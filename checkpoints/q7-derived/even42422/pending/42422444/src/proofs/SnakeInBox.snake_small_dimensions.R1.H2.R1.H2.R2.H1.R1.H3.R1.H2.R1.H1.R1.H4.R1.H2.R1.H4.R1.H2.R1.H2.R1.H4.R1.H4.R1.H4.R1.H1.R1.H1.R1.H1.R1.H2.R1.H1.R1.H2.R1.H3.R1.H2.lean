import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s27166 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136348770959412) (lf 57349) (lf 57349)) (node (lf 2885984291) (lf 13690830906) (lf 2885984291) (lf 2885984291)) (node (lf 6376005711) (lf 7453151215494289850380) (lf 6376005711) (lf 6376005711)) (node (lf 1007675) (lf 999890383050309670) (lf 1007675) (lf 1007675))) (node (node (lf 110511187435657) (lf 1138794) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941055131661) (lf 981896876067078220) (lf 26941055131661) (lf 26941055131661)) (node (lf 1818834) (lf 7010483405318030360596) (lf 1818834) (lf 1818834)) (node (lf 3162407) (lf 1071971067906097222) (lf 3162407) (lf 3162407))) (node (node (lf 14026940557) (lf 125351036928040) (lf 14026940557) (lf 14026940557)) (node (lf 104465954128038) (lf 139653412798566) (lf 104465954128038) (lf 104465954128038)) (node (lf 12986944728738600517664) (lf 855785094336987158) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3359067)) (node (node (lf 101715094462601) (lf 1035951066443415596) (lf 101715094462601) (lf 101715094462601)) (node (lf 12027628456416746422278) (lf 6493992579054663139336) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 136904835915977) (lf 7674593222366639472676) (lf 136904835915977) (lf 136904835915977)) (lf 900803497418096664))) (node (node (node (lf 1335429) (lf 139646432919563) (lf 1335429) (lf 1335429)) (node (lf 29140078338083) (lf 16643981370) (lf 29140078338083) (lf 29140078338083)) (node (lf 53331750395977) (lf 8191048000041778364428) (lf 53331750395977) (lf 53331750395977)) (node (lf 3195139) (lf 855780692129726512) (lf 3195139) (lf 3195139))) (node (node (lf 9887652990688889487364) (lf 981868287690637336) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4228243495) (lf 139651667968076) (lf 4228243495) (lf 4228243495)) (node (lf 12691792317210304249880) (lf 7674593213570546450452) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3211569)) (node (node (lf 14161191059) (lf 1117004865827602472) (lf 14161191059) (lf 14161191059)) (node (lf 11732696719620923834398) (lf 6051162634893771505672) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15369789603) (lf 6493992588950267789338) (lf 15369789603) (lf 15369789603)) (lf 3424613)) (node (node (lf 1319067) (lf 119852807700532) (lf 1319067) (lf 1319067)) (node (lf 48933703852101) (lf 8560036922513145774088) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315693613) (lf 8560081973902582349860) (lf 7315693613) (lf 7315693613)) (lf 9060122664))) (node (node (node (lf 1409392645) (lf 1035940073810214988) (lf 1409392645) (lf 1409392645)) (node (lf 10847144904496058220550) (lf 15435874368) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1008921229322158224) (lf 8560054939110678544396) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3195149) (lf 104465953390654) (lf 3195149) (lf 3195149))) (node (node (lf 647199) (lf 10201071640) (lf 647199) (lf 647199)) (node (lf 35737416622121) (lf 139652204838996) (lf 35737416622121) (lf 35737416622121)) (node (lf 122060489179290) (lf 81369766608916) (lf 122060489179290) (lf 122060489179290)) (lf 3440961)) (node (node (lf 14295441557) (lf 123151745187884) (lf 14295441557) (lf 14295441557)) (node (lf 15235375299) (lf 7453151213295266594824) (lf 15235375299) (lf 15235375299)) (node (lf 127558718603428) (lf 909811792090808346) (lf 127558718603428) (lf 127558718603428)) (lf 3359091)) (node (node (lf 6375596059) (lf 13690830900) (lf 6375596059) (lf 6375596059)) (node (lf 127557309112456) (lf 101164197281800) (lf 127557309112456) (lf 127557309112456)) (node (lf 1007735) (lf 999889283538681892) (lf 1007735) (lf 1007735)) (lf 1138728))) (node (node (node (lf 73735) (lf 14630838362) (lf 73735) (lf 73735)) (node (lf 57727112224777) (lf 9371954905720602493000) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933972369477) (lf 999876089399001100) (lf 48933972369477) (lf 48933972369477)) (node (lf 3227927) (lf 882809986475393086) (lf 3227927) (lf 3227927))) (node (node (lf 1695919) (lf 10201415704) (lf 1695919) (lf 1695919)) (node (lf 3959840803) (lf 126458870415456) (lf 3959840803) (lf 3959840803)) (node (lf 140202833862875) (lf 6125057705276382412822) (lf 140202833862875) (lf 140202833862875)) (lf 3195211)) (node (node (lf 1253401) (lf 1117002666804314156) (lf 1253401) (lf 1253401)) (node (lf 125908377182403) (lf 6051225685288554807304) (lf 125908377182403) (lf 125908377182403)) (node (lf 127558852821158) (lf 792721501253402656) (lf 127558852821158) (lf 127558852821158)) (lf 3506557)) (node (node (lf 35736342700049) (lf 15301640244) (lf 35736342700049) (lf 35736342700049)) (node (lf 51132458688525) (lf 8560226073697495678984) (lf 51132458688525) (lf 51132458688525)) (node (lf 958549) (lf 999900283486847014) (lf 958549) (lf 958549)) (lf 1138732)))) (node (node (node (node (lf 548869) (lf 109955995090955) (lf 548869) (lf 548869)) (node (lf 6644097059) (lf 1117009263874179130) (lf 6644097059) (lf 6644097059)) (node (lf 7449731147) (lf 8559955859918876213260) (lf 7449731147) (lf 7449731147)) (node (lf 2089087) (lf 7453277332776530870314) (lf 2089087) (lf 2089087))) (node (node (lf 900803497552822404) (lf 16644137080) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 59926403915789) (lf 8486511192379956658252) (lf 59926403915789) (lf 59926403915789)) (node (lf 14899888278) (lf 720657310145576980) (lf 14899888278) (lf 14899888278)) (node (lf 3309863) (lf 1071984262045827142) (lf 3309863) (lf 3309863))) (node (node (lf 11879587985) (lf 109955995140136) (lf 11879587985) (lf 11879587985)) (node (lf 16711622809) (lf 74775045799944) (lf 16711622809) (lf 16711622809)) (node (lf 15101313232) (lf 8560145016600784257046) (lf 15101313232) (lf 15101313232)) (lf 3211615)) (node (node (lf 101715631349897) (lf 1144037459110920236) (lf 101715631349897) (lf 101715631349897)) (node (lf 12027736546106338197510) (lf 7674584199774221926408) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136355080093896) (lf 828755800930730020) (lf 136355080093896) (lf 136355080093896)) (lf 981868290710913048))) (node (node (node (lf 1597575) (lf 524299) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 1035937872303685696) (lf 55528894341157) (lf 55528894341157)) (node (lf 12396644407632502259728) (lf 720652910891106316) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3318163) (lf 936845484885590064) (lf 3318163) (lf 3318163))) (node (node (lf 9887797121270128132100) (lf 1143997876691894296) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11879702695) (lf 119860995244116) (lf 11879702695) (lf 11879702695)) (node (lf 51133398212635) (lf 7453277320681902964756) (lf 51133398212635) (lf 51133398212635)) (lf 3391797)) (node (node (lf 14161240211) (lf 1026943867054456872) (lf 14161240211) (lf 14161240211)) (node (lf 35738356162593) (lf 7231754255613330292744) (lf 35738356162593) (lf 35738356162593)) (node (lf 1876069) (lf 7453232287984164061210) (lf 1876069) (lf 1876069)) (lf 3408231)) (node (node (lf 10805747853) (lf 524340) (lf 10805747853) (lf 10805747853)) (node (lf 57730333810761) (lf 828759097586614280) (lf 57730333810761) (lf 57730333810761)) (node (lf 69826438291503) (lf 7231979450987862016036) (lf 69826438291503) (lf 69826438291503)) (lf 109960223064104))) (node (node (node (lf 4630683653) (lf 1117004866834595916) (lf 4630683653) (lf 4630683653)) (node (lf 127005338427555) (lf 16643981376) (lf 127005338427555) (lf 127005338427555)) (node (lf 5704933443) (lf 792710506137124876) (lf 5704933443) (lf 5704933443)) (node (lf 3162383) (lf 1044942878038360132) (lf 3162383) (lf 3162383))) (node (node (lf 1187975) (lf 112160387203096) (lf 1187975) (lf 1187975)) (node (lf 11215841098488869093392) (lf 123159932829786) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6241869909) (lf 8560226080294565445652) (lf 6241869909) (lf 6241869909)) (lf 3178821)) (node (node (lf 1237015) (lf 139646432870444) (lf 1237015) (lf 1237015)) (node (lf 46734412161093) (lf 8559955857719852957704) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 6125057710773940551712) (lf 1892455) (lf 1892455)) (lf 3424633)) (node (node (lf 10805829787) (lf 1026937269984591924) (lf 10805829787) (lf 10805829787)) (node (lf 99739700883462732043010058) (lf 855758701897170952) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1007715) (lf 828759099599880230) (lf 1007715) (lf 1007715)) (lf 9328558124))) (node (node (node (lf 1122439) (lf 15033491552) (lf 1122439) (lf 1122439)) (node (lf 25841543503907) (lf 136352864600136) (lf 25841543503907) (lf 25841543503907)) (node (lf 102762974726248130400632900) (lf 8781695091172493295628) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3408153) (lf 1044939574134636606) (lf 3408153) (lf 3408153))) (node (node (lf 2214731789) (lf 4295327784) (lf 2214731789) (lf 2214731789)) (node (lf 1387172460461703188) (lf 1144037459111002208) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 140202833862863) (lf 7674584207470803320854) (lf 140202833862863) (lf 140202833862863)) (lf 3244369)) (node (node (lf 18143619768329) (lf 1008918473160097836) (lf 18143619768329) (lf 18143619768329)) (node (lf 117111478853765) (lf 693629114103578632) (lf 117111478853765) (lf 117111478853765)) (node (lf 66527500755045) (lf 882793492593016864) (lf 66527500755045) (lf 66527500755045)) (lf 3408255)) (node (node (lf 10625756967207516225552) (lf 868404) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 59928551661581) (lf 8781695088973470040072) (lf 59928551661581) (lf 59928551661581)) (node (lf 8523800679) (lf 8560145025396877279270) (lf 8523800679) (lf 8523800679)) (lf 9328607284)))) (node (node (node (node (lf 548875) (lf 119856096297018) (lf 548875) (lf 548875)) (node (lf 15235063971) (lf 15033172026) (lf 15235063971) (lf 15235063971)) (node (lf 14027448523) (lf 6493929530858903093260) (lf 14027448523) (lf 14027448523)) (node (lf 14093884496544902398014) (lf 101166478983210) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 221195) (lf 83566373699608) (lf 221195) (lf 221195)) (node (lf 1433647) (lf 9371954907919625748556) (lf 1433647) (lf 1433647)) (node (lf 66526426865737) (lf 7010501419716539875348) (lf 66526426865737) (lf 66526426865737)) (node (lf 3457321) (lf 1044949469739286608) (lf 3457321) (lf 3457321))) (node (node (lf 1204243) (lf 954873077803057192) (lf 1204243) (lf 1204243)) (node (lf 11585104751532957909018) (lf 792723702625468452) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101198496) (lf 82469278236694) (lf 15101198496) (lf 15101198496)) (lf 3342687)) (node (node (lf 828750302635278472) (lf 15435874348) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 57729259987013) (lf 8781388844198808289288) (lf 57729259987013) (lf 57729259987013)) (node (lf 61030076604459) (lf 828759099465662500) (lf 61030076604459) (lf 61030076604459)) (lf 1035911486239457304))) (node (node (node (lf 1597587) (lf 1008916277022687304) (lf 1597587) (lf 1597587)) (node (lf 125355399856260) (lf 1117004865827602496) (lf 125355399856260) (lf 125355399856260)) (node (lf 123709085556937) (lf 8560027917512914272268) (lf 123709085556937) (lf 123709085556937)) (node (lf 3383707) (lf 936845485422542896) (lf 3383707) (lf 3383707))) (node (node (lf 139275) (lf 1026904284635496472) (lf 139275) (lf 139275)) (node (lf 12819226795) (lf 9371954912317672259668) (lf 12819226795) (lf 12819226795)) (node (lf 104576584825608357357961242) (lf 101165002588180) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3522869)) (node (node (lf 46732801155093) (lf 1117018059967332392) (lf 46732801155093) (lf 46732801155093)) (node (lf 1597507) (lf 5682263782215928414216) (lf 1597507) (lf 1597507)) (node (lf 107598678058756990325784612) (lf 765696603746287642) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3359083)) (node (node (lf 87971266199692) (lf 1035937872303685684) (lf 87971266199692) (lf 87971266199692)) (node (lf 99135754527527676485861384) (lf 7674638242969750470664) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 140203773452495) (lf 8560145024297365651492) (lf 140203773452495) (lf 140203773452495)) (lf 123154362794024))) (node (node (node (lf 13221568645) (lf 14228185172) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663461) (lf 112163608428616) (lf 26940786663461) (lf 26940786663461)) (node (lf 14295916739) (lf 101164465569804) (lf 14295916739) (lf 14295916739)) (node (lf 3293455) (lf 130854232637510) (lf 3293455) (lf 3293455))) (node (node (lf 1302667) (lf 9150539907251877609496) (lf 1302667) (lf 1302667)) (node (lf 11879694480) (lf 126458467762266) (lf 11879694480) (lf 11879694480)) (node (lf 6241820749) (lf 8781695095570539806740) (lf 6241820749) (lf 6241820749)) (lf 3162439)) (node (node (lf 1252017190694215686) (lf 475180) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 55531042021381) (lf 6493929528659879837704) (lf 55531042021381) (lf 55531042021381)) (node (lf 65428391780423) (lf 738678305724858400) (lf 65428391780423) (lf 65428391780423)) (lf 3539321)) (node (node (lf 10671579287) (lf 1144030862041055284) (lf 10671579287) (lf 10671579287)) (node (lf 927853687049044106) (lf 882780299661443080) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 679987) (lf 8191147093527231856678) (lf 679987) (lf 679987)) (lf 9328656428))) (node (node (node (lf 40134926016521) (lf 1144039659006836836) (lf 40134926016521) (lf 40134926016521)) (node (lf 90068884478223274941366282) (lf 8265096220299510841420) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102762974726248130400518164) (lf 6124994653782087483412) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3244315) (lf 936856480538820676) (lf 3244315) (lf 3244315))) (node (node (lf 3288473609) (lf 360488) (lf 3288473609) (lf 3288473609)) (node (lf 12416606375) (lf 126459138850916) (lf 12416606375) (lf 12416606375)) (node (lf 17114587295) (lf 747680006213517334) (lf 17114587295) (lf 17114587295)) (lf 3391829)) (node (node (lf 48930482233365) (lf 1035944469373550636) (lf 48930482233365) (lf 48930482233365)) (node (lf 125907840311429) (lf 6125039683181291503624) (lf 125907840311429) (lf 125907840311429)) (node (lf 66527500738633) (lf 936836688792567840) (lf 66527500738633) (lf 66527500738633)) (lf 83571943604235)) (node (node (lf 123705863954585) (lf 109955995140154) (lf 123705863954585) (lf 123705863954585)) (node (lf 114912724033677) (lf 6051198665889813790732) (lf 114912724033677) (lf 114912724033677)) (node (lf 1693419988264583256) (lf 936839987327451174) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 116557292929076)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1105978) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 15435874362) (lf 12013887651) (lf 12013887651)) (node (lf 16040714443) (lf 6272586616372495335436) (lf 16040714443) (lf 16040714443)) (node (lf 17114579134) (lf 909828291610361904) (lf 17114579134) (lf 17114579134))) (node (node (lf 1269899) (lf 10200875032) (lf 1269899) (lf 1269899)) (node (lf 7449485359) (lf 13691076684) (lf 7449485359) (lf 7449485359)) (node (lf 53332287234073) (lf 738671708655091732) (lf 53332287234073) (lf 53332287234073)) (lf 3326251)) (node (node (lf 1812127763) (lf 13422362664) (lf 1812127763) (lf 1812127763)) (node (lf 69823350956091) (lf 101166881873968) (lf 69823350956091) (lf 69823350956091)) (node (lf 7181492323) (lf 999881586957287446) (lf 7181492323) (lf 7181492323)) (lf 3514795)) (node (node (lf 14698111123) (lf 139646433312812) (lf 14698111123) (lf 14698111123)) (node (lf 44535120453641) (lf 747672309632122888) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742821) (lf 7453277329477995986980) (lf 7315742821) (lf 7315742821)) (lf 1116976279532273688))) (node (node (node (lf 872488965) (lf 1117002668079775816) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 1117012562409111616) (lf 1368103) (lf 1368103)) (node (lf 1008921229322191048) (lf 828755799320117260) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3260681) (lf 8781695110963702595632) (lf 3260681) (lf 3260681))) (node (node (lf 253963) (lf 83569997725720) (lf 253963) (lf 253963)) (node (lf 16040583343) (lf 9371981933915436531796) (lf 16040583343) (lf 16040583343)) (node (lf 122610245001371) (lf 7453367392674450538516) (lf 122610245001371) (lf 122610245001371)) (lf 3244351)) (node (node (lf 10268876947) (lf 16643981352) (lf 10268876947) (lf 10268876947)) (node (lf 13624713411) (lf 6493920521460625080328) (lf 13624713411) (lf 13624713411)) (node (lf 128108474425509) (lf 792718201510559770) (lf 128108474425509) (lf 128108474425509)) (lf 3244399)) (node (node (lf 4228128799) (lf 954875276826345524) (lf 4228128799) (lf 4228128799)) (node (lf 128107132035209) (lf 8781442887394336833544) (lf 128107132035209) (lf 128107132035209)) (node (lf 131407076245678) (lf 1071946878650204196) (lf 131407076245678) (lf 131407076245678)) (lf 9329000488))) (node (node (node (lf 11074183301) (lf 1117009265149542484) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128487) (lf 116561655005256) (lf 57727649128487) (lf 57727649128487)) (node (lf 1728659) (lf 8560145011103226118156) (lf 1728659) (lf 1728659)) (node (lf 3227925) (lf 130854232637528) (lf 3227925) (lf 3227925))) (node (node (lf 1433735) (lf 125354526933016) (lf 1433735) (lf 1433735)) (node (lf 1466419) (lf 136354072559706) (lf 1466419) (lf 1466419)) (node (lf 12913153249393756454942) (lf 720658408449245206) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3293511)) (node (node (lf 10671562903) (lf 918844280247222316) (lf 10671562903) (lf 10671562903)) (node (lf 117111478853827) (lf 7674521149379438624776) (lf 117111478853827) (lf 117111478853827)) (node (lf 128108608643239) (lf 747685504979615776) (lf 128108608643239) (lf 128108608643239)) (lf 3391869)) (node (node (lf 14966579351) (lf 1035951066443415604) (lf 14966579351) (lf 14966579351)) (node (lf 1679437) (lf 74772696842248) (lf 1679437) (lf 1679437)) (node (lf 1728691) (lf 101166210400294) (lf 1728691) (lf 1728691)) (lf 125353654517804))) (node (node (node (lf 79791760605864921497911300) (lf 15436177510) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11678343306) (lf 9371900864724097204300) (lf 11678343306) (lf 11678343306)) (node (lf 117112082825364) (lf 6493947549655459119124) (lf 117112082825364) (lf 117112082825364)) (node (lf 3244321) (lf 1044946171204288582) (lf 3244321) (lf 3244321))) (node (node (lf 5436219409) (lf 123151745187880) (lf 5436219409) (lf 5436219409)) (node (lf 12416508055) (lf 139653278580836) (lf 12416508055) (lf 12416508055)) (node (lf 53332690018337) (lf 7231916392896497319958) (lf 53332690018337) (lf 53332690018337)) (lf 3178841)) (node (node (lf 10330573015638421438472) (lf 1144030862041055276) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 8412634141899923931268) (lf 7674566185375712411656) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282128667113555558440) (lf 1044923081460219936) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 83571943735320)) (node (node (lf 123705863905425) (lf 13422362682) (lf 123705863905425) (lf 123705863905425)) (node (lf 114362968211596) (lf 828743704692031500) (lf 114362968211596) (lf 114362968211596)) (node (lf 16712007864) (lf 8781559997477323096102) (lf 16712007864) (lf 16712007864)) (lf 1105972))))) (node (node (node (node (node (lf 90117) (lf 139646432870411) (lf 90117) (lf 90117)) (node (lf 3422855203) (lf 1008922871206674490) (lf 3422855203) (lf 3422855203)) (node (lf 7449747535) (lf 7674512144379207122956) (lf 7449747535) (lf 7449747535)) (node (lf 1007725) (lf 1044926379995103270) (lf 1007725) (lf 1007725))) (node (node (lf 684626317392527492) (lf 136348502524010) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 24741897609229) (lf 119860458373196) (lf 24741897609229) (lf 24741897609229)) (node (lf 14899888278) (lf 7231844334202947633172) (lf 14899888278) (lf 14899888278)) (node (lf 3211559) (lf 122052099637318) (lf 3211559) (lf 3211559))) (node (node (lf 10805715081) (lf 7114014760) (lf 10805715081) (lf 10805715081)) (node (lf 104465954128022) (lf 16643981418) (lf 104465954128022) (lf 104465954128022)) (node (lf 12986944728738600452128) (lf 1044936278686892054) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3391835)) (node (node (lf 88520954912905) (lf 123152416636972) (lf 88520954912905) (lf 88520954912905)) (node (lf 98531217785703672605851654) (lf 828752500516749320) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835899593) (lf 747687704002871332) (lf 136904835899593) (lf 136904835899593)) (lf 900803497686532120))) (node (node (node (lf 1597573) (lf 109960223064128) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 17046683706) (lf 29140078370853) (lf 29140078370853)) (node (lf 53331750363153) (lf 8781343810401557757964) (lf 53331750363153) (lf 53331750363153)) (node (lf 3227907) (lf 8560145030894435418160) (lf 3227907) (lf 3227907))) (node (node (lf 9887797105876965343236) (lf 1026904284635430936) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7449468967) (lf 8265123246295321624660) (lf 7449468967) (lf 7449468967)) (node (lf 12691900403601361141784) (lf 747678907909849108) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3244337)) (node (node (lf 10403111059) (lf 14227767336) (lf 10403111059) (lf 10403111059)) (node (lf 17114325167) (lf 6124949611188743929864) (lf 17114325167) (lf 17114325167)) (node (lf 15504007363) (lf 7453223280784909303834) (lf 15504007363) (lf 15504007363)) (lf 3457381)) (node (node (lf 10403094669) (lf 7114014772) (lf 10403094669) (lf 10403094669)) (node (lf 44535120437257) (lf 6494019600652427411464) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315497005) (lf 8781442902787499622436) (lf 7315497005) (lf 7315497005)) (lf 9328558120))) (node (node (node (lf 2483134469) (lf 112159515033676) (lf 2483134469) (lf 2483134469)) (node (lf 10847144907794660253702) (lf 1144040757645852736) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1008921229187940496) (lf 7010555458514021908492) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3244301) (lf 1044939579503476798) (lf 3244301) (lf 3244301))) (node (node (lf 647215) (lf 7822320290746845429784) (lf 647215) (lf 647215)) (node (lf 35737416605737) (lf 9372062998708729348180) (lf 35737416605737) (lf 35737416605737)) (node (lf 120410617757850) (lf 999880487445512212) (lf 120410617757850) (lf 120410617757850)) (lf 3506497)) (node (node (lf 117108257235077) (lf 7113965612) (lf 117108257235077) (lf 117108257235077)) (node (lf 1613893) (lf 7674512142180183867400) (lf 1613893) (lf 1613893)) (node (lf 1044961022799544484) (lf 936833390257684506) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3252619)) (node (node (lf 4228112407) (lf 1117004865827602484) (lf 4228112407) (lf 4228112407)) (node (lf 1044949476249731208) (lf 1044936277747367944) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 974947) (lf 1071946878650351652) (lf 974947) (lf 974947)) (lf 136348502523944))) (node (node (node (lf 188423) (lf 14630871130) (lf 188423) (lf 188423)) (node (lf 57727649128457) (lf 125357748158536) (lf 57727649128457) (lf 57727649128457)) (node (lf 46734814781461) (lf 1044912086343794700) (lf 46734814781461) (lf 46734814781461)) (node (lf 3277079) (lf 936853181466984510) (lf 3277079) (lf 3277079))) (node (node (lf 7600842271574581133446) (lf 136349643374616) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466531) (lf 9371981940512506298464) (lf 1466531) (lf 1466531)) (node (lf 15101321423) (lf 6272631657866327261206) (lf 15101321423) (lf 15101321423)) (lf 3342667)) (node (node (lf 18143619768341) (lf 1144024264971190316) (lf 18143619768341) (lf 18143619768341)) (node (lf 117111747322053) (lf 6125012661583527231496) (lf 117111747322053) (lf 117111747322053)) (node (lf 130857454854310) (lf 855785095008075808) (lf 130857454854310) (lf 130857454854310)) (lf 3539325)) (node (node (lf 53330676293657) (lf 1117018059967332404) (lf 53330676293657) (lf 53330676293657)) (node (lf 59928551710733) (lf 8781587002582412951560) (lf 59928551710733) (lf 59928551710733)) (node (lf 958517) (lf 1044936279760633894) (lf 958517) (lf 958517)) (lf 136348770959404)))) (node (node (node (node (lf 155655) (lf 112159514787898) (lf 155655) (lf 155655)) (node (lf 11208532131) (lf 1144030862041055290) (lf 11208532131) (lf 11208532131)) (node (lf 6375989319) (lf 8781316788803793485836) (lf 6375989319) (lf 6375989319)) (node (lf 69826438225983) (lf 792726998811541546) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 900803498022609030) (lf 17046757502) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11068532859376786292772) (lf 1008918473831350348) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 53332287332425) (lf 8560009907512451268628) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326247) (lf 999910174259609674) (lf 3326247) (lf 3326247))) (node (node (lf 14027071633) (lf 125351036977192) (lf 14027071633) (lf 14027071633)) (node (lf 16644513944) (lf 666609718516678668) (lf 16644513944) (lf 16644513944)) (node (lf 15101313184) (lf 882787995034877974) (lf 15101313184) (lf 15101313184)) (lf 3244383)) (node (node (lf 720660063086346376) (lf 1035953265466703916) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1646665) (lf 738665111585325064) (lf 1646665) (lf 1646665)) (node (lf 136355080077512) (lf 7010528450110397169700) (lf 136355080077512) (lf 136355080077512)) (lf 1008889888475185176))) (node (node (node (lf 1204363) (lf 136348502523968) (lf 1204363) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 13422362688) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912858317001) (lf 6493992581253686394892) (lf 114912858317001) (lf 114912858317001)) (node (lf 3350935) (lf 96762929397808) (lf 3350935) (lf 3350935))) (node (node (lf 13758505101) (lf 900803493190074392) (lf 13758505101) (lf 13758505101)) (node (lf 12819243183) (lf 9371927890719907987540) (lf 12819243183) (lf 12819243183)) (node (lf 52232909840411) (lf 7674638249566820237332) (lf 52232909840411) (lf 52232909840411)) (lf 3424565)) (node (node (lf 7748434236364146507923) (lf 15033172008) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 175926223028272) (lf 630578719320277000) (lf 175926223028272) (lf 175926223028272)) (node (lf 57731139018789) (lf 6494019610548032061466) (lf 57731139018789) (lf 57731139018789)) (lf 3457383)) (node (node (lf 1319061) (lf 918844280247222324) (lf 1319061) (lf 1319061)) (node (lf 48933703852041) (lf 7231916385199915925512) (lf 48933703852041) (lf 48933703852041)) (node (lf 13503516619794991923246) (lf 855774093852000292) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 109960491499560))) (node (node (node (lf 9463472261) (lf 1117004867103031372) (lf 9463472261) (lf 9463472261)) (node (lf 15503515811) (lf 17046683712) (lf 15503515811) (lf 15503515811)) (node (lf 5704933395) (lf 8191147079233580695564) (lf 5704933395) (lf 5704933395)) (node (lf 3211535) (lf 114361557975110) (lf 3211535) (lf 3211535))) (node (node (lf 1302673) (lf 9371864807339775852568) (lf 1302673) (lf 1302673)) (node (lf 11215908654132681310224) (lf 9150593986731289870426) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 6241869901) (lf 999880487445659668) (lf 6241869901) (lf 6241869901)) (lf 3195205)) (node (node (lf 10256524826167014998022) (lf 116553870164012) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 55530505183301) (lf 5903633718300100444168) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029942616135) (lf 6493992592248802672672) (lf 61029942616135) (lf 61029942616135)) (lf 3449251)) (node (node (lf 10805829783) (lf 1035944469373550644) (lf 10805829783) (lf 10805829783)) (node (lf 99740291179273090748661770) (lf 882780298453483528) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1007699) (lf 792724798580326438) (lf 1007699) (lf 1007699)) (lf 3892674571))) (node (node (node (lf 1237127) (lf 1117015861950873696) (lf 1237127) (lf 1237127)) (node (lf 58826892337187) (lf 139651399532616) (lf 58826892337187) (lf 58826892337187)) (node (lf 102762974726248130400632852) (lf 5682272796012252938260) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3490073) (lf 936856480001867844) (lf 3490073) (lf 3490073))) (node (node (lf 3288473613) (lf 109955994976296) (lf 3288473613) (lf 3288473613)) (node (lf 11363716796102272647188) (lf 136354475212896) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 140202833862815) (lf 738672808166719510) (lf 140202833862815) (lf 140202833862815)) (lf 3260753)) (node (node (lf 48930482233367) (lf 13690830892) (lf 48930482233367) (lf 48930482233367)) (node (lf 125907571875973) (lf 7453178234893030866952) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731273498665) (lf 7674728328156437577760) (lf 57731273498665) (lf 57731273498665)) (lf 3441023)) (node (node (lf 87046201075363972919787536) (lf 139646433312820) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 114912724082885) (lf 5534689831825006821388) (lf 114912724082885) (lf 114912724082885)) (node (lf 2039929) (lf 882796791127900198) (lf 2039929) (lf 2039929)) (lf 4295393291)))) (node (node (node (node (lf 286739) (lf 125353654517818) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 1117015860944044090) (lf 11476983971) (lf 11476983971)) (node (lf 14966989007) (lf 675616914617319436) (lf 14966989007) (lf 14966989007)) (node (lf 140203773386943) (lf 1044936280029069354) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 352267) (lf 83566776352792) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 125358016593996) (lf 3288719403) (lf 3288719403)) (node (lf 48933972287513) (lf 7231862348601457147924) (lf 48933972287513) (lf 48933972287513)) (node (lf 3522857) (lf 8781695128555888640080) (lf 3522857) (lf 3522857))) (node (node (lf 1543675923) (lf 1008916274136809512) (lf 1543675923) (lf 1543675923)) (node (lf 11585104751532957843482) (lf 101166210785318) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1859683) (lf 999881586957139990) (lf 1859683) (lf 1859683)) (lf 3408225)) (node (node (lf 1269787) (lf 1144040757645852716) (lf 1269787) (lf 1269787)) (node (lf 40136939708425) (lf 6494001586253917896712) (lf 40136939708425) (lf 40136939708425)) (node (lf 109412288176133265261609034) (lf 7010555471708161441828) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 83569997447179))) (node (node (node (lf 1597603) (lf 1026930675532202056) (lf 1597603) (lf 1597603)) (node (lf 125355399856260) (lf 14227767360) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912724066449) (lf 828753600296828940) (lf 114912724066449) (lf 114912724066449)) (node (lf 3178761) (lf 999895880608448560) (lf 3178761) (lf 3178761))) (node (node (lf 253969) (lf 10200973336) (lf 253969) (lf 253969)) (node (lf 16040452267) (lf 125358553464916) (lf 16040452267) (lf 16040452267)) (node (lf 104576584816600607743361050) (lf 855765298966937620) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3359035)) (node (node (lf 10182836929063844724740) (lf 15435874344) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 4765294659) (lf 5903624711100845686792) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076771388835266596) (lf 7453250302382673575962) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391851)) (node (node (lf 1302559) (lf 13422362676) (lf 1302559) (lf 1302559)) (node (lf 128107132035269) (lf 792708307113869320) (lf 128107132035269) (lf 128107132035269)) (node (lf 140203773452463) (lf 882795692824231972) (lf 140203773452463) (lf 140203773452463)) (lf 125353654517800))) (node (node (node (lf 10000375941) (lf 14227767307) (lf 10000375941) (lf 10000375941)) (node (lf 22542605918217) (lf 9150503904843137646664) (lf 22542605918217) (lf 22542605918217)) (node (lf 14295916691) (lf 936849886958714892) (lf 14295916691) (lf 14295916691)) (node (lf 3326223) (lf 1044946176573243466) (lf 3326223) (lf 3326223))) (node (node (lf 1433739) (lf 119856968712216) (lf 1433739) (lf 1433739)) (node (lf 11879694480) (lf 14630600794) (lf 11879694480) (lf 11879694480)) (node (lf 1826911) (lf 6272586621870053474326) (lf 1826911) (lf 1826911)) (lf 3211591)) (node (node (lf 1252017190627065862) (lf 125351036977196) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 97926090784102505085681668) (lf 7010438362724686807048) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029808136231) (lf 6494001599448057430048) (lf 61029808136231) (lf 61029808136231)) (lf 3187075)) (node (node (lf 12819095707) (lf 1008926169741606964) (lf 12819095707) (lf 12819095707)) (node (lf 981897982156300426) (lf 8781532959386884407304) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 111830139851395718072385586) (lf 8560081975002093977638) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 109960491499564))) (node (node (node (lf 40134926082057) (lf 126453166194790) (lf 40134926082057) (lf 40134926082057)) (node (lf 90068884532267569981440010) (lf 8486457149184428113996) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 117112149942421) (lf 6493929535256949604372) (lf 117112149942421) (lf 117112149942421)) (node (lf 3277083) (lf 999906875724726340) (lf 3277083) (lf 3277083))) (node (node (lf 5435957257) (lf 136347495268392) (lf 5435957257) (lf 5435957257)) (node (lf 12416606359) (lf 9371981942711529554020) (lf 12416606359) (lf 12416606359)) (node (lf 9371954918371161129118) (lf 7674593214670058078230) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3424597)) (node (node (lf 48929945329673) (lf 116555346772012) (lf 48929945329673) (lf 48929945329673)) (node (lf 125908377182341) (lf 6493974564656153624584) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500738601) (lf 87966836375584) (lf 66527500738601) (lf 66527500738601)) (lf 9060024331)) (node (node (lf 10805780625) (lf 524346) (lf 10805780625) (lf 10805780625)) (node (lf 114362968260804) (lf 6124985642184786214924) (lf 114362968260804) (lf 114362968260804)) (node (lf 1693419988130267224) (lf 91265371258918) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 123154362794036)))) (node (node (node (node (lf 1106053) (lf 475147) (lf 1106053) (lf 1106053)) (node (lf 15235113123) (lf 868410) (lf 15235113123) (lf 15235113123)) (node (lf 16040845519) (lf 7010456379322219577356) (lf 16040845519) (lf 16040845519)) (node (lf 140203706269886) (lf 101166881636400) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1400971) (lf 83566373732376) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 1117004865827848268) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769369) (lf 6494001592850987663380) (lf 66526963769369) (lf 66526963769369)) (lf 3391789)) (node (node (lf 10134659219) (lf 981896874993221672) (lf 10134659219) (lf 10134659219)) (node (lf 69823350956063) (lf 96765278355504) (lf 69823350956063) (lf 69823350956063)) (node (lf 6913024035) (lf 1044917583902081046) (lf 6913024035) (lf 6913024035)) (lf 3539297)) (node (node (lf 981871590588432522) (lf 16643981356) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 57730333745223) (lf 7674593206973476683784) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315742797) (lf 7674638258362913259556) (lf 7315742797) (lf 7315742797)) (lf 1143997877296545816))) (node (node (node (lf 1409359877) (lf 954875280517398604) (lf 1409359877) (lf 1409359877)) (node (lf 56627600613411) (lf 15033172032) (lf 56627600613411) (lf 56627600613411)) (node (lf 8265082710607389065360) (lf 7010528436916257636364) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3293449) (lf 882809992917844030) (lf 3293449) (lf 3293449))) (node (node (lf 385035) (lf 10201022488) (lf 385035) (lf 385035)) (node (lf 8781505959783715651750) (lf 14227947604) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 120410684874907) (lf 7674728321559367811092) (lf 120410684874907) (lf 120410684874907)) (lf 3309887)) (node (node (lf 117108257235091) (lf 17046683688) (lf 117108257235091) (lf 117108257235091)) (node (lf 14161584323) (lf 7010429355525432049672) (lf 14161584323) (lf 14161584323)) (node (lf 125909316706469) (lf 7453277323980437848090) (lf 125909316706469) (lf 125909316706469)) (lf 3285391)) (node (node (lf 6375612447) (lf 981896874993221684) (lf 6375612447) (lf 6375612447)) (node (lf 127557309112516) (lf 882806691161735176) (lf 127557309112516) (lf 127557309112516)) (node (lf 139654017433774) (lf 936838888352776228) (lf 139654017433774) (lf 139654017433774)) (lf 327687))) (node (node (node (lf 13221666949) (lf 1008926172627337306) (lf 13221666949) (lf 13221666949)) (node (lf 57727112241161) (lf 9371900862525073948744) (lf 57727112241161) (lf 57727112241161)) (node (lf 14698569923) (lf 909804095509413900) (lf 14698569923) (lf 14698569923)) (node (lf 3326229) (lf 1071984267011932264) (lf 3326229) (lf 3326229))) (node (node (lf 1695879) (lf 9371972893730832941080) (lf 1695879) (lf 1695879)) (node (lf 3959857203) (lf 139652607492186) (lf 3959857203) (lf 3959857203)) (node (lf 105785658228184424664121374) (lf 7674566193072293806102) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3342663)) (node (node (lf 1253527) (lf 981894675969933356) (lf 1253527) (lf 1253527)) (node (lf 125907571876035) (lf 675614716802023432) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407277777063) (lf 765699902281170976) (lf 131407277777063) (lf 131407277777063)) (lf 3416479)) (node (node (lf 14966841503) (lf 15033172020) (lf 14966841503) (lf 14966841503)) (node (lf 44535388921925) (lf 1044909887320539144) (lf 44535388921925) (lf 44535388921925)) (node (lf 15168323762) (lf 909828290939273254) (lf 15168323762) (lf 15168323762)) (lf 9329000492))) (node (node (node (lf 79791760605869319544422404) (lf 1144040758518464614) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11476942986) (lf 8265123241897275113548) (lf 11476942986) (lf 11476942986)) (node (lf 117112082825364) (lf 7453178241490100633620) (lf 117112082825364) (lf 117112082825364)) (node (lf 3277089) (lf 1071967769371164742) (lf 3277089) (lf 3277089))) (node (node (lf 9731940489) (lf 426024) (lf 9731940489) (lf 9731940489)) (node (lf 12819259543) (lf 15435907174) (lf 12819259543) (lf 12819259543)) (node (lf 53332689952801) (lf 792716002487304214) (lf 53332689952801) (lf 53332689952801)) (lf 3227993)) (node (node (lf 88520954929301) (lf 1008926169741606956) (lf 88520954929301) (lf 88520954929301)) (node (lf 8412670170696942895236) (lf 720650713075810312) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282196222757367775272) (lf 6494001601647080685604) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 83571943768088)) (node (node (lf 1008894837821472912) (lf 981896874993221690) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1695823) (lf 7010429357724455305228) (lf 1695823) (lf 1695823)) (node (lf 1040507) (lf 936839987864404006) (lf 1040507) (lf 1040507)) (lf 425995))))) (node (node (node (node (node (lf 155653) (lf 139647305891892) (lf 155653) (lf 155653)) (node (lf 2886000675) (lf 116555346772026) (lf 2886000675) (lf 2886000675)) (node (lf 5302214727) (lf 666609716570521612) (lf 5302214727) (lf 5302214727)) (node (lf 893021) (lf 828759099868315690) (lf 893021) (lf 893021))) (node (node (lf 7379382255801213173892) (lf 16644104312) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26941055082509) (lf 9150566957436944203852) (lf 26941055082509) (lf 26941055082509)) (node (lf 1720470) (lf 720657308937617428) (lf 1720470) (lf 1720470)) (node (lf 3227943) (lf 127550328864838) (lf 3227943) (lf 3227943))) (node (node (lf 11879456905) (lf 475176) (lf 11879456905) (lf 11879456905)) (node (lf 101167016493206) (lf 17046683754) (lf 101167016493206) (lf 101167016493206)) (node (lf 12986944728738332016672) (lf 855766397270605846) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3440987)) (node (node (lf 101715631349909) (lf 15033172012) (lf 101715631349909) (lf 101715631349909)) (node (lf 12027736542807803314182) (lf 738665110377365512) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 136355080093924) (lf 8560036937906308562980) (lf 136355080093924) (lf 136355080093924)) (lf 918817895927611416))) (node (node (node (lf 1204359) (lf 125353654517824) (lf 1204359) (lf 1204359)) (node (lf 55528357437477) (lf 918844280247222336) (lf 55528357437477) (lf 55528357437477)) (node (lf 101553310987325458780586000) (lf 6051252709085342334988) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3252619) (lf 882802288686039088) (lf 3252619) (lf 3252619))) (node (node (lf 81000834017446539126980612) (lf 10200907800) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449600047) (lf 8486484175180238897236) (lf 7449600047) (lf 7449600047)) (node (lf 12691900407449987383320) (lf 828759098391920660) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3309873)) (node (node (lf 12013723795) (lf 1008926169741606952) (lf 12013723795) (lf 12013723795)) (node (lf 17114325151) (lf 6272523563778688778248) (lf 17114325151) (lf 17114325151)) (node (lf 15504007331) (lf 6272640667264605274138) (lf 15504007331) (lf 15504007331)) (lf 3506533)) (node (node (lf 1269909) (lf 475188) (lf 1269909) (lf 1269909)) (node (lf 48933166948361) (lf 7010528434717234380808) (lf 48933166948361) (lf 48933166948361)) (node (lf 1957999) (lf 101166076330020) (lf 1957999) (lf 1957999)) (lf 9060220968))) (node (node (node (lf 4630618117) (lf 13691314252) (lf 4630618117) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 868416) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1728595) (lf 7231916387398939181068) (lf 1728595) (lf 1728595)) (node (lf 3260685) (lf 107764488126532) (lf 3260685) (lf 3260685))) (node (node (lf 81605370723245044590002182) (lf 8265042148516679974936) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35737416605713) (lf 8486511200076538052698) (lf 35737416605713) (lf 35737416605713)) (node (lf 999919527894007962) (lf 7674755343157132083220) (lf 999919527894007962) (lf 999919527894007962)) (lf 3522881)) (node (node (lf 14295408773) (lf 426028) (lf 14295408773) (lf 14295408773)) (node (lf 46734143692867) (lf 666607517547266056) (lf 46734143692867) (lf 46734143692867)) (node (lf 125909249589412) (lf 84668301492250) (lf 125909249589412) (lf 125909249589412)) (lf 3375481)) (node (node (lf 6375596055) (lf 1144026463994478644) (lf 6375596055) (lf 6375596055)) (node (lf 1663051) (lf 855758700689211400) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 8781695104366632828964) (lf 974931) (lf 974931)) (lf 139646432772107))) (node (node (node (lf 319495) (lf 1117012563684425818) (lf 319495) (lf 319495)) (node (lf 10920940888539839889416) (lf 126457259802696) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 51133264076869) (lf 1071933684510670860) (lf 51133264076869) (lf 51133264076869)) (node (lf 3293463) (lf 104459510792254) (lf 3293463) (lf 3293463))) (node (node (lf 1187857) (lf 139648178307096) (lf 1187857) (lf 1187857)) (node (lf 1466515) (lf 15033253984) (lf 1466515) (lf 1466515)) (node (lf 17114603743) (lf 6493992586751244533782) (lf 17114603743) (lf 17114603743)) (lf 3178833)) (node (node (lf 13745439023113) (lf 954875276826345516) (lf 13745439023113) (lf 13745439023113)) (node (lf 125907840344261) (lf 6272586614173472079880) (lf 125907840344261) (lf 125907840344261)) (node (lf 130857387704486) (lf 7231979448788838760480) (lf 130857387704486) (lf 130857387704486)) (lf 3359103)) (node (node (lf 10625612834976808763408) (lf 15435874356) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 44535388872717) (lf 1044909887320686600) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523817079) (lf 1071957877524906022) (lf 8523817079) (lf 8523817079)) (lf 139646432804875)))) (node (node (node (node (lf 155659) (lf 116553870163979) (lf 155659) (lf 155659)) (node (lf 11476967587) (lf 1008926169741606970) (lf 11476967587) (lf 11476967587)) (node (lf 7449731143) (lf 6051207673089068548108) (lf 7449731143) (lf 7449731143)) (node (lf 14093884496544902529118) (lf 8560081977201117233194) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1138699) (lf 17046683659) (lf 1138699) (lf 1138699)) (node (lf 11068532857727317475340) (lf 123158993305676) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 66526963769429) (lf 6125057704176870785044) (lf 66526963769429) (lf 66526963769429)) (node (lf 3408169) (lf 8781695125257353756746) (lf 3408169) (lf 3408169))) (node (node (lf 14027202705) (lf 524328) (lf 14027202705) (lf 14027202705)) (node (lf 34638576050203) (lf 666609718919331852) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709957996704) (lf 882787996242837526) (lf 123709957996704) (lf 123709957996704)) (lf 3277151)) (node (node (lf 828750302635278484) (lf 15301640236) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 44535120453701) (lf 8191093033839028895752) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030211084363) (lf 765702102512386084) (lf 61030211084363) (lf 61030211084363)) (lf 1008889888743620632))) (node (node (node (lf 1335435) (lf 954873081225707592) (lf 1335435) (lf 1335435)) (node (lf 11074289796) (lf 981896874993221696) (lf 11074289796) (lf 11074289796)) (node (lf 123709085573325) (lf 7010501415318493364236) (lf 123709085573325) (lf 123709085573325)) (node (lf 3449251) (lf 1044931877553094704) (lf 3449251) (lf 3449251))) (node (node (lf 13758472325) (lf 954846689523826712) (lf 13758472325) (lf 13758472325)) (node (lf 16040468655) (lf 8486511196778003169364) (lf 16040468655) (lf 16040468655)) (node (lf 50033349713947) (lf 792714904183635988) (lf 50033349713947) (lf 50033349713947)) (lf 3473717)) (node (node (lf 1220629) (lf 1117015860944044072) (lf 1220629) (lf 1220629)) (node (lf 175926223028256) (lf 630578720528236552) (lf 175926223028256) (lf 175926223028256)) (node (lf 107598678076773038304280644) (lf 828755800259641370) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3309929)) (node (node (lf 1319053) (lf 954873077803057204) (lf 1319053) (lf 1319053)) (node (lf 57729796874249) (lf 792708305905909768) (lf 57729796874249) (lf 57729796874249)) (node (lf 13503584176538449985582) (lf 7674701308757696561188) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 112159246352424))) (node (node (node (lf 10000343173) (lf 981901276328181844) (lf 10000343173) (lf 10000343173)) (node (lf 15503581351) (lf 7822338331533634011208) (lf 15503581351) (lf 15503581351)) (node (lf 1745107) (lf 8560081960708442816524) (lf 1745107) (lf 1745107)) (node (lf 3244303) (lf 12348751942) (lf 3244303) (lf 3244303))) (node (node (lf 1433745) (lf 8486457120597125791768) (lf 1433745) (lf 1433745)) (node (lf 11879694480) (lf 9371954915616207143002) (lf 11879694480) (lf 11879694480)) (node (lf 6510321749) (lf 1044916484390453268) (lf 6510321749) (lf 6510321749)) (lf 3227973)) (node (node (lf 10256524826167014998022) (lf 125351036928044) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 55531042054213) (lf 6051207670890045292552) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029942616103) (lf 738678304516898848) (lf 61029942616103) (lf 61029942616103)) (lf 3473785)) (node (node (lf 12819112095) (lf 14227767348) (lf 12819112095) (lf 12819112095)) (node (lf 99740291233317385788735498) (lf 7453367386077380771848) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1007667) (lf 7674638259462424887334) (lf 1007667) (lf 1007667)) (lf 9328607276))) (node (node (node (lf 1368199) (lf 15301927012) (lf 1368199) (lf 1368199)) (node (lf 58827831877675) (lf 9372062992111659581512) (lf 58827831877675) (lf 58827831877675)) (node (lf 102762974708232082422267924) (lf 5903633724897170210836) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3162395) (lf 107758045675588) (lf 3162395) (lf 3162395))) (node (node (lf 5435957261) (lf 123151745122344) (lf 5435957261) (lf 5435957261)) (node (lf 1387172460461588500) (lf 139653010145376) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 17114587355) (lf 6494001593950499291158) (lf 17114587355) (lf 17114587355)) (lf 3342673)) (node (node (lf 48929945346057) (lf 1117004865827602476) (lf 48929945346057) (lf 48929945346057)) (node (lf 125908377247941) (lf 693629115311538184) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500755017) (lf 882793493800976416) (lf 66527500755017) (lf 66527500755017)) (lf 3473791)) (node (node (lf 10805829785) (lf 16643981364) (lf 10805829785) (lf 10805829785)) (node (lf 114912724082829) (lf 5682263784414951669772) (lf 114912724082829) (lf 114912724082829)) (node (lf 13872496543863466164312) (lf 882796792335859750) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 9328656436)))) (node (node (node (node (lf 548883) (lf 126453166161978) (lf 548883) (lf 548883)) (node (lf 12013854883) (lf 125351439925306) (lf 12013854883) (lf 12013854883)) (node (lf 16040730831) (lf 675616915825278988) (lf 16040730831) (lf 16040730831)) (node (lf 17114710238) (lf 855785096081817648) (lf 17114710238) (lf 17114710238))) (node (node (lf 614411) (lf 900803493189976088) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 126457528238156) (lf 3288719399) (lf 3288719399)) (node (lf 66526426865689) (lf 738671707447132180) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162411) (lf 1044957166320730200) (lf 3162411) (lf 3162411))) (node (node (lf 1812111379) (lf 1035937872303685672) (lf 1812111379) (lf 1812111379)) (node (lf 11585104749883086422042) (lf 101166210834470) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6913040483) (lf 1044917583901933590) (lf 6913040483) (lf 6913040483)) (lf 3440993)) (node (node (lf 10404224882845061103626) (lf 868396) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 48933703852103) (lf 828753600028393480) (lf 48933703852103) (lf 48933703852103)) (node (lf 109412288176133265261609002) (lf 7231916400593078714404) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 10201653272))) (node (node (node (lf 7158066364012550996100) (lf 13422878792) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125355399856260) (lf 1008926169741606976) (lf 125355399856260) (lf 125355399856260)) (node (lf 123709085556881) (lf 747674508655378444) (lf 123709085556881) (lf 123709085556881)) (node (lf 3211529) (lf 1044931877553242160) (lf 3211529) (lf 3211529))) (node (node (lf 385041) (lf 954846689523875864) (lf 385041) (lf 385041)) (node (lf 12819226791) (lf 9371972926716181774420) (lf 12819226791) (lf 12819226791)) (node (lf 122610245066955) (lf 8560145015501272629268) (lf 122610245066955) (lf 122610245066955)) (lf 3391803)) (node (node (lf 10182981044251920580612) (lf 1144040757645852712) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 5033730115) (lf 6051198663690790535176) (lf 5033730115) (lf 5033730115)) (node (lf 107598678076773038304034852) (lf 7674611231267590848538) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3457387)) (node (node (lf 2214846491) (lf 1117002666804314164) (lf 2214846491) (lf 2214846491)) (node (lf 114912455598217) (lf 8191147077034557440008) (lf 114912455598217) (lf 114912455598217)) (node (lf 139654017630414) (lf 936838887815823396) (lf 139654017630414) (lf 139654017630414)) (lf 126452897726504))) (node (node (node (lf 11074117765) (lf 14228217940) (lf 11074117765) (lf 11074117765)) (node (lf 57727112241189) (lf 9371864833728054919240) (lf 57727112241189) (lf 57727112241189)) (node (lf 1794259) (lf 1044936278015803404) (lf 1794259) (lf 1794259)) (node (lf 3178773) (lf 114361558040656) (lf 3178773) (lf 3178773))) (node (node (lf 1695883) (lf 8486511163792654336024) (lf 1695883) (lf 1695883)) (node (lf 11879694480) (lf 1117012562409242714) (lf 11879694480) (lf 11879694480)) (node (lf 69825498701915) (lf 693636810684973078) (lf 69825498701915) (lf 69825498701915)) (lf 3227975)) (node (node (lf 10268893331) (lf 524332) (lf 10268893331) (lf 10268893331)) (node (lf 97926681079912863791333380) (lf 7231799291609604079624) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798918) (lf 828753601639006240) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3219847)) (node (node (lf 14966579355) (lf 14630469684) (lf 14966579355) (lf 14966579355)) (node (lf 981896882577490058) (lf 909801896486158344) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1859795) (lf 855785095410728998) (lf 1859795) (lf 1859795)) (lf 116553870049291))) (node (node (node (lf 79790579942186610048679940) (lf 15436144742) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 95668988559498) (lf 954875278302806092) (lf 95668988559498) (lf 95668988559498)) (node (lf 14295908548) (lf 7010438369321756573716) (lf 14295908548) (lf 14295908548)) (node (lf 3178785) (lf 1071964470836396100) (lf 3178785) (lf 3178785))) (node (node (lf 3288604689) (lf 139646432804904) (lf 3288604689) (lf 3288604689)) (node (lf 12819308711) (lf 15301689444) (lf 12819308711) (lf 12819308711)) (node (lf 1843297) (lf 747680007421476886) (lf 1843297) (lf 1843297)) (lf 3490133)) (node (node (lf 48930482233353) (lf 14227767340) (lf 48930482233353) (lf 48930482233353)) (node (lf 8412670172896167502018) (lf 7231844327605877866504) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 57731139051561) (lf 1044923081460072480) (lf 57731139051561) (lf 57731139051561)) (lf 112159246352395)) (node (node (lf 15100813465) (lf 136347495432250) (lf 15100813465) (lf 15100813465)) (node (lf 114362968260748) (lf 6272559594774731063308) (lf 114362968260748) (lf 114362968260748)) (node (lf 2040040) (lf 1044926379994955814) (lf 2040040) (lf 2040040)) (lf 125353654517812)))) (node (node (node (node (lf 1138821) (lf 1138746) (lf 1138821) (lf 1138821)) (node (lf 8338730055520019054755) (lf 136347495776314) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1712209) (lf 693631313126834188) (lf 1712209) (lf 1712209)) (node (lf 3162371) (lf 1044936280431722544) (lf 3162371) (lf 3162371))) (node (node (lf 1663115) (lf 83567179038744) (lf 1663115) (lf 1663115)) (node (lf 4228243499) (lf 1144026463994724428) (lf 4228243499) (lf 4228243499)) (node (lf 66526426767385) (lf 828753600833699860) (lf 66526426767385) (lf 66526426767385)) (lf 3457325)) (node (node (lf 10403094675) (lf 1008918473160097832) (lf 10403094675) (lf 10403094675)) (node (lf 69823216705567) (lf 5460866824533992112136) (lf 69823216705567) (lf 69823216705567)) (node (lf 15504023779) (lf 6272613645666841002010) (lf 15504023779) (lf 15504023779)) (lf 3375461)) (node (node (lf 10805797013) (lf 17046683692) (lf 10805797013) (lf 10805797013)) (node (lf 48933166964745) (lf 747672310840082440) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315742765) (lf 792723700276658212) (lf 7315742765) (lf 7315742765)) (lf 9060057128))) (node (node (node (lf 2483101701) (lf 981896878281670732) (lf 2483101701) (lf 2483101701)) (node (lf 10846892702916925472774) (lf 1117015860944044096) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 941365585509941392) (lf 7453250294686092181516) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3326217) (lf 104465953243198) (lf 3326217) (lf 3326217))) (node (node (lf 647179) (lf 1116976278525132824) (lf 647179) (lf 647179)) (node (lf 1450033) (lf 1144030862041235540) (lf 1450033) (lf 1450033)) (node (lf 122060489244874) (lf 882786896731209748) (lf 122060489244874) (lf 122060489244874)) (lf 3350935)) (node (node (lf 14295408787) (lf 4295393324) (lf 14295408787) (lf 14295408787)) (node (lf 15235326147) (lf 7231790284410349322248) (lf 15235326147) (lf 15235326147)) (node (lf 128108474179749) (lf 792718202718519322) (lf 128108474179749) (lf 128108474179749)) (lf 3309935)) (node (node (lf 2080595991) (lf 1008918473160097844) (lf 2080595991) (lf 2080595991)) (node (lf 114362699776136) (lf 101164197134344) (lf 114362699776136) (lf 114362699776136)) (node (lf 1144045712428351662) (lf 8560226089090658467876) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 1105960))) (node (node (node (lf 13221798021) (lf 1035947770391609434) (lf 13221798021) (lf 13221798021)) (node (lf 26940786647049) (lf 119860189937736) (lf 26940786647049) (lf 26940786647049)) (node (lf 14698569875) (lf 936825693676290060) (lf 14698569875) (lf 14698569875)) (node (lf 3162391) (lf 882809985267433534) (lf 3162391) (lf 3162391))) (node (node (lf 1433759) (lf 126454038577176) (lf 1433759) (lf 1433759)) (node (lf 3557187619) (lf 125359358771296) (lf 3557187619) (lf 3557187619)) (node (lf 12913288357932668928030) (lf 720658409657204758) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3408201)) (node (node (lf 1237139) (lf 1008916274136809516) (lf 1237139) (lf 1237139)) (node (lf 117111747289283) (lf 8191029983444245594120) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143526567) (lf 7010555469509138186272) (lf 131407143526567) (lf 131407143526567)) (lf 3441021)) (node (node (lf 1318945) (lf 1117015860944044084) (lf 1318945) (lf 1318945)) (node (lf 44535388921869) (lf 909801897425715208) (lf 44535388921869) (lf 44535388921869)) (node (lf 991349) (lf 936849888703545382) (lf 991349) (lf 991349)) (lf 1105964))) (node (node (node (lf 79791760605869320014209030) (lf 1106026) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 95668988559498) (lf 8412697194487219961932) (lf 95668988559498) (lf 95668988559498)) (node (lf 14295793812) (lf 6051252713483388846100) (lf 14295793812) (lf 14295793812)) (node (lf 3326241) (lf 114355115524166) (lf 3326241) (lf 3326241))) (node (node (lf 10805715085) (lf 136347495333928) (lf 10805715085) (lf 10805715085)) (node (lf 12013854871) (lf 1144040757645885542) (lf 12013854871) (lf 12013854871)) (node (lf 53332287299617) (lf 7674638250666331865110) (lf 53332287299617) (lf 53332287299617)) (lf 3277145)) (node (node (lf 84122774184073) (lf 14630469676) (lf 84122774184073) (lf 84122774184073)) (node (lf 8412670172895966150788) (lf 6125057697579801018376) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136904835916005) (lf 828753601907441700) (lf 136904835916005) (lf 136904835916005)) (lf 83565836697611)) (node (node (lf 1335331) (lf 1008918473160097850) (lf 1335331) (lf 1335331)) (node (lf 5436465227) (lf 7231790286609372577804) (lf 5436465227) (lf 5436465227)) (node (lf 1007723) (lf 8560226090190170095654) (lf 1007723) (lf 1007723)) (lf 1138740))))) (node (node (node (node (node (lf 286725) (lf 4295442443) (lf 286725) (lf 286725)) (node (lf 3422871587) (lf 14227767354) (lf 3422871587) (lf 3422871587)) (node (lf 6375989323) (lf 8191020978444014092300) (lf 6375989323) (lf 6375989323)) (node (lf 1711434936395595868) (lf 7010555475006696325162) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 900799099506311300) (lf 16643981323) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 59926672416781) (lf 9371927886321861476428) (lf 59926672416781) (lf 59926672416781)) (node (lf 1818774) (lf 7674566191972782178324) (lf 1818774) (lf 1818774)) (node (lf 3260711) (lf 1044957166320730182) (lf 3260711) (lf 3260711))) (node (node (lf 14026940553) (lf 139646432919592) (lf 14026940553) (lf 14026940553)) (node (lf 104465551376534) (lf 139654620758136) (lf 104465551376534) (lf 104465551376534)) (node (lf 123710025113761) (lf 855766398478565398) (lf 123710025113761) (lf 123710025113761)) (lf 3162463)) (node (node (lf 101715094446217) (lf 1117015860944044076) (lf 101715094446217) (lf 101715094446217)) (node (lf 12027736546106405347334) (lf 7453223270889304653832) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 128108541542600) (lf 6494019616045590200356) (lf 128108541542600) (lf 128108541542600)) (lf 954846692946640920))) (node (node (node (lf 1335431) (lf 1105984) (lf 1335431) (lf 1335431)) (node (lf 55528894308389) (lf 1008916274136809536) (lf 55528894308389) (lf 55528894308389)) (node (lf 12396576851988690042896) (lf 6272613637970259607564) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3260675) (lf 882802289893998640) (lf 3260675) (lf 3260675))) (node (node (lf 9887797121270329483274) (lf 1116976278525018136) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 11879702699) (lf 981901274113589332) (lf 11879702699) (lf 11879702699)) (node (lf 1794139) (lf 7010555462912068419604) (lf 1794139) (lf 1794139)) (lf 3375413)) (node (node (lf 12013756563) (lf 14630469672) (lf 12013756563) (lf 12013756563)) (node (lf 139650795946142) (lf 6493884492663606050824) (lf 139650795946142) (lf 139650795946142)) (node (lf 1035953273856082082) (lf 828753601236353050) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3539301)) (node (node (lf 1269901) (lf 125351036977204) (lf 1269901) (lf 1269901)) (node (lf 57729259970569) (lf 765686709349597192) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826438324327) (lf 1044936279626416164) (lf 69826438324327) (lf 69826438324327)) (lf 4295294987))) (node (node (node (lf 2483200005) (lf 13691347020) (lf 2483200005) (lf 2483200005)) (node (lf 11745419427) (lf 136347495776320) (lf 11745419427) (lf 11745419427)) (node (lf 6107603027) (lf 792710504929165324) (lf 6107603027) (lf 6107603027)) (node (lf 3326221) (lf 936856486981271620) (lf 3326221) (lf 3326221))) (node (node (lf 1187979) (lf 109961363914776) (lf 1187979) (lf 1187979)) (node (lf 35737416572945) (lf 1008926170412744794) (lf 35737416572945) (lf 35737416572945)) (node (lf 6510321755) (lf 936830092259754004) (lf 6510321755) (lf 6510321755)) (lf 3547567)) (node (node (lf 954846693886673028) (lf 136347495333932) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 55531042021443) (lf 8191020976244990836744) (lf 55531042021443) (lf 55531042021443)) (node (lf 127558718357668) (lf 909811793030365210) (lf 127558718357668) (lf 127558718357668)) (lf 3408249)) (node (node (lf 6375858207) (lf 1008922871206674484) (lf 6375858207) (lf 6375858207)) (node (lf 58829979623499) (lf 7674701293364533772296) (lf 58829979623499) (lf 58829979623499)) (node (lf 974899) (lf 828755801064947750) (lf 974899) (lf 974899)) (lf 3490021387))) (node (node (node (lf 581639) (lf 1026943869671735392) (lf 581639) (lf 581639)) (node (lf 10920940892388331913224) (lf 13422641224) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 48933972254741) (lf 999876089399148556) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326231) (lf 936853182003937342) (lf 3326231) (lf 3326231))) (node (node (lf 1140957193) (lf 3892674600) (lf 1140957193) (lf 1140957193)) (node (lf 1387172460461703204) (lf 1117015860944126048) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15101321375) (lf 738672806958759958) (lf 15101321375) (lf 15101321375)) (lf 3211601)) (node (node (lf 48929945346069) (lf 981896874993221676) (lf 48929945346069) (lf 48929945346069)) (node (lf 125908377215173) (lf 6493947543058389352456) (lf 125908377215173) (lf 125908377215173)) (node (lf 1908841) (lf 855771896036704288) (lf 1908841) (lf 1908841)) (lf 3383707)) (node (node (lf 10625756950164884619280) (lf 1144040757645852724) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 51132458639373) (lf 1071931485487562760) (lf 51132458639373) (lf 51132458639373)) (node (lf 8121147495) (lf 855775194571587622) (lf 8121147495) (lf 8121147495)) (lf 139647305891884)))) (node (node (node (node (lf 286731) (lf 119852807700491) (lf 286731) (lf 286731)) (node (lf 12013838499) (lf 14630469690) (lf 12013838499) (lf 12013838499)) (node (lf 7449862223) (lf 6272568601973985820684) (lf 7449862223) (lf 7449862223)) (node (lf 14093884496544902529086) (lf 101166478835754) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 106507) (lf 83565836828696) (lf 106507) (lf 106507)) (node (lf 11068532859376786243596) (lf 9150593979034708475980) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 53332287332377) (lf 6493992585651732906004) (lf 53332287332377) (lf 53332287332377)) (node (lf 3424553) (lf 999913472794493008) (lf 3424553) (lf 3424553))) (node (node (lf 7674638256168252833928) (lf 918844280247222312) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11585104751532957909034) (lf 792721503602212896) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123709957996704) (lf 936831191234428950) (lf 123709957996704) (lf 123709957996704)) (lf 3318163)) (node (node (lf 828746454143238280) (lf 1117018059967332396) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 48933166964805) (lf 8560027915313891016712) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030211084331) (lf 8560054952304818077732) (lf 61030211084331) (lf 61030211084331)) (lf 1026904287253135384))) (node (node (node (lf 1335443) (lf 1008916276754251848) (lf 1335443) (lf 1335443)) (node (lf 15302172834) (lf 1008918473160097856) (lf 15302172834) (lf 15302172834)) (node (lf 123709085573321) (lf 738667310608580620) (lf 123709085573321) (lf 123709085573321)) (node (lf 3514795) (lf 909823887658270768) (lf 3514795) (lf 3514795))) (node (node (lf 918813498284261508) (lf 1008889885857579032) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11745452199) (lf 123159530176596) (lf 11745452199) (lf 11745452199)) (node (lf 104576584825608357357961290) (lf 855785094202769428) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3506485)) (node (node (lf 46730922074131) (lf 15301640232) (lf 46730922074131) (lf 46730922074131)) (node (lf 175926222913568) (lf 5534689829625983565832) (lf 175926222913568) (lf 175926222913568)) (node (lf 107598678076773038304280612) (lf 7231889373497756303386) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3342697)) (node (node (lf 1220749) (lf 1008916274136809524) (lf 1220749) (lf 1220749)) (node (lf 57730333745161) (lf 7453277314084833198088) (lf 57730333745161) (lf 57730333745161)) (node (lf 13503584176538181550126) (lf 855774095059959844) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 116557292929064))) (node (node (node (lf 11074084997) (lf 1008922873824018516) (lf 11074084997) (lf 11074084997)) (node (lf 1035923583015338118) (lf 8265060189303468556360) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698586323) (lf 855785093665898508) (lf 14698586323) (lf 14698586323)) (node (lf 3260687) (lf 127555697705030) (lf 3260687) (lf 3260687))) (node (node (lf 1695889) (lf 116558433779736) (lf 1695889) (lf 1695889)) (node (lf 1450158) (lf 125358956118106) (lf 1450158) (lf 1450158)) (node (lf 6510321741) (lf 1071938082557329428) (lf 6510321741) (lf 6510321741)) (lf 3342661)) (node (node (lf 1252013892092182534) (lf 7114014764) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 55531042086981) (lf 6124994647185017716744) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273252903) (lf 7674584212968361459744) (lf 57731273252903) (lf 57731273252903)) (lf 3506553)) (node (node (lf 14966595743) (lf 1117009263874179124) (lf 14966595743) (lf 14966595743)) (node (lf 8043708269824413548682) (lf 7674728314962298044424) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 811059) (lf 792724799788285990) (lf 811059) (lf 811059)) (lf 4295327755))) (node (node (node (lf 1122313) (lf 15301959780) (lf 1122313) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 8043735291414593568844) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 102762974726246480931749908) (lf 6051207677487115059220) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3195163) (lf 1044942872669372484) (lf 3195163) (lf 3195163))) (node (node (lf 2214731785) (lf 7113900072) (lf 2214731785) (lf 2214731785)) (node (lf 12819308723) (lf 9372063005305799114848) (lf 12819308723) (lf 12819308723)) (node (lf 17114587343) (lf 828753600967917590) (lf 17114587343) (lf 17114587343)) (lf 3375445)) (node (node (lf 18143619751945) (lf 1144026463994478636) (lf 18143619751945) (lf 18143619751945)) (node (lf 117111747289221) (lf 6051252706886319079432) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500754985) (lf 909815090625691680) (lf 66527500754985) (lf 66527500754985)) (lf 3539327)) (node (node (lf 15100813471) (lf 17046683700) (lf 15100813471) (lf 15100813471)) (node (lf 112713566560397) (lf 5903624713299868942348) (lf 112713566560397) (lf 112713566560397)) (node (lf 1693419988264583272) (lf 909818389160575014) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 109960491499572)))) (node (node (node (node (lf 548899) (lf 9329000506) (lf 548899) (lf 548899)) (node (lf 15235080355) (lf 15301640250) (lf 15235080355) (lf 15235080355)) (node (lf 14966972619) (lf 6125012663782550487052) (lf 14966972619) (lf 14966972619)) (node (lf 17114710206) (lf 882806693846089776) (lf 17114710206) (lf 17114710206))) (node (node (lf 1155211) (lf 1026904284635398168) (lf 1155211) (lf 1155211)) (node (lf 4228259887) (lf 9371981929517390020684) (lf 4228259887) (lf 4228259887)) (node (lf 66526963769417) (lf 7674584206371291693076) (lf 66526963769417) (lf 66526963769417)) (lf 3195179)) (node (node (lf 3422724115) (lf 109958276907048) (lf 3422724115) (lf 3422724115)) (node (lf 1564735) (lf 91267720216614) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 936831191771381782) (lf 7181475939) (lf 7181475939)) (lf 3490145)) (node (node (lf 10404368998033136959498) (lf 136347495776300) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 57729796874311) (lf 7231871349203642138632) (lf 57729796874311) (lf 57729796874311)) (node (lf 109412288167125515646877738) (lf 792723699068698660) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 10200743947))) (node (node (node (lf 1089541) (lf 13422911560) (lf 1089541) (lf 1089541)) (node (lf 15302172804) (lf 14630469696) (lf 15302172804) (lf 15302172804)) (node (lf 123709085524113) (lf 8781397853597086302220) (lf 123709085524113) (lf 123709085524113)) (node (lf 3227913) (lf 1071953475720118320) (lf 3227913) (lf 3227913))) (node (node (lf 647185) (lf 1008889885857628184) (lf 647185) (lf 647185)) (node (lf 16040452263) (lf 126458065109076) (lf 16040452263) (lf 16040452263)) (node (lf 122610245066907) (lf 882786895523250196) (lf 122610245066907) (lf 122610245066907)) (lf 3440955)) (node (node (lf 83418980840614172431630340) (lf 868392) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 5033746499) (lf 6124985639985762959368) (lf 5033746499) (lf 5033746499)) (node (lf 128108474425541) (lf 7231916395095520575514) (lf 128108474425541) (lf 128108474425541)) (lf 3162479)) (node (node (lf 2214846487) (lf 1144024264971190324) (lf 2214846487) (lf 2214846487)) (node (lf 128106595131529) (lf 8560081958509419560968) (lf 128106595131529) (lf 128106595131529)) (node (lf 139654017630382) (lf 90165859631140) (lf 139654017630382) (lf 139654017630382)) (lf 126453166161960))) (node (node (node (lf 13221601413) (lf 1117009264881107028) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663433) (lf 8265096218100487585864) (lf 26940786663433) (lf 26940786663433)) (node (lf 1728707) (lf 855760900920426508) (lf 1728707) (lf 1728707)) (node (lf 3195157) (lf 127555697705048) (lf 3195157) (lf 3195157))) (node (node (lf 1302663) (lf 123155503644696) (lf 1302663) (lf 1302663)) (node (lf 1450128) (lf 1144034160576118874) (lf 1450128) (lf 1450128)) (node (lf 69825498701855) (lf 6125039690877872898070) (lf 69825498701855) (lf 69825498701855)) (lf 3260743)) (node (node (lf 10671562903) (lf 136347495432236) (lf 10671562903) (lf 10671562903)) (node (lf 97926681115941660810297348) (lf 675614715594063880) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108203214782563847118798886) (lf 747685503771656224) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375485)) (node (node (lf 12819095703) (lf 1026943867054456884) (lf 12819095703) (lf 12819095703)) (node (lf 981897982089117834) (lf 936823494653034504) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1859763) (lf 882806693175001126) (lf 1859763) (lf 1859763)) (lf 123151745122315))) (node (node (node (lf 79791760533807327459983364) (lf 15435874315) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 95668988559498) (lf 116561923440716) (lf 95668988559498) (lf 95668988559498)) (node (lf 14295908500) (lf 675621313871790100) (lf 14295908500) (lf 14295908500)) (node (lf 3211553) (lf 111056580591686) (lf 3211553) (lf 3211553))) (node (node (lf 5436088337) (lf 4295393320) (lf 5436088337) (lf 5436088337)) (node (lf 12819308695) (lf 136354743648356) (lf 12819308695) (lf 12819308695)) (node (lf 53332690018385) (lf 6494019608349008805910) (lf 53332690018385) (lf 53332690018385)) (lf 3539285)) (node (node (lf 10330573015638421454868) (lf 1117009263874179116) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 7822338331541218279556) (lf 720650711867850760) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500509225) (lf 936836689329520672) (lf 66527500509225) (lf 66527500509225)) (lf 1105931)) (node (node (lf 15100813457) (lf 1008916274136809530) (lf 15100813457) (lf 15100813457)) (node (lf 112713499443340) (lf 6493920523659648335884) (lf 112713499443340) (lf 112713499443340)) (node (lf 2039992) (lf 8560199068592405823526) (lf 2039992) (lf 2039992)) (lf 126453166161972)))) (node (node (node (node (lf 1204357) (lf 136348770959418) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 139646433312826) (lf 1351717) (lf 1351717)) (node (lf 53331750412361) (lf 7453178237092054122508) (lf 53331750412361) (lf 53331750412361)) (node (lf 3187075) (lf 7231979457584931782704) (lf 3187075) (lf 3187075))) (node (node (lf 1155085) (lf 918817891967926296) (lf 1155085) (lf 1155085)) (node (lf 7449468971) (lf 136353133035596) (lf 7449468971) (lf 7449468971)) (node (lf 12691900407449987481672) (lf 7010510426915794632724) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3178801)) (node (node (lf 12013707411) (lf 13690830888) (lf 12013707411) (lf 12013707411)) (node (lf 11732417495893935505438) (lf 5534653800828964536328) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15369789635) (lf 7453205266386399789082) (lf 15369789635) (lf 15369789635)) (lf 3391845)) (node (node (lf 10805797005) (lf 1144050653250650156) (lf 10805797005) (lf 10805797005)) (node (lf 57729259986953) (lf 8191102041038283653128) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693645) (lf 8191147092427720228900) (lf 7315693645) (lf 7315693645)) (lf 9328492584))) (node (node (node (lf 4630585349) (lf 1008918476045942860) (lf 4630585349) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 15301640256) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1008921229322190992) (lf 765688908372852748) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3178765) (lf 936853188446388286) (lf 3178765) (lf 3178765))) (node (node (lf 385055) (lf 1008889885857677336) (lf 385055) (lf 385055)) (node (lf 35737416622125) (lf 136353669906516) (lf 35737416622125) (lf 35737416622125)) (node (lf 122060489244826) (lf 936830091722801172) (lf 122060489244826) (lf 122060489244826)) (lf 3408193)) (node (node (lf 10268876933) (lf 112155286732844) (lf 10268876933) (lf 10268876933)) (node (lf 14161633475) (lf 666607516339306504) (lf 14161633475) (lf 14161633475)) (node (lf 127558718603460) (lf 1044936278955327514) (lf 127558718603460) (lf 127558718603460)) (lf 3482023)) (node (node (lf 4228112411) (lf 112157300195380) (lf 4228112411) (lf 4228112411)) (node (lf 127556839309448) (lf 936849886690279432) (lf 127556839309448) (lf 127556839309448)) (node (lf 1144045712428351662) (lf 8781587017975575740452) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 327691))) (node (node (node (lf 1105927) (lf 119856096428122) (lf 1105927) (lf 1105927)) (node (lf 57727649128485) (lf 123158724870216) (lf 57727649128485) (lf 57727649128485)) (node (lf 1744981) (lf 76971720097804) (lf 1744981) (lf 1744981)) (node (lf 3211543) (lf 7674728344649111994430) (lf 3211543) (lf 3211543))) (node (node (lf 1695903) (lf 9371981900930087698456) (lf 1695903) (lf 1695903)) (node (lf 3557187603) (lf 9371972933313251541088) (lf 3557187603) (lf 3557187603)) (node (lf 15101321435) (lf 8560009908611962896406) (lf 15101321435) (lf 15101321435)) (lf 3162443)) (node (node (lf 1302679) (lf 13422362668) (lf 1302679) (lf 1302679)) (node (lf 125907840311491) (lf 8559964864919107715080) (lf 125907840311491) (lf 125907840311491)) (node (lf 130857454854370) (lf 792721500045443104) (lf 130857454854370) (lf 130857454854370)) (lf 3473789)) (node (node (lf 35736342749209) (lf 1144037459110920244) (lf 35736342749209) (lf 35736342749209)) (node (lf 42336231399437) (lf 936823495189987336) (lf 42336231399437) (lf 42336231399437)) (node (lf 958565) (lf 101166210547750) (lf 958565) (lf 958565)) (lf 360459))) (node (node (node (lf 110511187370117) (lf 868363) (lf 110511187370117) (lf 110511187370117)) (node (lf 26941055131685) (lf 8486484170782192386124) (lf 26941055131685) (lf 26941055131685)) (node (lf 14967005335) (lf 6125039689778361270292) (lf 14967005335) (lf 14967005335)) (node (lf 3195173) (lf 1044949469739221062) (lf 3195173) (lf 3195173))) (node (node (lf 11879456909) (lf 139646432870440) (lf 11879456909) (lf 11879456909)) (node (lf 12819161239) (lf 136354877866086) (lf 12819161239) (lf 12819161239)) (node (lf 12986944728738600517712) (lf 792716003695263766) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3342681)) (node (node (lf 88520954929289) (lf 1026943867054456876) (lf 88520954929289) (lf 88520954929289)) (node (lf 8412670172896167501956) (lf 6272631650169745866760) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 128108608659657) (lf 747687702794911780) (lf 128108608659657) (lf 128108608659657)) (lf 83571943833624)) (node (node (lf 2617548835) (lf 1035940071326974010) (lf 2617548835) (lf 2617548835)) (node (lf 5436465223) (lf 666609715362562060) (lf 5436465223) (lf 5436465223)) (node (lf 1007707) (lf 8781587019075087368230) (lf 1007707) (lf 1007707)) (lf 136348502523956))))))
set_option maxRecDepth 524288 in
private def p27166 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cec38684d89d4f026c7534eb180a23ac2754c069009e021a256c4ad09523aa27e8c04b1d853f3e32780c49f9b013c7614fcb822a06527e4c10d1f8f104c071408382fa020a7e2c2ad05a93c8603080c500c23c827e1c32903c923d647488e7063223d27e0cf2d0c653eae03080950c523eaa7dfc119037a3d0a7dec3d908793c3614d8f0c9e5305d40f346e18da61b563aa86e08cbb026c15380e287a702741e9464d9e521972324c0c50c9219343a987430c661b5403b800907010f5e04e83d68da31b443a986e508513eee49989370b4e24ea7dcc06d0552038a7dbcf5703d53d660df80911eb13ed606780e105a13ece062864d0e861b542a983889f4f3e9c1eb4fb180720292328c0c50ca21c3c39e85ae9f5f033c16a4f9d81e210147ce4fab87fa018419b8faa9f5b01847d5c39907053e8e7d180c49f531b942134fa78052038a7d2c2b30b753e8e326863700f1194e32980c4829b01840b4814c879b16441e64fa189f63ada7cfc6370dd13e76131839f0c4b01843124f1f82d23c7a7cdc64901893c3e787823e9f330c5c1834f9780c2094c01e80749e67018403b8f330c653e560b480ef04ae0a540094f9380c200fc1d380769e3b0ca4165468989f610a2009c0611e921c3c344823d0026001c78e4f4980c218ec3328f489f2301840b481509f1f032c06e82d484fb026c13e46cd8e861b3236dc6bd0db53e3602a8f8b841a08b2325c64b01893ade06284291d6e19227c4cf5703c93e1e0c2830a9f0b018407380a100ee3e0e31b86429f0304640a5426f861a09ba7b6c5dd1ed93bc6161832e8d1f3bc43474f7f82123dda7bec31906551ad63ad86b49e3f018407781b71e3d3dee33086789ef31bb435e86469eef0aa416a4f758e921b027b9c5ef1ee3181c3a3875b0eb13c7e0f28f1f0cf13dbe35686918e7e1a422f8c5dd088e125426485f08c5f18bc37a4f6d8bca17ba381c75b0e051d263a587489ed7194406246f18eb61bc27b4c5e305b60ba27b3c2db05cd3d962b48ea29ec710542dd47658ece1d9477f46578cae1d5431a4f61820605fc0414f5f882a038a7aec20b04591a563a986949eb708142a982448d0b1d0c3424f5982323d0a7abc6790c6f1d0c31b4f1380ca095c7894f5580c605327a6c16903c93d0e0318f428d671d9c35946a18bc60b9c77b85ee8d2f1a5c35082c89db7013476d4f13807601d2320c7550c811a7e34f82c89d53174c3038ea90e8118c62ee86311dfd1c7629785d31e261c727a0c7550d2d1a060328f4c8c5706d406280a30c921d4c31f46298db6031431586528c3f1a04344861f0c5218cc36c8f409ea719340624625818a1924326861f0c4a18cc36a8f419e8201e27a8c7430da93d3e344870f0db13d36102823e9e97169c4704f4980ea00140a54ec1809e3b02350c7550d413d1e04e841101c53d167a280c48cc31d0c3304f458cc21d0c3264f43818a1934312866102a51a9631486a49e8300241c14f3f8ea6197279ec22712893c960318f249e7701d4785c0c51e1618ca339c73b0ce53ce679686749e333c643404f37837a052a79ac2b506093cce30f865d02993cc63a986809e5f01a4041466f8eaa19ba13ec20d04f93cb63a986d09e57031432686250daa0e02794c61f1e4f19d40f34f2582323c8e0628f218c9a3c7e31286610299198e331873b0d0d3c760a580751e37197478cc7530c653c5e33b8f158eaa195a789c7670e8108de04d82369d9302747644f118c521a22399c75b0e653c3e34480c50c52194211bc2b104f108be1178021046d066e04c819a9e1b081411e419b8246066a34fc0c50d3e3c2e3a98648811301a40444e9b8bca183c74d85ec9e13008c019822c9d67014475946318eca18c43abc7570c0d3c1e04c819a9d3b179474e4eed86c611d210bceed0d65085610a82170bb53c162c085f48be311ac37a85f10c5f18bc3a74f0382b60c12780c0ab07f13bfe2f286109dcf3b9c3594ef78e8e1aa63ad86a88c5b1d2431686c10655140e30385031dee1d6277ececb00693bee0f1832c9df31bc477bc75b0e253bd62268ef3828211da308c5fb0c213bc631686c09ddf1d94776c7670d4d3b3617486ab8c0e3b343554eeb8bba17c2379c74b0de519ae317866a9dd3016411847018ece1c02773c7670e893b963a586aa9dc700bc018852684eb0ac413a4ee1855e09da221c4ff0e921d2c38a44398872033c2214edf80d2041404143a987522f7c1cb8bd887530ea45f0839b17ad3b7616486810ea61a7a1d4c3a9072a2f6a76dc0690206060c0424ed98012001400083ff072a0e040a68ed78dae3b5639d86629da7035406d80349da3177c29a8ecf8c0e1c84766c74b0eb93b2e10782110bb53b2620b83d69d8f106c0714ec58baa120a761c10300d2062404147078ea61c1a760c0690772021a75fc5070826110275ec069020a021a75dc069076e021a75cc10905a93ade3a986e49d6b0ab42de4eaf813a0ce47574eb380d2041c1da80869d6301a408383b501093abe1f58411079d3ab6303832b0eb21d6c35f4eab899617fc1e3859b095e181c3808ea98ece1d5a753c2b304f13a9610982749d4717742f7852f1d431d1c38fc75b0e3d3a7e14586070d3a1cfc3af4437885e10dc0714e9d8bde183c74dc7451d331d9c3b2445388a2114c01a4e978b3a24da2f6c5dd0bd9) (q (ReplayFast.packedGroup 6 0x23ec2b989e0a16f1454297471d8a2a1c722f8c5e50be142d62c185f486ff113c23a437586ea008c1bf50b3820202ba858c05707de0ce41bb50af8dea1d72856c4d5098e1402855c44f08ed42262cc9088a153113c23d50a786320c4a852c44d08f1428e2268476a1430db42a246b78d6e3b947b4509f82b6120a382c521006912ce04880950966111c38286f38de611aa84ec5e51dd5426e290851f0069426622a84be8967132425950979eea0cb284ac1f703de038a849c6070b823baa848cf710bd9423e16d8314a11302540499088a11b3dc4775508b8e0a1d2477550898a2e165a259c4470965421e03286d91ea23c447a9800f047d421604b80fd01c5420e00f822ca1031904369507f870641f67e080789f8f073c0858fc6a0f700fc0788263074e01e283ccfc100ed41de83a8e2b074a389283ac393073a389a839c455097941c606780cd0b7541be2a585aaa05f028481781e6a0db041475dc0511d7541ae0e18f54a0d3115426f84bca0cf03b402283e501491a5e13f8696a0cb072c0fd5063839a07ea830c4e50a11417e36d8380a0bb0aac82a505b889a11d282cc447095d415e27a84409fef07fc7fb8f96a0ab043416a505388021c62828c50703f5413e2728618a09b00e41d183e5209701dc824cf830145411e0829001809a4002822c4c70c4d410e0c08ede9faf01ac7eb504187b2028a81fc10d087940f61558eb8a0770a7c7a94195861a06fc0ca50398556076c7e4503783b63b1a776c44d1dd940d627e8424a0670ccc1c04fe783ae01ac7f3503183ce028c817c6410ced40b619d837aa05708fc00b8382a00f106c803502985f6176a763c2b91d8d409e32c8642a04b3d5c0f350078c26401a811c2db061d40860f386790cc2052a80fc3e5014540760198232a0373cc4786501989fa079a80bcf551daa006280ac6611e6d404e2a48588a02307740c54fab9f5618ca807c7190ca618cc36d8079201b00241c04f7b9ef63d52805c23f20131a2c36d83849e4f1c647934fa98e323ea2803c2b90b7940162338134a0073c4411e5001830e3cba7ffc02704593ff676582349ff73c647864ff98c6e01e27fbc6331e6208f27fac04f1e5d3fce30983269fe30ccc1c14fef9d9e14ca7f6c53d06f53fae79f8f369f6304842ed4fad8a7a08ba7d5cf3f02993e7608083f1015d3e6e3308f548d2f0a4c100869704e10cee19e833b0bb53e560e087189f0b01d47adcf1b1e6d3d6627286149e9f01d478ec6331e7e3d520c1c10303063c3e0268f2e9d3b05a479b4e9b9e9e0e0a3b3c11902a51d8e0328f0e8c5703a43154761812a3e723afc4051f55187e033861e84df024c137468988021a223adc2971e390f3604a83cc8eb30a847ac475580ce3d6a318c5fb0c611d4e0478f848e9717ec74e43a98ace0ea20a5c1b7029505360db814c8e8706dc7ca473f87fe3eb239ec08f1f611cee02c822c8e6f17ec74d407980c201e203ac06100e901ee030807a80ef018403b407d80c201f22cbc5fd0b2d16562fe85948b2717f42c944af8bfe12ba298c5df0a6114ce2ef8532832b02440ca423d80ca08f2052c08f014902a604780a884e3024c13841978122065a1c2c06707090e0e03383828143023c05043cb812a0f2a1c0c06707010e260338388870f019c1c3424180ca0902122c065048908fe032823e84870194121415380c6054a0a7c063029d05460318150879302541e440a3811e028a053c08f014d0bae2f182ea85d3178c17442ed8bc60bb2236c5e108d911c62f0847088df1784237446b8bc211aa173c5e305cd09ce04982728bdf17742f7460d8bf61832187c601061d12ce2ff84b2896317fc25843158c020c52189c60106250c4630083108be717742f944698bc211a2307c5fb0c1d14d62ef85348a5b177c296452f8bbe14ba041c06b01051c863a587208e6b1d6c3ac469b8eb61a6a311c7430c451bee3a186fa8cb31d0c32c47198ea63e6a30ec7530c391b7e3a987368d8f1d4c36f46c58d8e1b12358c6c70d611a4e36386928e2f1c6438b46f58e321bd2398c73f0e691cae39f872a8e471cfc39145d38ece174a397c7670e611af635e872e8e231af438846ff8d7a1bfa376c6bd0dd91b3e35e86ce8e1f1c3c39e472d8e1e1cb2386c73b0e191bf639d86fc8cf71cec33d46218eaa1882365c7550d9519fe3aa867e8c0f1d8c303475d8ec2181a3acc7590c0d1d063af86068c4f1d7430345d38e82174a00cc6270031188e31180188c43188400c461d8c3a00627c4c0ef00c23e2218fc30d037e0a7418f4f0d80ca3c3279bc11900c63cda7e5c1b51f953fa607d804b1e5d3d9e2f18f669ec301a47b04ee181363b8213ac09b04e93afe0858ebe879f02741e740af812e02ba1e8c09d07a10f5604e83d4849f01b41274277813609da13cc09b04f13a9604d8ea484f7026c13d408580d20212045c0690115021e03480869d7b013c75e4ec1820e3b027f3c2b91ebd3f96035804b1ec13e267c480749f9702447e54fe387e210f27f0c6ad0d3b1cfc34e4f1381e23c4a7c0c1bf00ca3e027efc10b08793d267a486bb8e1e1aea371c6bd0dc53b7e0278ede81070134041466d8ea619b27eec08f01d60a1402180a08297044c0b1814a9fb704147bb4fd981fe0b527ebc1cb01c53f56019837c9fa7082c119464f82b61212062c0c50c9e) (ReplayFast.packedGroup 6 0x1a41e0858310d946b611380c901b20b540358069235a2e046728d9102da0c243ca51ad81ae0324035806904ae2e0c5a6830903f62dbc0b58794a35701b40348b99234735fc12e8dcaa32f01b4034839507562e623d0c5f706121e828c9c06b0909337e03680691736360412e8dcc99af09441298bb298ff44c4173482d84ae1ef23c0c781105e20b23d0c7a10f291e063c58781105e122c3c347b585aa38c23d0c0d7019207ec0358069004a006c3d087b5232e335c63f816b02e2466c5974c7f99ae01ac034802500362de45a5919302ce466c63f4cd780da01ac0b6817519ae336c12d919319bd1ed68ce91a3235635dc6b991931af246142a7825b0f6946ae03581692316345c12d91931a35468e8ce80d9019201a45ef8b7b2326462c5f282590f4b0b545d947a181ae03240fd80d900d2006c0138233233e468c8d487a117be2dec8c5825120aa2eca3d0c06d00d6094c3d887a50f42462c2828cdd0e261c6c0b286a90d8a0ba419682d91f3146a6035806919d62e2c0b48d50a347035c06481fb233e006c013823301b201ac0348025232e468c417814705aa46948d3cb3502ce2d328d2c25702e6323a8cbc82f232d468e06c80c900d601a4012801b04a60944417814705aa46865a881671671467e00d8025233a466c8cc519d80da01ac0348b9d19ea05a46ac519b905e051a8c9c0db0192464a8ccc06d00d601a48cc8b4f02e631c28ccc06d00d205b40b38b3699c301b4035806916fa05b4670482f80d61aca416c82d0926123c417482d909e126441651978f62123c3d751958aa609443da51938b0611028c8d0551c65463e012801b028d463606b80c903f5462e3d881e30f494626195876f8d8a1dba5dbc251176d208e417878103c6208a645c0d901920b5263fc06d00d2322c63f825b1665461e12b82531b2146160369146a307006c0138232a303036c0648440a2ff18e436b83990702002403b517d9e36054230fc61f047d45ee199838f070145e60ff9177854608fa8bac475028d3fe62128ff90dd145ce02580fb010945c61f7916f86720f3a25bc4b71e0d45b62768f068ecf06f43b3516988ae0d042ed51658536091289ec1c302a5425e07d808690ab078c84b85f2861f179c2ee904f1eb2139415c830f22ce286440e8819140e16c419280e31436164c4fc849110aa459450048558b8a1704268859b2279164e28490e5086d0c3e2f3830f15f60c3c8278f59057216c443e888109ca4254285430f9eb2139418784150a110c3e82785c70bba170418b8855061e1f8482784e51eb20ae4893832510aa45a4284904f1eb20ae42ee85a50b26038c272810b0a15164e422859310c145a6284843521ca038a42acf59209e13942f3916710aa449e8938f5920d210648b4516b88320d041e85169a09e3d6415c84e5221e439484a516789ca113424048558572459c26584c914ee21544288ab7064a16c484a850d086a038a8b3c2b915a221845548863064a16c426880e31506459621a8731a12a14322c9c5c10b860f1c2cd87410e62164a8b1c72f0d4d4586036824f005a038a8afc7470e3e14b28aec44d0bb5456e0268088a2b3161c2fa51578a2e14b28aac5c50b8e447a8a9c455091145460e690d0a29f17942f651438a3a450a26ac4c709aa12ba8a6c35b06d600d28a5c5e30d5545265ca8dd7072637628a3c51d0ac145161b383bea28715fc29f5141850a30e289fc2250a6944f61a490aea27710c428851258b46449289cc7470d523da27bdcf7b03d544de17491358d621d4477547db8b361f6a899c52f22631c8c356512f8f8215cc4374c43850609fc62146ab8d563d9a896c7470d523d9a895cc2d0502364a3d1c7a3044608a43d947a38f4608943fa51298a2e14ba893c09d0132138426051258b3a210a891c44708d5447604e8099223944862678626a23f11ac17486f78d621bda88ec44f0985446e00e9119805a08b288bc03900e9131604e809908aa13b426251158c021cd2889c8810b3a1f82888c86f0b322202887c4e50a15443622083f4a2170b6c7665109813a0264883c4550985441601c80771f061cf2317c62f08d5440e06980c705a11bce3798626a15f42bc2344f93855e084c1274f1d9e3a3e4a880c2a921f943fe02b80ae8d67113424242898bc61aa439a828905d90c3e2ce826d0eae086e359830e8433086410d85da9ed7024c1498f6aa1fb082c127461d80ca07fc30e50fb8aa60e1a87cc095080e1c6287bc2631bc543d60b68150a1e713dc26e50f1821243be0e680e2a1db0424875c1cf01c543a615382d0a1cf0a9c13e4ff582063fd23b2c7650e893a8675085eea1cb01ac24345338a2e14ca871c3dd07b62ff2870c337080a0e7483cd0790701437e602816d17d543760b2817319fd436e08580fd180541f61ff839920fa0e1a86cc03907ba028a86bc059028d43562c883caa1a73e0c050504181ce00e42839041087540160249004a1a3026c15880e2a19f3abc60050cd874a119c2504657874a119c32b8076a197044c08c8bec8caf195c09a50c9824e3c1a863c0631e45431602e90c38a7a08ca860c05d006942fe30985ba84e30a4c100827f04e13d16206854b07051c560db8f4502a113fe26684ff0e261c54378874908e211ac1c885c50bd942f607f80ae859f0b5c06682cea1773b9436050b993da))) (q (q (ReplayFast.packedGroup 6 0xb361048819030a0e740d5842300da009c1668dcf1ac235140778169036e2d046ce42cd841220640c2839d0356108c036802701e20b346ac919d1a8a06dc6c1803d04ba409403a4745a26214d2166c82d103106161048b3f103201ac01382cd0c562cc444583a5075639ac7258d0f1a8a05b42888db5030a1d12445c88b1c991a0614d8680859b01ac1668d11167e082440c8cbd0a0e35cc0368df301b241543a18e2a9987036c064843c859b20641d78b3f041232f42838cc31aea01ac68a806d1bea03640648743059a38b2685c2531fed330e40c83a5167e082465e850701b2330c6b48d0b20aa41da685c06b1a1601b43a18dea998703241c580db087a0f6459f8209103232f428380271a8a0fc46618ccb0f7935ae66580f100da35fc61a803d050a1cf47c1807499970af412b91aa998701b40358c8b1b9633ec6af8c471b2e05b4077803920923e5a660c641014532f60d5850a996f46447474ba58eca3db2445c511030a20bc8c7473b804e1cea40ccb3f21ca139406c802704ee1f7406c80d7064e01a443e88191116209c1368319174932862649122969344d47b44b479ad20e646b54b41a04a3e5a3d8c7b11b752cfe2118868967b171c1744b3180da37cc8cb8df090c336dc1d58db48c5718ac1d583ad1d0918ae73e83af1cfd08261048069167e18ac4308cbe8c5701a41048b3f19860e2c3d78cc1074a32dc28380290036428c26f862a841308241cf839d199a0824211838b166246041c9839919762cf42248c96967b01b465087b184a61ec2598c38b04120e4c1ce83991996428c26f8cc70052006c2838cbd0c570ddc1f88025036108260348b4716621dfc5a285f5072a0e3c1048b430c562cf2598c42300d22d1c5988b41071646047d94b4180d601a47f6818a966301a4809839507360e3c5a18b49167a0824315878b093a21aa315c0690716017c014801b09be428c7f68eaf09fe0ddc5998b41166a0f641f88025012a101458e862b1661404e0348b44841301a40368b3701b2032414a82d51671081e10482070ba53fb62838fb3968a0e545a14f898dae3d4476a8f53001a3d52211c4f508451ed628b85990a5d108e211838b01b6032422087b498ef14742a0462b808618aa5dbc5d509092d765db8ba08f6b107c3bf806918ee2f7a221c58b0b1214742a244238886159c20f838b16ba0e7421185f30e9e1c5c3da85048f8703bc036806b1a2e37ec6dd8169036e00f47c487c30656391e15080128f6b036c06c80c908821ed43e1c06d1bf601ac3a18d1688472d741ce83930886108c20f838b0efe036c064806d004e11046fd8e711a8a36ec12987c29a8b14f47744b5d8efe31dc20f838b16b931de24b848b105e215a5aec0db019231da221c41f0716036c064844316ba0ebc63bc4411cf92d761c580db0192110473f4443873a0e7c20f838b01b603242208e908847107c1c580db0192108c221839f088233223d6c6a905d9110e20f838b01b603242214423883e0e2c06d80c90846110e2208cbe8847107c1c58393073a460465d842308861dfc2c5444380da32842b3877f06da14f464b82530f861eb42f984cf0885108e1ce838b0726460465d806d19421dfc27f8c9704a6108a3f9c3931c8d1ebe1c5918089ff00a400d8fec88471f0c27f87ae883f01a420f8423177a0eac72644498a7a460a211c4490756108c0b0918d0fe521861d58cc0908b05a463b447180d633640b28c84884711241d183ab083e1084211838b0052006c2388795105e21141bd8e6c908b21141d183ab1cd921161d683ab1d0a14f4036806b00d234446f98cc1031636dc01d81131f2e18cc31a8f3f0c823d540de8d45033e028c62f47778bca18323a2c2530ef111c622483a3075a0eac20f8423071611c43ca461185421c52238c029003606147428e6d1ae611c4417837a88e301ac68881b700da37cc29e8db722fa3e5a224c41f0efe01a422484970916126427e88570f322ddc0c290a28893107c0348bd8883f107c211877f072a0e5c1cc838d110a17cc3a387450e9e1bc474c8717235a211442884cd08e211a428085c50896112422388610c22058c80987948c231ddc036806b00d2017c5ae8b4f09da222c308860d03720a847d946298c520e22809c161071606dc7aa86670db6404c1c44845884221148d6877f072a0e341cc838b00d22f441b6858aa35b0e5c1ca839900d22f921e4c33707913c960de8f24804b035c0128f06a3531d1c8cfc6a905cd466e1138f66a27344e42f950278146409c09a518b90462ef289fc4cd0a01420600b800720fd0d561aa86cb0c6939162d0913e90470e641d18e448f4318cc79683808f034204051477f8fe2466c3d0877f0f0217d43ca80d7019207ec06c801b004e46741298257235208cc2c1882305aa35823c0c0d7019207ec035802500361de48c58cdd02ca1e028cdc7a10fe21dfc06c80d7019201b4034801b004e2e742fa81fb16f6208c2c182d5176608cc5c5825123161de23d0c7f10efe1e8406b80c903f6467c3ca80d7019207ec0348b7b00d62d6c012801b02c6466c5a2519f8f2a1fce03583991a2205a46b94781a33632223bfc7bd0f42107406b80c900da01a400d80270fe207ec3c0877f078246bc1138583046646b46a4919f09fa1e2a3f8c3090bed1dfe3bf87f3091e20bc3f851af883a) (ReplayFast.packedGroup 6 0xe4c1ce838b00d60b34738848709a620bc27f87850be61d3c3a887170d8a0d123c2c06d1bf613fc3d8434580da37ec6dd82530f861412012c185025a0d14315822b068a0e3c1ca8069004a2f3c166818502ce04b41c5878b0f0a1444284806d00d22e6c06d80d90052006c85184e509fe0dec5c4857d1d7216f45d8919517c51e16034812d00d61e143cc478b868a01a40c28167025a01ac24890a30f0e1e160fa818a804b06141a2822b025a00943ba862b80d6121c85184d30efe213c245849110d500960b3838f022604b41c5806b00d2062c24384d30f16137c0128b75036e3d5432f86670cc2190436d86790c561e12012c471004a1e423c5c78b0efe125c3cc4791825a06c23c2c06b090e0e3c096838b01b603640368069214a2e5c3c3848b0f1613943c287910aa616f45e9478581b603240348549071210f4004833707b22cac5e683ed165118ae05b882f0f0e122c0f34345830a044c115812d071601ac03483450c562dec0c581b70f4a0ffc2028bdf1eaa2f74417865f18b61e1c3208bd1069201243c28b2b07da2cb23d2c34500d20614096806b0c56062c3d28b7a903303d486347a58ee206dc034811301b2032402f88191e4603d43d2481980da01a45ce829510a118ae1a2822b030a0e2c034881917be0e341ff8bd1166221845a3811300d2017c7aa8f230cbe023c04a80031e2a2cb45ee83ef0c55218603480d901f221825a3c069037a06845b64b3180da01a45ce80d9052a218675c8bb290a3322c5d9467f8bb20c1a1a2c38b045601a40c2816316f60d145ef83ff00da01a45ce80d9004e06b40d08b2d16da09dc04780ed174e0a6c7df447181b603247f1441f82263d521d7c1c51ea90d163ba9180845721440c2812d071601ac014801b191611c411590dd1c560eac1d78e291c5a30a45a38c4701ce01b46e583d9068a18d47cb84491b2d0d16073803b198108ae2388345030a21440788b5702ca08ac20f8b471662095c14a84491fee2182315c029003634141bb441f8036107c859862a84572d5c0b280f1025a0e2c06d80c900da017c115862b0cfe316c62f83af1bea39e414a8f130c6618d4320904116d23a1a62fc16501e2036c064806d00be37cc73b82951e2618cc31a864120822da47414c5b8052006c609c3eb1d5e42ac1bb467f98c60ebc62f422b96ae05940788c8b00760e2c6098b3104ae3c4c31a86410cfe1124430822b18ba0eac62f422b83fe00a400d80a3050a0f64115852906f1304e09680290036304c614d0a306ed304e60984491995304e1f583d902ca03c401d80750c6618d432084491ad60a540518ebf00be318462d8b69838a43e25abc0f100760e2c036806b0036009c6788d1104ae0eac0b983af1a1e01d468a86350c822d1c6098cc307b2029414290c319cd2d1e00d8f9c88e30d14428847110331ebc3bac50721c911c623883ab074a39aa238ce6d074639f220fc62b07e220621a2c41f068a322c6af4345830a107c428806b19b2044c096847100da355c78986330c6a19fc78a864101e200ec1c5805f026a117c5a38d7116d235a41a4834501462d5c6148d5b1f1a353430e80950eea0fb46b74b698052006c1bb83d907e2028c6144b4780da355c12b838b01b200a400d8027083a0e8c1d68b471aea13fc1bd8d4d0a5207fc115827f04ee356a20fc85100d62da4645841f036e343c1d58d10883f21440c2816f00da01ac20f8df11a1e38a40898cd4883f21440c2816f01de00ec1c5806d00d60e8c1d6841f03ce19e431b865900ea332c67d8f1319e237ac6898df499f701ac7128e2d19f6344e27f81131a0b117c09a441f89ea107a66acfab1e252da61c580db01b2035c064806b16d206dc0da81b9037633546828d13004a0c9c270844096d30e2c06d80c916d21102665cccb23562f561298d9696d321440c28b690cf22f5431b816f00da01ac6b08cf102263e6a6b0c16f0716036c0648f13087a036406483f105a241da5eac851030a05bc077803b0cf218dc33b86410716036c0648bd51f7a028a61ac01b1ffd2f5606c806d186a3c4c82a8c4696d313d4428818502de03bc0f3485180d206144288bd8883f13ec20f4b57812608143104b2b81d2028a428c38b10a2117c014801b00d2119c5e5837707b2122c0358b5702ce044c06c8bd5165601046b081a116d206f47aa865f0c82028c0758d7e9ac301a45958b7701d235825eac38b0052006c1bb806d00d22e640358b5721620fc45ea8bd7012a0ff46458bad052a03e486381b7037a2ddc0cf8b6890a304b485188509aff3ae45d6484f909e125c42b4d6d8cb219c26b0c06900d62d5c0db805f204135161ef80a29a37010407490269a1b175423d4cbd80da158260ac28501492d063a685f288db1bc42364b3f8d620bb20c2c1851117134c872482d8bde3bdc174479d81e2095c14a8719218e18cc002807487530eac72542cd80d20b341d4879d072a2f8240cc8191cda0ebc7374819874a0e9c74242cd873a0b323cec06907522f92166c399073e3a420c2c0d9167e06141048eb90a21082606c9054830b082440c8185073a0e4c036806b03560b346b68d0d1bda1d0c83a42cd841220640c2839d03560e7c036806b059a35e4211ce031a361d0c71a42cd841220640c2839d00da01ac01382cd19fe33d46a2825719d606bc60a82850f39)) (q (ReplayFast.packedGroup 6 0x2b5e2fd85ff15ad3b1e2ff8ec69f671afc1974fab850a0bb254cca990b4626527cbc36d08e93dee19c83d49ee32bd42d08994950f2a1c2e085cd226d3d961b6905a9ebb3a8c3a385cf233d3ca62e38c7e9503133c2638a809597050423e4a8fa26242da53ec4cf098e29f2476c229044e23b2542ca850996131c5474a859596133c5424cc38a4a176a566c229044e23ca4e9c9bd0996274a548c5d51e512a1e2ee8cc2945f28bc26384cf150d28d62ee908c945f2a442658acc945b28b451784cb146928b626384cf14593ca612585649c0317748484cc39c02189c2e38cc2952f17942f38a969253088c49445339d1614ca555d13305d92a96227847b80ba016423d4a73954a132c5394a799556132c53c462d8c5a17ba750c5991d42455a791c72310c13c4e2d0873491d308a411388e89def1c3c36c4eef826211aa75bc6b11d6d3b9e26484d1150d1c8639086c09dc3169c2f4860c9d8f111c68c4eb78b8e0b9a53dc4c909a2133453d4e958262317a748c72d0db13a3e28a85e71ec9276624689d88e0b151c2a083710e093a2e89882ec9d0f1b147784e8588aa120268cc5e1215d0bae68c82ea9c53179c7144b3f967e181a49fc59d0b3624fa741c4190ac939de2468c5fa2aa317a737c227216d393620883d09c5315a42f742098b3e0822700c5e3211937ce7338e65071a39826f8c5fd0b363ab26f5cecf0a5d343e6878eea9b830f5c20883f89aff00c41eb44438886151a3ffc5dd0bc61ffa6bac0310046051a06dc43301c500a601480da9ae3115c01a4d6f82b6121a0f6c1ed01c5036e06d83d69ad70d041eb4d698c02178c8854d6186323db4773902299973da477b8f6c89ab1794246908b09a91dae665876a9abf116401a4d5b891a124452f4d598baa12026abceef0c1d35361b2914298bf3bac3a386a90de2317a68cc5d108d5345e08584409a2b46a42f94c638bf6318a59ec7350c4e1d1c7728b3d0bdd344e20c916907ad34462d38ab69a1f1eb43a344d5888e1352682c4590bb51cde2d38736825717540ae812a99f742ec1974217a11e085c7b347658eca3baa678c0d90069339e218850899b30d942a24cd58d620ba2665c7491ed9330e77282e8996f17742f089ce98cf07240714c638e6a1d1c7b6471580c61c52630c5fb0e6a1d1c8a74c5f88d617441744c5b8bf617948464c479ee217ca43ec87d0b3221b24d1c6010bfa268a4f5c5fb0bfa27aa621c9e1185316644f44c1581e63fe242ac49b10a92f8e074902e85af03fc16b478781e61e1a104c569041112be07484ae97bb03cc8bf4bd5988644aa5e9c455213d0b2e07c82ca979b03bc7944ba7880243ca5cbc0f320f92e1e206906e8ebf03cc3af4789812e1e225bac04318292db620690fa96d303b480f4b5f855643c25acc04101412d5e076904c84df0a74137468981ee1a223adc0f50eb50f3620483cc8eab0a7c3aa475380721d4a3a5c5dd0e951dee02e877a8c3b075430e4b2b80822caa5aac2ad1d7114ce2cc853289671324259414b80c6052a39ec0e70e7904a60ea81288fb7168c3ed4b478096425a598c5530c3d2cb60488093211d2ca620d82b301c52c7e58f8b8704ae366258fc25104a62eba445c7490bdd21ae2be85f490c315ac11285a1216d099613290b70e3e1a32427c02f003e08ca324c6490006004483c482b80220e0240cc5d906091f0e0278f5c8f630ccc1c247af88320acc2dc461fa102187a3d2c20522c91e6e22a84ed09011e667298e5b0b22384a3c8c79115ea167c54c47918b361664549478b8a3a157a38dc10505a912de01c871a825304a425b478980d203ec7634787875613f4214478580960ee484b477f83fe0a8411e477b8a7a08c610682308eeb176c19d87718a4a00d23a7c2131dc11c6e07390d300e91bbe09484bb1e0d18ae8d1825717a9187620b84b909e516de011833922e916d62da80e10b6d146e14b80f91d6d14161d083e5008a03b41ff833322f61b4c7a886cb0dd20d4c247842488e33d441c0444980a20edc042422b8b3e14b2104c5e70a2a457c2f741858aa645da012c06b07160614115802508920e741cc8d17230201ac036802504560614224839d19ea01a41cc8d17041233fc12b812d11163464283818b19ba05bc3bc444980d601a4096838b16b60e541c7839b16b22d545af847104122c7c5a8862b21ca01ac0348b5b025a141c0c58b4b089205c45a682850ef513fe264844708d1081e2648447040d12be0209030868b06dc40c42e1836e3dea166ced70711081e3788468804b0614115806d004a0e741c9839902ca081c1668dfb1ce2322c71880f104ae0a542248ff71b75081e1a28185004a0594115839300760e74089812d00da01ac034805f0a0a062c3b8888b09fe428c27284df0f0e1e6c3c485e1088e17ec26484690dde1c0425784b1080a0cdc0de8f550cbe199c33786210db60e242f4851b040e174c6ac82e11f9513fe1c5822b073a0e4c0c2812d1ce6316c23884fe8a0b1dd41a244ff84560e7c1cc818500760e7406c806d1d2a38046338e8b196e023c19b8f130c6618742248dc0868b222c115834509fe00941ce818502ca0e64089812d00da01ac034877f0f32062c0ee85050e361b143d78dfb1056322c7188f130c663cfc835832c89ff21ac445877e868b0e2c06d80c908820094115839f0732) (ReplayFast.packedGroup 6 0x6ec5e646578076195a8f3c1c502a54796199838f08ce0d4a767cecf0d7d33ae0b48cea94eb0c5c53a51e381e201e273bc4cd1ced47862678734a34b10340ff8faa9d9f1ad4188c2db062108ae767822a8c5f18bc2f65157860e17642424bdd87fe2f72165c299059544362cc910c96eb16648ab478983b61e225acc0eb16e927f60748b588b6f17ec4fe433f867e16da7cdc1671f35184603286109f13018c7c4507984a646927d9c04707360ccc295846706ad3eae2a98e9b03093c961d1803f00ed05360b48bdd07323b540a68015000a41e267dc0911e490a1e1438faa851333ec7b442878c060a1c1448fb29f571cd431386bf1dca3eac1974f138bbe3c4a8efc4cb0c4d477630a82b90c31476e2d98616a3b3016c1bb51d782163d7a8eac2ad21d9442e88591c8a38f15dc49b519780a202221fbc097013a0fda8b1c15d176d45060ae8484a13305741824f99a36634124e9c099012e031c0689196815f03ec05749bb9376274a763c4c909a220f2678c4c91d8d20c60698cf08f1b1e3424b849b0f051e363c6849d1061293e3378634840f1d1c1038942949b293426684d1149d18b67cc862c9e0705040fa850b036204a423b4e75845a082c7814d578632355c7b3428b84da0a2a739c4df143e06842854a1f89be42622cac26d2376458c2ca4a0d8446471a4fec6010bfa287a4fdc9fb141a132c4fe49fb898e133c4fd4e078632471a702c31720dd363618c906e9b1339cc7304c3b9c0a45046c44bd597aa381c61d82851b15318604e8c60987f30bc7058c4905063672617cc2f04fe0a1461f4c2f985e0a046c64e739ce6182c73a51d3860241f418551d1a366424a8cac19923292da60228b68a39f083413d508383a63c1a66ec02f2105318619c803496b71774630484596b632244228b44916b123445a4b5ba39a2d6c0b78cdca39b058c0b28b7aa3970cfc1e74eab9782386c12b8dde9af33aac57e4cb78bc632da211cd7908462f928e4c3190659471e83790bb1ecd47161868892a38711740cc91c32122130a8e1c4bd097e0f440cc8ed2a35b46b465951c1a366176a8dfc03b00ed46f60f18ef0a30f088c10b4fc79f8e2e0c8c38d7ca377088c7b351b983b6121a8dbc0cd01960c9a708ce1b1b4a09fc70851b585e612128d9c2e323653e7602b8f9ca3533bd418545bf819a033c2df4fc79f8e46a28d9c2e5006910ee209843a8f5300943d451b1856e093a3cec0650f39358e71f84fd1ac53f1e12e825117292bbe7e3848694db2f0c70e82571bc5049622c812494c3114c01a813d08ed296e5368a6114b52b0e5058f6713a129b65368ac309162bba530c491091a29828d7c1f50a1d46b66838165179146ae0988c88a35337248c38ba88c93019c32451a380b6051a7d8c11f1f6107ce06780df03f507b60f981ec9dcf3b9c6e4825b1751465e0fd81b0a11f44b47b64a8d951a133484741258bb60494242519588ba12fa8c8c15f09113b9e12c826317291dde4e0842113651dae3b5877694f33b9c53c518f88b60f42555c229155512c622384c909611d163a282e6a31b15a44f251898b16395a8c1c285096d15c62b88573123146062f28ada957b17ec2fe8abca2ff2aa42658a76a2ef15cc486517588620eea8b4c4c912f912c625887568edf1dbc3074435886a10b40714a8b89962a2a794cf290a5d45962ed87718a461dc28afc48d13991d962f28764a29f03e42134b418e462d0289ac49b119d1bde37b846ea2670d3c1a68a50924b247426589249f4f02747d3512b899a2732894c4cd02622cfa891c16519fd3dc67b8859d0b322632886c5170b292246112889098ff31fc8944ad38bfe17f4569510ba1760ba287dc41b0c312b2e1b18acaa1f300840178146885713bc24340db8856036a879c5670be9014e0298146a1e3124c4d750e5821607ec06f843e906b009441a4c5b8bba316a743c1e31d0e181a86ec4570bb5434e20883d28e033c5436944b18e0212c2861d14d0a7d42be1b58542858b0b1415f8fce951b2a345575097849615824dcc4cf099a26e2546c4d11519424e22a85daa123105c1e8508f899e29da846c74d0e56155a845c4951d29420628e854294f7134c6b74a7589a61862537c4d3090d26fe0f1832e92e729ec5374965892e29624a1c9430b46166c4b9494394ea16744b2493f927e26fc4a1507d82b60c1a551c02100660dda538c47f0bb529be53884cf098e29ba538ca7109962a8a103c2071fed295e2e28d18949b29342678a5689ab0f1c26a4ad78bfa2b5a811d0230d620b9c2e685c72119260e4c1859b0b3a25a24c1ca8b0b46260a83bcff90e6941d655d859d12e92a9e2ff85fd154d3706495857714bd2ac601180ad06e2370252dcab1092e296a837c2c3065541ae04b809d018e0354886504d82163c02820c3d32063105c20c8614a05f15bc4f24c478bba311a4dfc5a3137d26ee26784c71375409e290821ca04b35441948d9c9d9b178c7664ad58bfe17f456a50238ea2424a6e0cdc107ed408615382769e2f04d478b81e6a03f0ce41e85013a026166c2ce896ea02726642d18a9c9fff2c142ce899c950f04b45434a999532166c2ce896a9ff32b4c2ce897c95372c0c2ce899a932f265c2cd859d12d9265e4cb85a315353fde54c859b15053fb68c4860e9fc7088c1734fcb8b3a26127dfcecb0459)))) (q (q (ReplayFast.packedGroup 6 0xe1a2bcc54b17fa21941c88f451d2215e25c3c2f517f12c36049809517ea300420890d096170964128825718122fc458e87571d82300a3abc553081a03e43968b1d17f23f346028bef1af60e54397ce9b0dd11cb607c82a304ae0e64598463187d6483a2d5c413057242fa28dc2f717f1135e25c8f0686372fec17f8bea85970a6407c83ff00ce0e5c763831b0596098c12c825f163a2fe45f98bf11f9a0bd45f78bfb0372135c7a2833100220cdc28d8fa9180213ec1ec857ba122301a26bcec706360b2c12f8bf104c62c745fc8fcd17de09645f982f517f606e407c829907fe019c7a88f5301261d3c5fa431b8636098c12c825f163a2fe45f98bf11f9a0bd45f7832917f50c6e763854b072e0a6407c83ff00ce2c2c58682c90c620e0c36c8f510e5a1c3c37485790af62e1c2d785ab229e10a42678f130eae1da439790891ea60c6c26b8efe8c630a6407c8ec70592152c1cb83ff00ce00441c386d91ea21cb438786e91ea615ec2d785ab229e10a418d84d7099e18c2763c54b072e0ffc3518e9b9ea20e1a738cb1d18bb0e7460247558eaa302412a8bf120862fe23aace71071641b45fe83b917fe31742a983331d361d52738c1051c13022c0c08bf89bf3154c199840d071126064c08bd1073239c24c0c38d07262f7a4b8c981091a25c24cfc99f131212344bc4c6d82da05cc0ba8c6c982303bc7a64c0d981a0a0c13f8c10981b30341408ce49b2746cc1814d8ba1c632ea662cd8b198a0f7c6014d8b87ca0f6c6004d879b26361c14b8d8a9b270a4c14e8d929b4f0ccc7a24d7b87fe13f41ca842897ab06dc0a84b8381ce44125bfc0f3075610a47cf807696fb3de42134b5da18e3e24536c0150701242e4858da71bc6094c5e1490b9216096c12a8b82921735f41308b9483e307c428748f783e2142a43ccee714d9216e5ae88791af6216c5ae88791af62e02461c467071e230a440c8f711d2242a43ccb5d04be098412a8b9290b709645be4847820a20fe0288086903b041404547e1804200cc1bd46ab9bf244bc42d80d3018e027404b809b107e22043f083c716fe30f43fe86ab050a0b4c70446ab907e216c40e84cb222617fc6fc85dd0d5520fe423883f1a9a37e43e0856f10f120fe41b883f1bf1216e04e8099220e218a40bc6010bfa205a426c31917a9210e04b80990361202e405826d10850fde1b683f6907f15dc3e048118bfe1804408483d909a20fc263883c909b132c267885a8fb744943ed896a90773b1c42684cb107540761b3905a9bf3159c2fa888890b3134426588589ba70b6c8854d7b84b6098c1308d7a964f3d448f64b25a0d60d941fb485f902209b442f4b21964a374c590827f164d374e140828317012f5604b809b17a921965f8852b17f9216643288589a1b3d441c14ba38db637e25bfc7e1110209b440e4b25964a2dfc1428ba290cb44744324cd586da34348504ac796ea3a8439385c719a92a2e2b98dd295032a045458ac69d9f13b430a476f86321dbc8e449d786323b3c8e4497fa31a27824a0d19f0b9e14c20a7c113029d09060ff8253048123e647c89d7044a2502494d01d06f523b6476892912fd48de2e782e6a42f485c03b52359e5a1be27ccc5a11f3148ce14a823ea4631904595522f9f8201ea916cf2d0d911e0607691ed07ba1e02556c0f31e492336556849b11992356246849511a94796246849511ad07e60fc8510a3ab01248f24f9984523ca26e9c2271e5136fe7cc80349b73106c8ea4d8589e218625c7c45523952d766c28b5d171d36166c2825704a636826c2cd8504ba374a5d0c25f04a22e826dacdbf1b72100c6da4dbf87fe10346df51d789f607a278bc20b1dd102be08981b71e2d012e02580aea1f7428c02d84749dbb0a140758edc9d1b026c15991d69cf70a841214b31881a2cc21aac03f066a0f7c1aa8e7981ce01e26fcc1b901ee194a6fbc5b521f616e26f7cdef1bee39e42a98e8c9bdf39ec6f7854b1bf139ee2a7854d1cf548a62a7855319a13eae5fe8bf317fe10340ff8333071e3eaa47ed22b245224e2479c93111fa08a447949e3844608944f1522ba45624bc2b48932a45715bc2b98af0a4532bdc2b58afea44f15d457b5219807a4862912d22502ea05a467f5225a44e2d42675d22502ea33aa913c16b176548965c5816b1699488e10a824ea44300e4050521f9d963ba210cc21904ed487620b84b922dd33361ce839f1999486e109855b049d486612e8074a42f18e437e84a0a42b0cdc2028382a42700e403b52118196037c21e520f8822407a906c0930122306262ec403081a3172323c6cf0c8d482e027822ca413040c832501981ee4062903c04d028d45e608181fa8d7b15348bc868b0d7a15e27d7d08707061d8e00880170ec53ad61568faf1d6940d61ca90348b5716742d54fd58672424277bcef70b553d7627084be9e533d742e18f289ebb3d742f7423580ba3f5411a52058a4615821a0c5d5097e130c1a09090a407105c1e7470989b2065c33787088edb114c23a472b8e561db222cc4590909480602e8c60a3ff13b483951fd8aa6153472751fb926e47e62cd891e9f4701847d151f7807604540778197149e01da8fac1c5083d47ce205917aa3e30ffc8bd41378cbe3c5409b51ef81360abc07151ed880a0cdc1c051eb822a06d40cb504b874a0f7c82551e989f2) (q (ReplayFast.packedGroup 6 0x1ec1378b1d02d22fbc0e481cf039a2fb48658c0717f6057c8f3426f97d60eec1668bee82a3032c010826f02a23cba137c26f163a2fac0ee816903163c72137c20b04262fd403880cb17de07240e68bed17f60c347e28bf517e22fdc13f88e682bf197c3338f410db6057c0fe820b04262fc45fa826f04fe3ae45fb415f849e15242ad8bff1812102c1cf838682af2fbc0e68bfb039e301c0e48bed00e2055c03d8c0b081e0a9479080f1219d055e5f781cd17f607245f6807101be037406b80d104262fd418681ed112505461dd818d02c22fac5f78bd50cbe19bc24382f501ba07548658ea503aa2fb45fd819517e901c67738151163a48f4038415182a215241dd8bef02ae156c6058bff02be0b360b58c0482bf10340658ebb17fa0eec5f780dd02be300c1dc82cd17f61c5407a85bba0aa2fda0afc40d066603dc1c6871507062fec36b81d303b63b5486591e7180d055e1258c091fb62fdc12f920b17e1054606580dd21fa093c5f880211e5e021c0b081511812097c7ed8bf682a30eec5f78ebb077230145fe8bff18062f5476b91f080e306cc06e8b1d00e243f47c98bf124922fd412e90e31816024c14f8bf717d62fe417a90551f0a300c5f7919f01e6072486590c680e3055c6048b1d00c206cc2a4855b18162ffc206807117d6075c0e881d903962fec5f68c0717de0a94305809101de1942038c1571812156c6058bff081a2c745ff8c0b0a9206cc0a886670db60e1c1c480710022005486382a51f3d055e58e80cb01ba098c91f407b81ba093c2ad8c0917fe15240d98c050736057c0ab8beb02a2199c76a86db0c720e143d8838700122ff41ff807b18063acc58e415f97fe0374127855b181230141cd854901963d3c0af8c0703b2073c5f58bef0b762f54797866700a21b6c8dcc7b117f9057e5ff840b248e057c5f54f4f83ae46e278ecb1d0366082c5f8803d24923c745fd81cd03ae074c5f78beb219603bc7a74f1d963a082c924821317ea3c745f781c9238a2fb278ec21317ea0a7418b8b1d041649240498bf1007a01840d980ef1e76492c78e8c07181207642dd8beaa497102c5ff524997e2098478e8c08a48f06cc06e824f0a92156c5ff8c0902a20e6c33386db070d4916602923d163a0eec5f7816b17d607440d85241a3e6137438686d6a47b301486f817503962fba867cf8f17ed3e162dd8c09163a03bc5fd8f1d18161c545ff4f1d81be037474ec55b0b711c560d982a5081a3e2438a809300222fd41c485491f2516ee58e80ef17f606cc06b80d11f0a302c2dd923d04c22fc45fc820b22020bc42a4855d17fe176c1cf9241180e07545f690cb1d3a3c743338ed517fa1b6c31c90c100ee1174004873f0706300c20290cea47b2c740778bfb17fe0e7c920807d180e18cc0ea8f3f1d3a2fb22ddcf8518162c745fd81b301be03745fb82971e9218242dd4f85963a03bc5fd81b31f0a48f45f681d5180e182c7c78f4917ed490e90c8bf09e9303bc19482631e920c82920c0ef0366032c06e839f0816192414b923f85a22fda91ecf85163a2ffc2068f21823202440d98f209f0b037c06580d7163a02d414f82a505322fd45fd8bf722a2075c0e98bef17d62fb40b490e717e200f41308f84a45f152c1cf922f070d402e0798fa29f3f2e1c5fd4f6b852e0a945fb8c0b021a10547dc4f139af61bb43334aef87762fbc07b83b7180a2ff46bd857b87fe1ba47a8917a8af32ff41998578859b0ad408383bb17de06dc759808717fa0084199824f0a920b340a843bb9e262ffc35e857b18121aac03483bb18063acc5fe833317f23f34761802105f22bbc8d8857918152bbe1268aee9e272fe478986bd0af6302435580691f9a2fc412f8f9f17ee300c1548aee9e273b1c35ecbf30af630240818f131816402c5fb8f6b1dbe022c7978bf10716014412a88650d793c4e5f98f1317ee402e5ff8f6b0af6302412c8c050776300c7598bfd06660e6c2a782951fea2fc40ff900a9e270ab408182d48af72ffc2bd8c0b1e262d545fb523b836e06e418d5239852609fc164521b821a467c601520f9e363e428cfc3ff17fd3e862008fa0a31b2e1c5f9512f9d662ff45ff8df90dae3b540a8401d803a027406386ab1802302404383b9180644965938bfea21701a408280e2a20f06e414b8718a20b024c14e8f529e333c6412150e384a62fe417c8bf2a1830cec8604b278e7203dc59386e91af6301285fc29105260a5414c8bf517e6486c605500384a207fc14a841918021ce480191eca1132fdc12e80f905323e4c164827f17e941ae08190db163a1ce412e803d1e993c4e7898bf3052a040c75d8c0517fa2fe40c48fcd01162fc41dc81ff04a2300c8f89003a0061b62789c57b18160adc2ad824f00423c4a2bdd06b17ee3dac2bd506b9ed641b45fe840d180a45ec36c8f111dbe2fc47bf8bf30546154c0ff82448af7040c797810308922ff42068023011630141c583b922f6300c7a880f90dd2109c21483d9198a13dc2bd4fab8772022a7d4c0691f7219745f98fab0eaa2fd27cfc26107762c727a6c0f300f10eee2b38103083a3d341dd808b1ed706245fc4f4d80a23c4e7618bf89dff03e42144739872a3012387c75717e603e439c8f510e1e10340338e9b0a923e4c87e8bf5056a3dac5fd81c31dcf2fac763c2f917f13a6e1cc8e91881a) (ReplayFast.packedGroup 6 0x55c20a807108821eac3d484f501c60ae45fd81b903d519461dc808b0ca205840d9c1b3090d198e20a8071199a2fcc12b866316391af620a80710776042c58e86bd04ae3a765f98ccd856e156c8b046bd980a055c20a86bd199a2fd4319901b17e60adc74e4ccd87762c740a8807d00f2437c01b803f007a2ff45f882f3076614f4851902c8d7b0eec58e810b082a01c404d82b31d1a3f5c0128bff21be01f47e091ed18021ebc2a4863123711aee156905483d70ca40f5431f821a1af2170cbef163a0b8418f8c8b17ed0b86332807105c20ab47e44665813a3c7218fc06d1d490b865f78b1d17ee3c4c0b480b701820fec03880e30e862fcc7a08bfb06520c8418f84f505c207ac60285bd000a19e42ad863717fe33342bc431f97de0ca458e8f1301820fec03884f31e4211545f68f91042a199435d831f04ee2fd27a0cbef163a1d0c8c64f218c3a3c76600840517fd3c4e15b8ea58e862fca6fcc55316161d8e843876307112f560ae8458800f001c03c4ba784ae1c54003c00704792db63ad8bfa922b01c412c825b17ee442c58e48eb82a63b5c8f6455d8aba176a473c6ed1dfd146e0e281c717d6146c5fd489389ee10045bf486583763e823acc2e31522330a35cc40d17fd0c863048bef036e03940638bf7056e01c40378169021e2fe417a8bfb1ed60ca47a4832118121ae42ad863721fa490a39fc1c302d21cfc907807b02b3056403b473f83860024002803d1eaa2fc433391010db6152439f8bfe8eab2fec0df8bed037206845f7471584ae478a386cbff071630142bd86888cbb2ff45ff833307fe019c04e838b00f601c420b870d18161c545f7875500d204148858fb90cba0aac5f98bf517f6154c0dc8d0d22091d5620e83bc8e2b10741dd83bc8e1b105c20e8071055a442c1de4387894e13620c2cbf303fe2ffc0c2868b0d0a1b6c20682a30aa605840328df907120e1c5fe801100a21c3460381b30e72300a386c3bb17de06ec7a980e5010d1af61568f5e8cc7094412c8bf11d8230222d5c5ab17e60b3c5858bf68b5700fc199840d071e15241c186db0c7a16ac5fb80f100ee184617c90de8b570e3c01f85791efe2fba2bcc0ef02ea01da137c2ad0b7109567c98bf283673014083841317fe0eec5f7806900e2095460486ab0736038c1378bf701ea15e42d582b705662fec5f98bf503720ca40d9854f0d021a1c33d905703d515e65fb8c09020e2ffc6058eb31d522fc412f857884df01a4209810700e2302435580e317fe3ee41568bf32452158c0d9891484ab041c2098bff07762fbc03480711d822fc412a8bf70cba41b45fa801d17fa038c7dc903906660e3c1568bf317f6302c0dc91a50eaa44bc5f542559d663b04083841317fe01a40388bfd06660e3c1378c01013a038c5fc90bf07762fbc07a8bf10ca22fac0db82cd081a302c15b82b317e62fd41288254859b3e241c0426f97fe2ff41c790bf07762fbc07a8107012a10145fc865117d606dc5ae425584fe23aa0ebc07105220a648858bf68367095412c8bf11d7a2fda0acc3ab1809030e376868880f703cc07b807a80e32ffc03880c281bf0e3481940c38186300c1378beb03962fbc0ec8c0709f630142879245072a056446240718186300c1ff826f17d607445f68091036601c45f9806503962fbc07b81d717f60a847e7870d1ea63d440ec8c0701be03741c58c05174e0e1c5b686090a9216f4605426f980a030c60183ff00e22fcc1378bef0d7a07240e68b1d17da2fec079875884df030c60180f71e262192061c07117e6032c1378b1d07762fbc1668c0901862fdc308825517f22fc47549043180a198c5f586d71daa2192308c26f163a0eec5f78c050c22199c38a8beb10cb05ac5ea471581862fdc1378b1d17f221941668c0900e22fcc0eb904317f62fc415081ff0e2a08fa432c68b0c231b6c3088663859a30241378b1d00e22fcc1c583b517fe2ff42a787b081870b34604826f163a0eec5f7807117e606cc12c829501ea198c1c583b517fe2ff42a783331f5e402406147158a9e2ffa331c07117e60b3460482590c2309bc58e80cb010e008c00f8ea9059a3024759886501ae03449088705125d0b361378b1d07762fbc0388bf31f1e2fdc14a80f504de2c741dc80cb059a16ee0b0808a859b198c603924b0c2202440068bed03a2074c5f585bb0599198e33181d917d5198e0ea8bed03b62fec0388bf31f0216ee3318bfb00e22fcc1378b1d1d822fc406e877f04a216ea308c26f163a0ee40388bf300ca06cc7e78ed50e2a18445f5471581963822328c181011518461378b1d07762fbc0388bf3059a432c0e9861117f50b360d98f5484df2ffc1668bfb03a62fb404881db180e075c5f5826f00e22fcc0d980dd08161e742dd42cd81ba16ec91e82cd17d6072c5f780ef03b2301c0d983290ca207ac27c8c048ca30b345f581cb17de03bc0e88bed01220764603807117e60a8403281b30cea492c38c42cda47a01c45f980dd059a095c2dd42cd80e22fcc0d980dd1c8e03c42dd426f839a075c5f7816917d5057e1f5843c8187030c0388bf30a9e090a0abc0f501e201ee5f783bb163901c6763807117fe09bc1dd8bef00f6302c5f58fdb17ee03d438a8f9e80e32fac03881b3163a48f40ab80ef180a43d476a863900fa05461ce8bfe80f72fac03880dd02a2))) (q (q (ReplayFast.packedGroup 6 0xabc5fa82b7181630042c88bff073e245a124cbff003a2c741248037056e302c1dd81eb17f1092601b82b71816103415780e10776055c00e8b1d0a9209241668c0102be2ff401f833307260b2c83f42cd98162fd400e8b1d0b220b2c48b839317fa43145f8827f11dd0b2e00e8b1d04ba2fc45fc90c517fa16ac602403780da0eec0ab801d163a0184038803718063d1c600809517fe0b2c202833704c609740a88bf117f2302c87e82f505f20a642a48bfb17d6070c31442cb806e300c03680710596301c20991ef01c62fd4355815105990b2e00e8b1d18ba101404a8037180601b41dd8157003a2c74165815118160a6418d86251f46152401e90fd17e10b2e1dd801d163a01c435580e3082a302c2a582990a361d8201bc06d0776007458e8071006e30243558263075a038c5ff82cb1816106c20c8c0718020c6c77388eb23da001436d863d030900de1dd801d163a01c45ff83ff0a4615242ad855918160a642b1803704ba2fc45fc870f05ea0be42d78bfb05e22fac30585db0386301c3af8c01082e12d47d34037803a2c740c28037007e00f45fe8bf10a7a3f4a2b1c01d163a18cc7968e9a8a472ffc1dd82bd003a2c7403890fd17e200f412e81850c761a94844824f0cca45821ddc2cf17ed0b3660585910f71057e1d9815e83d3007473841b38b7a2fba0c2c3991e9901ee1cf861e803b06cc00e852317ed00760d9807b0a922ffc0f48c0b003a3024355806900e2061460184151d66038c5fe82b705660e441998bf317ea09648048680830b06cc03d854917fe07a4605801d18121aac034807107fe0e5c16682b701c610640c28c010dd20cdc68641b380f60074604810517ee041c6018bff072e0ffc2a4873f0e5e3bfa03dcbff003a3024355807b17e60eec06680cf020a041c48a8bf718061cfc0d943bb80f607a460582cd1f8a2fda166cbf303d2302c00e8c090d5601a40388259059a038c20a800718050b3600e8c0904b22ffc2a781e918160eec5f782b305722fd45fd82cd0d01148e0f48fc51815135e0288f2e80f707a4605801d18121aac1dd8bef00d201c415b8f93236243f491d8bf500422fc426b80e3010e0e2c1dd8bef03d2302c20a8c030836301c03d809317fe019c7d082931f6a2fda26bc09317fe019c00e8c0901ca04140838bf718060a4c13f825f07fe1a7a166c6850d461d6a0f4c01d181207a42a58bfe83d307a46018bff081a00746048eb317fa0e4419983830db23c441668bf30546041c00e8c0904861e9412c8bf521d22fda166c2cd10ee2ffc206801d181207a46018eb317fa0e4419983830db6041c03383bb17de3e4c5fa829f2476194c0ab8f7717ed0b3600e8c090b4a1aac0348bd50ac60b34027820b006a148c2af42cd8b4a00742b18bff081a30240f48c031d662ff41c8833307063d4403383bb17de2fc47ed8bf702ae097c3df923b05323d4a0f4cc0517fe0074604839700f610341dd8bef0e5e35ea0d9c29507fe0e5c2a78eff0dd23d44342902a803b2ffc00e8bf7217e06cc601807b07762fbc0f48beb180a075e1ff81b702d60e540eb801116b9075e0b583950d7900761dd8bef003a0b340eb8c0a859b06cc60183bb17de01c43ab877883af41b45fe810507762fbc00e84d70b762ffc0d98c03180a0e84201807b07762fbc0f48beb036e2c9c19982cd03ae121a26bd06d17fa06cc60183bb17de2ffc3868b27180e197460041d79802105c0eb41b383d2041c1dc85bb036507a60f48c030772041c70441e987762fbc5ea807103d206ec0da8c0717da2ffc59384d7180107a61dd8bef00e207a45fb906d020a00743d487570da2302c6038417180a19747d48ebd17e11ea61dd8bef0ef3449460046d1880207a45fb906d17fa1cfc03d8bff071a0ccc36883808eaf1064156910a83d32ffc0f48bfd00a20edc5fc818101111cfe1dd8bef09fa30120f4c333071a0eec5f783ff00f6301427e8bf907762fbc17b8bfb07020ca436b867b03d11af60db82cc87f70ffc1c68ff0830b0eec5f783ff0836301c39c84fb1dfd001e5ff80cf17e6001c5f8900318161cb41658b1d18122bbc0c2808a800f0a54033807b07f61d5c6058419083630046038095066e1ce479581bb17de0eec58e91ed0db21b6c788863d000d199660584191802106c6038739066e0254033807b07f6084c5fa82931e560c6e0e281c70635198e0848bef021a194660185bd97f20be417a8beb0e7e2fea190c03d01ca15e403c8bef04ba04245fb41eb881a301414c8157073a07ac5fa809304aa2fcc5858b3084ab30141ce82f517f60be45f590df03862d720f5c29902ae07ac7c98b0b17e507ae1ce8b3104a905462de8c05181215240f58107163a1aec5fb841517f21af41908bf304ae0a545f7815702ea054478c807c8b7b07ac0838b1d0d762fdc604841517f21af41908bf304ae03345f781570b7a18243288c0502ea01f431d86a50cc60ecc5ff8bfd0eb62fec8038c07249606ec27c92408cc7162418488948ca305446024321819a156c2de82f906422faa0f5c415181201c474e8c0518122fe435d8bf70cc6194458e829500ca1af45f78157082a01c40ba815100fa18e431d867b0d4a07ac1d98bfd007e1ea43ad8bfb0ef2038c3328099036a2fb23bcc06b03161de2332c41500e2038c58686651e751ea615c8b6c83d7) (ReplayFast.packedGroup 6 0x1f62ff85e1096101c62eb8300806f0ae4877401d87de3dea00bc0171c1a0a0c6d04017850a0a046c7401387da42cc0118e4c801b03dc8294007866a4352002c005000e2fcc14a83ba800f00345f78005000e031c00e8b1d00e22e1c5fd82971ed619445fb400d800e04245fb8005052e2fec14a918c800b00145ff801717d6001c00e83ff081a102c60190db18160b846034005800a2fcc5c3800c800b005c00e8b1d21be00dc5fb8005001a005c5f58007019a007458e8071002601f40e281b7180e2fbc86d8bff0e5a3fcc605407d806e2fdc00b8beb003a1e7458e4013802e2fac00380e5003a2c7405c8012806f001400b8beb000e039400e8b1d02122fbc0db8012800b005c5f5800701ca033c06680c7003a2c740308257122a094c5fb8c0917e204340848c0317de05a40db807d0e3218cc01b8005218d01f600b8beb000e04245f781b7003a2c740b4807c806f001c072801d02b22c72006c01717d62fec0e1800701ca032400e8b1d17aa00dc5f981b3012602540068bf51802084c0f48bfd24022fc405f8c0321b604345f78bf702d207aa05fcbd501262fd410980951802001c064920117e2003400b8beb003a107405f8bf7021e055c3198f3f2279055e0ab800683d73d5478d921883d306cc0068003002e2fac0e1800701ca007458e81e917ee04340848c0317de0e8c0b48f3283d306cc0488bed012a30040498bf5001a005c5f58007003a2c740f490db17de0ca478f41e983d23cb40f58f9283d3007458e83a3000e033c31986e520f630247c98bf90ab20bc42ed914f09760f648e541b3802e2fac0e1800701ca033400e8b1d00c21c647a986330cea3d440f480bf03662fdc5fe807b04ba2fc487e81eb97fe15241fd41e9802e2fac0e18007003a2c7460190db021a2fbc5fb8329182106ce00b8beb0386007458e8061000e039438c86330192031c5ea841d017e2fdc0878bf905e205445f88157a0d62ffa0a8c20b218102fe003801d163a04240d94037802e2fac5fd81c3000e039400e8b1d00c200dc7238d0b04b6095c5f88c0917ee0434601807d0e32431c319800502b101f6003810d1806005c5f580e5003a2c74049800d17ea3d543bd8ed517fa18e47924037803a2c7486f8017800e007458e801702122fbc01b8175180900de7638bf3017e00dc003801702122fbc072801d163a018403e825317e22fe417b8bfb03720a8438c809321ce2fd205fc0072436005a03ecec717e600dc7988f0d17ea1c1c003801702122fbc0868c0301ca007458e90e717e2342c3bf921b017e0a8c5fd8c0b236e184c3048c0700f313ec26e4037800e007458e8017006e198c5f940378c66001c00b810917de043460180e5003a2c7401b825b04a630245f88bf9180a0eac0ba8f2517fa1dec5fa829b17fe0ffc32482f70ea900de003801702122fbc0868c0301ca007458e8c05075605d403e401797fe2fdc7638bf3052a007458e8257006e18cc7968f3103d201e40a8823f002e0e1203cc0370c663cb40f48bf71d8e2fcc14a801d163a095c7988c0307fe0e0400b823c806f007458e8bf71d8e2fcc12b800701ca03240638bd502ae301c23f8c05073a0c8403c8bf1007e00dc76590c117f9055e14a801d163a095c003840b02ae06ec5f790db0e7206145d3800920be1a2a0abc00701ca007458e80610ec605446018399201e000c0c24007800e2ffa03dc03f07463d3201bc2f317f1001e00380c100f5001e01b8bf3000e300c0a883bb052a007458e825702ae317430f415f8822057a0a8c55302a101ee03d806b040a10140f58c00840b001c60183bb006e2fcc14a801d163a095c0ab87631bf205462a78151181507ae0038c03003a2c740388f4718ba001c60183bb006e2fcc14a801d163a095c0ab8b3118160544159854f17ea1a043458f310db618cc1c280090e2901ee0038c03077600dc5f98295003a2c7412b815717d607ac2a48205181605442b386ab073e01ec2058c0704922fec81b8bb71979092612b8e7b0d0e3cc476a8633227a001438a4205877600dc5f9829502ae08120f5c3bb006e2fcc14a815703d6302c102c40d1bf107ae0038c03077600dc5f98295003a2c7412b815702a2153c1cf876118021ebc5fa86811e6218cc86f807c800f0eec01b8bf3052a007458e825702ae01c4396800707320ffc605861f0a9207ac5fa809b0566038c0358beb04921dcc102424983862fec0e29007180d0816030900e83d700dc5f9820507fe007458e8399077600dc5f9829504ae08f43458f310c661c54004905e806f007458e83bb02ae00dc14882b718160abc5fa81eb18062ffc201809304aa2fe20f5c037056e302c1dd801d163a0924139826318122fe41d98bff180a2ff42d581ea84e70a4415b8c0b055e2fd415a8bfb05920e2c0708157003a2c7416582730c6601f43088bf884e7024c0ab801d163a018403886950d8e1b7c38c91070b5a071c0df8bef0c120c746038bed0a0e13cc139861d094e005c1e68c0085970adc35c8c0a8593007458e815707161644600863117fa00fc03c863b0d4a0b241368904849300dc1578bf5056e302c1dd8157003a2c741248c0904c60b2c5f88697247216443518c010c6e18c483d8bfc85970eec1248c09003a2c74131806d17aa082c165920117fa0e9c48c42cb8776007458e8263006e)) (q (ReplayFast.packedGroup 6 0x6c41380d7019201b4034886903f6078c42b862d0e76322c1644857904e1e5443481e301ae006c06481fb0f7a01ac0348b7b108a467439d82531aa121263ca87bd00da21240b68d9d04a6373a424c06d00d633941298cec879f2c8461f816d079d20be40c801b0fff17d4185479580361e523fcc3ff07011f7625381968ec301b40348b9f08162e62316c06b00d231b45a58167166509fe85981b08037006c3de427380da01a412e82511739006e013801b103209cc119886d06120364064806d00d20b54417427390320c24442886d10ea1ef4413827305861f72139c82704e61fe43de8aef0ea21b143a386a90ace01ac034862d04fd09ce3de806d00d609cc5ff8307062e30d44138819061220d45fd88570ffe01b403484b110b6212444182bd09a237c2139c06d00d630043fc882710da01b4035806910fa1d8443a8aef0e8e1d4435486c505da09cc196487d904e21b419586c10e922bbc43a486d906a21b42bf918490db206418487bd0ff221f44364c01862e0c1c5ffc5d9232521b64368a8b110918b6036806b05b2171c3164bfd8bfe477a5fdc06922892fe6059807697ef3d6c3ab422b8b3e1454115481980da01ac40c848497eb06ec0f34bf38a2a42325f8c25d17392fbe1b2853e97db3ec423986d097d71484105854097b30f7439e48f9809a021a476c8ed11f12f5e04c8c668ae32f5c2b88a630aee24ba5ebca69244e24e2575caeb1ab62aba5e9cf0703612f3e0478095183d12d625a84172395292e4ce82c314952f2e161899a87fb0ff41ee84251ef2029222ed0dd1b7d0d5e233804906ad116e2ed845d08b52e9e24284571abd116e22d8034974312344914b8780821e025b9ca3f22ee2922201c4030851110682a80e108812dc628881cf0a11293e8f58a4f166105a60b4816f18d52dbe305888c96db15fc3c54b5d88320f42594c09b16512cf60488f948a6314541138530967708a48a54b31807603bc0b78074965f024c1498f528883043422046818d022c1a370c3c90dc247b2593cf6f04cd2a3e113919b0ad62a3a58ec4e10c312c3619191da8a6315ac29849ad9f2e175485048ab915626b487889c6915722ac457848b115926862ff8601134126b624c848f13592c2e2ee8b3c95df179c2b785ee94eb15fc63b48d5863223524fbc7130d7e078c77d8a750a0127c6273919093032cec0b68c74922f31b40b8891582d62cba46ac32d1eea3db2466c9cd092626ca44aca1b0b362802095c5d7025520be2c2885a8f73089c27447a9a02a19e23d2d1cb09090c3669e830d1c151e7606991b31e6a364a3bfc0e7222d1dee0838faa806f18648308037221d1de626f91528e1f0b6c113870e8ecb175c17290c28e8734ac68e8d2519a61d0c5b242a195d6123c55f415582aa2eda14ec2a1053a371a09dc82f0275086618c87648287176410c413b8276050c01a46bd836a1af201bc10b006d195e2f486568b5f078c2d7451b836a146a18ec03f0639075e07b81d68ee703dc6bd428b8b3a0a2a3b0c25d17411d7e0e790508de700bc379475b84ae43da1e4c40507911996086866481bf0ffc06f423f89ea08fa3abc0e724251d5601c8e788e8b05fc904473f88323e9239cc16723e91cbe03691ee8e5b023c9064721889a43ea0cdc1d103351c560898f9a8e1f166463f470d8bc6408a379c01f23851b7e0b391cc8db30b8c66146d180b23bf235ec0e903cd1ae614092208d4b074c86842b3856609f21c8c3911b4d055e0ab8981073a0e541c78bce82af055c35283a507422f5a352ce6b07562f2a0abc1571cd91a8e8c58e4a8d3f051409e877087e710c41b283f28b5f47247ba85ae8d2f133452b82ca87f71b6c1fd469590c21c84778421d84960872343c5dd18c500de20a80368d0b064c50f415782ae39f2340caff0b4e2c0a332c4150881198e1288edc8cbb062404546578a32169c2ab4653844608944f043cf879e303460746519ac63902323c10903f50ad61818305056a488a31dcd5519de05a45ca45e18bc21bca314c44d214611d402d8379067a1214179915c8c4b0d0c82d461f8b4a3b3a308c5dd1ee5063e0ad8f09031e46cc73a45c9844e14ba2dec4ed17a5109e1ff84268b7701141a98647014514be2f187410c0e1c8c358852e8b631684114871f0d5214be91b852e8b5f126c84e45ad8bc644a22d5d12d21390d2e8998a59069629da0a6c3ff0299164e0db81e68ac705c480c452382e2401228dc16f23ed13a616d874489bb13a425dc5b10c2912c61b28546881315a42f386a0800f1024003437b80b635d41bd43cf813e3034671828519ed0eee25086f90df63cb433c8381018202dc0f343ad881613e41c0923509410e7e1cf83bc874f27dc0f189f0873f10441e74321880e13e426c431d874a47a47ab85788637045432b42e1824235c2166c4e3090d0956113825505d90b2e2468e0085930b241658b7304a6354a165c25d04a22dc2164cd4b16de095c6a442af809e0222151c5c91d450a6e28e857f215d09fe174832f04e704b48084255a26214c20c7c059009e063a11fc23f23010926827832509ca164a11fc30f159108f620883ed07a5081646a88cc83d7027420b90ea802f005c6268c3104fe31020f4c43107f106ce541859f159d05660ea8f0682af26041d18bd882a301b40a840bf81924134085920107e9) (ReplayFast.packedGroup 6 0xda226ac4d5043e27c454385aa89ab27c42bb8a7d06d20d6c1b5856709621aac4d884d510d2458c44149b194fa0d0c1b4856713e215dc2588a8711fe24dc2fe91f913612a1e5438aeb974224aa543c56f15c2123455b45ab91fe16aa53ec3690ace151a4d8cc5b136113562b78afb152a2adc5808ae109aa2b4247fca670ade2adc2668ae08b5716ac47f48338ade23744f28ab710662b82533c92b099a248a2d5c56f143227942d58b0091ff23fc532ce9711e115de2bb89190ade29922bbc5770ada24ca47fc70d18b623fa4f8ca6306d214742b389f094c70da428e8a4d8ace150250bca4d0aee15ce2b9892288a714741b9845293e314fc4d5c05d1355277e24b8aea938b11344f849b1946a17142f38d19157126ae1168beb228d260e4c1848d1285258642b915c8e0b1aac2b3854706be1c1248ecee31f611666192859890731f0c1df413ba15604ec1bf47ef86b221822d7c6010fdd06460c68191027e021a2b9c4cd09a224722afc9c5099e277a275d0fb0069114e229888489130c8c071446d8bb20bf4244441b8baa15821b4c5eb11fa13ac2b985eb0d5615c420d83691245106e27585730ace106c2f589ab127617944b08899092a11b485c441b8bd613ac2b98571125620e449190b9099a123435585671066317c44c812d02b635bc5db85610836157a0fcc4dd161a07e2236c1311dd6343c89b87470a56174423644eb8bd623f42f585710b5e39cc56784eb0d56285c559905b0e4226c41ac824b10c1285e46c84c92116278250ac15d14cd26c62b392050d56113485187210d3e22124d5d04f09ca356424382ff0ac125862b884eb82b61aac2b384850baa35bc2b084e709c60934071843701020f020fcc4eb086e07e209dc359027505de0a4817691ef3d9c85d8f7c8b5f2b742f589e10ae248ac41c8ab3091a16bc51f48398d560da6226905b21460da41ac813d0eeb215c3ba45af907223642d7883315f22acc77687910f36428c53e8a8690731aac2b38ef502b635bc5598bb7099a317c2b0855f025a106a419c4cd1d2916be2d78a1688370934125841b14ce07b403f818a8fdf17f450a46f788ae2982057c163015d111e26484470dee3da2034c49500d113ae27588f68fa709b4886462d9bee185a0fcc1f901c513be27780e28b3313ac30c44bb89de12ea296d0831b0a3c1a1bcc3790fe228ac5918a6313f226cc4638a5f03c6257c1148f670d521afc7788918806f00dc30a437986f21aac41c88330fde3e643e943798ae218b477a862d089a29a4591837909c3297c24d88c686f318b45918a6308ee0514096847506f21664296437986f2138419d82d9135514b62268145027a11d41a1835d10ae176c3ba8513136214b45a08960935703642f98c470e8e1aa417489af099e26aa4dacea7046e186a4d8c9b11e5229a24b0c96113692c8e8b3862c936326d474789b092c308a44b04b219e063bcc0a081f5214a1444285805707e204a413f401b80362fb258fc01b16512bbe00d8bd688b7006c22d4037803600da22ec01b08b9299e00d8ba68da3006c368479d80361e723b2c01b0ec9063e00d818e8d3f006c34f46a580361a920f5c01b03d50b8600d82e08e63006c398477180361dc2530c01b22c9294600d8f46922f006c86048eb8036480218fc01b063d221600d91c09107006c84d476d80361db243ec01b1d1921d600d8db883db006c0f6486d80363182434c01b23a1218600d8a60886b006c21a4857803646ca06dc01b01b51c1600d87048eeb006c3ba485180364532424c01b22a120d600d90ec905f006c868482780362d7a40cc01b21091ef600d90948f2b006c81b4761803640e2071c01b01c510de00d8436806b006c01a44538036114a163c01b09ca0b1a270c59f14a113062708f5d231e1302316ca590c5a27e45318a5f12be168426680d9167626ca2ccc59914cd1cee68c85c5146918b6893862c8c7f466c89888608c5f07d4288462d94b218b48798a5d0992298c4af89b30b4208a406c852e8c5b296452e857114d2298c26480d914ce16643088c47061e356a163c0371eb109ce2f3861082a7258c7f189b6823313b430c40d98c0227e2064c35d08e901b6199835280d717042e5862e80d304c45a4405f97362e241288bb08053326c59c8253191d006e61a801a804b448c656401b80361ef40348025171609cc4284025804a1ef412b8c8b1091009600d87950f7a0364036919d1b063ae41398dce80371e543de80d9003630d475c80251092095c12e8ce0804b036400d87bd186a3ae4036806b00d200945a88027969e09445a6402581b2006c3de8c35004e3ae40d4819d01921e54413806d00d2017c0128b9317322d8c5918ce1058e0b0404881bd1fba18fc38c83ff0ec2141c66f402581b2006c3de8c35004e3ae40ce80690c5a09445b38119037a01a45d687bd004a054c475865f163e19bc0cb84a7005118b606c801b0f7a30d40138eb9033a03244138069170a2e045b082c7058202440de81191e86102c1ff8b8d0a0e2e22013c7950f7a03640358069233218b475c802704a2469a316c17302da094c63740d782e605b4639402780d601a48d0401b906a20bc3ca801b103201ac03480270e76035c48b862c8e77322c3ca87bd00da01ac03482c9244a05d40b58ceb04a22d3a06bcee90b060c2a064c7950f7a))))) (q (q (q (ReplayFast.packedGroup 6 0x4202483cda51782097470d48338d0e311c300890689c320cc270483b90760b1a52ec9db092e26ca4ecc5dd0e6a2d6c2fe8a9c928717744ec894314ee2ff455449d989fe2762445c5c1111527665418a5d14fa25f2234c46912862d6c56045ab8b561cd2457c8af13b2125452c478b8afe1e2c1e0427386e60d848ae89610a6e034488182729637124427f4b1784b6373a543c985099a25d2492c925127108161028c4684e7026c06380d301aa458479786ab012e2a1a102c27304092c260c183c0950f005c42d879e94730c8c15d4a318c562e641288bac92672c6c5848257162d24965e58a48878f28c452383c714710d7e1af8442916b015485e4623893622d2097c12f0c45246e48d8924916f125445b4437926624ac5438922869f10dc288422b869e08aa48dc4c7099e246a5f6c43507e92f5e2ef8fee943b18042fe8a1c979f3a9c11b861694ff420c094861a830b00f40c2496584e61a1c4b24a7394e613242688a7e9793170c55a4bbf940213445034bbb94221334503495592aa168451f4ba79c3e119c6534b6396c6266a5d0c3b30a212d3e5a7850a973f37cc5cf8e5f072a39725cfc38f0742398a5c9cac11a222aea22dc0230066027422d83d2919323242cf88d8971b399c5e483991cc92ad62ef8dea92b717ec4ad48e3891a2ad2150c2a111c52d865b088a496c7168457b4b618b4223625a7c41308791bde68286f7006904de0898137083d2cde6628d8b19712cd659a8251166d0e8e1d18b4e9047208c5ca4b5f9bbe05b46774929a0163e8c0738c528a9b24a42a6854f1ca124a66ec854b1bc9208e6ec83991bb905960b28cd71716095c6ce41659b9e2fc46c1402582ca095c01241659946059467a47f38a7a24a2141cd7d18660a0c6e346a38d46208c3f98bbe87530ea45df839517790ea61ce83a89047208c1c68bba96a339446f2854f1cb52d3e1c98d42969b1a441334b498d1a099a4efcd5b13bd2a260ad877893bf277c52c407d80fa45fa4b0c88312c1235e1b981452151228646b8a7f098e2a2244fc8a10996227a5a0c5e70bca256206cc34901b120f688e883c967716744a24b2981e601da591c34308852c367f483bc915f276446348ad915a12344574afd99aa428455cc145027a220a474c8e91102089449e4a878bce0b2a2cdc59d12a913c616380d50b3513be27884ee94fb168c26883490c1d02be07b80ae8807039c55c40f981f2100a35cc0e70d710a8e2e082a280f3100403c49b181ee2a1a3afc0f714f90536077814c89cf15fc8a3447388e626c209dd11d027507c627381f08de7042c3af403180621bca574c091179d0a1e2f182868cc70a543314697891a1a5a05fc0ab017d0cfe018833e859713341654ac5881a48ba55cc04520951c260e087088547180c151432183760c8218dc17306352a9e07a9106801b06ec0064079837601e254ac40b24812a1e1ff903494fb06ec8eb4a638c02452a035c069188e01ac5534a4d80d22b4c4b98c46946b176c19d847323b1285e41e8c4693e301a430849df8bd6277a4ecc491093a233a4dec5b7188d01f6264807c881f103c06241998332287a3c5c78b228e0adc7b149b9a2be276a4d5c36307f1240e30085fd1205259655c849511bd256e2fe8abd091a2ba24accab9091a2b8a4a7c9d9139523fe4dc89c709a226f246bc4cb099e2b1241cc9590996256a419c49d092e235a3b2c6010bfa286a39dc2231231183e39d85ab8b9611a22bbc6010bfa253a2b7cec90c29150e8648306883720e48a34369806a220c86e406980d227c481788fa849311fc183406986d2106c80e841b00d21aac12485ab0aee01a40ad842b0b360da420d856f0aee23fc54383650a861c3410f815b176e29322b7c41b00d21aac2b78249a09e0c8c124456f8ade16ae2bb88ff150e20cc4918e95113115be2bb806902b610ac2b7859ba09e3d6419185b88adf29f410f857711fe2a1c2cd870d0a87150c2b791fa8b3701a420d85bd06d2159c29f852109622ac411645779356106a2a1cafb0b362a5220dc57706d21aac20d844d0db2150c229c36108a513561b6853e883716ac6e084d5083516ae03486ab058d106e20d85ab0686183c50b8a99146a171468c870d12461c1611189748c1f17f48e380d888371aac1b485ab0a3a04942b3837106be1c1442b888502a2106a2d5c3690a87159c28e853e89ab356c4b243c391c21674452413f8bf617f457e412ba3ca44d455740698b5601a203ec4d1150501a626a807d0ade27c455b8b010bca15bc4f2812b11ba01a450c412b8bf615dc2b789e506d2159c0ad877915a213240958a951322088c2d1914b143104ae1b2917480fb17ac4f8892300fa226424a85b51f760c2c72c407d80fa056c5db407d8eca0da403e89f10aee135447d86ab0ace14fc1b28937025607d41b4857706ca424c0ad84d503163acc287812509ce012c5e9412ba3f2424c56b821f0bba04b417686a70d623a643038a790bca04ac18b8139a0fa04940a8412b9f76183a03ec9f1027e13542bb815b0ef20da42b384b1126e47e435585411d8a220c26981390256064c491807d124d04fe26a85770ace0da41b5807f0a86175409f83c28ecb27c42bb83690d56159c171876487870f0c0ad909f0a0e062a4d5ca6306d2159c4d59142936304848d144d589aa16ae4f88577203a) (q (ReplayFast.packedGroup 6 0x36b46d58c2d1b5214146d74065820e05840978b9f1fd207748ad883303620fe417c851103360e9c742879b0c3a01b40f18a2512120194514406d922625745138a0d135d019659b817118ae379c032823b00d904be1db919680db010404781711cce39841f28b690c861b347308b9f1cca01b4199812e907339a40b88cb4906720cc0b1816b196520ce63a81711a0d20b62c0808b1c42040c0b88d5c8bbf01a42f2861087cf177c2d1871f0d361cd472283e7051d202e2f18b3e8fdf10c44d5442788fe3b2a1c6c38d084d1f4679f8f2d081629b41d747ab8f561f4444e41cd839a073c30c47e782e641e40b68c708dbf211463687e70dbe05c45a547e798da245459947d1858622923e6c975058628ca3d5c2c311811e765e28395178d1e368d6898102e6059c5a9478b81161dec08185108c8f191c06e8eb88edb09645d941f383e6345a155c2ab0c2d1a0e03080671779090612080e719821a0a3accdd9081637823a5c0690e951cde49782c3131917561b5835b0e6e214215ac5d50a3e215c15a80348e6f0574172879d049d1c868568ef9194111d61b384748e3b2f2c1bf444f889e2a947df459b8b3629122c5c9f50516291a2c2c8fd0b0a36822b8c2cf0ae2162c6d046c195962a12351d12b13b5188e51d84cd1465183e16189448b5727a411385aa845308a479e88f08453089411488fa8bdb176417190fb08d117162d088f08b5727a411488ee89e313c4447822711350b9617290988ae718042fe88b88457177c268822a86df0324430836f028a11f22b0c5a104522ad2278c229112113762ef871c898314a44744491a45a01b2236d0a3028a1a7c2b0824b08d31fbc3b6443388663c02229cd7f1e0d114645684950936271a21ec623116e280a09dc44f0db204ea21bc5dd0d7e1b04445873485fb0bf44f0441b961617042e6882c843b149410e40c988a203221d4c57f08350c4607b8864843709b410d42fd8b3e270214dcf9911e1081e111898c81b30a8c5e4861080fb2e8c1c04031806201f454e820701b20a6c17e844d15010bf68b3878c853700c403e8a9d040e01a454c82fd15a60a6a17ec03102a601f214dc5f30e8e1aa43a491670751081e034803100fa03642f5830b1532081c0a98ad7059e1134540809b012e428c096829b05fa30ec42f84cb10150bf641c849d113d0a6e3438b0b100909ee3f387cd06321f42103c5eb006201f406c830b059e416c3ac9197120e386c04d8097185e1e7a0a9d11d089e0dfc36c845281b33bd403ec03114ea054c45780310a3a15142f58153061600c4167807d00d2465c06c8a1706860c4206cc06906862a6421b407d806201f40a9829a80fb17ac018806902a622bc28e82cf0616036403e8207151a424c83484df08da15948388419087a022c3518fc7121e1344488420780d200c40a988af01b2147403e919704f6081c849427b82a617ac1858a99115e0b3c2b94207a0d2137c19c83d108da3a0a0a9c03114ea081c13d8207153201a42db81531432277a0a9c5dd0d0e189c3088ee50b8e2b0424881531231036654c80d905f90c462f987470de21d244a184dd0be61d1c37886b5163a130418b8193177e0c443074207953201a423482070b7a2932234c78b14322a3221bc5ab13b2311a17ec5f30e8e1bc453e846885a72d6c4b7427b93be081e2728d6e806300c480e820684e7088c6c8420785a601a42ee8a99040e09cc3cd897315a6189c3088ee50b8e179c4a789711fc610da139c2d300d217cc3a482fd153225ac5468c470e1a088c481420785a601a41038a8d12b5081e2db8a99114100c613980310bd6110a018c2d313be0b3c2f5858905a62a8c13d8343006201a42f982070e9225ac00b90b123fd0ad60ae82b48753177462389fb1376259c8dd891a840f17cc1038a4c85fb23fc49f89a3188d00c61d482d305fa00c482d878d21460dcc1b0813d12c900c616980690f1600c44fd8737145a0c64517403180d20b4c17e80311066235c44185f30e8e1aa42ee915d17820b64854812d05d225a21d4cef505fb0b4c0348a990b6e277c45042d389e2171480e85c504e73bd482d90a30e4204f42f68a31018e034c06a808505a610f4359827305e60bf41d48fc70f5528c61b0896590ae220c51a45ed8bd601a42f645c5946201a454c85b70b8a28644b245c58b6e2a640348e7314f6177403e86870c2217142f38a971af208fa1fec0ed07f928c603485b71532311c50cce7300f9281650084cb141d17b62c4830b1cad16ae2ee85ab0e8e17b42e08a568b571bc42d549d98c0217f45024983863228624adcb411306256a06ccc470b8203624adc95b0c2103662f687471c02276406c8abc8c5718ac5188b84937b092c18344798baa2ae423c45438336150a3c5ca9913790a6e5b6878b053641c47974bcb889a45045e0c37306c22582540c75908e922865468c4690672a6445047598a3a114c3ac821c8ae701a448385731065285e48385729143447440b8a16843b0b8c10e475984f63a9c3ac4737950228bc39b88a094e3056c0c6430394e20c0a5adc5a3133925a64d1893f13b647844e0496792d2133c2638966923f24ac267891e930b24fc4ea8bfd1381183e49f89c1139a1344307497b9dea231a4b5c577153217744c2912112d525a64bd8bfd12d12a761b38a7694fb172c6234a778afe) (ReplayFast.packedGroup 6 0x376c7ea8dd685270e1c5ca80391bbe01ec44781071bba13f42bc81750c6a18e4320867b0d7a349c2388dd7071a0f641ee829288e30e1c5ca8ddf0072223c2bc86350c82041c5b48ddc870f376407d8c331bbe01ec0838ddd070e375c23883d907ba3f546ed4471820e37741ff81031aaa377c44789b10dd21b9c7a88641201a116e07d8c33071b039405143878206355407d8c33020e37741f2857b13610c460838ddd01ca0e343748f5101bd06166e48d7d030a3e0c5ac42b39a4e0a4e90e8dda84fb03ec5ca8dd9111e039401f80770c66041c6ee8f2d01bd01ee0838ddd1bc201ec07cc4f71bbd01ee6f08dd900f630cc07c8d550206042403c83fd1bb501e60818b95007204246e48079020e3774200888f01ca09f42128c150dce3f1c320873d0502224213ec1071bba033c1ec83e5203e375a07cc08f00ce041c6ee888f062201e40838ddd0802223c07c8b95020a37241498dc7113e1ba43738f510c8209f48f68dda84fb041c6ee80cd038a2d6413e8d7c838b0f641f28b5d0672375a07cc1bb020e3774200888f01ca033c07c86e90e1610941ec83dd07ca376c6eb838722dd03e601c888f0c6e228203ccde501f237240848d5500ce223c0838ddd038a1a2437486e505661c1c2d480788567223c7a88e90838b355404781071bba223c18840f9811e019c0838ddd0802223c07280cf057a0a6407c83110dd21b9c3728d550c6e190438c8b3d020606140e28d27172a0ff467780391bb6048c05183d907ca375c5c78ecb11d501ee6ec8de100f637846ed833701fa35540dd80ff1b92019c0838ddd0802223c07282b31b8e11c459742b39bb603fc07d81071bba0334159827d030b2e547e381851af90ace19b81071bba100444787a080f703fc6e481071bba100444780e500f618cc31e8f2d0dda0acc21280f906620f645ae8de480f703fc6e481071bba1004447807b1dfd0ace44781071bba10041c0407b81fa355403381071bba100444786e90dca3d4403d882b001901ee07f8dc9019e0a646f2807b07a245ac22d407b81fe37241498dc70532379407d8b95020e37741f782b31bae3f1c03d48a18af2377a44fc88f020e3bfc6ee43fd972a00e46e481071bba100444780cd07ba0ff460a828111163f1a447c1070eff3774351cddf0c9b0e546ec410d8c9a052a083c0e5021a04040838c33172a00e444786a300ee1dfc44d8eaa846308c46e3489b873a3762351c6350c821a8c6f28107172a0404619810d1b923f7435c8d7d11230acc6e3488f820e2e540858d550f0f05d46ef46a39bbe043408381011866042c6aa86a31bae2e5401c83a50af21e1c31a86411b92033435c888b84fa371a3c3c6350c821e1c6e446a3821a372414c8107172a01840808c330072023c0858d5501ca37642068ddf073a15e43198635154e1c643208dd5037606d40db8de11a4e33bc35187879fba35f2351c123018e0bec21389168c471b943c344cd8d462a1c3118bbb099a0a2c53344af8586088c30287470ea21a6c35484af051d133655d84cd15c922060348ba48d2707340fd44af9fc60bb416f82c30d8a1a4c8378ef104ce05bc0dc8d1b099a12ba432c857060121862f1911490bf03bc79345bf8b7e022a32ec1030cb920de30c85f70f3b0bdc2434645971a20dc3ce43e39bf638c412b8bde87c324844e1822312d90b1625c920284d319141f083e3080e025407489fd1f9e07941108269058a3a7a422c5e717e638a241cc093207520de1d5839d1cc520ce441853e8e77045425587088cc723cc33189e3159a251a331c93113c6263a1afc5eb06be00c22cac59514d201a42ca8a690cc629ac4d989f905b61cec10f8f671a2a1ac43a885ef061e297c4ef849b12f51cee4fc85950cc629ac4d9837914d21cec01882db1ece34543588751135a17bc18789de8e77257c39d89b28cc7198c515482d89921a1a331c59514d23db43a886c51232257c6c689f88ca3181c75b86108b2b16544fc461d899a04c424789f709831aa437884c08b2b1fc446389b312be0b6c2ca8a5f12323f8c35486bf237a28aa2caca2b123226cc2ca916714d60c64506895e8b2b20dc2ca82c714d516564d987f1118e29640988f690d521afc48c8d8d12bd15762ce859489830ba42e88eee85170b0c111828b1fc246ea24fc737147d0d3e2ec89bc84b725f4161892684b3096c1a78bdb04b22e621a7c26304ae37d212dce2d175a096c6e541278bb63b2c09388ea83ff0adc91182f10ab901968498bd2809b0584032804d061501b608d833b0da101960b08fe903ba39040b8816b195e34048ad811b01060e2c08281071c2a38fc328806d1c7a0edc1ff8e431dfe01a437486fb093e117c8d1404d82c23fa4032804d020e07fc2fc404d80ca0584797804d195e05c472041ff825e01b67208c4f1c7e38ec2828e3c80cb0584032806d1e0a0aba036d0f300ca15240b08fe903fe16048ad808b1066041417c834f098205c44168c5700da36ba260c005194e01b4648434f9bce05c464f41ff80ca15240b08fe918b236c40ff8e2300da37a4734816b05f234220ffd047107101b60ff866304a248ca032c1611fd20774032808b1e5e014402790b50bea1dec288806c80cb17d40b080c71fd2041c06580cd025e01942c181dd069e08bc036c06d11da078c1d3c4c11102269c111895280db))) (q (q (ReplayFast.packedGroup 6 0xd0443440df81be01141f284908527050415083c10526416a150c2a120b50b96000836285430a8400082e506c7104421f42e585ca0ed45ca838b054200046ec8ddf08be376c1b18de1082610fa1b1c33700060eb403c8d55067f06a461942e588720a866ec905b1bbe000c1f883eb1866376c17282a1060305f475842e587d6376c1b6836305ca35546ef83d908be000467783010736378c0a0839d08922e52180c33700060de41d691ed0dc2378436b84a7082613cc76a81d505f73cdc69342e59bbe000c82d83f106c60fac6198ddb1db60a8603c8b94820b33ec6774079873a003619b84050f421d5a001c00d1aaa000c5ca8ddf02e606ac64e400380f237740068d55020a141c6f08ddf02c23ac46eb80030772378c6ec91f30da61b2c0c18ff5193a3ecc6be410783063552082c00d1aaa04140c18c9c820b05840068d551bbe059c677800120c901e603c81611fd201e40068d55020a06a464e407980f2041c5af8b9480f301e46eb81610527000426b4107820e00346aa903d054230cc03c8dd7020e0a4c64e804105ca00346aa830105c6378c35580011bb20e5c3c08ddb10da23ac028890b172a2e5c2a682bf855a10647eb42a180f2375c1498c9d02c200042248105820a2e52149c00d1aaa041c03c8dd718660584000829308920a640e2809d1bb62e54076841d21b2190c7a88dd9104647b214ccb950072107419c8ddb1bb2208c3c0429380f2375c02d82e5020e30cc0068d5502c2378c3558069038a00cc19c8ddb1bb2468c1ee83970bf211a41ae8a52838b016c81e8864820f01e46eb8c3302c2000426b8b950072377c1d58173193a041c0c2c33f0213376c3c08dd8820f00040b080791bae135c5ca8ddf02e632745af811b075630cc01c8dd90f02376c23980f9813a376424086d1030a0f647ea40e580e61652053c12b054102960768b7d014501e603c8c32800705840014079871a377a036c66902f100360b080010f0e2e540068cef02c63c3c64e404387ca16ea006c787172a00046ef817101063272001c08b0003000461980ff1b92000c6f080a51aaa041c6ee84fb0802223c00688e70cf900360008c33052603fc6e480031bc202946aa81071bba01b43af832905f63752000c0031bc202946aa81bb020e377427d8401111e03940478079084a1b9c37286eb0c8219ec3af81e7014605840008043007200346be8b951dbe372415f80a680f3041c6ee83e51bae01e40838ddd019e0f641ee916f1bb5029603680cf0196033440c81091866372405282810286371a052c0f90c86032c06680cf103230cc0818b95007201e40838ddd01ca419c5ec80a51bae376c1ec916e81f303e464e80cb019a033c40c8c3302062e5444786370eae04160b98dde81f3000c6f0806d033a349c0e080f9020a083c11641058196033406788191866023c0818b95007204246e481071bba000c6f08401111e03947e38d7d0eaa24a41428635053219046f28bd9014a07146ed40f98212372406580cd019e20646198103172a223c0838ddd00b2016c7e38d7d1bae1d541428f8320cd01e625381071bba000c6f080f9020a35540848103070e30cc0018de107fa376403c8dda820b041c6ee80031bc2100403680e509f606ec0828dd505f633bc26c87110cfa079c0b58dde820b000c6f081071bba116c3af83291b9204145ca91e91bbd116e0018de10376041c6ee84fb080219d438384db0c12182c8388de4870f041c6ee80031bc2100403680ff01fa37246aa84fb03760a4c17d8dd506521d7c33a870709b10a4e0838ddd0006378407e8d5509f603ec44780e519de18ec2c986750fa2376203ec3dd0672376a001c1071bba01f46eb800305262e5455686331e5a037c6ec4311833a3552001c0030527376403e8dd701f630cc02281071bba0f9406f86d30c82116a001c07d1bae01b40838ddd1bb20ffc1498ddf05f614146ea800318650a4e03e8dd7020e37746ec80cf0196033431d881918660f94188407d820e377403d807c824f01a4252407d80fa01b42ec848505f601b203ec06d0bae176444781071bba033c06680c71baa000c619807d1aaa040c41a8b951b920a5c6ef8293037e349c6ec83870eae18cc79687f923da0cc46ed82c5024e0f640c2438782e6067464e4293972a00e46e4808f00da223c0728fa30eb63f1c10790c480fb37541498b9500a20a4c5ca81051b920a5c0018c33011e01b444781071bba031c6ec885700ce0cc403e42938372000c619888f020e377401c8ddf09fa09f62bc86390cf62f32001c88f020e377407280fb01fe03f45ca8dc91aaa0ca40dc8ddf04fa000c238427d89fa05d47db857880db041c6ee806d00f70ffc6ec406d852630cc6ef8387172a03f46aa8175020e377427e8b7f04fa375c1498c3301fa35541c38b9500f6041c6ee80c7007600f464e8d7d1bb20534677847f00d911c60308aa70c4509f66ef8387172a0a4c61980fd1aaa05d413e42939bbe041c6ee84711bae0a4c1c6c5051bb10a4e1c680c7019e01ec06682931aaa20d46e48387172a223c2bd4471871a031c067807b019a0a4c6aa88351b920e1c5ca888f08e215ee5c182850502222c6be4471871a031c067807b019a0a4c6aa8835070e2e546ef81071bba2d7c0b98c9d023611fc19d86d1030a37621c6c07b020e37741ec83dd07ca) (ReplayFast.packedGroup 6 0x195479680f91bb1068e00182ad057237240628dd4833b0ce402883b5182506460048c9d036a158c6ee80ef0636375c7578dd9094e0e7428d411d836a002464e811519de04745ca80ef0e2a0c6c3388dd7032e05ee2538eae823b0774004818d19de327408a80031d62375c8028feb0ca9031607a8fc28167104427a809d001232740008041023a35540e48aef0522031405981c71baa0ac44138dc71b920a040508ddf0c863d448f9817a818b377c0478411013a03140758dc9063e209c6f28dd50c162a540bdc6311bad031620580671ea603147a884a723e63abc6eb411d811e102c0338009193a000c00081bb01d23c9c0f382910cf2294433081d1083e33ba083c4f51bbe002464e81150816000c38484a71d5e375c05bd1f30e024012041c00303b2073c67785931aa901ee01f8578801300240d78c32808b3acc5ca4039873a377a004c00909ea01146eb807b172a02dc6aa80391bba020c06fc0e700061d5c0c886391bc219ec5fa40398072349c05b8d5500f62e540048ddf0132039c27a8003000237641ce87570c6a18e4320867b03ce47a40dc8de11baa104c35287610187371c35c8dc8807302dc6aa807b172a00e4073800909ea000c00086bd0cf219dc31b86410eae028c1c583d9169e144205bc07b172a00e40228dd70012000c0ce8a1f016e377414c8823030a0f641ee83d51bb502de0018eaf1bbe376c03c8dd881070eac6ef407b820e02dc6ee8009008a375c03d80011bbe13d40018dd9072a0ffc061808319dd030e0db8593029219d205bc009008a375c03d800109ea000c1da83011d623b6c67781411aaa164c33c8661023a0bea03dc0ed01d237746aa81f51d61011602280e701d2041c5ca40459bbe000403d8cef018602dc6938045001213d400183a5030a2d5c201875707b237746ed8639082219ec35e8d550a0e2e3c24040c380f633bc000819d1aaa37641c780c307b20f941ef8ddd1bb6020c5ca831d1bc212e486940c3808a000c0008185016f020c5ca407b801202dc36b807b1bb102de00484f500063b5433d8f370b260c44693407b86660e3c02284f5000647c48f98385070247b46ee8de10a9203042068ddb0a0e37946aa8be30d76372414087af1b8d0026001800100120e2c03d80c31bae037c0bd83d907da30cc0228185172a020c67780b70146190c3308f37034a349a05bc00900f6000c1c5817b07b2037c1f68c330186375c0228185172a37646ef8001010633bc05b80e922f6355436b819d1daa0bea0c2c75701ce41220bdc07b05ca037a07cc40d22f5037e6ef800101f2020c5ca8ddb00120e2c0018dd901be376c004807b1bb210140618dd7000203e40418b95007e018404a838b012e06a40d18d551a4e03bc2bc831d036a18cc6f08719082607640a6c29101c503e66778ddb0186375c004838b000637648f686d30dae190476a8f371a4e06740d18d55186601140748d44818701ec004838b00060ed45ca8dd9018633bc07c8ddb001a47b461986d71daa068c17d40f9972a37646ef829305c9030e03d800101860fac1b140c3801201ec6ec83b5172a0e2c0018ddb0186068c06fc00d1865030e00080df001201ec1d98de30d56075c6aa8d27036a37646ed8405076a2e540778ddf0716000c0618de10826076407182910c91030e0c291e880f7037c6ee8ddf01f2375c02d807b09fa35540bd8cef1bba03e46eb80091bb2030c1db814d1729030e6ef80091bba01ec27e8b091aa901ee07c8dd71bba037c06181d719de01ec0e241d780b605ee08d817a838b030c6ec81c5037a0de20e2cddf1bba00241c580031db2052431981c516522e520e2c1830187377c6ee80090716000c0008d550186020c6ec8cef07fe075c0db829102921b9477f871b1b9105267968f3f070200547aa40c3972a37746aa80c31bc203e46eb8009071606440a48c32832303dc00180390eae18d431c86410cf6028c86c86bd07b20aca0a4cb951bbe377400181a31a4e06d480c867b17ba3762061cddf1bba0024000814919de020c5ca8191018635520c8c0df029233bc08d80f91bae016c0bdc17b028d030e1c591e9018619f20a4c14914dd03e607c8d5503060004004834301f235540c88cef1bba000c5ca8aad0c663cfc1c340f98686002400080f919de064604183bc81f306dc6ee8ddf0006406433b864116d230cc0d187a91a4d002600480f91bae377c5ca817d874a1652004cdd90006377c0c88b95073a07141ec82931bba0ffc15080f31aaa002436d863d02f900261ec8dd901be000c8f683811bb600248588077209230ca150c3ff073a26c43748f510c6e0e0400485788527000c1f883eb186601e46ed41c59bb20e7406f80030002476419c8ddb00f247b461986d70352068c33d8d551a4e47a40da8de1203210ec6ee419180b6000404341859e7247b208ec05b023a06440a3417d8eae0cfa07cc00111f1037e6ec82931bbe0a846ee845f00060e5422686b3023605f427e8d551db606a40bd8b9518661e0c06f803900f2375c0c28ddb038a03e20a6c00317ba053476a8d55070f3cdc1bcc19d1a4d05f66ef82a11bba0e54149845f00062314250817d0dfa2f745ca429385260e2c6ef82a11bba117c0018001089a3bb46ec8ef3028a416c2248359172a2f7437e84a109fa35540d4819d186601e46ed809d07aa)) (q (ReplayFast.packedGroup 6 0x1f40228ddf1136002464e803b1bc2076c000807d082620bc6e38ddf0af218d43208f9d18661ae482e8dc880fb377c0048c9d0006377427e807d172a00ec5bf407d9bbe377402b8ddb001232746ec807d1bae0f6c05280ae80fb377c6ee80011bc2002c61980970f2a37943518dd900ae376c19b80a11bc60edc03e40af87b64752050c0a11e8901f6005807c81433d44374877280fb2d1c6194075894e0f5a031c3af0cce1b6c819405780fa37846ef8dd90012327403a8d27022a018c6198003016e015c6eb407d8012018c619807d07de375c64e80751a4e04541ec80031bbe401432d86cf23aa376203ec07d1bae12d420b8009193a01d469381151bbe000c80286550cda0f4c1a084a7032e06f40df8cef2052375203ec06300ae30ca03ac0751bba377c0318c3300fa378420b84b922e2375c0048c9d08ce01240508cef033e355427e80ae814301f40508de0814b1b3437489b080fb01d46ee80631866377c00184f7033e35540dd80f703ce19f4376864d0d1101d60318c3300ea37841f684111bbe067c6aa83d109f2002464e800306620ce46eb8dd908ce0e3c1dd4075897208f2031cddf0012327400180631aaa01f40058de1082201d469384b91d5e375c23380a119de044c68d83d90f49028625c819a80eb018c6aa807d1bc2002464e800b1bbe04540da811d03b201d432c85230322375c33b8eaf0cde1f7203ac67901f1018e6ef809d0012327400180a1172a039c6ec839d0eae01d4693831b00c6002c0bd8dd680eb02845ca80031bbe37641ce87570c721bf431a86cb0c663cb41e280751bc2002464e84b900163abc6eb8467066645ec3d884a306ae10342b48844814300240508dd7033a002a050cdd91bbe02940428cef00123274050800b1d7e3782042cddf00123274001800102fe02140288dd7214a230a052cdd91bbe002464e80030716002c20e819d0772375c6f18467014a33bc0608de123e61b5c37e8069094503060bf86f2816701a446840a59bb20ccc0048c9d08ce019c0ee8041011e000c0008b13162a044c0508de1039e02948bd87b10182153420f8137202e2c7c32f866705ba371c36586ff04020d5c20484a2814b119c02086d30dae1b2c37e83530942133c1f4850281431ce476b91f280fb0f1403a80091bbe000c07481bb09f2002c0f3819d0cf2375c7a891f31bb101d65ca80e71bbe376c0048c9d172a00ec00180751126377203acddf172a00042088075087e002464e803b00060f641f683eb1866375c1d2818480eb377c5ca807508620fac0be8dd680eb13d46ef8009193a2e5401d800300fa01d431986391e7e1c1c37e873919de02848668dd6814313d45ca8eaf094e134c04e8009193a00ec001800102be378c6ec8759158a13646f281c71fce375203ecb95000201f40af8879121622d46ec8c330166041c693407d89ea377c0048c9d0076000c6eb83a508ce485a021c009193a00ec00184111bb643846ec40159afa0a146e4809f05060a9c00082d08017000c021801500ba01f45ca800b1b92028443c8127096d02860058dc900fa2e54021801500ba000c29e88230ea60a04118400b80fa208c03e8b950086005402e8009193a041408a8d270132044c677800b022237740768041000600040c2875707b20f7431b8ddb067221b4162820d1bc2371c20080c31aaa0afc81e8de51baa071c41c407d9bba010c000801500ba04140048c9d022633bc0438dd907fe377c7b08d55071601040d1807d0149005604f80011afa0054141828521d2372200acddd01da002464e80410142190c7a881091bc6010c06f8051020a04546938099022633bc00a80030002021c7b0838b1aaa377c6ec84fd17c60ffc1c181b9037615346ea87951bc1042606f804300023aea06fc0df172a000c4118752820b010c6ee8009193a01040018ddf02120ce43268105172a06143ab875307b218d478a813508be037c02e823506ee14f41e0412785023e2c6e340df813e000406f90e9050504166ee80431bbe04243268009193a010400181a907b2041409a865b0dfe3f546f084f7094104166ee80ed0212010c19c8dd907fe06a41ec805108be0ddc1db81051bc637746ec83ff1bbe1934076800308521ba437d8126820b0f646ef8003000213d427e84f71aaa37840f581cf058a0a440fd8d2702fe04120d4cddd1bb20ffc6ef864d0012327402080a48213377c0218ddd0012327402080030002376c1ee81a9172a04241c5883e8213002464e8041021237720d4c3ab0309010e6ee8dd700860e846ef40439bba375c0018009193a377c5b486430cb203b42339005002a010a0d1c3ff001232740208395014a0f746ed83d901da000c27e87730dd619ec0f386bd0376349c1628de081bf2e546be80031b923f1c8c140578012428c02b83ef06720df404e80df003a4654086c88310d1037e1f78fd4818713ec06f40638012327408a86330c6a19b43208197000207040df8de11baa105c4248827018500660db8009193a044c03180e900820254001800116262c540a5810d0cbe198476a84f50c823c5433c8b2b026a04cc1ec83df08be375c02883b506ee10ec1988de104d200620c8c009193a04540018ddf032240145ca819d1bad03e60048c9d022a06d43388197094e000452881a31bca377c7578dd70012327408a8003200a) (ReplayFast.packedGroup 6 0xe654c85e713e100ae2668cb715322bfc03487350e8e3db426689e712b21c3200cc015009e3cbc06388830a7e0d9c00a804f1e5e031c8d18851041e220c0658ff51fd2019200ac04f005600bc50a400b80163a246688b8718d100360038000801737f474985531cfd00266ff854f1d01001e8fe8b5080072e743b68be48003001c6aa8009193a000c6ec8001001600340bf8eb11bae377c04290a508ce0ee46f185f9016500366ec8b950072015c6ed8dd9000e3554001800d035a30ca005c77f000e35540058c331bba000400c80f30029006602b8ddb1bb247b436d863d000e35540058c330002002464e8003237e00567f28b94800300540048c9d19de044c02b8ddb1bb20cdc2028067000e355404a80430cbe1b5432083c9079600046f084ab1a4e067c6198041014603ac05486211b9207f413590211b8d000667780150086197c320866f003200ec0008d268077001c6aa8009193a02640cf88751866372402080eb014500060038d55039e000458f8dc70012327408981951baa0ae47f940199bb2015c6ed8337080a33bc00a803b0712010c32f86d5079614641e491ed071600640048c9d0226019c04a800116262c546f285510b1a3aa46be80470c42080c02284ad1a4d011603380571bb602540048c9d02260cdc0238621001232740238f150c82001c6aa8003033e04cc61982210151010e6778009193a000c0a7403b8012327400186d71daa053a00cccef1bb2015c6ed8009193a000c5ca803b0032010c8f64019972a00e46ec401599de015c6ed8dd9002a375c1ef80191865010e36b86db1daa18f45fc841e8033002464e811300ae376c20280071aaa000c0cf8d271bbe06f41c790050292195200ac0151bba0f646ec80071aaa000400c8c3300862e541da84870a0e10ea021c0571bb6000c03c8dde8033001c0d68d54802b0f6402b8ddb00020f741ed8c3321fe375a003c003000e06ec00a8ddd01ee13ec0f38679002a37746ec8019072a377a00cc0571bb60cdc7a880150ff2377200ac01900ae376c0218dd7000e101c0dd8095001232746ef807b172a01146938015094e01240cd807c8093015c6ed80431bae001c0048c9d08ce0cd4001838b075a376200acddf00921be40048c9d000e010c6eb846709f2000c00a84a08093015c6ed80070e0e0c82022c1150956148c6b691ea80330064677800709a6015c0048c9d008a04546939073033501160218dd7000e002464e80031bb202dc6ef401980ae376c0218dd700123274003814b008a2e5400c8c33168e002464e811300ae376c20380030716018c6ec40459daa18e405a8009193a010c6eb8049000601bc8a480768087001c0dd8009193a000c0218cef0296198476a86790c72011414880b503ca3acc5ca80a116610116003804319de002464e8113008a0e2c02b8ddb080e06ec04a8003218e0d140778dc9108e2e52021ceb3172a0294693809903a2377c077806100ae376c003840703760254001800109f2010c0a6885e814b2e540778009193a018402b8ddb000e101c0dd8095000612ac52791eb0ce619b47e7867505220794050c2c120aa3722022cddf000e06ec0048c9d09f20114041c03b04f9001e02b8ddb000e10146ec407d801232746ef846703ba015c6ed800319de06340899173014a30ca003c0070efe377c003889b172a01f47598dd680fb377c0038015871e3762003c0151bca001c6ea81b91bbe378402b8ddb012a002464e800101422e5401d80ef0af2030c31c829d0cf62c7c03e808303aa30cc27e8d271bba0c6c7ce8dd6814300546f280071baa378400080c1015e028414b829d1b923e3c58f40c181d203d461982d71b91028600a8de5000e37546ef81b900ae376c04a87190cea01f46198f530d9a000c79380c5203213d46e48ddd0cca1e141da8de30142375a03ec1b90006002c06286bb1b9100560038dd50372377c02b8ddb012a002464e82a500fa375c0608c33008203a40058015008a030e03080c2802b377c00a889b172900560608c330016002464e80e9000e375415281b91bbe015c6ed80951bb2019c1cd864b1bc61904760801513f9030e7858578818301f46eb80071baa0a946ef8dd900ce03047ce8ddc818306e402b8ddb012a000c07b84fd1e4d01f603e80af80ce3762052c3df1a3501f602b8ddb012a377c0038dd503720a9403d8b950012327403e80a5186603a41ef92310c9502961c58b4680fb015c6ed80951bbe001c6ea81b9054a01ec5ca807d01ee03a407a8ddd186637243c28de301421b2479683911bb1028602b8ddb066a002464e846700920d5c1a9852b07b222d46be407d80ae376c04a81b9054a01ec5ca83350012327423380491ea61b341a983d907be012c619407b80c20e940778f0b00f5001e6ef8de100ae376c0048c9d0002076c03e8413105e371c0508dd70092119c19a8007172a01841d280ef00f618cc31a86370d8e1b2c1a983df1866025c3ca8de510720f340da81b7094e349c0cd8cee800f002464e8ddf0142375c2338de100ae376c0018001000e37943c48795186602641ef8d1b022a349a003c009014237840ed800100fa104c41781dd000e210c3b0400780ae376c6e385911bae00046e480a507723b046be82710d321b8c7de8006814b371c14f80571bb616446eb8de31bb20e442a58ef68143)))) (q (q (q (ReplayFast.packedGroup 6 0x1fc4052892b113203140f1890c818b2264062892311f60294495861d1219031649188fb113204c449d88fb121a374c48240c3861229c2060c4c920b102de2929096816b00ec4f640b3907a1332057c05d0fe5029605780a50166248c05b8899121a02d449d80c109ea1efc3dd849500d202843a386b50be2249c50f8193120a429c46a821900320a7c0f081df081d030609888fa816f02d449d80af0bee24e403488fb016e04b46658904816f02bc0fa8a7081672c840598595016e24e40578899093a01a4060905b1eca395c29e8030818302dc49c80b30b2a226424e80af00d24622059c0b7016624e205bc0af0bed02ce47d80692146416c80e812d068624bc5638936815f2434057892311e223ec05989390612226409880b5127624dc48282db1ed20c6410d86a6816b1f0416340b3815e17ac18581f50166443c49d40b380d2248c532868709922a2449340af91f646a4057892f045217142fa8567120a189427440af8f822f2c82d40a986921652052c5f71271028e2ee8650814301a47b6409b949624ea042c7ab113101fe7da903e80fb2c9c7b3407b84462c9c7f14079844e0b0c2d88b4880ef2c1c18c8a4880cb229c4a3813112ed018e42e87f7108220542658a6280c317a47f640578b46189a024cee10e56195a00bc4f1002d011e06484ea808b13541b683f708f100ee0348041008a006c4e6803b13aa13242ff8c470c220c3c4dc40458036273401d89d5099217fc4f789e91676177a021c0690bdd00ee00d89cd007626e424a8a89116500ee03485f30e8e1ccc35a89a513d217f400d89cd00822514136803b078a165c2e185cf05960c5434289da807727a42fe801b23fe41a44f784cd0bbd00ae2f58014803701a401589e10076270400d89db099e24fc4d28601188e407452e402b80d2006c4ed8ef51166126c2f987470e3e416c1a18b7513d1006e00d89e120b6459c1a189ef0bca27a40348ea0803700ac01d87fd0062147482d90a306c2006a015c9e5007627043fe802b06fe0d0c104871d13c100ae4f285e7007617744ea802b203a26cc2b680430bdd00ae01d89c1099617fc2f589e50bce0bf4015861080871d244c2403b8076010c4f7403b808a2754893804513aa3d944f089e900d225144d289db007617cc3a387330c3e1f4a022cf6513d201a42fe8c4322ce276c01d84c7188d010e0348f6d0e8e1c7c4f48f6513c208a43da4041967627a201fc60f11f500ee27a8eed14b900ae4bf89ec80330c643a54017914622c41118896802b006400a822f059e00ac24f898d125e27841118017061636744378f711dea2acc246815b15ba1de41638acf105a2be2015c019002a08a401589451ee23ca2015c015003200ac11482a3045e0b3c2d0803b13521ff430780d91b2216142b8830b0716058401f8f6d13de07e477a84cc807f16843a3874d0e3e1a6c1f386911c8a0a3c133803f030900ee00a80191f3100ae14d88fa803301a400a4017859e127c139892e802b0b3c492822f0cc616142b88d910616005435590b916c62dcc0158019002d00ae5318a20802b0b3c11789250cc615c42c28015124a0b3c6c8830b111227b4524801983f22c1c47b8a20802b0b3c11789250cc6364418585710b0a005c00a8af6802f133409d86c0802b0b3c11789250cc62c445b1852f13d900367e58ae4800f24b451e8ae7130e284c14589dc8003003427385f500020054003806915fe153c0158019002e3142015d1cf0015005e006800909ce001c03485f500022bfc2a78bbd000e003400085f509ce01a457f854f0716005c7074007802a0034000800907162f0c00c800718aa005c709401580120f047ce83be800f00640048bc3001a139c0058015000214a41c5820d1f1a175462a8e490eaa439c1aa86331c3a394c798829504861ebc0034019801a00241678878802f3fec3aa40158012003427380150002001c06a80d3001a139c2dc4015813a1aac06a809b0f6e21cc43c826f0f310036004838b001a152434180150132026c04b809d0d5631545e18e131ca6393c69f80e7242a101436b8f511daa1d9c68182ff1c8606fc8824015801a1474005820b024a21441d4400d8016002487e80d3041617541df400b896200c42fa893914ea0b3c2fa84b10062002c34085a50012216c30b82f5124a2ea470e82611b21002e00482cf10b6002c5f591b08017002c0068be904ba3712006c26304be2e42005ce39177209846d140098bea0024258803100161aac04b809b2206005c3f1400b8012002c0068181176e1502006c7ff00170024005807f0a820554441400b8012151c005800906d6150463b8beb0569002e00484b1006217d4273800b09ae151a005caff019a033c2dc800c8013013c88c803b0a760d6c1b383650032020400a87c309ce17d4428820d008200241678d6f147213ba004c38b01020ed41078009009e1f0c022800b0bce01a454c886920fa35bc56b831709a6220453c8610801701a454c820d043e04fc01581f10a1e138c26f80e314e60b3c34382bb086e24d45218e051325002687f8047009e1f0c021868115fe00246f788691ef500260058a9f00120f74632854f186d011e3cd85db0086011453f81b0808b06240c74043830e063a020c7c30076006400a8851041e139c83e90071add00ee01d804f223100ee00a804f1065) (ReplayFast.packedGroup 6 0xc6402340658fae1f3c0f180c30ef9011e048809306261ad435f8d8d008d004e00987e5104202440498803230e1f12009c07120620194009861923ba2f3c192808d01c60244049872d1a5a206407d80ff05ee0bd43a14013810201940388bcf0e5a40c40488093023245c482d81ad1a3a024c048872d206204648b88d2f0c2e1fc47f48b6501260244696872d016202f405c80bb1a26004c76482f31a620e8c6ba81690c9102060328071179e1cb4818808d03b613b482080ab091101965e78071034e40c403284b903aa114a032c08f0126186430a81d30b4a1bbc0328c3905ee0bbc60785db0a2606940d08005184e058c3be88bb0f2622cc2ae80c480e3024404a809300e22f3c6994071834e02540478093179e30f2032c08f01260c2461c404b8236121201bc07100ca3c1405280370096069404080a7077217d2040ce730335012e782838b09ea02040d7804b1f3a42cc01180831ce60e7a041c0b9012202546a38c7b1a3e020c5b540a783161b7c3cb408190ee0244047809318322ba43a787af010100de217808d0122023c0498507035a06843de80371842306457482b10e7e306c5b78c22814b21dc048808f012614442848b7103ee06b40d08c19163e1d3c040cc23182e154c60e40718ff6019489d84310c5e023c0d681ab0f2e1fbc002813110a5019603287fa80d721ac24f40658fe21e5c032813100c6202424984b31ce6203a032c091012601ac3ea8065101901ae73990a320b606ac0d781a50a223abc5744065842e088c05240638d6e2cb202cc55b236100e62f580691f3202d2005c6450b290026203873a800f08a44c6400180022c9485a8001098a22243ed8135016620443558031043e18442f3806280030194000854500ca000453b8039216a0c2c0038521027201c2003c03900ca000453b90b5062e002c2b3830b000e3bb4266800900b21d9410240598786003442a859a800f0b3c0188007124a00246c884cf07c1002650e82cf124a2c64004403980ca00040ad8bb70a89002654d8925028100060538317043e42d406b84cd196e016401080330422082c43482cf09ce01ac5f7800900022b4c54c830b05ee0524095806900723e1c0a5842280d7029c02c802f0042084401988692106019406b8325064601ac0ad90d701020ef47f48f610361020606d90e504fd01ae2b380590416139c053806500420844019886905c642d406b8cb7099a0c941918317043e0c14185842b01c602040f68433031604b454c8ad3029201ac20d8039129d02de07689da80b3016485a80d7016e04ae05383250646056c21580e3010207b40c5405980b20b8432780d7216a02da06bc06520b5029e053853900ca00241df40b7843e02d426680b701ae049683a908b0785035e2668a63087a1c3205bc4cd143a2afc54d8a63142216b445e40a780ca029c02c90a50042049410f90b5071604d406b8069026e0c2c09d812b016d04ee8e983032362186a09bc38b216a049402c90a5026a035c03485bd099a087c5698ab100722a640a58c4681af0b3c02c804f00aa008449280d70b7a04dc83e8139a362185a09bc15b02c2176484f8159157e04dc5d98c4919fe2fdc69e413782722e9c2338136827300146398c7917ee2ce209bcd371756311467c81bf22fa1d5a06bc30b1c36385c6528ba908ce05cc46840b78be61d1c35482d9016d029e85a8f09014d02de173803a814f049442b80350416474a032d0b506b60dac42b80d700ca14ec09c813680cb0dac1ad80a70a4221a403240a786d60d6c42b813b08b9019685a836506ce0dac1ad88570062265c56a84cd196e181c358875d0dea0d0c29085db088a04fc1b5835b10ae14842ed80d700ca1d3c12489b480cb0d9401880b706ce0dac1ad8857216a409c167824709de35bc053830b00c902de05b80d7029902de1b5835b10ae15fc28e80b70ded0536066862c827f04b423789cf1ed2282206bc36b06b604fc4348ad306ca3dec167885708ba0c5c85a8367196e133411b80d70062409c4cb892505ea3ab41e38e1881af0dac1ad813f10d22b4c0928857062e42d41b38cb7099a0d9410f815109ce035c4cb8149924a052206bc367099a0d941a1806901ae01a426689db127e1a5c30885e71395052e051894e82931d04756869d0b16255a0a0cead149104fe29d813b8a6e002a09bc53d0616000209ad1430afe35345ea835b06d602dc0048ed310a20f04063843e80cb32c470880648267337486b41278ad6099208ec22711b1045663e8c9902d631ba089c3ab0b2904261ce8594820f05940b88028804f009c0b24105909e435a07cc2271d15035e54c80a2804b00948d08bb2804b035c012402780521f9c07c8167004d00a60148b3504ba095c64640f98fce468207bc2ad055503ce42d80c481df07348bc40ed9ece2842039c2c300e6078c133868f1de103ae28a856081d3171c02140e7935a00c206fc59f099e172206cc71f044e250206ac49909262aba064c01714c503164828047814a011c48f80c5025a23ec30082db23f63b32023c8fb018a04b448282db0c02029402384cd14ca3b32023c0c9127203143e0813d089a3d9477685f5008e1b642c340c9920a031409688fb014a24ac73b8069124644e40a0849b1131031685180a5099a031449c8aeb127201a42f9874711f624145328860818b)) (q (ReplayFast.packedGroup 6 0xdc7b2800100760fcc6a6836503d210c41e280b709a646bc586403b805600ec73980371eca03042ca80691eda1d1c37886a9005603142f5908f2376087c4ba844306862c6a060c0bd0286281a02bc02b007601a4018821f211e015c54c80690bca17ec502861080af00ec034802b0062087c8478f6d0e9217ec2ee801514022efc02b8950816f01a47b687470e06038c0608b92802b00ac22780e6800300ac00a800101ce087c00080110e8e1aa48b380b6802b17ac00a80110e9200042ee814d00622a6422780c2829b3d94000414b85be174a061c0c3006d052625e80368287117c00084a70992010a0a0c91d240d04fe2ac85da827726344a287b912a104e60c3915a826f055c1de8594826b02cc369412ba24e00da011c0210046149a092d1b50bb5046688d822d0b12083c53040ff88f63ff201bca37006e275207dc4990b29025650680c4806f25f401b8adb012a031411188f7141d00de07d8609006d03ee4ea897d00e22b6400887470d523d9c50740ed869a1652074c0930e25038e034876a81c323940988ac081bf095c06240dd816a0314114820681af2bd42d38af881ab034c31640a38eee276a020c2750e9e19fa006c7350c0617f406a89e88003177402084cd00221d1c000800d00733dc439a400d8aee00e42d740018eca01042ee84cd00221d1c39a80410bd600443a380b5001a1aa405e8f67043e028c37885bd00022c8c06e40bd817a2542051c04100221d1c26685eb014602d400887470de201a40928c470b962764777857281471334228800d10c210f2020c01100d2449c020803b01460f6406b80e101be28da070c01100d2132451980df895e031206bd16912e9028e06b804180221d1c89385dd014626840208734814700443a385dd014617fc39a9113058d028e01580a300221d1c2ee8599224e413c2728f590646037c40b9076814700443a386a900d200c410f80a281bf10d4398850d083206b41fa40d7a24e20ea051c0d701450036006848d20e903767fc84ff20e9036e20a8fde81af24fc7b3889481ab01a405140c38bfe4112046cecd0ba21782001c08d000502f62ce8a1a81770abc8cb8544808700443a380690bba1cd434385ff15b5006e06b89d0802301a402185e71eda02ec05e916720b6004443d899313ce3e645e58af2802302ec05e916700d23db44ce8011017602f48b380691eda006c7cc8af8802302ec05e916700d23db47b2901d01ce054c10f8adb018629544b189b709960042061c0bb017a459c03485f31eda127406a80c312920b4c05140c3817602f48b3801b0023010c2e080691eda177400880c281ab132c77a88ca8187015c55040bd80d23db40618aed018602ec03485f31eda125c24d80bd1dea22a401c88da817b035406180bb00d2010c2e08f6d0bba3d94073813502a6295410f8963136e28bc05e40d5818602ec03485f30086179c7b68ae309363bd446f40c380d217cc015800109c23bd405dc0690be6010c2f38f6d0bd6030c05d80c300d23db406a8e7315b6132456040d789922b6a06ac0c300d23db47ff803b008617042ee86271dca030c03480430b8e3db44ce8fe30189030e021830f00d217cc2f589df0002005205dca5b12b2267c09a803911c602ea05ec01100ad02ee56f8039131102e62688f67120a01a417385c700863d9c4f98f67095e2542008cee50e920042051c0a30b821734350400f801e431a059c00f0c4102c6007864a814f20c4127407383a6075430c4037946e2b6c4ea892712fa088c3f888d3006e029456490f300e502962728836812b096c51b403795b600dc56c80950b29028617686050d5a1c8c0094095812a218c1634095812a42d45674095959202845548a37012a2752050c5f50ace27544938227146e14a47768a83059e08bc12d8b1101bd02562fb861d0612234a01bc03713aa283c2ca8095047e3fdc0528acf01422752052c031043e029a04aca0f13aa02940d98031043e0254053cf670d621d4402140a595062b242678a63043e00c456780a19516031201bc0a113aa283c2ca8d4d15a201a42f385ef0e8e1aa47b3821f006e0002050c06913aa25f47cc8ace806f00dc01885d70a3e0fcc689856e812b08fc000409382621302048cb0f1d0d023e0e5887c811b023412b82631c05023658b8e3481070e542ca4081871e165201bccd9006100762498594802715ac737401181d20b9a007c013001e223405087470d6a00da007c00f0e8e1a6c43f87fb01021f7a007c79b0026010c2f385eb0162004405e80b901760244049808d001e020c6968d3105f20c2c1c48cd302c23e22007c0130086179c041800f0176024404a808f012630646998d25003a08f41228d2f1a6234d41fd868a811b1d3c04680a501ba0c8c2a140a583361d3c13b8143005e420c183408d8e9e023413c80130086179c43b80b1017a02e405d8091012a038415385b3014a348c69d8d2904a21d8c6a0408da39e0232052cd6b0ac9023600980430bce21dc0488095012612ec0418d331e120f5a041c19b08b214b2040c08f01261674146807184460312032c2c3018900de04880931036429c4144013910e00dc009406381aa1652023c131155d004e009809100e2011c3e587c713ae018c0ee812d00c901c63e788070122024c03840478026011c40d40718fd6085c11187a6808f) (ReplayFast.packedGroup 6 0x3460778018818f043400c40c19e0a0062053c309003101a62be801880b7160400c40538b060062011c0b71e2e2e2405e8bb0801f01bc1e08019001e02e403685830b02014c18480231e2e0be40348d9b00b6005a034c2a900d2093a02dce3102da33f2011c01900da0c242c085831b9a37ec88180a700b605b40008cf31aea43e408d82f3004600d2053c01900da0c240378473026d016e00c806d061222cc0628583243e04746c04053817203140298253003201b418480a71165014e0628253017203040298e8b0032160452085830ace255485b4053803202e400780c500da094c3d686bf0b020bb4356872300a60c2405388dc80a7030412982390ace42dc2988343065e0cac18b801903ba160c036830900b60c1c08f800100a5016e00c81dd0b06046c0298eed0f21014e082805300b60fe446440c18032094c2c1806d06122364053c001003201b4184806f216a04146dd816d19d2046c8d18136801f037c007405b9b7605d46a7400f8002003a02cc215014d003e00c80b9001e1fc487c400f803202e4063805b018203c415e806d018a098c12e8dbd1b02160402c82f51f260bc46dd8db51b5a361c19d82f9014e33a4088816d0386003a063c06f026d030600c90b5045d02e600c80b9012a160c1678cab093e08bc1148c96817b127c113860f074d02e600c806d017233246638cbf02122d0c05e8309025d02f665d8cc7010232fa05cccbf02b2331a05bd0b5003101ae0358018816b1fc400c409f891e273204eccdb1aee059c0b58c86813305d40b98c86812f00740768162812b17d400c4077800225d2038c0830c5501b62fb801880d3000487c4047808e276a02bc131012601b2021cfb1234500ae459801710150066000806900ae027c05a8043008a00ac53180b500e2006202bc0b5016e18240348077012a0062022c4cd099204aa01dc001099900e65bd8b7901062dda01bc3690465006e0898b808003416c00d80370002113429b81250bed00de2fa801b8036051400d800106e6429200dc44d08ee04f400d8001089a00dc1fb8afd0232011201bc001007604b482d836112c202e402b8d69018202f200dc44d08ea000622690a3025a3bd400d8001013200b404e87f50fb220940a78ee9006e459c43887b30f46381c40940378bfe1e3c41287f501a2031c04b886703f6078c26382870f463092000c00121e6006c4f0801b21463bd409680dd006e0b3c24f8039045e368201cc49f074e23b400b81e30512038a01bc44d01fe428c000905b1dea037400d85af0bc604b40d285f7024a1a7c19e85871dda1e4401b82cf093e053c07583a711da005c4df84c700721afa075c80b1a4212a46cc40dda146000482d85f501ba1a7c0d58ba10b0d037600085f7089a049200dc001003643cc28b89e90036173c851812d05d21ab4391851720b60d0c7b885ab0a69006e117801b2146416c1a1844d059e037477a80eb02a61a7c19e8527042a055c8ad858701e5055e00d905b068603ac4d18c291dda055c1148bd682af276c26789c082a711340a985ed0bb5054e82d8ef51166276c851805b089a03ec2ed82e310ae0dbc0b880a30c523952075d0a320b60d0c06e812d018a0d0c11382550a66159c0ab856b08da2bea06ec12d0d561ff412a85c501b9006e851800120b617d42fb801b0c5206ac5d0401b800208bc851813d20b617d42b39167138a016c1a1812d089a3bb48ac82cf0036034c19380eb22220372075c7c90fda1fa4426880481bb0954555879e80370d743ba4001a0b6428c09683430036000405a80dd0a6500de0a99091006d039e28a80e701d505c61ac835d087105260a1814882d30e2c1c04163876216520afc3930b29056e1cc859482b30e6c2ca41578aea16520aac48b0b29054e25383d482a3129c7834037897e00da0a7c4c3006d053626f80368287115401b40ef814a03ba086c0a50d2500f601e824081cf181455540238046176a071c94d0446240206bc4ed006d030e21085948003000457b4077800201da060c00110b102f6000884a8173000440040b78002292204fc001160d01a60008a2080af000440f404380022afa01dc001132d00c60988d688057000454d401b80022c0a00cc0011335005606b8af0802326441618a40801b22ec7b388b2800317ac0628001001a02d42cd80bd00221d4436280691b1a00646b0858f132900362f580b5005601a4000801b0d0e003401884cd043e423c00a89fa801b006c2668f650055000600d80110e8e1aa42f58001005603142ee8fff001a030439a84cd164a3bb41b6844308fa11347848cdd0da100367ff80110e8e1774018821f001a00c410f80b70abd006e015805700360d940f4809f0076000406285eb00221d1c34d80b501363ffc4ce8223051d006e02b802b1eca000401d8fff0bd6177400d8371088616dc10f80110e8e1aa439a8ac3017227ba00dc59500ae00ac7b2800100763ffc03480c50bd6030c221835f0686006c88481990219006e00887470de20f6401b80431636006c4bc84af1465030e00887510d8a015c0158f65000200ec7ff80c50bd6446c7848cdd045a220c42b820b10d200dc8e98143062e25e48378a32818317342fe89991fc627aa02bce7300ad02de00887470d523d9c5114057800200ec0088749202600dc2ee8bfd154100ee02b802b1ce6))) (q (q (ReplayFast.packedGroup 6 0x197424382f300060be42b28f6301a601a4117808f043a1bdc0568f710902115c0a181f3085a01d45aa84f507b215241a18023034200ac0048031006e12ac6258bb51ba200f46cf4037845e36646548baf02e6005a018cb67021234e2004ccad1c6638bc0048d3c80570214013801d19e100a649e81311139009e519806512e90096519897500ca0cba00fc0e5168a2ce400e87cc801700940d68069045e0b3c2b380030bb2002c00f878d069e04dc1a18041079e23d47b8813a803f01b4034822f059e007a005c06d00d208bc167800b003f0bd400f400b80da002c02d80a703e610b40f7810b035a01a411782cf00061e34183824d0e5e1ef41e7827a804b01b41678069045e012c00fc0270189002e851805b00d20dd400582cd1fbe04da005c06d00b6029c0f9806906ea04da001c095000601a4043822f059e007c00580c10032000406a401f80da000c060802b014e3fa4068808b0112032c00f81b100e6054406b400b80da029c45d80c51166000c060809500d2021c2b382cf0f5608bc00b807d1b3a01bc084862a800701b404a8567014e000c45980c511760b6c167800b00de1eac03d88a4801701b400180950ace029c005821f1f5a08bc02980f0801701b40538003018a02543d5800b00a62f54040806d010e029c062802b012a002c02985370086017c00c81f31f3a013c0d8400b80da006400084cd014e000c45d88b316c20322001c00100da002c05380c70216006432380d1010e00944ed80c50006027c00c84cd012a159c0b2893307c6087c05180b705fa00bc4f0400380da002c06280a7018e042c00c864701a2021c04a802902ca08bc66e8053000602fa014c06d0016077401280c50032276c05388ab091e25d405b89c914661a544e5402580da002c0ee80a701a2006432380c7021600ac0438095004a04c406280291f5a04da012c06d003213340158087012a159c5578a33018a1f34012832f05ee1afc36186190e2e134c28080fb12ea02dc2d88ab2804b1f34012400b80da00ac04a8019014e00e42f180310002133401b800b025e3fa43bd80bb036201cc04e80c5008e2abc51989750f9a0242023c13101ba001201bc0370017002c062403780da0254053812f1fd21dec1fc8a98806301b401c8095014e00dc0978fe90ef60fe454c806d0056029c04a812f214a00640188a1103c627ca018c4cd1ad200c402c8046806f01b40158019014e274c04386df00e601740d88037020e031201bc06d05ee186417980368073026401c403780aa05742138036813300644ed81e3135100e6036801913b600ac04a8567014e03144d289e50c0202ac005812f1fd242940d883f9139a01cc4e0809d018608ac019c0b713c1002e03680ab0056021c36f809905ee01cc30c805d059200cc09b800b007102ae036802b010e0254053877b01721b7c16482f700e618640d8847f015502666bb809916f101ce036807305ee048c8b6861881bb322464185051909035e06b8ec5008500ce23f867e805701b405380dd016e000400c84cd025a3dc40198573005500ce03680dd016e000405380c102820b3c0438105018a05947b88019099a04b404a85670eca001c017880b0065037603680a70002006404380950046033c09b8441010204cc04280d580c60372043c06d05ea025430b82b70ab618b2021c06d01ae050c021405d80da0064053864701ee3f640d8400b80da017476580870466002c29d835b0bb6221417780d4817703dc38d40b981ee4152055c0551f7d021e03682f503fe185a041c0a70109013e0398150800f194c00340118022031201acea922363c2466e804f015600d202cc1e3146500ce4ed848f139100be55a85c90a2a2792016c0b51ab202ea005c069228d000e167800b01560084043802d018a000c12c808302b202e2016c00b059e00840558087026e14f4038400b815600840438137154600b4123800b0a222dc428481eb035a2fb2005c0e317d601a40628021005e02ac0438213048e0b5403680a7028e0bd400582f9026e0d0c01980eb00b2121c09480ef0dbe073c0fd40ef8f560c3445d40eb890a050c07580fb02aa233a075caed142203ac18c88be81c701b4055802d01c6091c17a84ef0c31038e0558021010e04dc04a853d00e203dc16a40ab8156008406fc06d0113029c04440cf827201b2040c0df010203bc5d940ab812a033c00080e3026e02ac55140e3819600bc0198021005a038c2c38883110a050c0a8800100da029c0a380cf020206c2075c04701d503c616788b3018a22ec04280df00fa0204077c15f1c5503ae50889db088e2aba055c0ab059e043a071c02d005e00843b8824b01c646dc03685650c261e72071c24b004200cc0168857005e1dc418385db08fe18648388a90810302040be8bac81bf2eac71281091c4d00e601c811302b635ca067c0cf0216040c09b80010fc20084016802f11062a8c07e803310ae176c0a1807507e901c6062805f80be01c40b240dd82ca031205cc10917c1017e1f1862b0212017a025c2f1027d010e30c82ef0bb5008e1bd85370085003e00080230172003c036804b014e2e6c05b8105171209441678bb0809702e403681870095029604280171b35008e05c806d0046061c000804ba40e048402540238172003c000802300da0304154824f014e43e200cc0a50031) (ReplayFast.packedGroup 6 0xc5804011800e00340078005000e000404a80c50ace030457880791321002e05a88dc8013260c5804007816e000605a8001012a01a400288dd000e000404a8069018a00140728017003a1e2c00882cf1765001e000809500d200145708001016a0254034800f018a0014520801711ba04c40f180248003000c2db8009001a1cdc0628001000e08bc1678d9d003a0052004c023018a0004004800f012a159c07680d90dba089c0058605007613a4288841d002602d445d400b812a159c7b885c88003002c04a800f018a159c00680b50002039403c807680030004467401780022ada00ac0b511b1004e0728096801b003c51f80c5012a159c4f9870f1489002e0008ab2800b000c002899d001e003400280c5016a000c04d8223000202542b380e115f2005c17680b70d5a03945a64005818a004c00a86090a92006400d80b7016a00140308319117600740144005816e15243d5800500860394005401b8032004c006800f016a127c00f81310035007e00688d88037025416780b5045e003c00382ed1b3a1aa402a86bf02ea0cba00cc01900260054304800f016a006c09888c08037000416780b70a92003c00d821f0446227400e80e5004e001400f8be702ca43e48d8401b9182000416780b70a9200740728027000a007c0998b8a8033003451f4013818a003c00980010e0a003a009c001146600542f48d57140d00360628001001a28cc0098015001e17a41138d570bf600042b58a33129602d402788ba8027003400780c5000600044bc863f1415003600780c50026000c09880b5001a22a405a85a1151e22ea006c0150bd202d400780130262031411388bb001a355c3568f231139005e05a88e48027003c06280210ad6089c3d685150bc6000c00b80190056004c29887b50c060d1c1a8846105da1a9c58285e90296006a015c00f01f20312010c2270141006600b856b044e1eb428a80190a621ed41a3835122aa0bb435786f508d6112c582801b8ed21ca400a860d0aaa155c2058067047604d40b440198e4a1c9c37a86b105d5005e2b5851501da0952007c0c5001e025400d806913c9003e00b80330096003c4ed80190a9200844f78015016a22cc014c0e5004f009c75a881d17cd009e71b85bf1765003e00789a90bd2005405a88b303c61dbc4d240238b0e0252010c0950036000402980b5119a22ca00dc9e1002f000400d801718520b3c294822f135200fc04a8567000e27bc6ce8b11003201144ed802f0182055200dc001002e30a41678529045e26a401f80950ace17ec0038d9d0036002406080ed02aa3b446ca89db09920dd428883eb029a052200dc001012a26a401f82cf0a5208bc0038d9d128a17ec00b8c290ace161c4f2802f0d2a133423281dd1742365200bc0011399003e00189ee801716d45f34005800201bc0628095004e026c00581dd004600f400b8183008200c401b83b9010a008400d800f0e8a14240a684c90096001402b401b812a00f402980090022005400b8085077200dc08180410306008c06290630a12401c0038028801f026c0048011002a0214007801b012a014c24f80c5044a00a60028dc28037004404a856722ae121c11c84d300922652007c0092362455a005c00b012a033c02d801100a600e400d812f025a03142b384330f220142005c09b001e02d400080c50096009c0428131001600a41178007022900a60008027012a014c034802d003a00448038015199d003e04a802b00520ee41db8035016a02147f4800580020254029822f004e031402580070262003c0028c930a0a325201ac09b012a00a402d80110bd2014c1db83b90bf601bc000849f004e031411780bd052e0af404a85671aa232648128db31b7636dc07a81b912aa0d441a3846300ce0ffc09384dd016208ec08b80b28053000401380c5012a2d1c01a80b501be02140458021003a03340268029193204c44d4402984a200a413b8c2e809b183c19491aa805300a41d38ca300d2093a015c02b018a02540b0804d025e359c64080591ac9011e0f1848f008e1c8404984d3028619a40bb8482804b000403184cd01ca015c0bc866b0d86009202ec08d0b96173488f405988ce00043e6405597023fa43bd812f1856366c6ca85051b2d0146003849f216e1c9c35882ed0097183c4d44015816a02542b385a70a9218242fd89e90096014c0628a4511c200544ca804f80f21a540b780e68097012c2d389e9012a159c2a48609148a03144ca80e50586088c133868d0d520bb4096813121462e4a025c0b51e95011e0f1848f01d244fa021c0b7003901060288030807b19740364039a00201b201bcfd100d900c6761806c80473f34036401b830e01b200bc18900d9002e17b806c801301b4000809500b601a401880af059e002432e80a70046005c00582f900e1005e03680a7059e021400b80a500363672018c06d012a002402d865d026d0026000806d012a01a402d80090cba01fc1ba8081006210e406d8ebf03ea009c00c805b00d2159c01b80c50072007446484f1116613a445d403980da2f44072825711ca37b417a8d88806f016c03480c511b2039400e8bd080630d2c54980a9156500ae041806c801301b404a805b1d7e197403484870902356405382f9028615945aa8f7100120204035802701da00aa004c06d012a016c75f80a71ab2)) (q (ReplayFast.packedGroup 2 0x5435f800906590056003800f018a1aa417682270446262a009c003000a004c003800d001e04c4062801503ba374c00c80930d7e3bc44c8401980021324268814d19ce27fa00ac001000e44ec2858791029a132402e4013800a005c0028ae1000e0034009803b0006003c0988046802700140054003800a) (ReplayFast.packedGroup 0 0x80c1000a005c0058007000a000c3048011001e0034098801302ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27166 : (runProg 6 (evenMask 217) (s27166,get4 s27166 0) p27166).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h56 h64 h78 h84 h90 h91 h94 h99 h107 h108 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u78 Z1536 78) 94) 126)
  have u96 := (R u126 (R u94 (R u78 Z1542 78) 94) 126)
  have u86 := (R u126 (R u94 (R u78 Z1546 78) 94) 126)
  have good : Claims4 f s27166 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4308 u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z817 1),(R (R (R Z5539 u56 56) u93 93) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1986 7),Z6895,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7627 u108 108),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z185,(R (R (R Z4712 u56 56) u117 117) u120 120),Z185,Z185⟩,⟨Z1079,(R Z5728 u117 117),Z1079,Z1079⟩,⟨(R (R (R u107 (R Z2236 u99 99) 107) u108 108) u123 123),Z7073,(R (R (R u107 (R Z2236 u99 99) 107) u108 108) u123 123),(R (R (R u107 (R Z2236 u99 99) 107) u108 108) u123 123)⟩,⟨Z3498,(R Z7826 u99 99),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z5109 u84 84) u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R Z5867 u56 56) u120 120),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R Z2477 u64 64),(R Z7248 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3733⟩,⟨⟨Z580,(R Z5293 u86 86),Z580,Z580⟩,⟨(R Z1787 u43 43),Z6795,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2700,Z7496,Z2700,Z2700⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4419 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z869,(R (R (R Z5584 u56 56) u93 93) u120 120),Z869,Z869⟩,⟨Z2041,Z6929,Z2041,Z2041⟩,⟨Z3319,(R Z7701 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R Z268 u14 14),(R Z4776 u86 86),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1146 7),(R (R Z5751 u56 56) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2264 u43 43),Z7102,(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3546⟩,⟨⟨(R u65 Z422 65),(R Z5146 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1578 u27 27),Z6717,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u121 Z2542 121),Z7309,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3778⟩,⟨⟨(R u94 (R u78 Z681 78) 94),(R (R Z5332 u90 90) u93 93),(R u94 (R u78 Z681 78) 94),(R u94 (R u78 Z681 78) 94)⟩,⟨Z1829,Z6816,Z1829,Z1829⟩,⟨(R u62 Z2790 62),Z7520,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4536,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z941 u27 27),(R (R (R Z5644 u56 56) u96 96) u120 120),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z2081 u120 120),Z6980,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3373,(R (R Z7737 u28 28) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4835 u56 56) u96 96) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1187,(R (R Z5787 u56 56) u120 120),Z1187,Z1187⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z7154 u99 99) u108 108),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3616⟩,⟨⟨(R u78 Z479 78),(R (R Z5201 u86 86) u90 90),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u65 Z1704 65),Z6742,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z7377 u99 99),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3833⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1869 u99 99) u108 108),(R (R Z6844 u28 28) u108 108),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u57 Z2938 57),(R Z7561 u108 108),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R (R Z4180 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4638 u56 56) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z986,Z5692,Z986,Z986⟩,⟨Z2138,(R Z7019 u99 99),Z2138,Z2138⟩,⟨Z3425,(R Z7772 u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4898 u56 56) u117 117) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1253 57),(R (R Z5844 u56 56) u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2430,Z7202,Z2430,Z2430⟩,Z3663⟩,⟨⟨Z546,(R Z5256 u86 86),Z546,Z546⟩,⟨Z1746,Z6765,Z1746,Z1746⟩,⟨(R (R Z2663 u99 99) u123 123),(R Z7440 u108 108),(R (R Z2663 u99 99) u123 123),(R (R Z2663 u99 99) u123 123)⟩,Z3878⟩,⟨⟨Z775,(R (R (R Z5405 u56 56) u90 90) u120 120),Z775,Z775⟩,⟨Z1933,Z6876,Z1933,Z1933⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7594 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R (R Z4244 u56 56) u86 86) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4375 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z827 1),(R Z5549 u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1993 7),Z6899,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3211,Z7637,Z3211,Z3211⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4724 u56 56) u120 120),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1095,Z5733,Z1095,Z1095⟩,⟨(R (R u107 (R Z2241 u99 99) 107) u123 123),(R Z7078 u108 108),(R (R u107 (R Z2241 u99 99) 107) u123 123),(R (R u107 (R Z2241 u99 99) 107) u123 123)⟩,⟨Z3505,(R Z7832 u99 99),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z5115 u84 84) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 Z1430 91),(R Z6015 u108 108),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),Z7263,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,Z3752⟩,⟨⟨Z589,(R Z5297 u86 86),Z589,Z589⟩,⟨(R Z1791 u43 43),Z6801,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7502 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z4018⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4459 u56 56) u96 96) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z882,(R Z5593 u96 96),Z882,Z882⟩,⟨(R Z2055 u56 56),(R Z6939 u99 99),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3326,(R Z7713 u99 99),Z3326,Z3326⟩⟩,⟨⟨(R Z272 u14 14),(R Z4783 u86 86),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u71 Z1161 71),(R (R Z5765 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2304,Z7122,Z2304,Z2304⟩,Z3564⟩,⟨⟨(R u65 Z431 65),(R Z5172 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1614,Z6723,Z1614,Z1614⟩,⟨Z2560,Z7326,Z2560,Z2560⟩,Z3786⟩,⟨⟨(R u78 Z689 78),(R (R (R (R Z5349 u56 56) u90 90) u96 96) u120 120),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1835,(R Z6829 u28 28),Z1835,Z1835⟩,⟨Z2843,Z7531,Z2843,Z2843⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4546,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z956,(R (R (R Z5650 u56 56) u96 96) u120 120),Z956,Z956⟩,⟨(R u57 Z2091 57),(R Z6988 u108 108),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3382,(R Z7746 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4856 u56 56) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1205 u56 56),(R (R Z5820 u56 56) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u62 Z2354 62),Z7165,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3632⟩,⟨⟨Z493,(R (R Z5207 u86 86) u90 90),Z493,Z493⟩,⟨Z1723,Z6746,Z1723,Z1723⟩,⟨Z2613,Z7398,Z2613,Z2613⟩,Z3860⟩,⟨⟨(R u71 Z733 71),(R Z5376 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1893,(R Z6852 u108 108),Z1893,Z1893⟩,⟨(R u57 Z2942 57),(R Z7578 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4192 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4662 u56 56) u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1024,(R (R Z5705 u56 56) u120 120),Z1024,Z1024⟩,⟨Z2157,Z7036,Z2157,Z2157⟩,⟨Z3433,(R Z7792 u108 108),Z3433,Z3433⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5060 u84 84) u86 86) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5849 u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2435,Z7210,Z2435,Z2435⟩,Z3691⟩,⟨⟨Z551,(R Z5261 u86 86),Z551,Z551⟩,⟨Z1753,(R Z6772 u99 99),Z1753,Z1753⟩,⟨Z2668,(R Z7461 u99 99),Z2668,Z2668⟩,Z3882⟩,⟨⟨(R Z782 u14 14),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1943,Z6883,Z1943,Z1943⟩,⟨(R u57 Z3029 57),Z7603,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4260 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4392 u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z847 65),(R (R (R Z5569 u56 56) u93 93) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2007 71),Z6906,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3234 u64 64),(R (R Z7648 u28 28) u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4752 u84 84) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,Z5737,Z1129,Z1129⟩,⟨Z2256,Z7086,Z2256,Z2256⟩,⟨Z3512,(R Z7844 u108 108),Z3512,Z3512⟩⟩,⟨⟨Z387,(R Z5128 u84 84),Z387,Z387⟩,⟨(R Z1470 u30 30),Z6359,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R Z7274 u99 99) u108 108),(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,Z3757⟩,⟨⟨(R Z597 u108 108),(R (R (R Z5304 u56 56) u86 86) u120 120),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1821,Z6805,Z1821,Z1821⟩,⟨Z2735,(R Z7512 u28 28),Z2735,Z2735⟩,Z4030⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4488,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z5606 u96 96),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2067,Z6957,Z2067,Z2067⟩,⟨Z3341,(R Z7723 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z302 7),(R Z4793 u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1169 71),Z5773,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2318,(R (R Z7133 u28 28) u108 108),Z2318,Z2318⟩,Z3570⟩,⟨⟨Z456,(R Z5181 u84 84),Z456,Z456⟩,⟨Z1659,Z6732,Z1659,Z1659⟩,⟨Z2584,(R Z7336 u99 99),Z2584,Z2584⟩,Z3801⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z5358 u90 90),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1844,Z6834,Z1844,Z1844⟩,⟨Z2868,Z7537,Z2868,Z2868⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4578 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z971,(R (R Z5660 u56 56) u120 120),Z971,Z971⟩,⟨(R u121 Z2117 121),(R (R Z6994 u28 28) u99 99),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3388,(R (R Z7753 u28 28) u99 99),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z324 71),Z4866,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R Z5829 u56 56) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,⟨(R u62 Z2365 62),Z7172,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3642⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R (R (R (R Z5232 u56 56) u86 86) u93 93) u120 120),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨Z1732,Z6753,Z1732,Z1732⟩,⟨Z2630,(R Z7407 u108 108),Z2630,Z2630⟩,Z3864⟩,⟨⟨(R u71 Z742 71),(R Z5381 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1920 u117 117),(R Z6859 u108 108),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2947 57),Z7585,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4204 u86 86) u96 96)⟩⟩,⟨⟨⟨Z160,Z4692,Z160,Z160⟩,⟨Z1046,Z5710,Z1046,Z1046⟩,⟨Z2162,Z7040,Z2162,Z2162⟩,⟨Z3445,(R Z7808 u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R (R Z5070 u56 56) u84 84) u86 86) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u91 Z1369 91),(R (R Z5854 u56 56) u120 120),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u107 Z2446 107),(R Z7220 u99 99),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3708⟩,⟨⟨Z559,(R Z5272 u86 86),Z559,Z559⟩,⟨Z1757,Z6780,Z1757,Z1757⟩,⟨Z2680,(R Z7469 u99 99),Z2680,Z2680⟩,Z3895⟩,⟨⟨Z791,(R (R Z5509 u93 93) u96 96),Z791,Z791⟩,⟨Z1963,Z6887,Z1963,Z1963⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7613 u99 99),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4274 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4410 u56 56) u93 93) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R (R (R Z5578 u56 56) u93 93) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2019 71),Z6920,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z7691 u28 28),(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4765 u56 56) u84 84) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2260,(R Z7091 u108 108),Z2260,Z2260⟩,Z3525⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1557,(R Z6493 u28 28),Z1557,Z1557⟩,⟨(R u57 Z2518 57),(R Z7287 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3763⟩,⟨⟨(R u78 Z632 78),(R (R Z5309 u86 86) u117 117),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1825,(R Z6811 u99 99),Z1825,Z1825⟩,⟨(R u62 Z2777 62),Z7516,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z4042⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4508,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z917,(R Z5630 u96 96),Z917,Z917⟩,⟨(R Z2077 u120 120),(R Z6972 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3355,Z7732,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4822 u93 93) u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1175 71),Z5782,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2336,Z7146,Z2336,Z2336⟩,Z3609⟩,⟨⟨(R u78 Z467 78),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u65 Z1692 65),Z6737,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2590,(R Z7346 u99 99),Z2590,Z2590⟩,Z3821⟩,⟨⟨(R u7 Z713 7),(R Z5363 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1863,Z6838,Z1863,Z1863⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7551 u99 99),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4584,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z977,(R (R Z5669 u56 56) u120 120),Z977,Z977⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7007,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3415,(R (R Z7765 u28 28) u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4891 u56 56) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1235,(R (R Z5835 u56 56) u120 120),Z1235,Z1235⟩,⟨(R Z2423 u43 43),(R Z7195 u99 99),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3649⟩,⟨⟨(R u107 Z526 107),(R Z5247 u86 86),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1740,Z6759,Z1740,Z1740⟩,⟨Z2643,(R Z7419 u108 108),Z2643,Z2643⟩,Z3874⟩,⟨⟨(R u71 Z749 71),(R Z5398 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1924,(R (R Z6865 u99 99) u108 108),Z1924,Z1924⟩,⟨(R u121 Z2963 121),(R (R Z7590 u28 28) u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4232 u86 86)⟩⟩,⟨⟨⟨Z164,(R (R Z4700 u56 56) u120 120),Z164,Z164⟩,⟨(R (R (R Z1073 u86 86) u93 93) u117 117),Z5716,(R (R (R Z1073 u86 86) u93 93) u117 117),(R (R (R Z1073 u86 86) u93 93) u117 117)⟩,⟨(R (R Z2186 u108 108) u122 122),Z7057,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3471,(R Z7821 u99 99),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5081 u84 84) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1375 91),(R (R Z5861 u56 56) u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2461,Z7240,Z2461,Z2461⟩,Z3725⟩,⟨⟨(R Z572 u28 28),(R Z5276 u86 86),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1761,Z6788,Z1761,Z1761⟩,⟨(R Z2689 u56 56),(R Z7484 u108 108),(R Z2689 u56 56),(R Z2689 u56 56)⟩,(R Z3978 u84 84)⟩,⟨⟨Z802,(R (R (R Z5529 u56 56) u93 93) u120 120),Z802,Z802⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z6891 u28 28),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R (R Z3121 u108 108) u122 122) u123 123),Z7622,(R (R (R Z3121 u108 108) u122 122) u123 123),(R (R (R Z3121 u108 108) u122 122) u123 123)⟩,(R (R (R Z4302 u56 56) u90 90) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4311 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z819 1),(R Z5544 u93 93),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u7 Z1987 7),Z6896,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z3181 62),(R Z7628 u108 108),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4714 u117 117),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1082,(R (R Z5729 u56 56) u120 120),Z1082,Z1082⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z7074,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨Z3500,(R (R Z7827 u99 99) u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R u91 Z1390 91) u123 123),(R (R (R Z5869 u56 56) u117 117) u120 120),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R Z2478 u64 64),(R Z7255 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3735⟩,⟨⟨Z583,(R (R Z5294 u86 86) u117 117),Z583,Z583⟩,⟨Z1788,(R Z6796 u28 28),Z1788,Z1788⟩,⟨Z2706,(R Z7497 u108 108),Z2706,Z2706⟩,Z4004⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4422 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z875,(R (R (R Z5585 u56 56) u93 93) u120 120),Z875,Z875⟩,⟨Z2048,Z6931,Z2048,Z2048⟩,⟨Z3321,Z7703,Z3321,Z3321⟩⟩,⟨⟨(R Z269 u14 14),(R Z4778 u86 86),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u7 Z1148 7),Z5761,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2266 u43 43),(R Z7103 u108 108),(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3547⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1597 91),Z6718,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2547 121),Z7314,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3780⟩,⟨⟨(R u78 Z683 78),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1831,Z6818,Z1831,Z1831⟩,⟨(R u62 Z2792 62),Z7521,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4540 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z942 u27 27),(R Z5646 u96 96),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z2082 u120 120),Z6983,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3375,(R Z7739 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z316 7),Z4839,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1193,Z5788,Z1193,Z1193⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7155 u99 99),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3618⟩,⟨⟨Z481,(R (R (R Z5204 u86 86) u90 90) u117 117),Z481,Z481⟩,⟨Z1712,Z6743,Z1712,Z1712⟩,⟨(R Z2610 u122 122),(R Z7378 u99 99),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3854⟩,⟨⟨(R u7 Z722 7),(R Z5371 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1870 u108 108),(R Z6846 u28 28),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u57 Z2939 57),(R Z7563 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4640 u56 56) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z989,(R (R Z5695 u56 56) u120 120),Z989,Z989⟩,⟨Z2145,(R Z7020 u99 99),Z2145,Z2145⟩,⟨Z3427,(R Z7777 u99 99),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4901 u56 56) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5846,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u107 Z2432 107),Z7203,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3670⟩,⟨⟨Z547,(R Z5257 u86 86),Z547,Z547⟩,⟨Z1749,Z6766,Z1749,Z1749⟩,⟨(R (R Z2664 u99 99) u123 123),(R Z7444 u28 28),(R (R Z2664 u99 99) u123 123),(R (R Z2664 u99 99) u123 123)⟩,Z3879⟩,⟨⟨Z777,(R Z5406 u90 90),Z777,Z777⟩,⟨Z1934,Z6877,Z1934,Z1934⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7595 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4248 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4380 u93 93),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z840 65),(R Z5550 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1995 7),Z6900,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3231,(R Z7639 u108 108),Z3231,Z3231⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4726 u56 56) u120 120),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1098 u30 30),(R Z5734 u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2253,Z7080,Z2253,Z2253⟩,⟨Z3506,(R Z7837 u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z5121 u84 84) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z6029,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z7265 u99 99),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,Z3753⟩,⟨⟨(R Z594 u108 108),(R Z5298 u86 86),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1818,(R Z6802 u108 108),Z1818,Z1818⟩,⟨(R (R Z2718 u84 84) u120 120),Z7503,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z4022⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4462 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z887,(R (R (R Z5595 u56 56) u96 96) u120 120),Z887,Z887⟩,⟨Z2057,Z6948,Z2057,Z2057⟩,⟨Z3328,(R (R Z7714 u99 99) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u78 Z288 78),(R Z4787 u90 90),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u71 Z1163 71),Z5767,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2310,Z7123,Z2310,Z2310⟩,Z3566⟩,⟨⟨Z436,(R (R (R Z5175 u56 56) u84 84) u120 120),Z436,Z436⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6724 u99 99),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2576,Z7332,Z2576,Z2576⟩,Z3789⟩,⟨⟨(R u94 (R u78 Z690 78) 94),(R Z5352 u90 90),(R u94 (R u78 Z690 78) 94),(R u94 (R u78 Z690 78) 94)⟩,⟨Z1836,Z6831,Z1836,Z1836⟩,⟨(R Z2848 u56 56),(R Z7532 u99 99),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4144 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4548,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z958 91),(R (R (R Z5651 u56 56) u96 96) u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u57 Z2093 57),Z6989,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3384,(R (R Z7749 u28 28) u99 99),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z320 71),Z4858,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1207 u56 56),Z5821,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u62 Z2356 62),(R Z7167 u108 108),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3633⟩,⟨⟨(R Z514 u27 27),(R (R Z5225 u86 86) u93 93),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1724,Z6749,Z1724,Z1724⟩,⟨Z2619,Z7400,Z2619,Z2619⟩,Z3861⟩,⟨⟨(R u71 Z736 71),(R Z5377 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1894,(R Z6856 u99 99),Z1894,Z1894⟩,⟨(R u57 Z2943 57),(R Z7581 u99 99),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4199 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4666,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1030,(R (R Z5706 u56 56) u120 120),Z1030,Z1030⟩,⟨Z2159,Z7037,Z2159,Z2159⟩,⟨Z3437,(R Z7798 u99 99),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5061 u84 84) u86 86),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1312 u28 28),(R (R Z5850 u56 56) u120 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2437,(R Z7211 u108 108),Z2437,Z2437⟩,Z3692⟩,⟨⟨Z553,(R (R (R Z5265 u56 56) u86 86) u120 120),Z553,Z553⟩,⟨Z1754,Z6773,Z1754,Z1754⟩,⟨Z2670,Z7463,Z2670,Z2670⟩,Z3883⟩,⟨⟨Z783,(R (R Z5414 u90 90) u117 117),Z783,Z783⟩,⟨Z1951,Z6884,Z1951,Z1951⟩,⟨Z3071,(R Z7605 u99 99),Z3071,Z3071⟩,(R (R Z4263 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4400 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R Z5570 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2012 71),(R Z6910 u99 99),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3257,(R Z7650 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4754 u84 84) u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5740 u56 56) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2257,Z7087,Z2257,Z2257⟩,⟨Z3515,Z7848,Z3515,Z3515⟩⟩,⟨⟨(R u1 Z389 1),(R Z5131 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1471 u30 30),(R Z6409 u28 28),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2507,(R Z7275 u99 99),Z2507,Z2507⟩,Z3759⟩,⟨⟨Z599,(R Z5306 u86 86),Z599,Z599⟩,⟨Z1822,Z6807,Z1822,Z1822⟩,⟨Z2740,Z7513,Z2740,Z2740⟩,(R Z4035 u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4492,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5614 u56 56) u96 96) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2069,(R Z6961 u28 28),Z2069,Z2069⟩,⟨Z3351,(R Z7727 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4796 u56 56) u90 90) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1171 71),(R (R Z5776 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2320,(R Z7141 u108 108),Z2320,Z2320⟩,Z3589⟩,⟨⟨(R Z461 u14 14),(R (R (R Z5184 u56 56) u84 84) u120 120),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u1 Z1663 1),Z6733,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2585,Z7337,Z2585,Z2585⟩,Z3803⟩,⟨⟨Z705,(R (R (R Z5360 u56 56) u90 90) u120 120),Z705,Z705⟩,⟨Z1856,(R Z6835 u108 108),Z1856,Z1856⟩,⟨Z2869,(R Z7542 u108 108),Z2869,Z2869⟩,(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4579 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z973,Z5661,Z973,Z973⟩,⟨(R u121 Z2119 121),(R Z6996 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3390,(R Z7757 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4880 u56 56) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z5832 u56 56) u117 117) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨Z2401,Z7176,Z2401,Z2401⟩,Z3644⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R (R Z5241 u86 86) u96 96),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨Z1734,Z6755,Z1734,Z1734⟩,⟨Z2632,Z7412,Z2632,Z2632⟩,Z3866⟩,⟨⟨(R u71 Z745 71),(R Z5390 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1921 u117 117),Z6862,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2948 57),Z7586,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4208 u86 86)⟩⟩,⟨⟨⟨Z161,(R Z4696 u117 117),Z161,Z161⟩,⟨Z1049,Z5712,Z1049,Z1049⟩,⟨Z2171,Z7042,Z2171,Z2171⟩,⟨Z3446,(R Z7812 u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5071 u84 84) u86 86),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u91 Z1370 91),Z5856,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2451,Z7222,Z2451,Z2451⟩,Z3710⟩,⟨⟨Z561,(R (R Z5273 u86 86) u117 117),Z561,Z561⟩,⟨Z1758,Z6782,Z1758,Z1758⟩,⟨Z2681,(R (R Z7470 u99 99) u108 108),Z2681,Z2681⟩,(R Z3903 u84 84)⟩,⟨⟨(R u78 Z795 78),(R (R (R (R Z5518 u56 56) u93 93) u96 96) u120 120),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6888,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R Z3097 u28 28) u64 64),(R (R Z7614 u99 99) u108 108),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R Z4286 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4411 u56 56) u93 93) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2023 71),Z6923,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3263 u123 123) u125 125),(R (R Z7693 u28 28) u108 108),(R (R Z3263 u123 123) u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4768 u86 86) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5748 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2261,Z7096,Z2261,Z2261⟩,Z3528⟩,⟨⟨(R u65 Z415 65),(R Z5140 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1563,(R Z6519 u108 108),Z1563,Z1563⟩,⟨(R u57 Z2522 57),(R Z7288 u108 108),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3764⟩,⟨⟨(R Z651 u93 93),(R (R (R Z5310 u56 56) u86 86) u120 120),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1826,Z6813,Z1826,Z1826⟩,⟨(R u62 Z2780 62),Z7517,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z4046⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4516,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z921,(R (R (R Z5635 u56 56) u96 96) u120 120),Z921,Z921⟩,⟨Z2078,Z6973,Z2078,Z2078⟩,⟨Z3357,(R Z7733 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4823 u56 56) u93 93) u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1177,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1177,Z1177⟩,⟨Z2339,Z7147,Z2339,Z2339⟩,Z3611⟩,⟨⟨Z470,(R (R (R Z5191 u56 56) u84 84) u120 120),Z470,Z470⟩,⟨(R u65 Z1694 65),Z6739,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2596,Z7347,Z2596,Z2596⟩,Z3823⟩,⟨⟨(R u7 Z714 7),(R Z5365 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1865 u99 99) u108 108),(R Z6840 u28 28),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R (R Z2875 u117 117) u120 120),(R Z7557 u108 108),(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩,(R (R (R Z4177 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4624,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z980,Z5671,Z980,Z980⟩,⟨(R u121 Z2126 121),(R Z7016 u99 99),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3420,(R Z7768 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u71 Z329 71),Z4893,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1242 57),(R (R Z5836 u56 56) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2425,Z7197,Z2425,Z2425⟩,Z3651⟩,⟨⟨(R u107 (R u91 Z529 91) 107),(R Z5250 u86 86),(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨Z1741,(R Z6760 u108 108),Z1741,Z1741⟩,⟨Z2646,(R Z7427 u99 99),Z2646,Z2646⟩,Z3875⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1925,(R Z6867 u99 99),Z1925,Z1925⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z7591 u28 28),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩,(R (R Z4240 u86 86) u117 117)⟩⟩,⟨⟨⟨Z165,Z4708,Z165,Z165⟩,⟨(R (R (R Z1074 u86 86) u93 93) u117 117),Z5725,(R (R (R Z1074 u86 86) u93 93) u117 117),(R (R (R Z1074 u86 86) u93 93) u117 117)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7062,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3472,(R Z7822 u99 99),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1379 91),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2463,(R Z7241 u99 99),Z2463,Z2463⟩,Z3727⟩,⟨⟨Z573,(R Z5285 u86 86),Z573,Z573⟩,⟨Z1762,(R Z6789 u108 108),Z1762,Z1762⟩,⟨(R Z2691 u56 56),Z7490,(R Z2691 u56 56),(R Z2691 u56 56)⟩,(R Z3982 u86 86)⟩,⟨⟨(R Z809 u96 96),(R Z5534 u93 93),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1977,Z6892,Z1977,Z1977⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7623 u108 108),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R (R (R Z4303 u56 56) u90 90) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4312 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z823 1),(R (R Z5547 u93 93) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1990 7),(R Z6897 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z3191 62),(R Z7633 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z189,(R (R Z4722 u56 56) u120 120),Z189,Z189⟩,⟨Z1088,Z5730,Z1088,Z1088⟩,⟨(R (R (R u107 (R Z2239 u99 99) 107) u108 108) u123 123),(R Z7075 u99 99),(R (R (R u107 (R Z2239 u99 99) 107) u108 108) u123 123),(R (R (R u107 (R Z2239 u99 99) 107) u108 108) u123 123)⟩,⟨Z3501,(R (R Z7828 u99 99) u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R (R Z5112 u56 56) u84 84) u93 93) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R u91 Z1391 91) u123 123),(R (R (R Z5870 u56 56) u117 117) u120 120),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R Z2479 u64 64),(R Z7258 u99 99),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3737⟩,⟨⟨Z584,(R (R (R Z5295 u56 56) u86 86) u120 120),Z584,Z584⟩,⟨(R Z1789 u43 43),(R Z6799 u99 99),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7499,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4448 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z877,(R Z5587 u96 96),Z877,Z877⟩,⟨Z2052,Z6932,Z2052,Z2052⟩,⟨Z3322,(R Z7705 u99 99),Z3322,Z3322⟩⟩,⟨⟨Z270,(R (R (R Z4781 u56 56) u86 86) u120 120),Z270,Z270⟩,⟨(R u7 Z1149 7),Z5763,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2267 u43 43),(R Z7118 u28 28),(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3550⟩,⟨⟨(R u65 Z427 65),(R Z5165 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1598 91),Z6719,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2548 121),Z7320,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3782⟩,⟨⟨(R u94 (R u78 Z684 78) 94),(R (R (R (R Z5337 u56 56) u90 90) u93 93) u120 120),(R u94 (R u78 Z684 78) 94),(R u94 (R u78 Z684 78) 94)⟩,⟨Z1833,Z6820,Z1833,Z1833⟩,⟨Z2825,(R (R Z7527 u28 28) u108 108),Z2825,Z2825⟩,(R (R Z4138 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4542 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z943 u27 27),(R (R (R (R Z5647 u56 56) u96 96) u117 117) u120 120),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z2083,Z6984,Z2083,Z2083⟩,⟨Z3376,(R (R Z7741 u28 28) u99 99),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z317 7),Z4842,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1196,Z5818,Z1196,Z1196⟩,⟨(R Z2347 u125 125),Z7158,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3619⟩,⟨⟨(R u78 Z484 78),(R (R (R (R Z5205 u56 56) u86 86) u90 90) u120 120),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1714,(R Z6744 u108 108),Z1714,Z1714⟩,⟨(R (R Z2611 u118 118) u122 122),(R (R Z7379 u99 99) u108 108),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3858⟩,⟨⟨(R u7 Z723 7),(R Z5372 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1871,(R Z6849 u99 99),Z1871,Z1871⟩,⟨(R u57 Z2940 57),Z7566,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4187 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4644,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z994 u28 28),(R (R Z5699 u56 56) u120 120),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z2147,(R Z7021 u99 99),Z2147,Z2147⟩,⟨Z3428,(R (R Z7778 u99 99) u108 108),Z3428,Z3428⟩⟩,⟨⟨Z334,(R (R Z4902 u56 56) u120 120),Z334,Z334⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z5847 u56 56) u117 117) u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u107 Z2433 107),Z7204,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3689⟩,⟨⟨Z548,(R Z5258 u86 86),Z548,Z548⟩,⟨Z1750,Z6767,Z1750,Z1750⟩,⟨(R (R Z2665 u99 99) u123 123),Z7453,(R (R Z2665 u99 99) u123 123),(R (R Z2665 u99 99) u123 123)⟩,Z3880⟩,⟨⟨(R Z779 u14 14),(R (R (R Z5409 u56 56) u90 90) u120 120),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1937,(R Z6879 u108 108),Z1937,Z1937⟩,⟨(R u57 Z3019 57),(R Z7596 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4251 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4383 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z843 65),(R Z5559 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1996 7),Z6903,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3232 u64 64),Z7641,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z194,(R (R Z4727 u56 56) u120 120),Z194,Z194⟩,⟨(R Z1101 u30 30),(R (R Z5735 u56 56) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2254,Z7082,Z2254,Z2254⟩,⟨Z3509,Z7842,Z3509,Z3509⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R (R Z5124 u56 56) u84 84) u96 96) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1461,Z6031,Z1461,Z1461⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z7268 u108 108),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3754⟩,⟨⟨(R Z595 u108 108),(R (R (R Z5300 u56 56) u86 86) u120 120),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1819,Z6803,Z1819,Z1819⟩,⟨Z2722,(R Z7508 u108 108),Z2722,Z2722⟩,Z4024⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4474,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z5600 u96 96),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z2058,Z6950,Z2058,Z2058⟩,⟨Z3333,(R Z7716 u99 99),Z3333,Z3333⟩⟩,⟨⟨(R u78 Z291 78),(R Z4789 u90 90),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u71 Z1165 71),Z5769,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2313,(R Z7124 u108 108),Z2313,Z2313⟩,Z3568⟩,⟨⟨Z440,(R Z5176 u84 84),Z440,Z440⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6727 u108 108),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2581,(R Z7333 u28 28),Z2581,Z2581⟩,Z3799⟩,⟨⟨(R u94 (R u78 Z692 78) 94),(R Z5353 u90 90),(R u94 (R u78 Z692 78) 94),(R u94 (R u78 Z692 78) 94)⟩,⟨Z1837,(R Z6832 u99 99),Z1837,Z1837⟩,⟨(R Z2849 u56 56),Z7534,(R Z2849 u56 56),(R Z2849 u56 56)⟩,(R Z4146 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4560,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z961 91),Z5653,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6990,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3385,(R (R (R Z7750 u28 28) u99 99) u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z321 71),Z4863,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),Z5822,(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨(R u62 Z2360 62),(R Z7168 u108 108),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3635⟩,⟨⟨(R Z515 u43 43),(R (R Z5229 u86 86) u93 93),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1726,Z6750,Z1726,Z1726⟩,⟨Z2620,(R Z7404 u99 99),Z2620,Z2620⟩,Z3862⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1897,Z6857,Z1897,Z1897⟩,⟨(R u57 Z2944 57),Z7583,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4200 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4682 u56 56) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1032,Z5707,Z1032,Z1032⟩,⟨Z2160,Z7038,Z2160,Z2160⟩,⟨Z3441,(R (R Z7799 u99 99) u108 108),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z5066 u84 84) u86 86),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5851 u56 56) u120 120),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2439 107),Z7216,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3696⟩,⟨⟨Z555,(R Z5266 u86 86),Z555,Z555⟩,⟨Z1755,(R Z6775 u108 108),Z1755,Z1755⟩,⟨Z2674,(R Z7464 u108 108),Z2674,Z2674⟩,Z3884⟩,⟨⟨(R u78 Z785 78),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1954,Z6885,Z1954,Z1954⟩,⟨(R Z3092 u64 64),(R Z7608 u108 108),(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R (R Z4264 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4404 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z851 65),(R (R Z5573 u93 93) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2013 71),(R Z6913 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z7688 u28 28),(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4756 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5744 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2258,(R Z7088 u99 99),Z2258,Z2258⟩,⟨Z3517,(R Z7849 u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u1 Z392 1),(R Z5133 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1472 u30 30),(R Z6411 u28 28),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 Z2509 57),(R Z7276 u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3760⟩,⟨⟨(R Z620 u14 14),(R (R (R (R Z5307 u56 56) u86 86) u117 117) u120 120),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1823,(R Z6808 u28 28),Z1823,Z1823⟩,⟨Z2741,Z7514,Z2741,Z2741⟩,(R (R Z4038 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4502 u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z5625 u96 96),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2071,(R Z6964 u99 99),Z2071,Z2071⟩,⟨Z3352,(R Z7728 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z305 7),(R Z4816 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1172 71),Z5778,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2332,Z7143,Z2332,Z2332⟩,Z3591⟩,⟨⟨(R Z462 u14 14),(R Z5186 u84 84),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u1 Z1666 1),Z6734,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2586,Z7338,Z2586,Z2586⟩,Z3806⟩,⟨⟨(R u7 Z707 7),(R Z5361 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1857,Z6836,Z1857,Z1857⟩,⟨(R (R Z2872 u117 117) u120 120),(R Z7547 u99 99),(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4580 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z974,Z5662,Z974,Z974⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6999 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3412,(R (R Z7759 u28 28) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z326 71),Z4884,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z5833 u117 117),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z2404,(R Z7181 u99 99),Z2404,Z2404⟩,Z3645⟩,⟨⟨(R u107 Z523 107),(R (R (R (R Z5244 u56 56) u86 86) u96 96) u120 120),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1735,Z6756,Z1735,Z1735⟩,⟨Z2634,(R Z7413 u28 28),Z2634,Z2634⟩,Z3868⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1922 u117 117),(R Z6863 u99 99),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2961 121),(R Z7588 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4215 u86 86)⟩⟩,⟨⟨⟨Z162,(R (R Z4698 u56 56) u120 120),Z162,Z162⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z5713 u117 117),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z7044,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨Z3469,(R Z7814 u108 108),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5072 u84 84) u86 86),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 Z1372 91),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2454,(R Z7223 u108 108),Z2454,Z2454⟩,Z3713⟩,⟨⟨Z564,(R (R (R Z5274 u56 56) u86 86) u120 120),Z564,Z564⟩,⟨Z1759,Z6785,Z1759,Z1759⟩,⟨Z2682,(R Z7472 u99 99),Z2682,Z2682⟩,Z3931⟩,⟨⟨(R u78 Z797 78),(R (R Z5519 u93 93) u96 96),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6889,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),(R Z7616 u99 99),(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128)⟩,(R Z4292 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4412 u56 56) u93 93) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z859,(R (R Z5582 u93 93) u117 117),Z859,Z859⟩,⟨Z2030,(R Z6925 u99 99),Z2030,Z2030⟩,⟨Z3317,(R Z7695 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4771 u86 86) u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5749 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2262,(R Z7097 u28 28),Z2262,Z2262⟩,Z3531⟩,⟨⟨(R u65 Z418 65),(R Z5141 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1569,Z6713,Z1569,Z1569⟩,⟨(R u121 Z2535 121),Z7295,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3775⟩,⟨⟨(R u78 Z679 78),(R (R (R Z5311 u56 56) u86 86) u120 120),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1827,(R Z6814 u108 108),Z1827,Z1827⟩,⟨(R u62 Z2781 62),(R Z7518 u108 108),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R Z4122 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4524,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z938 u27 27),(R Z5636 u96 96),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z2079 u120 120),Z6976,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3359,(R (R Z7734 u28 28) u99 99),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z310 7),(R Z4824 u93 93),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1182,(R Z5785 u117 117),Z1182,Z1182⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7148 u108 108),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3613⟩,⟨⟨(R u78 Z473 78),(R (R (R Z5195 u86 86) u90 90) u96 96),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u65 Z1695 65),Z6740,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2602,(R Z7349 u108 108),Z2602,Z2602⟩,Z3824⟩,⟨⟨(R u7 Z716 7),(R Z5366 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1866 u99 99) u108 108),(R (R Z6841 u28 28) u99 99),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R Z2876 u120 120),Z7559,(R Z2876 u120 120),(R Z2876 u120 120)⟩,(R (R (R Z4178 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4632,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z982,(R (R Z5684 u56 56) u120 120),Z982,Z982⟩,⟨(R u121 Z2128 121),(R Z7017 u99 99),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3422,(R Z7769 u99 99),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4895 u56 56) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1244 57),(R (R Z5840 u56 56) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2426 u43 43),(R Z7198 u108 108),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3653⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R Z5251 u86 86),(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨Z1743,Z6761,Z1743,Z1743⟩,⟨Z2652,Z7435,Z2652,Z2652⟩,Z3876⟩,⟨⟨Z758,(R Z5401 u90 90),Z758,Z758⟩,⟨Z1928,(R Z6870 u108 108),Z1928,Z1928⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7592 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R (R Z4242 u56 56) u86 86) u120 120)⟩⟩,⟨⟨⟨Z166,(R (R (R Z4710 u56 56) u117 117) u120 120),Z166,Z166⟩,⟨(R (R Z1075 u93 93) u117 117),Z5726,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z7068,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨Z3475,(R (R Z7823 u99 99) u108 108),Z3475,Z3475⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z5086 u84 84) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 Z1381 91),(R Z5865 u117 117),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2472,Z7243,Z2472,Z2472⟩,Z3729⟩,⟨⟨Z574,(R (R (R Z5289 u56 56) u86 86) u120 120),Z574,Z574⟩,⟨Z1763,Z6793,Z1763,Z1763⟩,⟨Z2694,(R Z7491 u28 28),Z2694,Z2694⟩,(R Z3983 u86 86)⟩,⟨⟨Z811,(R Z5535 u93 93),Z811,Z811⟩,⟨(R u7 Z1981 7),Z6893,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7625,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R (R (R Z4304 u56 56) u90 90) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4371 u93 93) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z825 1),(R (R (R Z5548 u56 56) u93 93) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1992 7),Z6898,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7634,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4723 u56 56) u120 120),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1092,Z5731,Z1092,Z1092⟩,⟨(R (R (R u107 (R Z2240 u99 99) 107) u108 108) u123 123),Z7077,(R (R (R u107 (R Z2240 u99 99) 107) u108 108) u123 123),(R (R (R u107 (R Z2240 u99 99) 107) u108 108) u123 123)⟩,⟨Z3503,(R Z7830 u99 99),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z5114 u84 84) u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R Z5872 u56 56) u120 120),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2489,(R Z7261 u108 108),Z2489,Z2489⟩,Z3750⟩,⟨⟨Z586,(R Z5296 u86 86),Z586,Z586⟩,⟨(R Z1790 u43 43),Z6800,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2715 u84 84) u120 120),Z7501,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z4010⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4458 u56 56) u96 96) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z879,(R Z5591 u96 96),Z879,Z879⟩,⟨(R Z2053 u56 56),Z6934,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3323,(R Z7708 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R Z271 u14 14),(R Z4782 u86 86),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u71 Z1158 71),(R Z5764 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2295,Z7119,Z2295,Z2295⟩,Z3563⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1603 u93 93) u96 96),Z6720,(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨(R Z2556 u117 117),(R Z7322 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3783⟩,⟨⟨(R u94 (R u78 Z686 78) 94),(R (R Z5346 u90 90) u96 96),(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,⟨Z1834,(R Z6825 u108 108),Z1834,Z1834⟩,⟨Z2836,(R Z7529 u28 28),Z2836,Z2836⟩,(R (R Z4139 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4544 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z954 91),(R (R Z5648 u96 96) u117 117),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u57 Z2089 57),(R Z6985 u99 99),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3380,(R Z7743 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4846 u56 56) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1199,(R Z5819 u117 117),Z1199,Z1199⟩,⟨(R u62 Z2351 62),(R Z7163 u108 108),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3620⟩,⟨⟨(R Z490 u90 90),(R (R Z5206 u86 86) u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1720,Z6745,Z1720,Z1720⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z7384 u108 108),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3859⟩,⟨⟨(R u7 Z725 7),(R Z5375 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1879,Z6851,Z1879,Z1879⟩,⟨(R u57 Z2941 57),(R Z7568 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4191 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4652,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z996 u28 28),(R (R (R Z5702 u56 56) u117 117) u120 120),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2151,(R Z7031 u108 108),Z2151,Z2151⟩,⟨Z3430,(R Z7787 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5059 u84 84) u86 86) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5848 u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2434 107),(R Z7208 u99 99),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3690⟩,⟨⟨Z550,(R Z5260 u86 86),Z550,Z550⟩,⟨Z1752,Z6768,Z1752,Z1752⟩,⟨Z2666,(R Z7457 u108 108),Z2666,Z2666⟩,Z3881⟩,⟨⟨(R Z780 u14 14),(R Z5411 u90 90),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1942,(R Z6880 u108 108),Z1942,Z1942⟩,⟨(R u57 Z3020 57),(R Z7601 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4252 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4391 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),(R (R (R Z5563 u56 56) u93 93) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1997 7),Z6905,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3233 u64 64),(R (R Z7645 u28 28) u99 99),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4751 u84 84) u86 86),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1102 u30 30),Z5736,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2255,Z7084,Z2255,Z2255⟩,⟨Z3510,(R Z7843 u108 108),Z3510,Z3510⟩⟩,⟨⟨Z386,(R Z5127 u84 84),Z386,Z386⟩,⟨(R Z1469 u30 30),Z6307,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z7273 u99 99),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3756⟩,⟨⟨(R Z596 u108 108),(R Z5301 u86 86),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1820,Z6804,Z1820,Z1820⟩,⟨Z2723,Z7510,Z2723,Z2723⟩,Z4028⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4486,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R Z5601 u96 96),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z2061,(R Z6955 u108 108),Z2061,Z2061⟩,⟨Z3337,(R Z7719 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R Z296 u86 86),(R Z4792 u90 90),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u71 Z1167 71),(R (R Z5771 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2316,(R Z7128 u28 28),Z2316,Z2316⟩,Z3569⟩,⟨⟨Z444,(R (R (R Z5180 u56 56) u84 84) u120 120),Z444,Z444⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6731,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2582,Z7335,Z2582,Z2582⟩,Z3800⟩,⟨⟨(R u94 (R u78 Z695 78) 94),(R Z5356 u90 90),(R u94 (R u78 Z695 78) 94),(R u94 (R u78 Z695 78) 94)⟩,⟨Z1838,Z6833,Z1838,Z1838⟩,⟨(R Z2850 u56 56),(R Z7535 u108 108),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4562,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z966 u84 84),Z5656,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2115 121),(R Z6992 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3386,(R (R Z7752 u28 28) u99 99),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4865 u56 56) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R (R Z1230 u84 84) u86 86) u96 96) u120 120),(R (R Z5825 u56 56) u120 120),(R (R (R (R Z1230 u84 84) u86 86) u96 96) u120 120),(R (R (R (R Z1230 u84 84) u86 86) u96 96) u120 120)⟩,⟨(R u62 Z2362 62),(R Z7169 u108 108),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3641⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R (R (R Z5231 u86 86) u93 93) u117 117),(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨Z1729,Z6751,Z1729,Z1729⟩,⟨Z2623,Z7406,Z2623,Z2623⟩,Z3863⟩,⟨⟨(R u71 Z740 71),(R Z5380 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1919,Z6858,Z1919,Z1919⟩,⟨(R u57 Z2946 57),(R Z7584 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4203 u86 86) u96 96)⟩⟩,⟨⟨⟨Z141,(R (R Z4684 u56 56) u120 120),Z141,Z141⟩,⟨Z1044,Z5709,Z1044,Z1044⟩,⟨Z2161,Z7039,Z2161,Z2161⟩,⟨Z3443,(R Z7801 u99 99),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5069 u84 84) u86 86) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u91 Z1368 91),Z5852,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u107 Z2444 107),(R Z7217 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3707⟩,⟨⟨Z557,(R Z5267 u86 86),Z557,Z557⟩,⟨Z1756,Z6779,Z1756,Z1756⟩,⟨Z2675,(R Z7468 u99 99),Z2675,Z2675⟩,Z3886⟩,⟨⟨(R u78 Z788 78),(R (R (R Z5416 u56 56) u90 90) u120 120),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1957,Z6886,Z1957,Z1957⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7612 u99 99),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R Z4268 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4408 u93 93) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5574 u56 56) u93 93) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2018 71),Z6919,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z7689 u28 28),(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4762 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1137 7),Z5746,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2259,Z7090,Z2259,Z2259⟩,Z3519⟩,⟨⟨(R u1 Z395 1),(R (R Z5134 u84 84) u117 117),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1553,(R Z6435 u108 108),Z1553,Z1553⟩,⟨(R u57 Z2512 57),(R Z7283 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3762⟩,⟨⟨(R Z621 u14 14),(R (R Z5308 u86 86) u117 117),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1824,Z6810,Z1824,Z1824⟩,⟨Z2744,(R Z7515 u99 99),Z2744,Z2744⟩,(R (R Z4039 u56 56) u120 120)⟩⟩,⟨⟨⟨Z35,(R (R Z4504 u56 56) u120 120),Z35,Z35⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z5629 u56 56) u96 96) u120 120),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨Z2074,Z6970,Z2074,Z2074⟩,⟨Z3353,(R Z7729 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z306 7),(R Z4819 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1174 71),(R (R Z5780 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2334,(R Z7145 u99 99),Z2334,Z2334⟩,Z3593⟩,⟨⟨Z464,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),Z464,Z464⟩,⟨(R u1 Z1672 1),Z6735,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2589,Z7345,Z2589,Z2589⟩,Z3818⟩,⟨⟨(R u7 Z710 7),(R Z5362 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1860,Z6837,Z1860,Z1860⟩,⟨(R (R Z2873 u117 117) u120 120),(R (R Z7548 u99 99) u108 108),(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4582,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z976,Z5665,Z976,Z976⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7005 u108 108),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3413,(R (R Z7764 u28 28) u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4886 u56 56) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R (R Z1234 u84 84) u86 86) u96 96) u120 120),(R Z5834 u117 117),(R (R (R (R Z1234 u84 84) u86 86) u96 96) u120 120),(R (R (R (R Z1234 u84 84) u86 86) u96 96) u120 120)⟩,⟨Z2411,Z7189,Z2411,Z2411⟩,Z3647⟩,⟨⟨(R u91 Z525 91),(R (R Z5245 u86 86) u96 96),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1736,(R Z6757 u99 99),Z1736,Z1736⟩,⟨Z2635,(R Z7416 u99 99),Z2635,Z2635⟩,Z3873⟩,⟨⟨(R u71 Z748 71),(R Z5397 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1923 u117 117),(R Z6864 u99 99),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2962 121),(R Z7589 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4227 u86 86)⟩⟩,⟨⟨⟨Z163,(R (R Z4699 u56 56) u120 120),Z163,Z163⟩,⟨(R (R Z1072 u86 86) u117 117),(R (R Z5714 u56 56) u120 120),(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z7049 u108 108),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨Z3470,(R (R Z7819 u99 99) u108 108),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5075 u84 84) u90 90) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u91 Z1373 91),(R (R Z5860 u56 56) u120 120),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2459,Z7227,Z2459,Z2459⟩,Z3715⟩,⟨⟨(R Z569 u28 28),(R Z5275 u86 86),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1760,(R Z6786 u99 99),Z1760,Z1760⟩,⟨Z2686,(R Z7479 u108 108),Z2686,Z2686⟩,(R (R Z3963 u56 56) u120 120)⟩,⟨⟨(R u78 Z799 78),(R Z5525 u93 93),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6890,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),Z7621,(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128)⟩,(R Z4296 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4416 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z864,(R (R Z5583 u93 93) u117 117),Z864,Z864⟩,⟨Z2035,Z6926,Z2035,Z2035⟩,⟨Z3318,Z7697,Z3318,Z3318⟩⟩,⟨⟨Z247,(R Z4773 u86 86),Z247,Z247⟩,⟨(R u7 Z1145 7),(R (R Z5750 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2263 u43 43),Z7098,(R Z2263 u43 43),(R Z2263 u43 43)⟩,Z3545⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1574 u27 27),Z6714,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u121 Z2541 121),Z7301,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3776⟩,⟨⟨(R u78 Z680 78),(R Z5312 u86 86),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1828,Z6815,Z1828,Z1828⟩,⟨(R u62 Z2789 62),Z7519,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R (R Z4124 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4528,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z940,(R (R (R Z5640 u56 56) u96 96) u120 120),Z940,Z940⟩,⟨(R Z2080 u120 120),(R Z6978 u108 108),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3372,(R Z7736 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z314 7),(R Z4831 u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1184,(R (R Z5786 u56 56) u120 120),Z1184,Z1184⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7153 u99 99),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3615⟩,⟨⟨(R u78 Z477 78),(R (R Z5197 u86 86) u90 90),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u65 Z1703 65),(R Z6741 u99 99),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z7360 u28 28),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3830⟩,⟨⟨(R u7 Z719 7),(R (R Z5369 u90 90) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z6843 u28 28),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R Z2877 u117 117),Z7560,(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R (R (R Z4179 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨Z88,(R Z4636 u117 117),Z88,Z88⟩,⟨Z983,(R (R Z5690 u56 56) u120 120),Z983,Z983⟩,⟨Z2136,(R (R Z7018 u99 99) u108 108),Z2136,Z2136⟩,⟨Z3424,Z7771,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z331 71),Z4897,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1245 57),Z5842,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 Z2428 107),Z7200,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3661⟩,⟨⟨(R u107 (R u91 Z538 91) 107),(R (R (R Z5255 u56 56) u86 86) u120 120),(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨Z1744,Z6762,Z1744,Z1744⟩,⟨(R (R Z2660 u99 99) u123 123),(R Z7437 u99 99),(R (R Z2660 u99 99) u123 123),(R (R Z2660 u99 99) u123 123)⟩,Z3877⟩,⟨⟨Z764,(R Z5402 u90 90),Z764,Z764⟩,⟨Z1931,(R Z6874 u108 108),Z1931,Z1931⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7593 u28 28) u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R (R Z4243 u56 56) u86 86) u120 120)⟩⟩,⟨⟨⟨Z182,(R (R (R Z4711 u56 56) u117 117) u120 120),Z182,Z182⟩,⟨Z1077,Z5727,Z1077,Z1077⟩,⟨(R u107 Z2228 107),Z7069,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3489,(R Z7825 u99 99),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5087 u84 84) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1384 91),(R (R Z5866 u56 56) u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2475 u64 64),(R Z7244 u108 108),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3732⟩,⟨⟨Z577,(R Z5292 u86 86),Z577,Z577⟩,⟨Z1764,Z6794,Z1764,Z1764⟩,⟨Z2695,(R Z7494 u99 99),Z2695,Z2695⟩,(R Z3986 u90 90)⟩,⟨⟨(R u1 Z814 1),(R Z5537 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1984 7),(R Z6894 u99 99),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7626,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4306 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27166 ok27166)
