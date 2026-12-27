import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s27333 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123155503644696) (lf 90117) (lf 90117)) (node (lf 90067113590792198824411146) (lf 1144014369366392884) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1745097) (lf 1130512370872401982) (lf 1745097) (lf 1745097)) (lf 3162391)) (node (node (lf 900803497552822404) (lf 13690830900) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 105015911211163) (lf 8412697184591615311930) (lf 105015911211163) (lf 105015911211163)) (node (lf 1585320401457348688) (lf 765686708812726280) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3391829)) (node (node (lf 100615985504407) (lf 126459138850916) (lf 100615985504407) (lf 100615985504407)) (node (lf 117111747289221) (lf 137999045009434) (lf 117111747289221) (lf 117111747289221)) (node (lf 129207851638955) (lf 720657309608706068) (lf 129207851638955) (lf 129207851638955)) (lf 981868290710913048)) (node (node (lf 14966841503) (lf 1026940568519524392) (lf 14966841503) (lf 14966841503)) (node (lf 51132458639373) (lf 1130491477735243802) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577781943) (lf 891800692518862880) (lf 16577781943) (lf 16577781943)) (lf 100064618266676))) (node (node (node (lf 1597573) (lf 1026904284635496472) (lf 1597573) (lf 1597573)) (node (lf 3154468903) (lf 1053965465221333044) (lf 3154468903) (lf 3154468903)) (node (lf 104576584816600607743361050) (lf 138002265931850) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3227943)) (node (node (lf 112159649513604) (lf 126456051843126) (lf 112159649513604) (lf 112159649513604)) (node (lf 12819325087) (lf 9371900862525073948744) (lf 12819325087) (lf 12819325087)) (node (lf 15504007363) (lf 891787499989942280) (lf 15504007363) (lf 15504007363)) (lf 3457381)) (node (node (lf 88520954929289) (lf 123151745122344) (lf 88520954929289) (lf 88520954929289)) (node (lf 15503794375) (lf 1130512367248523272) (lf 15503794375) (lf 15503794375)) (node (lf 139653682086094) (lf 8191210134026410508308) (lf 139653682086094) (lf 139653682086094)) (lf 12214951990)) (node (node (lf 11208532131) (lf 119852807651372) (lf 11208532131) (lf 11208532131)) (node (lf 6375989319) (lf 138001058627616) (lf 6375989319) (lf 6375989319)) (node (lf 2056411) (lf 90166933454884) (lf 2056411) (lf 2056411)) (lf 1026920779927552054))) (node (node (node (lf 4630585349) (lf 9150638986443679940632) (lf 4630585349) (lf 4630585349)) (node (lf 1499191) (lf 7822320307239519846454) (lf 1499191) (lf 1499191)) (node (lf 6241869909) (lf 7305577260705321746440) (lf 6241869909) (lf 6241869909)) (lf 3522869)) (node (node (lf 5435957261) (lf 119860189937736) (lf 5435957261) (lf 5435957261)) (node (lf 12685090977) (lf 9371927886321861476428) (lf 12685090977) (lf 12685090977)) (node (lf 134155788124324) (lf 7453151215494289850380) (lf 134155788124324) (lf 134155788124324)) (lf 3424633)) (node (node (lf 50031738707987) (lf 981884780365135912) (lf 50031738707987) (lf 50031738707987)) (node (lf 13490512069) (lf 137998105182220) (lf 13490512069) (lf 13490512069)) (node (lf 2007219) (lf 7305631311597431685142) (lf 2007219) (lf 2007219)) (lf 15436177510)) (node (node (lf 55528894341157) (lf 981886979388424236) (lf 55528894341157) (lf 55528894341157)) (node (lf 1745107) (lf 134701180911652) (lf 1745107) (lf 1745107)) (node (lf 17114587327) (lf 101166479114282) (lf 17114587327) (lf 17114587327)) (lf 954873081225707592))) (node (node (node (lf 319495) (lf 426028) (lf 319495) (lf 319495)) (node (lf 9076653869361651925158) (lf 8634085132875273601078) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825364451407) (lf 7231844327605877866504) (lf 69825364451407) (lf 69825364451407)) (lf 3342661)) (node (node (lf 14161240211) (lf 123159530176596) (lf 14161240211) (lf 14161240211)) (node (lf 46734412161093) (lf 8412724223781565628506) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500755017) (lf 909804097522712588) (lf 66527500755017) (lf 66527500755017)) (lf 3408255)) (node (node (lf 6375612447) (lf 1026930672914726952) (lf 6375612447) (lf 6375612447)) (node (lf 120410282221763) (lf 137998642249748) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007269) (lf 999881587628425238) (lf 2007269) (lf 2007269)) (lf 112159514787880)) (node (node (lf 88859811120685952419553286) (lf 1144030862041055276) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 117112149942421) (lf 138001058709546) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227913) (lf 891820483728162884) (lf 3227913) (lf 3227913)) (lf 1144034161448697946)))) (node (node (node (node (lf 548871) (lf 136349643374616) (lf 548871) (lf 548871)) (node (lf 102266058326154) (lf 1116994970222805044) (lf 102266058326154) (lf 102266058326154)) (node (lf 2040033) (lf 134702925938750) (lf 2040033) (lf 2040033)) (lf 3293463)) (node (node (lf 106507) (lf 15301640244) (lf 106507) (lf 106507)) (node (lf 9224227824150619963546) (lf 9371999934020294885434) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101321377) (lf 101164197216264) (lf 15101321377) (lf 15101321377)) (lf 3539285)) (node (node (lf 12282159251) (lf 136354877866086) (lf 12282159251) (lf 12282159251)) (node (lf 7822338331541218279556) (lf 1103464381204840456) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315742765) (lf 828752501322055700) (lf 7315742765) (lf 7315742765)) (lf 1053925882802143243)) (node (node (lf 1297054836638023696) (lf 1035951066443415592) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 121509793800333) (lf 138001058578458) (lf 121509793800333) (lf 121509793800333)) (node (lf 1693419988264583272) (lf 828753601907441700) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 119852807651339))) (node (node (node (lf 1597575) (lf 8633895965198249279512) (lf 1597575) (lf 1597575)) (node (lf 3691421747) (lf 1144039658134208564) (lf 3691421747) (lf 3691421747)) (node (lf 121510733373595) (lf 16442523728) (lf 121510733373595) (lf 121510733373595)) (lf 3162411)) (node (node (lf 385035) (lf 109963645616186) (lf 385035) (lf 385035)) (node (lf 17114325151) (lf 9150611991234194735176) (lf 17114325151) (lf 17114325151)) (node (lf 8634112179769926238370) (lf 74773770665992) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3309929)) (node (node (lf 12416393367) (lf 139646432804904) (lf 12416393367) (lf 12416393367)) (node (lf 1646665) (lf 134699302060040) (lf 1646665) (lf 1646665)) (node (lf 974899) (lf 891794095449096212) (lf 974899) (lf 974899)) (lf 13422911560)) (node (node (lf 11476983971) (lf 128649974415404) (lf 11476983971) (lf 11476983971)) (node (lf 14966972615) (lf 137999447359520) (lf 14966972615) (lf 14966972615)) (node (lf 893021) (lf 882806693175001126) (lf 893021) (lf 893021)) (lf 918836587893719098))) (node (node (node (lf 10000343173) (lf 12214255656) (lf 10000343173) (lf 10000343173)) (node (lf 101717107957927) (lf 8043699250522946633782) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241820749) (lf 666607518621007880) (lf 6241820749) (lf 6241820749)) (lf 3522871)) (node (node (lf 1204243) (lf 128656283091016) (lf 1204243) (lf 1204243)) (node (lf 1597507) (lf 9371972922318135263308) (lf 1597507) (lf 1597507)) (node (lf 13208400238713586335782) (lf 5682272791614206427148) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3539321)) (node (node (lf 85232590957989897410068490) (lf 1144014369366392872) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 110514207752328) (lf 1130491477332590612) (lf 110514207752328) (lf 110514207752328)) (node (lf 2056419) (lf 828752501456273430) (lf 2056419) (lf 2056419)) (lf 16643981323)) (node (node (lf 125355399856260) (lf 918844280247222316) (lf 125355399856260) (lf 125355399856260)) (node (lf 1728707) (lf 90168208719908) (lf 1728707) (lf 1728707)) (node (lf 3219847) (lf 104465953521726) (lf 3219847) (lf 3219847)) (lf 1035937874518523976))) (node (node (node (lf 1368199) (lf 13690830892) (lf 1368199) (lf 1368199)) (node (lf 9076653868811560468630) (lf 9371981917422762115126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025195679) (lf 720650714149552136) (lf 123710025195679) (lf 123710025195679)) (lf 3260743)) (node (node (lf 10182981044251920580612) (lf 136353669906516) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 97926090784102505085681668) (lf 9371972930014716657754) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500738601) (lf 6124994653782087483412) (lf 66527500738601) (lf 66527500738601)) (lf 83571943604235)) (node (node (lf 4228112407) (lf 954875276826345512) (lf 4228112407) (lf 4228112407)) (node (lf 8634004080183119200394) (lf 1103472078725873686) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8121147495) (lf 738675008263716890) (lf 8121147495) (lf 8121147495)) (lf 125353654517800)) (node (node (lf 126455045701766) (lf 1144037459110920236) (lf 126455045701766) (lf 126455045701766)) (node (lf 1827027) (lf 1130514568553513002) (lf 1827027) (lf 1827027)) (node (lf 3178765) (lf 108858631127110) (lf 3178765) (lf 3178765)) (lf 1053968765970890854)))) (node (node (node (node (lf 286739) (lf 900803493189976088) (lf 286739) (lf 286739)) (node (lf 1053944578863022218) (lf 1026932871938015284) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 2039961) (lf 138001863278660) (lf 2039961) (lf 2039961)) (lf 3244315)) (node (node (lf 1155211) (lf 17046683700) (lf 1155211) (lf 1155211)) (node (lf 1564735) (lf 8265060189303468556360) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 8191210127429340741640) (lf 6913040483) (lf 6913040483)) (lf 3318163)) (node (node (lf 18143619768341) (lf 139654620758136) (lf 18143619768341) (lf 18143619768341)) (node (lf 8412670172896167501956) (lf 1130491476527284232) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1925351) (lf 6272640663966070390804) (lf 1925351) (lf 1925351)) (lf 1138728)) (node (node (lf 123705863954585) (lf 1053968763756265512) (lf 123705863954585) (lf 123705863954585)) (node (lf 990904631520952460) (lf 1130514567479771162) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 136905708437688) (lf 7010528450110397169700) (lf 136905708437688) (lf 136905708437688)) (lf 136348770959412))) (node (node (node (lf 1335443) (lf 8633913979596758794264) (lf 1335443) (lf 1335443)) (node (lf 12282388643) (lf 1144050653250650164) (lf 12282388643) (lf 12282388643)) (node (lf 120410684874907) (lf 630578719991365640) (lf 120410684874907) (lf 120410684874907)) (lf 3440941)) (node (node (lf 1302667) (lf 123157785346106) (lf 1302667) (lf 1302667)) (node (lf 1144019321196298398) (lf 8043735291414593568844) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 107598678076773038304280612) (lf 5903624713299868942348) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3457387)) (node (node (lf 12416393365) (lf 112155286732840) (lf 12416393365) (lf 12416393365)) (node (lf 57729796874311) (lf 1130485979237498892) (lf 57729796874311) (lf 57729796874311)) (node (lf 811091) (lf 909808495569223700) (lf 811091) (lf 811091)) (lf 14228217940)) (node (node (lf 15235113123) (lf 918834384642424876) (lf 15235113123) (lf 15235113123)) (node (lf 53331750395977) (lf 1130494776941264932) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007261) (lf 999900283486847014) (lf 2007261) (lf 2007261)) (lf 1008908580441292858))) (node (node (node (lf 11074117765) (lf 14227767336) (lf 11074117765) (lf 11074117765)) (node (lf 135802102669479) (lf 8486457137089800208438) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305045) (lf 8191029983444245594120) (lf 15101305045) (lf 15101305045)) (lf 3473723)) (node (node (lf 10134659219) (lf 119860458373196) (lf 10134659219) (lf 10134659219)) (node (lf 13624713411) (lf 9371999943915899535436) (lf 13624713411) (lf 13624713411)) (node (lf 127008828350631) (lf 738667311682322444) (lf 127008828350631) (lf 127008828350631)) (lf 3391869)) (node (node (lf 981871590588432522) (lf 981886979388424232) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 58829979639883) (lf 1130496974890811412) (lf 58829979639883) (lf 58829979639883)) (node (lf 1859763) (lf 882806692101259286) (lf 1859763) (lf 1859763)) (lf 9328492584)) (node (node (lf 30239321546787) (lf 981896874993221676) (lf 30239321546787) (lf 30239321546787)) (node (lf 1744981) (lf 138001058676774) (lf 1744981) (lf 1744981)) (node (lf 3318163) (lf 108863999836230) (lf 3318163) (lf 3318163)) (lf 1008918476045942860))) (node (node (node (lf 40133852274697) (lf 15301640236) (lf 40133852274697) (lf 40133852274697)) (node (lf 16711622809) (lf 8412616119798322495546) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862815) (lf 8191093033839028895752) (lf 140202833862815) (lf 140202833862815)) (lf 3195211)) (node (node (lf 954846693886673028) (lf 128657491050586) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 117111747289283) (lf 8634103170363527299168) (lf 117111747289283) (lf 117111747289283)) (node (lf 1925227) (lf 675621313334919188) (lf 1925227) (lf 1925227)) (lf 10201686040)) (node (node (lf 10805829783) (lf 1035940071326973992) (lf 10805829783) (lf 10805829783)) (node (lf 1679437) (lf 138001058545686) (lf 1679437) (lf 1679437)) (node (lf 7986798647) (lf 891797395594592282) (lf 7986798647) (lf 7986798647)) (lf 139646432772107)) (node (node (lf 57727112241189) (lf 1144039658134208556) (lf 57727112241189) (lf 57727112241189)) (node (lf 2023647) (lf 138001461477438) (lf 2023647) (lf 2023647)) (lf 3326221) (lf 10200875032)))) (node (node (node (node (lf 1106053) (lf 837753097467297816) (lf 1106053) (lf 1106053)) (node (lf 1351104630041640972) (lf 1117009263874179124) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1117015867118911640) (lf 138001997496390) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3211553)) (node (node (lf 1155085) (lf 116560447045686) (lf 1155085) (lf 1155085)) (node (lf 69823216705567) (lf 8265096218100487585864) (lf 69823216705567) (lf 69823216705567)) (node (lf 15772459235) (lf 882780300735184904) (lf 15772459235) (lf 15772459235)) (lf 3514795)) (node (node (lf 10330320810210796666888) (lf 109955994976296) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12027736542807803314182) (lf 134702523547656) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892559) (lf 828755799856988180) (lf 1892559) (lf 1892559)) (lf 1105972)) (node (node (lf 1335331) (lf 102258474123308) (lf 1335331) (lf 1335331)) (node (lf 5436465223) (lf 1103472079396962336) (lf 5436465223) (lf 5436465223)) (node (lf 1007707) (lf 855774096133701668) (lf 1007707) (lf 1007707)) (lf 918834388870463542))) (node (node (node (lf 1089541) (lf 8634058094784834912280) (lf 1089541) (lf 1089541)) (node (lf 1387172460461703204) (lf 8264979114614571089974) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 9224362949183415074970) (lf 6124985639985762959368) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3391797)) (node (node (lf 1695903) (lf 136351925076026) (lf 1695903) (lf 1695903)) (node (lf 1564857) (lf 8634031101774372962380) (lf 1564857) (lf 1564857)) (node (lf 125909316706469) (lf 828743704692031500) (lf 125909316706469) (lf 125909316706469)) (lf 3359091)) (node (node (lf 12416393353) (lf 126450682724392) (lf 12416393353) (lf 12416393353)) (node (lf 44535120437257) (lf 1130496974353940492) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023669) (lf 6051225692985136201750) (lf 2023669) (lf 2023669)) (lf 15301927012)) (node (node (lf 29140078370853) (lf 1116992771199516716) (lf 29140078370853) (lf 29140078370853)) (node (lf 12396644407632502292496) (lf 138001058660388) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2089087) (lf 91266445082662) (lf 2089087) (lf 2089087)) (lf 1116994971498381370))) (node (node (node (lf 13221798021) (lf 15435874344) (lf 13221798021) (lf 13221798021)) (node (lf 135802505322663) (lf 8265123229802647207990) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826911) (lf 693629116385280008) (lf 1826911) (lf 1826911)) (lf 3350935)) (node (node (lf 10403111059) (lf 128656551526476) (lf 10403111059) (lf 10403111059)) (node (lf 14161600707) (lf 9150611997831264501844) (lf 14161600707) (lf 14161600707)) (node (lf 1108012517094375590) (lf 101164465651724) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3506557)) (node (node (lf 1302559) (lf 1116994970222805032) (lf 1302559) (lf 1302559)) (node (lf 99740291233317385788735498) (lf 1130512368053829652) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 958565) (lf 891795194960723990) (lf 958565) (lf 958565)) (lf 100064886702120)) (node (node (lf 56628540203047) (lf 1117004865827602476) (lf 56628540203047) (lf 56628540203047)) (node (lf 12544308438262509879316) (lf 137999850012710) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3547567) (lf 122058139566174) (lf 3547567) (lf 3547567)) (lf 1035944471588290644))) (node (node (node (lf 79791760605864921497911300) (lf 17046683692) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11585104751532957909034) (lf 8412634134196832010298) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 17114587295) (lf 747672310303211528) (lf 17114587295) (lf 17114587295)) (lf 3178833)) (node (node (lf 84022336846697872777953286) (lf 126458870415456) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 125907840344261) (lf 9150639028225121796196) (lf 125907840344261) (lf 125907840344261)) (node (lf 109412288167125515646877738) (lf 6125039689778361270292) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 819738704125280280)) (node (node (lf 12819095707) (lf 1035944469373550632) (lf 12819095707) (lf 12819095707)) (node (lf 51132727140421) (lf 137998776270870) (lf 51132727140421) (lf 51132727140421)) (node (lf 16712130743) (lf 828753601639006240) (lf 16712130743) (lf 16712130743)) (lf 125353654517804)) (node (node (lf 1333122667058085896) (lf 1144042956669141036) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 2023575) (lf 138003608961118) (lf 2023575) (lf 2023575)) (lf 3260687) (lf 102264782405656))))) (node (node (node (node (node (lf 155653) (lf 125354526933016) (lf 155653) (lf 155653)) (node (lf 90068884478223274941366282) (lf 981886979388424244) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 2040021) (lf 1130514569895690302) (lf 2040021) (lf 2040021)) (lf 3211543)) (node (node (lf 109960357789828) (lf 14227767348) (lf 109960357789828) (lf 109960357789828)) (node (lf 102816351084699) (lf 9371927876426256826426) (lf 102816351084699) (lf 102816351084699)) (node (lf 1585320401457348640) (lf 855785093397463048) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3424597)) (node (node (lf 10671562903) (lf 128658162139236) (lf 10671562903) (lf 10671562903)) (node (lf 125907840311429) (lf 138001460928574) (lf 125907840311429) (lf 125907840311429)) (node (lf 1126029114627145898) (lf 8191075026037589147668) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 1008889888475185176)) (node (node (lf 8191210140627843104918) (lf 1053962166686400552) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 100344827939107644646129676) (lf 1130493676758532122) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2023607) (lf 891800694129475616) (lf 2023607) (lf 2023607)) (lf 100064886702132))) (node (node (node (lf 1138823) (lf 1053925882802372632) (lf 1138823) (lf 1138823)) (node (lf 4228243499) (lf 1035953265466703924) (lf 4228243499) (lf 4228243499)) (node (lf 122610379350219) (lf 1130525565817438282) (lf 122610379350219) (lf 122610379350219)) (lf 3260711)) (node (node (lf 13691363466) (lf 128655075131446) (lf 13691363466) (lf 13691363466)) (node (lf 17114325179) (lf 8634058121173113978952) (lf 17114325179) (lf 17114325179)) (node (lf 15504007331) (lf 909801896888844296) (lf 15504007331) (lf 15504007331)) (lf 3506533)) (node (node (lf 10805780631) (lf 125351036813352) (lf 10805780631) (lf 10805780631)) (node (lf 15503777987) (lf 1130514566271811592) (lf 15503777987) (lf 15503777987)) (node (lf 1007735) (lf 855765300040679444) (lf 1007735) (lf 1007735)) (lf 12482723851)) (node (node (lf 11476967587) (lf 123151745187884) (lf 11476967587) (lf 11476967587)) (node (lf 13893198023) (lf 1130507970812559392) (lf 13893198023) (lf 13893198023)) (node (lf 2056379) (lf 999889284209819684) (lf 2056379) (lf 2056379)) (lf 1035927978913873974))) (node (node (node (lf 1409392645) (lf 9371999915328597213208) (lf 1409392645) (lf 1409392645)) (node (lf 34638307581975) (lf 8265042165009354391606) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241869901) (lf 7453151213295266594824) (lf 6241869901) (lf 6241869901)) (lf 3359031)) (node (node (lf 2214731785) (lf 123158724870216) (lf 2214731785) (lf 2214731785)) (node (lf 1548449) (lf 8486529206778466173004) (lf 1548449) (lf 1548449)) (node (lf 1892455) (lf 666609716033650700) (lf 1892455) (lf 1892455)) (lf 3449251)) (node (node (lf 10404224882845061103626) (lf 1008906378532012072) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 110514274869385) (lf 1130525561656688652) (lf 110514274869385) (lf 110514274869385)) (node (lf 2056439) (lf 720658409120333846) (lf 2056439) (lf 2056439)) (lf 15704342539)) (node (node (lf 11074289796) (lf 1026922976333217836) (lf 11074289796) (lf 11074289796)) (node (lf 14698586323) (lf 137999715794980) (lf 14698586323) (lf 14698586323)) (node (lf 1148555360443547838) (lf 909820590197129258) (lf 1148555360443547838) (lf 1148555360443547838)) (lf 981894678989979720))) (node (node (node (lf 581639) (lf 12214255660) (lf 581639) (lf 581639)) (node (lf 9076653869361651925142) (lf 8486529194683838267446) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12913153249393756454942) (lf 7305631303900850290696) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3162439)) (node (node (lf 7748434236364146507923) (lf 125358553464916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 55530505183301) (lf 8634085152666482901082) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500754985) (lf 76972793921548) (lf 66527500754985) (lf 66527500754985)) (lf 3441023)) (node (node (lf 2080595991) (lf 1035937872303685672) (lf 2080595991) (lf 2080595991)) (node (lf 129207314784459) (lf 1130488178931875862) (lf 129207314784459) (lf 129207314784459)) (node (lf 2007253) (lf 7010483408616565243930) (lf 2007253) (lf 2007253)) (lf 116557292929064)) (node (node (lf 88859811120685952352403462) (lf 1026940568519524396) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14832804037) (lf 1130507971483648042) (lf 14832804037) (lf 14832804037)) (node (lf 3260681) (lf 891820485338775620) (lf 3260681) (lf 3260681)) (lf 1035953267949748324)))) (node (node (node (node (lf 155659) (lf 139648178307096) (lf 155659) (lf 155659)) (node (lf 128654337392778) (lf 954873077803057204) (lf 128654337392778) (lf 128654337392778)) (node (lf 1843353) (lf 138001460822078) (lf 1843353) (lf 1843353)) (lf 3326231)) (node (node (lf 221195) (lf 15435874356) (lf 221195) (lf 221195)) (node (lf 9224218816401005428890) (lf 9372062984415078187066) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101304993) (lf 101164197412872) (lf 15101304993) (lf 15101304993)) (lf 3391835)) (node (node (lf 12282224791) (lf 139653412798566) (lf 12282224791) (lf 12282224791)) (node (lf 8412634141899923931268) (lf 1130485978969063432) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693645) (lf 7231862348601457147924) (lf 7315693645) (lf 7315693645)) (lf 1116976279532273688)) (node (node (lf 10625756950164884619280) (lf 1035953265466703912) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 120960038027460) (lf 1130507970409906202) (lf 120960038027460) (lf 120960038027460)) (node (lf 206716307161204) (lf 747687703466000420) (lf 206716307161204) (lf 206716307161204)) (lf 119856096297012))) (node (node (node (lf 1204363) (lf 9150404799263056248856) (lf 1204363) (lf 1204363)) (node (lf 3959857203) (lf 1144040757645852724) (lf 3959857203) (lf 3959857203)) (node (lf 122610245066955) (lf 16845176912) (lf 122610245066955) (lf 122610245066955)) (lf 3195179)) (node (node (lf 385031) (lf 112162668904506) (lf 385031) (lf 385031)) (node (lf 105015911309471) (lf 9150620998433449492552) (lf 105015911309471) (lf 105015911309471)) (node (lf 1876069) (lf 999873891047030792) (lf 1876069) (lf 1876069)) (lf 3359083)) (node (node (lf 10805780629) (lf 100059182432296) (lf 10805780629) (lf 10805780629)) (node (lf 44535120453701) (lf 137997836943368) (lf 44535120453701) (lf 44535120453701)) (node (lf 1007715) (lf 8191246162823429537812) (lf 1007715) (lf 1007715)) (lf 13691347020)) (node (node (lf 12013854883) (lf 136347495333932) (lf 12013854883) (lf 12013854883)) (node (lf 1695943) (lf 1130525562998865952) (lf 1695943) (lf 1695943)) (node (lf 1711434936395595868) (lf 891813892429758502) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 981886982408585274))) (node (node (node (lf 11074084997) (lf 12482723880) (lf 11074084997) (lf 11074084997)) (node (lf 105015777091751) (lf 8412634131997808754742) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305051) (lf 828744803935240200) (lf 15101305051) (lf 15101305051)) (lf 3359035)) (node (node (lf 1543675923) (lf 136352864600136) (lf 1543675923) (lf 1543675923)) (node (lf 4765294659) (lf 8634112166567665778764) (lf 4765294659) (lf 4765294659)) (node (lf 108203214755541699262988326) (lf 6125012663782550487052) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3187075)) (node (node (lf 120409073901723) (lf 900822184887795752) (lf 120409073901723) (lf 120409073901723)) (node (lf 1663051) (lf 1103472078591655956) (lf 1663051) (lf 1663051)) (node (lf 2056403) (lf 738672809240461334) (lf 2056403) (lf 2056403)) (lf 16644137080)) (node (node (lf 125355399856260) (lf 954873077803057196) (lf 125355399856260) (lf 125355399856260)) (node (lf 1728659) (lf 137999715991588) (lf 1728659) (lf 1728659)) (node (lf 3227907) (lf 891820490707484740) (lf 3227907) (lf 3227907)) (lf 1117002667811340360))) (node (node (node (lf 1630343) (lf 14227767340) (lf 1630343) (lf 1630343)) (node (lf 12416639129) (lf 9371999931821271629878) (lf 12416639129) (lf 12416639129)) (node (lf 15101321423) (lf 828752500516749320) (lf 15101321423) (lf 15101321423)) (lf 3293511)) (node (node (lf 83572884127876) (lf 139652204838996) (lf 83572884127876) (lf 83572884127876)) (node (lf 97926681079912863791333380) (lf 9150639022727563657306) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731139051561) (lf 6272568606372032331796) (lf 57731139051561) (lf 57731139051561)) (lf 100064618266635)) (node (node (lf 6375596055) (lf 981896874993221672) (lf 6375596055) (lf 6375596055)) (node (lf 8634058124478226456714) (lf 1130493676490096662) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 8121147447) (lf 828753601236353050) (lf 8121147447) (lf 8121147447)) (lf 126452897726504)) (node (node (lf 1035927981061849222) (lf 1035953265466703916) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1728711) (lf 138000118448170) (lf 1728711) (lf 1728711)) (node (lf 3195149) (lf 999907975907491910) (lf 3195149) (lf 3195149)) (lf 1117021359509012586)))) (node (node (node (node (lf 548883) (lf 1026904284635398168) (lf 548883) (lf 548883)) (node (lf 24741897609229) (lf 1053954470104891444) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101239497) (lf 1130525565414785092) (lf 15101239497) (lf 15101239497)) (lf 3277083)) (node (node (lf 1269899) (lf 102266795671606) (lf 1269899) (lf 1269899)) (node (lf 34638576148527) (lf 8486421118188385828936) (lf 34638576148527) (lf 34638576148527)) (node (lf 7181475939) (lf 855758702970912776) (lf 7181475939) (lf 7181475939)) (lf 3342687)) (node (node (lf 13745439023113) (lf 3490021416) (lf 13745439023113) (lf 13745439023113)) (node (lf 1630279) (lf 1103472077786349576) (lf 1630279) (lf 1630279)) (node (lf 2089195) (lf 828753600833699860) (lf 2089195) (lf 2089195)) (lf 1105964)) (node (node (lf 15100813471) (lf 1117019159478976552) (lf 15100813471) (lf 15100813471)) (node (lf 120960037978252) (lf 137999044706330) (lf 120960037978252) (lf 120960037978252)) (node (lf 2056315) (lf 891813892295540772) (lf 2056315) (lf 2056315)) (lf 139646432870411))) (node (node (node (lf 1597587) (lf 8265042148516679974936) (lf 1597587) (lf 1597587)) (node (lf 12282388627) (lf 7379535399074901999670) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956933029675210) (lf 630578721601978376) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3457325)) (node (node (lf 1695883) (lf 125356808634426) (lf 1695883) (lf 1695883)) (node (lf 12819341497) (lf 8265096220299510841420) (lf 12819341497) (lf 12819341497)) (node (lf 107598678058756990325784612) (lf 6051198665889813790732) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3539307)) (node (node (lf 101715631349897) (lf 116553870114856) (lf 101715631349897) (lf 101715631349897)) (node (lf 44535120453641) (lf 1130488178260787212) (lf 44535120453641) (lf 44535120453641)) (node (lf 811059) (lf 81370840432660) (lf 811059) (lf 811059)) (lf 14630871130)) (node (node (lf 1351717) (lf 981884780365135916) (lf 1351717) (lf 1351717)) (node (lf 53331750363153) (lf 1103475378200330276) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007229) (lf 101166210678822) (lf 2007229) (lf 2007229)) (lf 1026922976333217799))) (node (node (node (lf 13221601413) (lf 14630469672) (lf 13221601413) (lf 13221601413)) (node (lf 105015642841239) (lf 8634031089679745056822) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101305037) (lf 675614717875765256) (lf 15101305037) (lf 15101305037)) (lf 3522875)) (node (node (lf 10403094675) (lf 123158993305676) (lf 10403094675) (lf 10403094675)) (node (lf 14161584323) (lf 9372062994310682837068) (lf 14161584323) (lf 14161584323)) (node (lf 16577781927) (lf 828753600296828940) (lf 16577781927) (lf 16577781927)) (lf 3416479)) (node (node (lf 981886983952621706) (lf 1008908577555300392) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 58829979607107) (lf 134702523645972) (lf 58829979607107) (lf 58829979607107)) (node (lf 1728691) (lf 101165136740374) (lf 1728691) (lf 1728691)) (lf 9060122664)) (node (node (lf 30239724216359) (lf 1026932871938015276) (lf 30239724216359) (lf 30239724216359)) (node (lf 46734814781461) (lf 1130507971215212582) (lf 46734814781461) (lf 46734814781461)) (node (lf 3350935) (lf 108864000032838) (lf 3350935) (lf 3350935)) (lf 1026932874555457612))) (node (node (node (lf 40134926082057) (lf 15435874348) (lf 40134926082057) (lf 40134926082057)) (node (lf 136351858475160) (lf 8486403096093294919738) (lf 136351858475160) (lf 136351858475160)) (node (lf 14967070927) (lf 738665112659066888) (lf 14967070927) (lf 14967070927)) (lf 3260747)) (node (node (lf 116558232961156) (lf 136354072559706) (lf 116558232961156) (lf 116558232961156)) (node (lf 125907840311491) (lf 9150639026026098540640) (lf 125907840311491) (lf 125907840311491)) (node (lf 13355992207901063921738) (lf 8191029990041315360788) (lf 13355992207901063921738) (lf 13355992207901063921738)) (lf 83571943735320)) (node (node (lf 12819112095) (lf 1053954470104891432) (lf 12819112095) (lf 12819112095)) (node (lf 44535388921925) (lf 1130507970141470742) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114800375) (lf 84669375315994) (lf 17114800375) (lf 17114800375)) (lf 102258474057735)) (node (node (lf 57727112241161) (lf 1053968763756265516) (lf 57727112241161) (lf 57727112241161)) (node (lf 1826967) (lf 138001998348358) (lf 1826967) (lf 1826967)) (lf 3162383) (lf 10200907800)))) (node (node (node (node (lf 1138821) (lf 1026904284635430936) (lf 1138821) (lf 1138821)) (node (lf 1351139264859291684) (lf 1144030862041055284) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 1794139) (lf 1130525565549002822) (lf 1794139) (lf 1794139)) (lf 3244321)) (node (node (lf 9887797105876965343236) (lf 119858981978166) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 69823216672815) (lf 8412670170690432434248) (lf 69823216672815) (lf 69823216672815)) (node (lf 15369789635) (lf 7453376393276635529224) (lf 15369789635) (lf 15369789635)) (lf 3375461)) (node (node (lf 88520954929301) (lf 112155286667304) (lf 88520954929301) (lf 88520954929301)) (node (lf 12027736546106405347334) (lf 138001058430984) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 2089167) (lf 891813891221798932) (lf 2089167) (lf 2089167)) (lf 425995)) (node (node (lf 2617548835) (lf 109955995041836) (lf 2617548835) (lf 2617548835)) (node (lf 6376005711) (lf 1130493677161185312) (lf 6376005711) (lf 6376005711)) (node (lf 1007675) (lf 882795693897973796) (lf 1007675) (lf 1007675)) (lf 954863185621057590))) (node (node (node (lf 872488965) (lf 8634085116382599184408) (lf 872488965) (lf 872488965)) (node (lf 1387172460461703188) (lf 8412553067204515938358) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 9224371956382669815962) (lf 828743704423596040) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3424565)) (node (node (lf 113260301992070) (lf 139650460008506) (lf 113260301992070) (lf 113260301992070)) (node (lf 12819308705) (lf 9150539935839179931724) (lf 12819308705) (lf 12819308705)) (node (lf 134155788370116) (lf 7010429357724455305228) (lf 134155788370116) (lf 134155788370116)) (lf 3252619)) (node (node (lf 6789122479188201341064) (lf 136347495333928) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 57729259970569) (lf 138001058463756) (lf 57729259970569) (lf 57729259970569)) (node (lf 2056437) (lf 7010456384819777716246) (lf 2056437) (lf 2056437)) (lf 15301640203)) (node (node (lf 55528357437477) (lf 1144014369366392876) (lf 55528357437477) (lf 55528357437477)) (node (lf 12396644407632502259728) (lf 1130507971080994852) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1720444884832141406) (lf 999890383721447462) (lf 1720444884832141406) (lf 1720444884832141406)) (lf 1144016568389681163))) (node (node (node (lf 1105927) (lf 15704342568) (lf 1105927) (lf 1105927)) (node (lf 135802505322647) (lf 8412697182392592056374) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825498701915) (lf 6051252706886319079432) (lf 69825498701915) (lf 69825498701915)) (lf 3547567)) (node (node (lf 12013723795) (lf 136353133035596) (lf 12013723795) (lf 12013723795)) (node (lf 14161633475) (lf 9371972926716181774420) (lf 14161633475) (lf 14161633475)) (node (lf 66527500755045) (lf 101164465848332) (lf 66527500755045) (lf 66527500755045)) (lf 3539325)) (node (node (lf 2214846491) (lf 1144016568389681192) (lf 2214846491) (lf 2214846491)) (node (lf 113813212455107) (lf 1130514567077117972) (lf 113813212455107) (lf 113813212455107)) (node (lf 958549) (lf 8191246163922941165590) (lf 958549) (lf 958549)) (lf 102258474024967)) (node (node (lf 88858040197222780681601030) (lf 1144026463994478636) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 102762974726246480931749908) (lf 1130525563401519142) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3383707) (lf 891817185193279550) (lf 3383707) (lf 3383707)) (lf 1008926172627337306))) (node (node (node (lf 79791760605869319544422404) (lf 12214255668) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11585104751532957909018) (lf 8633995063081749282874) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9371954918371161129118) (lf 8191102041038283653128) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3211601)) (node (node (lf 10256524826167014998022) (lf 128657893703776) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 125908377215173) (lf 9371999957110039068772) (lf 125908377215173) (lf 125908377215173)) (node (lf 15772442827) (lf 828750302298767380) (lf 15772442827) (lf 15772442827)) (lf 900803497418096664)) (node (node (lf 14966579355) (lf 1053958868151468072) (lf 14966579355) (lf 14966579355)) (node (lf 59928820162629) (lf 1130525562327777302) (lf 59928820162629) (lf 59928820162629)) (node (lf 2089207) (lf 747685506053357600) (lf 2089207) (lf 2089207)) (lf 126453166161964)) (node (node (lf 1400875) (lf 1026920777309929524) (lf 1400875) (lf 1400875)) (node (lf 14966907031) (lf 16443179112) (lf 14966907031) (lf 14966907031)) (lf 3293455) (lf 109961363914776))))) (node (node (node (node (node (lf 286725) (lf 126454038577176) (lf 286725) (lf 286725)) (node (lf 90068884532267569981440010) (lf 1026922976333217844) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1745049) (lf 138001460625470) (lf 1745049) (lf 1745049)) (lf 3227927)) (node (node (lf 900803497552822404) (lf 14630469684) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 9224227824150620029098) (lf 8634103149472806371386) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1585320401323032608) (lf 882806691161735176) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3473749)) (node (node (lf 12282175639) (lf 136354743648356) (lf 12282175639) (lf 12282175639)) (node (lf 125908377182341) (lf 1103463281693196296) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315742821) (lf 720657311219318804) (lf 7315742821) (lf 7315742821)) (lf 1026904286984699928)) (node (node (lf 1318945) (lf 1144034160575987752) (lf 1318945) (lf 1318945)) (node (lf 121509793849541) (lf 1130494776270176282) (lf 121509793849541) (lf 121509793849541)) (node (lf 2039929) (lf 87967910199328) (lf 2039929) (lf 2039929)) (lf 109960223064116))) (node (node (node (lf 1204359) (lf 1143997876691959832) (lf 1204359) (lf 1204359)) (node (lf 4228243495) (lf 1053967664244621364) (lf 4228243495) (lf 4228243495)) (node (lf 122610379350171) (lf 138002266128458) (lf 122610379350171) (lf 122610379350171)) (lf 3309863)) (node (node (lf 253969) (lf 136351656640566) (lf 253969) (lf 253969)) (node (lf 12819292319) (lf 8486511190180933402696) (lf 12819292319) (lf 12819292319)) (node (lf 15772442819) (lf 909801898499457032) (lf 15772442819) (lf 15772442819)) (lf 3539301)) (node (node (lf 101715094462601) (lf 126450682658856) (lf 101715094462601) (lf 101715094462601)) (node (lf 15503843527) (lf 137997836746760) (lf 15503843527) (lf 15503843527)) (node (lf 974947) (lf 7305793440084505690132) (lf 974947) (lf 974947)) (lf 12483387450)) (node (node (lf 12013838499) (lf 125351036878892) (lf 12013838499) (lf 12013838499)) (node (lf 14966972619) (lf 1130512368859136032) (lf 14966972619) (lf 14966972619)) (node (lf 1007725) (lf 828755801064947750) (lf 1007725) (lf 1007725)) (lf 1053942377423388726))) (node (node (node (lf 4630618117) (lf 360488) (lf 4630618117) (lf 4630618117)) (node (lf 11437512784544503578662) (lf 8486403093894271664182) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510321749) (lf 666607517010395144) (lf 6510321749) (lf 6510321749)) (lf 3408183)) (node (node (lf 5435957257) (lf 125357748158536) (lf 5435957257) (lf 5435957257)) (node (lf 1515681) (lf 8634103159368411021388) (lf 1515681) (lf 1515681)) (node (lf 57731273252903) (lf 8191020978444014092300) (lf 57731273252903) (lf 57731273252903)) (lf 3473785)) (node (node (lf 10404368998033136959498) (lf 1026920777309929512) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 13490512009) (lf 1130485979774369812) (lf 13490512009) (lf 13490512009)) (node (lf 2023651) (lf 720658410730946582) (lf 2023651) (lf 2023651)) (lf 15704612970)) (node (node (lf 15302172834) (lf 1053944574500093996) (lf 15302172834) (lf 15302172834)) (node (lf 14295916739) (lf 1130525563267301412) (lf 14295916739) (lf 14295916739)) (node (lf 3187075) (lf 104465953325118) (lf 3187075) (lf 3187075)) (lf 1008916277022687304))) (node (node (node (lf 1122439) (lf 12482723884) (lf 1122439) (lf 1122439)) (node (lf 9076626847213796245654) (lf 8634103147273783115830) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321435) (lf 720650712538939400) (lf 15101321435) (lf 15101321435)) (lf 3211591)) (node (node (lf 1220629) (lf 126458065109076) (lf 1220629) (lf 1220629)) (node (lf 55531042054213) (lf 9371954915616207143002) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273269289) (lf 5682272796012252938260) (lf 57731273269289) (lf 57731273269289)) (lf 3473791)) (node (node (lf 4228112411) (lf 1117002666804314152) (lf 4228112411) (lf 4228112411)) (node (lf 129207314800843) (lf 1103469879702585366) (lf 129207314800843) (lf 129207314800843)) (node (lf 2023543) (lf 6125057707475405668378) (lf 2023543) (lf 2023543)) (lf 119856096297000)) (node (node (lf 127005875298467) (lf 1053962166686400556) (lf 127005875298467) (lf 127005875298467)) (node (lf 14295802005) (lf 1130511270018580522) (lf 14295802005) (lf 14295802005)) (node (lf 3293449) (lf 107759119499332) (lf 3293449) (lf 3293449)) (lf 1117018061242564708)))) (node (node (node (node (lf 286731) (lf 83565836828696) (lf 286731) (lf 286731)) (node (lf 128655344099466) (lf 981894675969933364) (lf 128655344099466) (lf 128655344099466)) (node (lf 2040009) (lf 1130512371275055172) (lf 2040009) (lf 2040009)) (lf 3490073)) (node (node (lf 352267) (lf 15704342580) (lf 352267) (lf 352267)) (node (lf 9224227823600260169882) (lf 7822338331533634011208) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709958095008) (lf 7305766411889671651336) (lf 123709958095008) (lf 123709958095008)) (lf 3211615)) (node (node (lf 6715326495144419672198) (lf 136355146301546) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8412670170696942895236) (lf 1130488177992351752) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693613) (lf 738671708118220820) (lf 7315693613) (lf 7315693613)) (lf 1143997877296545816)) (node (node (lf 10625756950164884619280) (lf 1117018059967332392) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 112713499443340) (lf 1130511268944838682) (lf 112713499443340) (lf 112713499443340)) (node (lf 206716307144808) (lf 8191102056431446442020) (lf 206716307144808) (lf 206716307144808)) (lf 126452897726516))) (node (node (node (lf 1335435) (lf 9371765728147973521432) (lf 1335435) (lf 1335435)) (node (lf 3959873587) (lf 1117021358502264884) (lf 3959873587) (lf 3959873587)) (node (lf 122610245066907) (lf 138003608305758) (lf 122610245066907) (lf 122610245066907)) (lf 3244331)) (node (node (lf 647215) (lf 116560715481146) (lf 647215) (lf 647215)) (node (lf 140200551866551) (lf 9371981927318366765128) (lf 140200551866551) (lf 140200551866551)) (node (lf 57731139018789) (lf 5534689831825006821388) (lf 57731139018789) (lf 57731139018789)) (lf 3391851)) (node (node (lf 101715094446217) (lf 102258474123304) (lf 101715094446217) (lf 101715094446217)) (node (lf 57729259987013) (lf 1103463281961631756) (lf 57729259987013) (lf 57729259987013)) (node (lf 1007699) (lf 891794097059708948) (lf 1007699) (lf 1007699)) (lf 14228185172)) (node (node (lf 15235080355) (lf 139646432870444) (lf 15235080355) (lf 15235080355)) (node (lf 1827023) (lf 134700912672800) (lf 1827023) (lf 1827023)) (node (lf 2056413) (lf 909828290939273254) (lf 2056413) (lf 2056413)) (lf 981886982677020730))) (node (node (node (lf 13221568645) (lf 13422362664) (lf 13221568645) (lf 13221568645)) (node (lf 105015777091735) (lf 8633995060882726027318) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832853205) (lf 7305586267904576503816) (lf 14832853205) (lf 14832853205)) (lf 3391803)) (node (node (lf 1812111379) (lf 139651399532616) (lf 1812111379) (lf 1812111379)) (node (lf 5033746499) (lf 9371981929517390020684) (lf 5033746499) (lf 5033746499)) (node (lf 15504007367) (lf 6272586616372495335436) (lf 15504007367) (lf 15504007367)) (lf 3219847)) (node (node (lf 120409073868947) (lf 918836583665713192) (lf 120409073868947) (lf 120409073868947)) (node (lf 58829040083011) (lf 1130493676355878932) (lf 58829040083011) (lf 58829040083011)) (node (lf 2056371) (lf 828753600967917590) (lf 2056371) (lf 2056371)) (lf 17046790270)) (node (node (lf 15302172804) (lf 1035937872303685676) (lf 15302172804) (lf 15302172804)) (node (lf 14698569923) (lf 1130496976098770982) (lf 14698569923) (lf 14698569923)) (node (lf 3252619) (lf 107764488208452) (lf 3252619) (lf 3252619)) (lf 1144024265575612488))) (node (node (node (lf 1122313) (lf 14630469676) (lf 1122313) (lf 1122313)) (node (lf 16711622839) (lf 7822320309438543102010) (lf 16711622839) (lf 16711622839)) (node (lf 17114603743) (lf 7305649318299359805448) (lf 17114603743) (lf 17114603743)) (lf 3342663)) (node (node (lf 954846693886673028) (lf 123159932829786) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 97926681115943860034904068) (lf 9371999951612480929882) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66527500509225) (lf 828744804740546580) (lf 66527500509225) (lf 66527500509225)) (lf 10201653272)) (node (node (lf 6375858207) (lf 1008918473160097832) (lf 6375858207) (lf 6375858207)) (node (lf 8634058123378647646346) (lf 1130494776001740822) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8523800679) (lf 101165405372442) (lf 8523800679) (lf 8523800679)) (lf 126453166161960)) (node (node (lf 126456052375686) (lf 1053967664244621356) (lf 126456052375686) (lf 126456052375686)) (node (lf 1728663) (lf 1130525563669954602) (lf 1728663) (lf 1728663)) (node (lf 3244301) (lf 122052770775120) (lf 3244301) (lf 3244301)) (lf 1117021359777448042)))) (node (node (node (node (lf 548899) (lf 83566373732376) (lf 548899) (lf 548899)) (node (lf 59926403964965) (lf 1117004865827602484) (lf 59926403964965) (lf 59926403964965)) (node (lf 16711950537) (lf 134703328591940) (lf 16711950537) (lf 16711950537)) (lf 3326235)) (node (node (lf 1400971) (lf 109963377180726) (lf 1400971) (lf 1400971)) (node (lf 69823216705591) (lf 8633995070778330677320) (lf 69823216705591) (lf 69823216705591)) (node (lf 7181492323) (lf 7305793433487435923464) (lf 7181492323) (lf 7181492323)) (lf 3440993)) (node (node (lf 18143619768329) (lf 100059182366760) (lf 18143619768329) (lf 18143619768329)) (node (lf 12027628456416746422278) (lf 1130494775062216712) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1925327) (lf 7010510426915794632724) (lf 1925327) (lf 1925327)) (lf 360459)) (node (node (lf 15100813465) (lf 1144040757645852712) (lf 15100813465) (lf 15100813465)) (node (lf 1695823) (lf 1130525562596212762) (lf 1695823) (lf 1695823)) (node (lf 1040507) (lf 101166076264484) (lf 1040507) (lf 1040507)) (lf 837769595577647158))) (node (node (node (lf 1597603) (lf 9150485864056349065240) (lf 1597603) (lf 1597603)) (node (lf 12550824099) (lf 7527109351664846848054) (lf 12550824099) (lf 12550824099)) (node (lf 9224371956933029675162) (lf 5534689829625983565832) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3522861)) (node (node (lf 1302663) (lf 126456320278586) (lf 1302663) (lf 1302663)) (node (lf 1564861) (lf 8412670172889455689804) (lf 1564861) (lf 1564861)) (node (lf 107598678076771388835266596) (lf 6124985642184786214924) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3285391)) (node (node (lf 10805780617) (lf 123151745187880) (lf 10805780617) (lf 10805780617)) (node (lf 57729259986953) (lf 1130491476795719692) (lf 57729259986953) (lf 57729259986953)) (node (lf 679987) (lf 999880488116797460) (lf 679987) (lf 679987)) (lf 15033491552)) (node (node (lf 29139809902627) (lf 1026920777309929516) (lf 29139809902627) (lf 29139809902627)) (node (lf 101553310987325458780586000) (lf 1130496975964553252) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1810621) (lf 891803991053746214) (lf 1810621) (lf 1810621)) (lf 1035930178205564986))) (node (node (node (lf 11074183301) (lf 15033172008) (lf 11074183301) (lf 11074183301)) (node (lf 100617327796375) (lf 9150539923744552026166) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832804045) (lf 7305604282303086018568) (lf 14832804045) (lf 14832804045)) (lf 3244351)) (node (node (lf 12013707411) (lf 125358016593996) (lf 12013707411) (lf 12013707411)) (node (lf 15235326147) (lf 8265123246295321624660) (lf 15235326147) (lf 15235326147)) (node (lf 15503777959) (lf 828755799320117260) (lf 15503777959) (lf 15503777959)) (lf 3441021)) (node (node (lf 981886983751221386) (lf 1026922976333217832) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 99739700883462732043010058) (lf 138001058529300) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9224480056518695862450) (lf 101165136936982) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 100064618266664)) (node (node (lf 56628003282983) (lf 1035940071326973996) (lf 56628003282983) (lf 56628003282983)) (node (lf 51132995510293) (lf 1130512369261789222) (lf 51132995510293) (lf 51132995510293)) (node (lf 3416479) (lf 111063023288394) (lf 3416479) (lf 3416479)) (lf 1053954472319729740))) (node (node (node (lf 79790579942186610048679940) (lf 15704342572) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1531963) (lf 9371846811632964010042) (lf 1531963) (lf 1531963)) (node (lf 17114587355) (lf 828753600028393480) (lf 17114587355) (lf 17114587355)) (lf 3342667)) (node (node (lf 116558434312324) (lf 139652607492186) (lf 116558434312324) (lf 116558434312324)) (node (lf 125908377182403) (lf 9150621013826612281444) (lf 125908377182403) (lf 125908377182403)) (node (lf 13355992207901063921706) (lf 675621314945531924) (lf 13355992207901063921706) (lf 13355992207901063921706)) (lf 83571943768088)) (node (node (lf 14966595743) (lf 1008922871206674472) (lf 14966595743) (lf 14966595743)) (node (lf 44535388921869) (lf 1130512368188047382) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712130791) (lf 6125057710773940551712) (lf 16712130791) (lf 16712130791)) (lf 109960223064108)) (node (node (lf 57727112224777) (lf 1144040757645852716) (lf 57727112224777) (lf 57727112224777)) (node (lf 2023623) (lf 138002266783818) (lf 2023623) (lf 2023623)) (lf 3211535) (lf 10200973336)))) (node (node (node (node (lf 1204357) (lf 1143997876691894296) (lf 1204357) (lf 1204357)) (node (lf 11068532857727317475340) (lf 1053962166686400564) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 52233044189259) (lf 134703462809670) (lf 52233044189259) (lf 52233044189259)) (lf 3277089)) (node (node (lf 9463480452) (lf 123157516910646) (lf 9463480452) (lf 9463480452)) (node (lf 11732412989545260630046) (lf 8634031099575349706824) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15369789603) (lf 891787498379329544) (lf 15369789603) (lf 15369789603)) (lf 3391845)) (node (node (lf 84122774184073) (lf 116553870049320) (lf 84122774184073) (lf 84122774184073)) (node (lf 12027736546106338197510) (lf 1130507969201946632) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 17114685647) (lf 101165002522644) (lf 17114685647) (lf 17114685647)) (lf 1138740)) (node (node (lf 2885984291) (lf 112155286732844) (lf 2885984291) (lf 2885984291)) (node (lf 5302214727) (lf 1130494776672829472) (lf 5302214727) (lf 5302214727)) (node (lf 2089211) (lf 891802891542118436) (lf 2089211) (lf 2089211)) (lf 981884783653765174))) (node (node (node (lf 1409359877) (lf 9371972893730832941080) (lf 1409359877) (lf 1409359877)) (node (lf 11363716796102272647188) (lf 8633913996089433210934) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1810525) (lf 7010429355525432049672) (lf 1810525) (lf 1810525)) (lf 3473717)) (node (node (lf 1140957193) (lf 112163608428616) (lf 1140957193) (lf 1140957193)) (node (lf 1564833) (lf 8265123241897275113548) (lf 1564833) (lf 1564833)) (node (lf 134155788370084) (lf 7231790286609372577804) (lf 134155788370084) (lf 134155788370084)) (lf 3375481)) (node (node (lf 1269787) (lf 139646432870440) (lf 1269787) (lf 1269787)) (node (lf 57729796874249) (lf 1130507969470382092) (lf 57729796874249) (lf 57729796874249)) (node (lf 2007267) (lf 828750302432985110) (lf 2007267) (lf 2007267)) (lf 15301959780)) (node (node (lf 55528894308389) (lf 900822184887795756) (lf 55528894308389) (lf 55528894308389)) (node (lf 1728595) (lf 1130512369127571492) (lf 1728595) (lf 1728595)) (node (lf 1720444884832141374) (lf 855785095679164458) (lf 1720444884832141374) (lf 1720444884832141374)) (lf 918844284206678088))) (node (node (node (lf 73735) (lf 16643981352) (lf 73735) (lf 73735)) (node (lf 135801968320663) (lf 8634058111277509328950) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825498701903) (lf 6125039683181291503624) (lf 69825498701903) (lf 69825498701903)) (lf 3195205)) (node (node (lf 14161207443) (lf 139651667968076) (lf 14161207443) (lf 14161207443)) (node (lf 15235375299) (lf 9371981933915436531796) (lf 15235375299) (lf 15235375299)) (node (lf 57731273498697) (lf 855760901994168332) (lf 57731273498697) (lf 57731273498697)) (lf 3359103)) (node (node (lf 2214846487) (lf 918844280247222312) (lf 2214846487) (lf 2214846487)) (node (lf 120410416455883) (lf 137998642053140) (lf 120410416455883) (lf 120410416455883)) (node (lf 958517) (lf 891795196571336726) (lf 958517) (lf 958517)) (lf 109960223064104)) (node (node (lf 88859811084653856798556166) (lf 1026937269984591916) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12544308438262509764628) (lf 134701315325990) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3178761) (lf 891817186803892286) (lf 3178761) (lf 3178761)) (lf 1053962168901124186))) (node (node (node (lf 79791760605869320014209030) (lf 12482723892) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11585104749883086422042) (lf 9150539925943575281722) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1843297) (lf 747672311913824264) (lf 1843297) (lf 1843297)) (lf 3244369)) (node (node (lf 10256632915856673923078) (lf 136354475212896) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 125907571875973) (lf 9371999958209550696550) (lf 125907571875973) (lf 125907571875973)) (node (lf 15772442795) (lf 7010483405318030360596) (lf 15772442795) (lf 15772442795)) (lf 918817895927611416)) (node (node (lf 12819095703) (lf 1144030862041055272) (lf 12819095703) (lf 12819095703)) (node (lf 44535388872717) (lf 134700241584150) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114783927) (lf 101165808025632) (lf 17114783927) (lf 17114783927)) (lf 128652189450284)) (node (node (lf 58827831877675) (lf 1053942375476805684) (lf 58827831877675) (lf 58827831877675)) (node (lf 1108007568218308758) (lf 16845832296) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3326223) (lf 116558433779736))))) (node (node (node (node (node (lf 548869) (lf 128653061865496) (lf 548869) (lf 548869)) (node (lf 129205167022243) (lf 1053944574500094004) (lf 129205167022243) (lf 129205167022243)) (node (lf 1843401) (lf 1130525565012131902) (lf 1843401) (lf 1843401)) (lf 3277079)) (node (node (lf 109961364447366) (lf 15033172020) (lf 109961364447366) (lf 109961364447366)) (node (lf 9224227824150620029082) (lf 9371972912422530613306) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101321437) (lf 891813890416492552) (lf 15101321437) (lf 15101321437)) (lf 3490133)) (node (node (lf 10671546515) (lf 139653278580836) (lf 10671546515) (lf 10671546515)) (node (lf 8412670172896167502018) (lf 1130484879457419272) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315742797) (lf 6125057704176870785044) (lf 7315742797) (lf 7315742797)) (lf 1035911486239457304)) (node (node (lf 53328528744465) (lf 1026943867054456872) (lf 53328528744465) (lf 53328528744465)) (node (lf 112713566560397) (lf 1130496975293464602) (lf 112713566560397) (lf 112713566560397)) (node (lf 1693419988264583272) (lf 6272640672762163413028) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 116553870114827))) (node (node (node (lf 1335431) (lf 6863008534118911098904) (lf 1335431) (lf 1335431)) (node (lf 1466419) (lf 1117018059967332404) (lf 1466419) (lf 1466419)) (node (lf 121510733439179) (lf 138003608223824) (lf 121510733439179) (lf 121510733439179)) (lf 3457321)) (node (node (lf 385041) (lf 139650191573046) (lf 385041) (lf 385041)) (node (lf 17114325175) (lf 8486529204579442917448) (lf 17114325175) (lf 17114325175)) (node (lf 15772442787) (lf 999873890375827464) (lf 15772442787) (lf 15772442787)) (lf 3457383)) (node (node (lf 10268893321) (lf 136347495268392) (lf 10268893321) (lf 10268893321)) (node (lf 8486430125394151096454) (lf 1130525561388253192) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 974931) (lf 882786897804951572) (lf 974931) (lf 974931)) (lf 13422878792)) (node (node (lf 15235063971) (lf 126450682724396) (lf 15235063971) (lf 15235063971)) (node (lf 1695947) (lf 1130514567882424352) (lf 1695947) (lf 1695947)) (node (lf 1007709) (lf 855785095410728998) (lf 1007709) (lf 1007709)) (lf 1053942377691824182))) (node (node (node (lf 9463472261) (lf 426024) (lf 9463472261) (lf 9463472261)) (node (lf 11437512784544503578646) (lf 8633977046484216512566) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510321741) (lf 8191020976244990836744) (lf 6510321741) (lf 6510321741)) (lf 3424567)) (node (node (lf 5436088337) (lf 126457259802696) (lf 5436088337) (lf 5436088337)) (node (lf 104466222612640) (lf 9150611993433217990732) (lf 104466222612640) (lf 104466222612640)) (node (lf 13208400238713586335814) (lf 666609717644263436) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 3506553)) (node (node (lf 10404369013426501148682) (lf 1035927976698888232) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 13490495625) (lf 1130488178797658132) (lf 13490495625) (lf 13490495625)) (node (lf 2023603) (lf 6272631657866327261206) (lf 2023603) (lf 2023603)) (lf 16644104312)) (node (node (lf 125355399856260) (lf 1116994970222805036) (lf 125355399856260) (lf 125355399856260)) (node (lf 1794259) (lf 134701181108260) (lf 1794259) (lf 1794259)) (node (lf 3195139) (lf 999903583229689918) (lf 3195139) (lf 3195139)) (lf 1026930675263766600))) (node (node (node (lf 1237127) (lf 13422362668) (lf 1237127) (lf 1237127)) (node (lf 9076653869361651826838) (lf 9371972910223507357750) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140202833862875) (lf 8191075019440519381000) (lf 140202833862875) (lf 140202833862875)) (lf 3227975)) (node (node (lf 46732801155093) (lf 128657088397396) (lf 46732801155093) (lf 46732801155093)) (node (lf 55531042086981) (lf 8634103167064992415834) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500738633) (lf 5903633724897170210836) (lf 66527500738633) (lf 66527500738633)) (lf 3539327)) (node (node (lf 6375596059) (lf 1144024264971190312) (lf 6375596059) (lf 6375596059)) (node (lf 8043708269824413548682) (lf 1130491477466808342) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523817079) (lf 7010501423015074758682) (lf 8523817079) (lf 8523817079)) (lf 125351036780555)) (node (node (lf 100066766635142) (lf 1026943867054456876) (lf 100066766635142) (lf 100066766635142)) (node (lf 9003002017000365523092) (lf 1130512369530224682) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326217) (lf 999907975236288582) (lf 3326217) (lf 3326217)) (lf 1144039658134208523)))) (node (node (node (node (lf 548875) (lf 83566373699608) (lf 548875) (lf 548875)) (node (lf 1053944578863022218) (lf 1144024264971190324) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1646745) (lf 134703328395332) (lf 1646745) (lf 1646745)) (lf 3195163)) (node (node (lf 614411) (lf 16643981364) (lf 614411) (lf 614411)) (node (lf 1548475) (lf 8043699260418551283784) (lf 1548475) (lf 1548475)) (node (lf 1859683) (lf 855758701360300040) (lf 1859683) (lf 1859683)) (lf 3277151)) (node (node (lf 1253401) (lf 139653681234026) (lf 1253401) (lf 1253401)) (node (lf 8412670172895966150788) (lf 1103469878763061256) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315497005) (lf 738671709728833556) (lf 7315497005) (lf 7315497005)) (lf 327691)) (node (node (lf 10805829785) (lf 1144039658134208552) (lf 10805829785) (lf 10805829785)) (node (lf 120960038027404) (lf 1130512368456482842) (lf 120960038027404) (lf 120960038027404)) (node (lf 16712130745) (lf 828755800930730020) (lf 16712130745) (lf 16712130745)) (lf 126453166161972))) (node (node (node (lf 1597579) (lf 8043618169236979400728) (lf 1597579) (lf 1597579)) (node (lf 12550856883) (lf 1144042956669141044) (lf 12550856883) (lf 12550856883)) (node (lf 122610245001371) (lf 5460866824533992112136) (lf 122610245001371) (lf 122610245001371)) (lf 3375405)) (node (node (lf 81605370723245044590002182) (lf 119859250413626) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 140200551833759) (lf 9150639012831959007304) (lf 140200551833759) (lf 140200551833759)) (node (lf 107598678076773038304280644) (lf 5682263784414951669772) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3441003)) (node (node (lf 10268876937) (lf 109955995041832) (lf 10268876937) (lf 10268876937)) (node (lf 40136939708425) (lf 1130484879725854732) (lf 40136939708425) (lf 40136939708425)) (node (lf 1007667) (lf 909808493958610964) (lf 1007667) (lf 1007667)) (lf 14227767307)) (node (node (lf 12013887651) (lf 837769590141796396) (lf 12013887651) (lf 12013887651)) (node (lf 53331750412361) (lf 137999447556128) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056381) (lf 101166210482214) (lf 2056381) (lf 2056381)) (lf 1008908577555300359))) (node (node (node (lf 10000375941) (lf 13690830888) (lf 10000375941) (lf 10000375941)) (node (lf 101717107859607) (lf 9150503894947532996662) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853197) (lf 675614716265152520) (lf 14832853197) (lf 14832853197)) (lf 3440955)) (node (node (lf 1812127763) (lf 116561923440716) (lf 1812127763) (lf 1812127763)) (node (lf 13356277955) (lf 9150639015030982262860) (lf 13356277955) (lf 13356277955)) (node (lf 15504007335) (lf 7010456379322219577356) (lf 15504007335) (lf 15504007335)) (lf 3375485)) (node (node (lf 837756402512576650) (lf 954865381221548072) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 58829979623499) (lf 1130494775867523092) (lf 58829979623499) (lf 58829979623499)) (node (lf 1859795) (lf 8191102048734865047574) (lf 1859795) (lf 1859795)) (lf 2953117707)) (node (node (lf 1368103) (lf 954875276826345516) (lf 1368103) (lf 1368103)) (node (lf 14698569875) (lf 134702523793446) (lf 14698569875) (lf 14698569875)) (node (lf 3285391) (lf 107764488405060) (lf 3285391) (lf 3285391)) (lf 981896878281670732))) (node (node (node (lf 22541666230281) (lf 15033172012) (lf 22541666230281) (lf 22541666230281)) (node (lf 136901614297241) (lf 8043681238323460374586) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101321375) (lf 738665111048454152) (lf 15101321375) (lf 15101321375)) (lf 3457353)) (node (node (lf 116558434312338) (lf 125358956118106) (lf 116558434312338) (lf 116558434312338)) (node (lf 125907571876035) (lf 8486529217773582450784) (lf 125907571876035) (lf 125907571876035)) (node (lf 13282128667113555558440) (lf 7305586274501646270484) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 10200743947)) (node (node (lf 10805829787) (lf 1026932871938015272) (lf 10805829787) (lf 10805829787)) (node (lf 8634058124478159274122) (lf 1130496975025029142) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8523800631) (lf 891797393983979546) (lf 8523800631) (lf 8523800631)) (lf 128652189450280)) (node (node (lf 22542605918217) (lf 1117018059967332396) (lf 22542605918217) (lf 22542605918217)) (node (lf 1827015) (lf 138000118644778) (lf 1827015) (lf 1827015)) (lf 3260685) (lf 1144042956669141003)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819738698689380376) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403915789) (lf 1026937269984591924) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101141145) (lf 1130514570432561222) (lf 15101141145) (lf 15101141145)) (lf 3178785)) (node (node (lf 1663115) (lf 112162400469046) (lf 1663115) (lf 1663115)) (node (lf 69823216705583) (lf 9150503904843137646664) (lf 69823216705583) (lf 69823216705583)) (node (lf 15504023779) (lf 882780299124572168) (lf 15504023779) (lf 15504023779)) (lf 3490145)) (node (node (lf 18143619751945) (lf 102258474057768) (lf 18143619751945) (lf 18143619751945)) (node (lf 98531217785703672605851654) (lf 1130496974085505032) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2089191) (lf 8191102047635353419796) (lf 2089191) (lf 2089191)) (lf 1138732)) (node (node (lf 123156108132504) (lf 100059182432300) (lf 123156108132504) (lf 123156108132504)) (node (lf 5436465227) (lf 137999044902938) (lf 5436465227) (lf 5436465227)) (node (lf 1007723) (lf 101166076461092) (lf 1007723) (lf 1007723)) (lf 900819990092513334))) (node (node (node (lf 7158066364012550996100) (lf 9371846792941266337816) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550824083) (lf 8043618185729653817398) (lf 12550824083) (lf 12550824083)) (node (lf 9224371956933029609626) (lf 6051198663690790535176) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3375413)) (node (node (lf 1695879) (lf 128655343566906) (lf 1695879) (lf 1695879)) (node (lf 12819341473) (lf 8486457149184428113996) (lf 12819341473) (lf 12819341473)) (node (lf 107598678076773038304034852) (lf 6272559594774731063308) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3482023)) (node (node (lf 12416458905) (lf 125351036878888) (lf 12416458905) (lf 12416458905)) (node (lf 57729796874309) (lf 1130494775330652172) (lf 57729796874309) (lf 57729796874309)) (node (lf 111830139851395718072385586) (lf 5903651740395191353366) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 15033524320)) (node (node (lf 55528088969251) (lf 1053942375476805676) (lf 55528088969251) (lf 55528088969251)) (node (lf 12396576851988690042896) (lf 134702523777060) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 137455329837244) (lf 891803992664358950) (lf 137455329837244) (lf 137455329837244)) (lf 1053944576715079738))) (node (node (node (lf 13221666949) (lf 15301640232) (lf 13221666949) (lf 13221666949)) (node (lf 105015642742935) (lf 9371900852629469298742) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008927827197329612) (lf 693629114774667272) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3277119)) (node (node (lf 14161191059) (lf 126457528238156) (lf 14161191059) (lf 14161191059)) (node (lf 13624729795) (lf 8486484175180238897236) (lf 13624729795) (lf 13624729795)) (node (lf 135805189808295) (lf 855785093665898508) (lf 135805189808295) (lf 135805189808295)) (lf 3473789)) (node (node (lf 8043618172539877081226) (lf 1053944574500093992) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 99740291179273090748661770) (lf 1130507970007253012) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 991349) (lf 7305793441184017317910) (lf 991349) (lf 991349)) (lf 100059182333963)) (node (node (lf 56628540153895) (lf 1053954470104891436) (lf 56628540153895) (lf 56628540153895)) (node (lf 12544308438262509879364) (lf 1130514568285077542) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3514795) (lf 12348883024) (lf 3514795) (lf 3514795)) (lf 1144026464867303500))) (node (node (node (lf 79791760533807327459983364) (lf 16643981356) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 34638576050203) (lf 8043699252721969889338) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967070879) (lf 7305658325498614562824) (lf 14967070879) (lf 14967070879)) (lf 3490125)) (node (node (lf 1237015) (lf 125359358771296) (lf 1237015) (lf 1237015)) (node (lf 117111747322053) (lf 9371981942711529554020) (lf 117111747322053) (lf 117111747322053)) (node (lf 13355992207901063725098) (lf 828747003763834900) (lf 13355992207901063725098) (lf 13355992207901063725098)) (lf 83571943833624)) (node (node (lf 10671579287) (lf 1026937269984591912) (lf 10671579287) (lf 10671579287)) (node (lf 42336231399437) (lf 1130514567211335702) (lf 42336231399437) (lf 42336231399437)) (node (lf 2040055) (lf 738678306798600224) (lf 2040055) (lf 2040055)) (lf 112159514787884)) (node (node (lf 1333122667058085924) (lf 1117021358502264876) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 1630359) (lf 16845832272) (lf 1630359) (lf 1630359)) (lf 3244303) (lf 100065759117336)))) (node (node (node (node (lf 1335429) (lf 900803493190074392) (lf 1335429) (lf 1335429)) (node (lf 1351139264859242508) (lf 1026943867054456884) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 52232909840411) (lf 138001997692998) (lf 52232909840411) (lf 52232909840411)) (lf 3162407)) (node (node (lf 112159649513604) (lf 125356540198966) (lf 112159649513604) (lf 112159649513604)) (node (lf 12819325111) (lf 9150539933640156676168) (lf 12819325111) (lf 12819325111)) (node (lf 15772475619) (lf 8191246156226359771144) (lf 15772475619) (lf 15772475619)) (lf 3424613)) (node (node (lf 101715094462613) (lf 119852807585832) (lf 101715094462613) (lf 101715094462613)) (node (lf 13893181639) (lf 1130511267736879112) (lf 13893181639) (lf 13893181639)) (node (lf 17114652879) (lf 101165002719252) (lf 17114652879) (lf 17114652879)) (lf 12214255627)) (node (node (lf 2886000675) (lf 116553870114860) (lf 2886000675) (lf 2886000675)) (node (lf 6375989323) (lf 1130496975696117792) (lf 6375989323) (lf 6375989323)) (node (lf 2056427) (lf 891802893152731172) (lf 2056427) (lf 2056427)) (lf 1026920777309929483))) (node (node (node (lf 2483101701) (lf 8634112137980363456536) (lf 2483101701) (lf 2483101701)) (node (lf 1387172460461588500) (lf 9371783759039157452854) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6510321755) (lf 7231790284410349322248) (lf 6510321755) (lf 6510321755)) (lf 3506485)) (node (node (lf 2214731789) (lf 116561655005256) (lf 2214731789) (lf 2214731789)) (node (lf 1548473) (lf 8634058123372137234508) (lf 1548473) (lf 1548473)) (node (lf 1099004218327990436) (lf 7305577262904345001996) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3408249)) (node (node (lf 50031738740763) (lf 954863182198259752) (lf 50031738740763) (lf 50031738740763)) (node (lf 12101532530700077006856) (lf 1130512367516958732) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 2007251) (lf 7010483406417541988374) (lf 2007251) (lf 2007251)) (lf 15435874315)) (node (node (lf 29140078338053) (lf 918836583665713196) (lf 29140078338053) (lf 29140078338053)) (node (lf 6107603027) (lf 1130514568150859812) (lf 6107603027) (lf 6107603027)) (node (lf 14093884496544902398014) (lf 909828291207708714) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 918844284475113544))) (node (node (node (lf 188423) (lf 17046683688) (lf 188423) (lf 188423)) (node (lf 7010591510958326464662) (lf 8412724203990356328502) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825498701855) (lf 828750301493461000) (lf 69825498701855) (lf 69825498701855)) (lf 3227973)) (node (node (lf 12013756563) (lf 119860995244116) (lf 12013756563) (lf 12013756563)) (node (lf 1613893) (lf 9372062998708729348180) (lf 1613893) (lf 1613893)) (node (lf 57731273498665) (lf 891789697402585100) (lf 57731273498665) (lf 57731273498665)) (lf 3383707)) (node (node (lf 4228128799) (lf 954873077803057192) (lf 4228128799) (lf 4228128799)) (node (lf 129206509478091) (lf 134700107366420) (lf 129206509478091) (lf 129206509478091)) (node (lf 2040053) (lf 82470352060438) (lf 2040053) (lf 2040053)) (lf 109960491499560)) (node (node (lf 88859811120682653817520134) (lf 1053958868151468076) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14295916741) (lf 137999850209318) (lf 14295916741) (lf 14295916741)) (node (lf 3211529) (lf 104460584615998) (lf 3211529) (lf 3211529)) (lf 1117012563684425818))) (node (node (node (lf 83572078723204) (lf 13422362676) (lf 83572078723204) (lf 83572078723204)) (node (lf 105016045559979) (lf 8265123232001670463546) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332689952801) (lf 7305676339897124077576) (lf 53332689952801) (lf 53332689952801)) (lf 3342673)) (node (node (lf 10256632915856606773254) (lf 139653010145376) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 125908377247941) (lf 9372063010803357253738) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772246187) (lf 7305631310497920057364) (lf 15772246187) (lf 15772246187)) (lf 954846692946640920)) (node (node (lf 14966579351) (lf 1008926169741606952) (lf 14966579351) (lf 14966579351)) (node (lf 59928820162573) (lf 137998776467478) (lf 59928820162573) (lf 59928820162573)) (node (lf 2023655) (lf 7305793446681575456800) (lf 2023655) (lf 2023655)) (lf 136348770959404)) (node (node (lf 58827831894059) (lf 1116992771199516724) (lf 58827831894059) (lf 58827831894059)) (node (lf 1843413) (lf 1130511271360757822) (lf 1843413) (lf 1843413)) (lf 3195157) (lf 119856968712216))))))
set_option maxRecDepth 524288 in
private def p27333 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c0a325c5d5171205e475a45d58b3e04cc4fe8b030b3e04cc788853b0a92164c115827b0c961b7c31b8239036606f425e8a648b7f159c2c4413382662fc47488179171104ce2ce85a302660ac40998e6b057616fc0d98af302f205f40c08b8116c62e542ea82731e2a044408a8b4d161917562b78f110b42164c2cf85d4826716fc579856f1e2216842c9859f1e262e2c1628ba31cea05ec60381330bab09c457585d5143a116c2058a20826709cc0d980b502f6301c78a8133022a2d3458e46478da61a2a2dfcaf30ade08b478885930b3e3c5c57d855d04f6192c32786530dbe1b0c32d86370c8e1b9c11c8245037a07bc57887eb15f216fc57582731636399403f4af18b26394429d8549097a16842cf8ae708b610245784afb95e63c5c2cf8a2d0b263c647288afb0dc13c662d0859f143a116c2048a209e2f15bc78885930aae175451285890d7e2bee369864d1c9d289629d85490b3e13a425e8a248bab155c11685d4826704cc089804b16392bce116859f0b3a28bc2ae8f110b2609ec32586df0c6e14ec2a4859d0b3e28bc11c81b3037a12f457d4aeb8b3a167c57f85a115d6116c2058af29e2b16842ce859f108620e422d8409107504ce0888113174604cc58e46c18d861b02789cb8b039a2dca788c59f10b53c3e0e68b888d031b4c3404f0d8aba08ac11d4f0b86de300a784c21117c53c1e030859f0b4639cc0ed8ec3170d3c1615c8b889e0704545864f01845608e277fc17905613bf60b78e749df7136c6ff41cd82ee073277cc0931def16842d18ef29deb024c2d085a3007a2d5c779c0d302a9393e116829504f51b7636f86dd1c9d3bc6090807e9ddf38145864eed875a11ea775c2cd002d3b5e1d0839f1dad3ba626a83fc849b16742d1817d049a0ac26fcc0d31bf13b9e0d081c29cdb02c47364ecf9d9e2d8c0ad8b669dcb03e406780cb168d18a636586289dc716842cf8be91c5e2f9a770c6bb0c413b7e30d85e18d76178276ec5a10b3e2c8c7178b209db7017c07d4ed9822a062276bcbd71c5e2f52755c05f1d553b5636f864a9da716842cf8e2f18313b462ae82391cae1622767c15d02c62e02766c5a30b3a15342a181730576099415845eb8d9a17aa701c5370b56380c35c4ea198320fec613461f82b602bc04d85f30d9617a2050c0530141174e0488ea08ba319b405785d30bf9171630f86250b8a17442ee866b1d513b2e2fb80ae8b9b02bc2f985f70b8a17342ee86671d533aa403c4ec9815e0c5c2fb8ec78d76199a762c06100c62f52761c19904213b060cf81dc9d7f0b3418e4ebd806208420e6c09303993aee7178c1a9d732e3c7178b909d6f01d400180f8969b01fc024804b16993ad673a8b889d67012403f4eaf9d5e02ba756cead015d3ac635d86049d5f181435d85f69d5b17e471380f89d5702bc2fb85cd0c0a03fa754c007062d3a9e045808d170d3a960488e6c9d471b2c3004ea1808e027274fc10f00fd184e35a86129d3b058c07c4e9b8b8a180407d45cf883e173a74cc6cd0c1d3a5e36586629d2b02bc2fb85cd0cce0c522e7c145015e172630786cd0be900260a2860f0c2617242e785f50ce602bc00483549d17033c02f8e8a9d27168c2cf874503fa1c92737c0bb072a06240578e6f0c2d3a462d1859d05613a3e2a6854300ce01a41328e6a9d1b02bc745c5f71d13173430280fa9bf305e46fc4e8780a20272742c6070d6a188a741c0f900ea3a0630086cb0bb917fe36685fe9cff168c2cf8e7d812a083270fc0971c3d39ee2e886249cf3011c03f4e778dc21ab636986ac9ce3189405785d10bf507362d185a11ce107160e2801f039939d62d185a102a7024c0a94e73833e076a738c0d902ad39be36585f29cdb013c04e4e6b8b46167405a82b09cd301a4733c1a103cd021603280849ccb152429d804b009a12fa731c04d010539862b385bd1bee161a72fc0211cbb00d40e145db8dba176c367c6cf0b5537e62d185a10126055a324c5671bf117662ec86488bab09ec325864d0bb6175431b86bd0c8a08e42c481f10489392e725864a8baf06ac0d685548b170f64343858b0bae1b1a72dc10504c939662b484e10b0d393e2b38e4e9caf1afc72ac6d30c71394e0d380369ca315bc2df46438dbe190a727c5950b7d393636e8e4b8dbe18da710c23b0c7716ac710863a9c93155c2c546838d861a0a306c5d70c19391e2d18287051208d410544a989521552722c6c30c7512a601880330951390e0d8820a9c83115417f838a9c7f120434ac6c10d861a5271ec01d00660c2271dc28b1c7302540d1820a9c6f068c1044e3585460a1a719c06500fd38c614789be9c0f0b5c7034e2f812e0e8c16b836e9c5b046c06880ea956b25a455d84e915690a2e2d1828a9c5703ec714c6691c4f1ad43034e25816602dc01b4e238b561a7c710c6c30da9069e0d281a70aa9387e1d2836e9c3b0eb405d4e1b88a60e3a70cc3970771385e0b88121032d04ce032813300fd38560328135068e0202709c12b0831384622983929c1f01940414e0d876a382e3318e098d9619e2703c09707460d9a702cb23083e2c9a701c6df0d9d38062cc8507069e13da6ffc5570b1212c46fec6bf0d3b1b4c34e4dfb88a616da6fcc5890b7a37de35e8df58dbe1b726f9c0e102a137c62ab856b0b1537be2ab858b0a5208e22c3c5570b0d) (q (ReplayFast.packedGroup 6 0x7cc41181d1172d208e06788229d0b09dc14e4b4f969e20c65e981d1170a04540ac80b100ba167c2d1883104ee3a0e1068bcc9063033c0458830969f090c0588b4f1ce600e401d809d167939ce0e88b8b019e0454061815900ba01dc735ce9b0bb93996058859f0b4606640cf8f08969f061407b81d10306301419983ef180120c60a181e19d1218420e8c0b10b42167c2d1817b03a220c40f08bda906305ec0e680b90a8616742cf854b106128b626a852083c307843278bcc83c307445a78df903c205bc5ce811502f22f4c516815900ba023411180af0be61b2c2ee8bdf00ee0cf45ec4b4f807a3be45a74df98b42167c76b4b458186290e0628ba883c307340bd8b7b1c1205e45b981d116da28945b7822302de2d9c061815900ba023405785f70d76199c2f986cb0bba078405c805d0b3a167c29084d509862dd45bf83351d5107860e6817b16f638240bc8b7303a22db45128b6f044605bc5b380c302b2017404680af0be61b2c33c80b503c22dac0d081e909aa2dfc5ba8b79066a0d3623f83ba83c307340fa8b7e83a304f40da816f02f605e40e68159016201742d085a303a207845b38b7316f6030c1128e091cca2d140578b310be617d42fb803b0d961b3435d85e90b8e188452181ef16d62bec5b7819f0699290e058859f0b4639cc0ed8ec316dd2506058859f0b4639cc0ed8ec3173d1b9e02e8a430d2218940ed8011000a3a0a0f0c1d102de05ec0ac80b100ba167c2d18df90dce08944a081e11756045452186910c4a39cc0ed8b499d862fb2521c05d0bca182475b49419bf21b9c11281d102de056402e80c3017a2cd477c8af316922e7c08980cb1ce63a1407c41e19bf21b9c11281d1017201742ce859f12821ad43118b4703c125066fc81d1039a05e42a68543039e09a42ce89411d2225240e881cd02f215342a181cf04d205bc0bd80b90b5a15242ce859f08b614845d784d91752123419e8321148525066fc81d1039a05e42a68543039e09a42d089408dcf07440bc816f02b2017477a8ba30186045437380749bf307bc0f981d1017201747358df90d6a05bc7488bae9d672e9c7178ba49d23181c0ac8e8780ba045407e4e6b97962bec5f748398d6a195a300cb9f15f62e6a0e8c17903a2090c30087a583e6302a0e8c1cd02de02c42d085a303a21e9441c41d1839a2d14598803b02f62dec704817916e608940b78b670186056402e8e65015e17d436685c70be61b2c2ee85e9027a06d405885a10b4601d40e8834d82aa073405c80b10b42167c01980c906de005c5bb834d01352d160e6817b16f638240bc8b73044a05bc5b380c302b2017473280af0be61b2c2ee8ef9168a00f408b807503de080c5b54e65811a02245b78af3166138262d0859f073e0e845bb8e2f16e918060b7817900ba090c77a8ba30186045403a85dd0d961804704464f8c9e0842704c17902de2e8c08a815900ba38245abcb57019603ea704c0b11ded37e6110819f0b3a167c3118b4d83c62d1e2618520960716742d18efe96033ac43084afb8346288232fc6bb0cbd19b632c866c95e702442cf85a304192bc60d181c295d709dc2e4c0af0b92050a530c0af077638242f94a2d81863bf45ce4a25812a18b2510c59f0b46083e04a820e8f4b044c3d24a1d9dbe06224fec0cf10870454411484184ee050a41fc5e10bd920ee06780f88c9f00c40aa45bf8aae16fa325c0930b42168c32741b582363bf40da462d8b3e168c31641b5826606d408d806d04d607342a68543027637e413141b58236073404985a10b46192c0da8117022a20e67798b4490633ba4290464b823620c40bd81cd0b4216742cf8843107220ec41f864b16f520fe2d1811b0126168441f80c902a920fe0998241104520ee2d0859f107216744218bab0c97116c325883a906339d408d464d8da61932411c05d018605740c480f90fd73ac430d47a5822e2d9a0dac1cd16ce044c77c8b48823706d45a3811b00ca0124097807e82372c34782811a8c73199c18b411b836a2d1c58081331e2215342a1859d0b3e168c08d8b6304c609a4135826d058a2e0408a884310622104411822b0476190432d86c90b7e07d45c180551dcd046e0da8b470236034478887a5170a07bc31c47a58266093c5c447098cfe19642f846e78bba1b2c30080fc8c732e0c02a80ea836b2e24099826b0369080e0488e86836b04cc788859f171209b40da8a2d040628945cb41b5836a2c347888203170606f4032859f00fe39944814203836a080c586462d83520842101c6e71c6506d60998b8904da03945808f110b3a167c2d187a5108620c43848823108206d436986bf0b7e138c0fa81f3107e2e0c5c281e50dce070a0dac22b00ba2c0409982411e22164c31c864d047209ec13e81b5037207bc14b829904062e14316824f0d762d8c3028ee48f4b045c1628b808dcf03942d6853b0b3e152c02c83e70d17223440380e711cd16262c486278b561afc36986d08bab1adc31341338d1604cc2ea82950b3a167c48741238a86152c09183fc8d17167c451465380fe193e00e8154823f02d4759411b8b5e047c08d82c68c9716b4246458b8aae0efc220858a826704cc2eac59f0b4622da099c5d50b3a168c099864b1dfe0aec5c085a10b3e29742ce8a6b0f4a168c12682b116c606045ca845b14c2102c2038829010e) (ReplayFast.packedGroup 6 0x44c07d4a7180ba045407d45cd83da090414e4293862601c451281d1017202c403685ad0a7616842a4859f0b460a4c1d0839d0732309c5f58b93185630840c0833506d60dbc60282d104ee0d2425d8c11072629c4256820317850a4e05c859f0b3a1484261807103a228947538159016201742d08b4d05262fbc6158223066602bc5bf85f7076e1aec1b8866706d60c5c1668c2485272d3405c859f0b3a148426181d100e2289475381590162017419a8b7f0b9a2ec418d8ea702b202e405885a10b3a167c2d186670cd21aec35a85f70c0e02bc1118b9f170e2fac0b883b716de0dc4067836b01fe2fa414d8293083e2a0a5d8c05d017205640388a2503a23a9c2ce859f0a42130c5a68335177205d45d88bec9773173402e80b902b201c451281d11d4e16742cf852109862d3419a8b9f1763088c05785fd0cda2ec22e6c05d017205640388a2503a23a9c2ce859f0a42130c5a683350b9a2ec433386690d761ad42fb8607015e088c5c38bed02fe2dbc08a8e6a9763017418d45cd830a017405880b902b201c451281d11d4e16742cf852109862d3419a8b7f052202d422c8183069a2fac11185cd03ea2f0c5fb824f1ccd2dfe2d0859f0cfa19fc35d86590cce17f418b80af05920b341118b6b86de2fa2530c47f14c12d360e88b4d1e0a2e2a5a6c0b90b3e167429084c302b22dac6058c2b02e605f41998baf169a2dfa5b5cb6b1d360ae40b98ba096d70cd405c859f0b3a1484261815900ba2dac22c818108c204540678bb11c560c5a5d8c0071ce52dae5b58c0716e30ae45fc4b6b866a02e42cf859d0a42130c0ac805d16e205f45b58b4d819e2d325b8c0b9016216842cf8c0508fe0eec33e86bb0cce0c5c16482cd1e152dae0c281d103060ae45b84b678bc219f25a6c05d022a03ec714831a945b16742cf8a2c9693088c13b8013002a05241a98204947f0c4c2a1854b02e205d41fe45cd80ba1732413c5d10635195608a883a88c3301c0bf8b72832317cc057407188c205c40388b9d018607445c2808b0caa056402e819117b637e405785f30d9619e45ef8bd90b9f11fc19e83ba80e3195405c859d0b3e1484261846102e206440e8805d00e22e545d5808b0186209c2e780b90b3e167429085a10a92150c26c8c271c5e0e5c611482780e2064441345cf82b202bc2fb86bb0c4202c42cf85a310463b045a440718caa02e42ce859f0a42130c230817103a20564058805d0b42168c03885cf1702030c51f8a43042200d40cc836f1046023c5c84a439d4e2e1c0cf8822947f16842cf839f07423ae22e7c0710caa02e42ce859f0a42130c230817102b201742d0808b0b9e28fc5218823073e0e847594a3f8162167c2d18199033e28fa2e7c08b00e2195405c859d0b3e14842618159016201742d085490a86168c06184d9062638bc5a681990022067c1088ee3073e173a5a6c82307361e961cf8c2080e301c42308171032207440f781f3175e1e945cb4a3986660eea3d2c0b90b3e167429085ad0b4215242a185a309b22f2c2468c2b1c5e2bec23f8c2517de107c13b8a7e80e3195405c859d0b3e1484261846102e205f40c8807102b201747898ba31cca301c04580c314721e944114a398b42167c1cf83a1180638bc600465588c205c40be81910b5a28e41128ba3180e302c2468c0503e6195251cc46102e205f40c885ad173a2f4c5ed8223179a2bec5ef8bb1091a2f640fa865588fe2152300cebb1845118603881d116c606445bd80b1017216842cf85a30c022dbc108803506de2ddc20f8b6d03462dac0f78e0908c2022c0ac805d0b5a167429084c30caa208c1128b731d9a2d9c5bc848d08fe25fa411ce7103b91806038819116f638245b6846103a22d8c0458159017201742ce859f04421484261860103ba189434885fb015e19560628b78832301c40bf8b6d032218060f98b7e832301c40bf8b6d08c206045b98225017201742ce859f03222d1c0ee44618162167c2d18199033e08445b7419182fe01c40ba8b67018607445b1808b16da06045b9822502b2017431286910bf602bc05c85a10a92150c2ce859f0a4213645bc8e2f072e2dda038c54d0a8603dc4118e8b1d220a4413482430c0206440678225052203dc0e8815900ba11840c1865500e2066c51c4655852207440c185e5858a2fe2230c2430c0211840c8c22503a202c40c88f070c4a1a442fd85e503a2056402e8b93172e03141cd833d015e000403c460183a207cc5cb81ef048608940ac80b900ba16742cf8bb90c02067c13b829d0caa1aec3108b4c977307bc121822502ea209c038c07104ee0b145f08afb177101c62d085a300e228da748ce9110463a6e5d182c517e13a4607b88231d9a0ae45d04a3f84222e7a51cc1db12831894348860901fd209e0f98c2c88c3090c1128175019e056402e80ff0c0e1ad4311894103e62eba0c8cb9502ea2e02038c0cf011605642ce85a3147e118422d8eab14720644203882700e228ca745c823173a2d3e1628bd09047208c5a782b917a13a2602a813101d539ae06780fa969f060408a80c303a2056402e82b917122fe40678b4f177239ac4184b4f83a22e2404581150186056402e8afb17c23a2c11080af07360e7c1d08ed317e920c602e81ef007e01d2411c11503a22d3c4188823171520c60ac8b4f1062045406182250dce))) (q (q (ReplayFast.packedGroup 6 0x25c2d0859f028128e60118a391ce630440118a391ce60e5c1f78c18982715242a1859d1c1130461f78c16947328e460882230116059402e80af0be61b2c33c8023075a307c74d8c13168e305c1fd8b76983f16842ce807108f611f41498a2d07760cf460f4c138b42008c2ce8071075a11ec23e8c110446022c0b2805d015e17d4366862b0be61b2c33c827708b23a6c0cf8205069e2d1c70c8ea116f12d1e0b2808b18252d1602e859d0b3e14842618b45185528e660882230116059402e80af0be61b2c33c802300e216842ce8b47075a11ec610847d14713aa62a485430b3a167c1d68a3e968f3044111808b02ca017405785f70d76199c2fa86cd0c56183c0118b4900ba16742cf83ad168d39c602e8ea89823008c7388eb318220d2c771839917d53ace60885a10b3a01c41d2847b08fa025c2cf836f05a20b241b5837106963b8c5f28eb3065e198c3658679076a2faa759c05d17d63aa619983149d370fbc5ea4e718046059404580710b4216741d6847b08fa382c5128a2d17ce3a447388bef0cc60cd4365867907762faa373c2430dcd3a467398c171d170e5c60c4e73873a0e646104e718b3a0eb402e859f0b9e0b345a3cb470639382e2ce83ad0a92150c704c59f0a420fbc26c4c13819e2efe1218eaa96e330145b5c2b917ed1ec606180c5180a0af45d4465585722fca0f0c371076d04fe1628bf4804716842cf813f0046025c71783a706d60dbc60d837105920b44609832f184e0e64062859d0b3e148426183b71c1618b2011c13f184e07840118bed0caa05940ad8b6b180d19562ce859f0a42130c09f8c23072e0314045807100ba168c3d88c07056219541268c1b145a2f6c6168221033e2d160f98822849b0e5c02e82cd04991ec62ce859f0a42130c1cb80c50116017411180af0bea17dc36686bb0c1e18ac3338621169218b460d8a2d17b62d14616462d80ba093619983168047167c09f80230b460254316821117b6068c1268bc483c304fc6118c2703c2301c09f8b708cab09046118397018a022c02e86670cd21aec35a85f70c0e02bc1108bdb057a095c5d586551505078609f83ab18360ccc0598397018a022c02e816503c22fb411180af0be61b2c33c83b706e20dcc1ba8c1301422d0a0f0c05d0b3e168c316821117b6068c11281e1178907460e880ae8b931b2c33c83b6827f01c42d0859f0b9204fc04b8140827f1724011813f083e01c42d685a31806308415e8b7f091a2e9c23f87b096ff02ec15c8e8e8b9304fc20f85430a960eac1d38e0907f909360f7884a827f01c42d0859f027e025c1d3814186de00a405d413f827e088c126841f02ce008c045805d1506308406780c50736172209fc41f02ce022c2d0859f027e0504420c097074e00a41b7424d80ce008c03881410446210420f8167011601742ce859f184203141cd80af0bee1aec3338621049a14842618843182e28b45eb8c25168b07cc760484387360174199831a849b022c20f8c21018a059c02e839b015e17dc35d86670bea1b3430783ab182e0ccc0a180130629050620f8167011604fc6088b451dc504fe2cf85a318422fa41cd80950c5a08442e7819903462efa011c13f028209340118b7b00e216742d18e73180e0ac4120884316d72eac15d8bf88047167c01180970b420e9c1b780291c55008e011841f049a0504038859d0b462a0c60182b10482210c5d382bb17e9008e20f85a10b3e168c13b8b7f004e008c01480b704222daa126c141027e39c47398c07049a2fe2739c08b0b3e168c13b8bed012a18b4608821117b6308c0cc81a3044a2f140f7803f184e01742ce859f018a0e5c41180af098617d429086cd0756171c7758c1a9ce3019c5bf841f1c12025c1d380671c5701c405d4e09980609345fa4b7f883e04fc045859f0b4609dc5bf8bb1012a18b4108819903462efc608c5a3012a167c10880350b420e9c1b74bbf80ba16742cf8c1718422f5c5df83ab018a0e6c11281ef0a42130c4114b7f84ee04fc5a2c3a1083e022c03888410b9f01742cf85a317d2308404a862d018a173a51fc4d90a41210604b83a70175173e108833317ae068c1128bbf03c302bc0f7803f03a317dc2f0807880e30744062807101720784149ca2d1831078651f8b4503a301c40e880b9052607845168b8e83c30a4c0e88071144a3a9c0ac80b900ba21040f0817102e605d47158c11015e17d4366860f028a2dfc0a28147019e09dc5b941e1817201c40f08071052630440e88a251d4e056405c805d0b9e382433f817d0cb238ac6fcc5fd015d2a0e5bd841f16ed21060e88071144a3a9c05c8293108205cc715815900ba05d460880af0be61b2c33c80b10b42167c5168c1f1836306419e841f076e2a0c60b484180e202e46fc81e1945a05fc0c0829303a201c45128ea702b201745d28b751082033c08a81e09c5738ac1118e6b945a3002715ca25145a2f9a420cb7517ce300406788409bf337e4704c07103a2060c15c8293017228b45f94df980e20a4c6088a2517620744753815900ba05f45dc8223015e17cc36586790b9d304605c8bcb945a306c1cd8c188b9f0a4c03880b9145a306c5d28c1f0b9e30625dcc5a10b3e30046038e2f083e300a5d8cee3083e2fb25bfc0cf16dd2d3605c80b10b5a16842cf809d01460084029836f07152a0e1b8836a81f7) (ReplayFast.packedGroup 6 0x2dd401880c901a62d6408980f90482079a2e3c02300e201742d085a3052e2e440e6815716ee032406980fb16b50d4e2e8808d0446008c1d68293072a017405785f50d9a171c1d583a701660d4c5718bd90caa30821a9c08d004606d4038805d0b42168c5c78bd5182e055c0cf83530192034c00b803d16b12b8e01183ad05260e9c1ca80b300e216842d1829717222f5c3efc1cd02ae2ddc0648bbe8ba3008c03885d1144a39d45c347ab9d2e17722e8c7ab004616742cf85d1147e148418984c31cfe3b8c5f58bcd17de023c1cb8225067a0fbc1498bfc8ba31eac01180b3074e0eb41d585d10b26172414982250ca91eae05e80c51c111956047839500ba02bc2fb86bb0cce0a5c6158ebe8b27008c03885a10b3e168c5c7859317cd174601180710b42167c2d18b850b262f322e4c02300e216842cf85a317222fa42c9cebd02ad0a5e01181b5069e0502149c16902da2dec0e68b948283023c199805d024702bc2e485f280df017404785d10499008e011814101862e82011c141018a02f401180710b42168c6028b411c1209dc04887ab01760eb41d58951028203140618ba9004616842d1806f024620ba0a0c0710b260a5c1ca8655052619541ca839d0282308232ac39507320e5c5168141182d0a5e2c98071052e19540b28eb31d71195614b8b6b0ca91d961d68c268cab0a5c2c98a25004601740458c050fbe2faa14bc59300d2022c0388765052e05940b18eb9057a1e945b980bb07f6024404b8c01167a39c460142978eca164c14b829115c6195259dc47f0fb52b8e14b876515c60ae45378bf895c70a5c189859300e216742d182b104ae150c2a5845907f90a5e14b87650b262894034802300e216842d18a2d18023aec5f34a6f866601c402e85a10b3a11ec23e8e9a947309dc23f8b9e852f1d942c98069004601c42d685a1052e02ec0488097167a0e3c60187e186ea1f3a2e7c45903fe298214bc5930eca16742cf8521098601a4011808b00e201742d085a30176025c3d687e10b9e0a5c05747658eca0ae451c83ab17e506363f5818c9473152c3b2859300e216742d182b104ae150c18983ad07f91d962c98a250046022c02e83ad07561e943b28c0117ce1f7e13b8223015e17d4366860f028d1e960b28167180d1d96045805d0f4a02bc3b287df04462fc23efc593144a1d945f041ff8b5a061423f848d03fd1e963b283a7066628e45f8476587560eb42c980690a86152c28c81ed049e0ff2300cba304462e7a0ffc5a10b3a167c2d18a7f15ca2b8c0ff829717c5173e2fb86bb0cce17d4366860f049a18b42e78c028b2701c42a685430b3a168c53782b1057209942c983950c0228fc1fd87a48c030e6475a86008b2729bc5b58b3b14de01c415e80230b5a168475a848d0b262e745ed847f0fb62dfa2c9c0710b3a0ae414880230a7616842a1859316fe16443f087650fbe07cc7304ba185720af45d04b3b94de0ae45fb8a6f057a0eb45a283ab05722cec5f94b4582ce056c5d54b3b94de0ae45e883ad14de0ae45fc8a6f074e02cc15c808b168a08846098bf5059a2cec1264c138b3e168c262820d17dd2cee15c802301161994366867106aa0dd45f08af316752d1619980710b3a168c158824100ba02bc2f985f70d961aec33c86670c422d14316801503c52d1615e84c5069a2eba537ca6f180a29bc5a2839518261e961ca85a10b3e28fc71787a5184d2d160b2808b14de3b0c73f8bd917d608940cf8b449d9b09dc0a34ec382ca29bc045805d074e0eac6108bd918320b3411280af0bee1aec333831d185713146154b3f8d9a19c2537ca6f167e304a760c0950175307e04b836a97bf09dc3d64b3f875a29be0458c1f167e18045378c0717a6059c2ce859f0a4239fc2618c0b17c60cf41108bfc8c0316842cf839b072e1802537cb3f004616842ce859f0b4628fc290806b098639fc7608bdf179a0cf413b832114dd3b060b28023011601c42d085a3044a2ff419e8bef1d7709dc3d680ba97fb017405785f30d9619e473e81f3185a2ff41a682c5175d39f602e80af0be61b2c2ee8079000a208a606c5a31cf92cfe60f8b3f0756300259fcc1f00ba008c0b283950166022c2cf85a3074e0eac60b8bd5044a02bc2fa86cd0c1e18ac3388b3f06aa2d241068be6967f02cc1b8837306ea30340508b3e983f0c4c51f8c1f180e2f4c0b383990046022c02e83a718060b3475d824d098a302a75dc6650cce1b3435d86710bee0d54057837504423a0e59e8af317c5307e1d3816501660ccc1cc808b00ba167c2d18a39015e088c1128e8296e30dd455e4a3980ba17d42fb86cd0d76183c33385cf06291ec60b2808b019205122e7c1650046022c00982cd029209dc2e7402394721ec451c8c1f16e2008c32aca2d0caa300275ac59d0a9a150c2d182b105720fcc13240238046307c6094b7194723ad45b84eb9827a16742d1815b1d9e2e8c75bc25705613ad603885a10046167460f847b08fa01741998e9b873216742cf852109863a6a759c2bd18093a862d0859f06df025c1b74e9b86360eee33186cb0cf20eea738c03b059a0dd404d85ed0d76199c7384a39804628e406180c500e216842ce8c1f08f612245d44e7380d202ea704cb4115e62faa51fc5490a8616742cf8a3e983f0eb40114a39804601c451c83a50281304619c83b48283)) (q (ReplayFast.packedGroup 6 0x168c1b58a3d146e078c1c583510c4a014c34885fb015e0d4c1a18e0e8ba305d45f58b9f179a2dbc1cb80c7168d0a5e2d685a3071e0a5c13b836b0bca090c5ec85d1166d17962d18b790ba22cc214bcbeb179a2ce45b783750486225a09fc54d0a860a4c1348187062601c40c18b4d0b5a04fc1c7829704ee0dac1218b4e852f16845f58bcd16722ec41ba824314910a4e038859f0162168c106807102fe05c40c38313052e0a4c2f282770b8e02d40818e788bcb16b424685a10b3a168c5f58b9f17622fb423f8a5915ca0a5453f429382fe16b40b880b90b3e16742908313016a0e3c14982770b8e040c19080868ba30dd445545c78b5a123401185a10b463bbc5938b2516220fee23f8a7e86d716842cf85a3147a28dc1a78a34852f042c03842938b5a12342d08beb173e2ce45d88bed08fe2dc20c3c071017228fa038c59f181a01c209fc5ad071e16842ce85a315062de4598837514ee2b0414a8a4880e301c409f8b8b02d20a4c0908b62827f05940b187a516e604861fd8ea881f725040f1408187160d0c04140718a9a150c0388269004616b409f811b17162e445868b8516c62e4c032824301020eac05d8091024203ea09fc071027e0204035831307560fbc2a6854304d216b42d080bb01220e3c0c38c03177230143f08b3c830f16842cf85a304ee1e543d687b70f522a0c1a7824317ad04fe2a6854304d2008c2d685a10b3e2c5c5f18be9179a2dbc032824301020eac05d80910f4e1e74090c38f069e1e62040c5430a963aa41fe4071852e019c011859d0b3e01c409f8a3f0a4202ec1fd801b0102061c586408180ce04840404187804616842d18eef17be2c7209fc07100ce008c2a68543027e2c3409082c504c2171c086413f875a01c409f85e507563b141ca8071052e0284753841f030e1b342fa86650d1a02bc1b5846308fa385a2e3c01d1de10dae20f83ab1d8a0e540118b2516420b342e38462830f107c1d5839500ce19c40c3812106d6301460082cd06aa0dd473c8b3c830f183c20f80231d9a2c72038c067014216b40c3811b17222e4c5c080c700e228fc05d83fb012203ec2468b95071e0d3c23f87d0830f061c1fb8a3e830f0a5c0508ea7072a0eb41d580710b2617240c38bab018e1d922e4cc21018e2e9a0c3c27706a63b142d6848d0b42168c20f836b14fe1b343328127105e061c5d28ba9059a171e1d983148b2730140638ba286d7183c20f8ecc86a7008c58880c71649047608e807e852f008c58b80670b3a167c14b812106a628fc29080bb00360206190808086a72fa45f58397179a01840118b1701423a9c1d683ab06a602bc0608e7916710d4e5f48be7059a2e1c5f6841f072e008c58b8ea70bea1b34338835506e62f94026807e852f2fac5c38be900ce02842d685a1173e031c0388e0b017612345f6841f16750286050822304422f4a050c5d117c501c61d58ec5075a0e5475380af0be617d42fb85f90d961b3435d86b50cf2183c3108657014201c2094c41f17f102861d68067004616bc16380a1048204a414b8b0c8253019c0118129163a0a5e092807f003a0432094c12900ce008c086801d0f6201fc77740a18b5e0b1c1d58ec5075a0e540338023052e3a145868b8517262e540508b8e852f0eac76283ad072a019c0118b1d17a630146038c0101430494011819f03c613145d7834d16560ca404340718bf21ad4347839517d22e1c5f58bed173e107c037c47f08c5008e050806f052e01c42ce85a30562092c0118b8885332c0c15c8264852f01bc01180710a9a150c2ce85a305620ae47878264836b0e541ce8e6a82830b3474a40a180e239d2037c02300e20a5c01180710b8e01bc0da802301f60284037836a81f716b42d080930122025c599838f0fc22e42050c0711ce501be01185430a960eb41d580fb00de02845c940fb80460eb414983ab072a02dc0598ae300e201742d085a30b262e3c0468223039a055c0578b750192034c2fb8b590d76044c30280f90caa090c5ea406f80460eb41d583a70a86152c0378b91014307341fe406f8532289401183ad05260e5405b80b315c601c402e85a10b4602840e681570062032406981e909860934037866904461ad45b78b510c0e03ea050c299144a008c1d68293072a02cc5718b87044605041b8837306ea2e340508b328533008c1d68293074e0e540598ae300e216842d1829917ae17245c88225011a1f7a14cc023075a0a4c1ca80b300e216842cf85a30532055c018821106a6088c2e8c22517990d4e166808f06662b8c02e8e948533008c1d68293072a2b8c5c2822500de13145cb41b5804601c40da82979cea2e2a0dac02300e2171c5718353004601c414b81b5145a39d45c741b58b3e167457183530a42130c2e8822303f6008c0da805d0b5a16842d18a3f1c5e210c0498091170a2e445cb838f072e0d3c0f987a90fae0a64521484395c60d4c1b5ca3f00d638aa14bc59f0b3a2b8c1a9852109861744111808d004601742d08399066629bc14980af052e17cc2fb86cb0d7619e43338843076e2e54611837101260daa571c02300e203142e3ce7517250d4e01183ad05260eac1d38395016e02cc2e88223011a01c402e85a10b4602bc2fb86bb0c0a0d4c32a85c7172607340ab8b790192034c07d8b5c8cab008c038805d0b42168c5c781cd02ae) (ReplayFast.packedGroup 6 0x2bc04a80fb003e041403f40af836a00242a1854d02ae09940be8e8f0b3e174c05781210e8a3872090c11b0b42167c09488f0815f150c2a6815704ca04842d68009057a02bc5c08b9516660e3c5c9848d08fe0dd446940af815e16840ce841f0e6506760ce8bec815f002415e8b450a8615340ab826502fa3a3c04780bb072a07fc5ce8bab173e2cd40308221083e0eac1498ba9174a02bc1ba82cd0bfa0d54108c6590ce907fe00481b50a8615340ab826502fa3a3c0ff8157041b16842d18be1115e07f44364201809638ca08ec049023907fe05d8395057a2d14047841f069e2f6c5f68b4300c2088405f861f1cde00e474f41b582ae02820cece930e2d055e15c80088107032c08880f88013002477e80830012055c5f88023163a192c0ce41578b5e0b1c0ab80090c96020c0cec069027201fa0c3c033061d055e041800900462c8c0118b1102be023c5128069012616842ce859f0b4606740c384c30a4207a405c803102ad03ee2cf85a30421020e0048efd010502860118b1a810700240418c03012616842cf85a30c9e008c58e864b00ca01fc0478ba3027a3c4c0ae81cd01f602846028593072e02bc2fb86bb0c0a2fc4087815d00462c740968b56810700242d782c7010604e403280930b42168c329413f827238ca07dc05f00c22db2041c1cd0126008c58a8b2316222c2c112815f0486023c03080230b3e168c5928353072e02bc2fb86bb0c42020c0f18199033e084458b4083804616742cf84c30a420eac59584c5164100260418b91001228940ce8b8f059a0e745c58b870446008c5868ea717262e5c19880fb027e2e0207dc0630b3a167c0af80c7015e17cc2fb86cb0d7619e43338317098614841d6834d1729020e004808301f604fe16280690a9a150c09f801f0036079c0f482630a3206260b880ba827f01a409a807e81f7008c1628b1a810703ec0048069004616742cf83ad033a1484261813f163a300c0da8c050b2630046058063059a0cc418b86630d9619e41db837301062ffa09fc0090b3a167c07d83ad0a42130c0ce8a251d4e059409f8be91842172460b8c250446018c1cc8331104d020e0268347010504fe004819d041a2894753859f0b3a03ec1d68521098605940c385af0a761524163813f097a07fc13b82010312174c149c2931752030459a4293818e02fc5a0420d873a3a2a0c4c22302ca02bc0c485f717522e945d786bb059a0cc431c42018b46018c3ad87b30ee606ec5de41898446059403480af0be617e436586b50c2e195c742824103ce007c03f810f031107fe0ce8a2500d22e7c5f58e9117de2f9c063833100c60b3418b86630d9619e41db8375041a2ce20c3c023162e0d4c5928b211656088c1cb8063059a0cc476440fb8012289475387a501f6300c603841f180e0e7c5d18a25033a30142c98c0103fe11fc03180af0bf21ad4347846281f7002451280fb17d209dc6118ba70b5a168c2468c2108fe22c207dc009144a03ec5128351052e067410085af058e0a4c0c34351844618045f68beb083e07fa14bc395073a2f2a149c06905262ea405f820d16810a4e03480c701822cd4106c1391cf108062d6848d0b46018c5f38c1b18322e9413b847f0f5d06761d58a2c830f16bc163813f0f4a2894753853b0b4215242d180af0bea1b3431584bd030e309c5f58bc3083e09dc0ce8a8112a206ec10041878a9214ec25e80af0bf21ad432b85f70d76199c2fa86cd0c56183c2f986cb0cf216b42468a250b42168c0c38293083e08344a88a3912fd0a4e512806917da30b413b8b490b9a130c26a8c1b06620c5a106c5a10b46107c1068277033a08040dd8a80841b16845cf8bef08fe0d342758ae0830f16842d18bb5178a2e6c13b841f07f504fe034804b1c6609ac73340fb80462c5c13b85c6810315bc701407180ca012c041400980e200245c58b85044a01845c8808f02b202e4058859d0b3e168c2908b971726130c1cb808115f62bcc1088b83166606640f880fa81032e445c98397017216742cf852109862e5c51f808f170a008c5868159027e03040408b32827f2e1c0cf822500c2008c5868a43015e07c42fb8b8917061aec0258e330c4204940f1824316c503ee0608822801303ec5e98c0300462c740c38071016a02c42d6853b0a92167c2d18c05181600240fd8afb15e608447418bbb097a0e3c00f837503e2020c4b78343095a2ffa004c0fb180630141cb8071017216742cf85210986302c5e98e6500c2008c58e818701160564050800902ea164c41181f11776012c1908e0e8013028407d813f16e6033c0388c051806008c58e818706262ee40048b3d0103011c05a80b10b5a0202004c397011605640608375001104fe07d8c03180a0e5c0388c0b17a6061c189808b0b5a03dc0b8817f08c22e8c2c98bb9027e07ec57d8af31d062eec1c7837503e2213a09fcbd300c2008c58e8159016a173c19483371cc62ffa07dc18700e2056405c80b10b3a167c29084c3027e2f5c1fb8b7701f6167c2d1820d17d103ee12180cf044a01840cf80fa827f01c42cf80b10b4608342a68543052609a40388187011602d405880230b5a028409f82970ba209dc1a88b15008e0206040809e86a305d405c859d0b3e148405a802306a2090c58580470642020a1a8c19f00c202e42ce859f0a42130c0ac85ad0b42)))) (q (q (ReplayFast.packedGroup 6 0x3dc3c18721168a0a4414a85030e991e0e116822b0f052d162b58b44967318ac59c4b45848e39242ecc5d90d912d0e04b809316830f1c21c46838d061722560cac107ad2cf62ab85870d7e2cee34e85cd0a5612c259cc6c90b0d2cde0d481e892bf25dc4b482e312bd2cd628481fd0d9e3b5413c41af835e06c42aa4b33834207a2598c36906de2cae2278950964f08940b68eca964b336c0218d1e9647012c04246dd8dba1af2590cdfd0b0d2c7e24984b4963b0dd41b98cbc9637189c6f847af8f5e0c5258bc03b06ea026a58ac05501e12c4606580cf195d198e02f8e8c8287032c0b186630c22050a586c059006d2c2e09a808495e70e8c5794b0799e60fbc6774b0382ba3abc07e4b0187fe101c1844afb853e08bc14240f5892212c2069c0d3029d03be07a801d01dd2bce16b832695d718cc35743118a6612d2183c30700420c42572c053070e2b8e168830895c308a431582389583187c2e7483b8a0a20ea541c6810d3a12bc53fc53107ad29de1e183e694e30bfc1f344f78d9e17f427b4a6f820a29662c183fc9493160c1314a438b96183c27c42d38a9e12f425d805905a60c22317c5fd0c5d28fe17f8460947b0d8c3ca4a398b0604141314a37889e0d8c2194a35893a00da341c68307b128b62b38e48944b127424d8036943b0f0c2194951878e10d2210c441084125062bd85029157183c2e548438b56148c724427d845609f241dc08f011a209a417c6271c91209e24984f888430efc2104823812202ea3f5c01d03851f8622784388fbf014c04f47d7983e0dbc1688e108f6f0b3419a87b3862e1eac03c465580be195471480fe8f633a8c2f447af8f5601da3d6c047013d1e9e01281508f4b11cc1e384328f3b05dc06c814e885b10b41fd479982d2090c07c4795878e112c23284328ee705bc0a7476582ea02ea3adc08d04462baa36fc2d506111b6e16185b68db30d1404246d7857e16da36ac57b08da140a369c03b06720df403b86d1907e026a366c499097504b6024812c8d9710fc2e4418980ce0622361c27702ca050a35dc2a101751ae60c08e1c8d6f0b2c18a46b58a2a02ea358c059061118660c5809b0bd61862355c2d506191aa624c84c08d4f0df404d46a1868e0212338c6710bb91a7e16783088617072c01a830a8d331fac76d412d825a38ca34bcedb16020512349c1a703951a461d5868f859e0c9a346c4c505960c5a343c163019e3b6a33fc3ab017519de71184b48ceb00c40e546719d46194a337c2cf0619199e2f686639d623b6a16ac2d505a61552330c0491c6519763118e2701fd171e08a85c684cf160c134425f84be151c133465b819e03fa2e2c0630b8919660628c10869b0e6c1a64657844a2d1a32ac39f1d7d19262ca864881070574041465382ba29c2316c3990c59193e2cd8e4e8c97165473046418b2a394231cc5a31c6918d60118e0480f3017403c407580ba01d203dc05d00f501de02e807680fb017403e44f78b2e13da27cc59709f113d62cb84f489e7165c27944b38ab212ca25ac5590969050e045814283b701840ed4145811605120a4c08b02910c660318318862f018c18b4357811e0d5a18ac06306290c76031831c8637018c18d41478116051a0efc06103bd078e03081e283bb01840ee40ff80be03fa07ec05f01f903e602f80f886ab023c1aa409b8112026a11ec55d047908ee2ae823a847f157411f43dd8ab60f721edc55b07b50f662ad83d88473157411c4205811a08121acc08f06b116ee2ca85ba84f3166c13c44218b32108213ec59b04f909ee2cd827a8b1b155c2c643d78ab60f5a2dec5950b7912de2ac84b6895f156425744b18ab212c208ec067023918ce361869e8b9b1b4c2e640178d76005a0c8c6cb032118ae32d86408c4b196c31a46218d321a5a30fc6990d0d187634c86768c1f1adc35846078d6e1a9a302c6b70cdd180635b86a08a6f1b7c29b45fd8dbe1aaa2fdc6590d2517e632c867e8bef196433045f58d221aa22f9c6b50d1d179635a861c8ba31b3432e45ab8db616aa2e7c6d90b55173636885aa8b971b5c2d545c98daa16aa29bc6b90a6d005e2e580168243030c02e81208b8f033c02f8e9c8b87011c71945938aba3c022c8c0951c8514ee04a8e3686cf025c1b344bd8ac212f20f3c06903cd0da604b836886db025c1b641eb80d207aa0f4c06903d107b603481ec84130254104420b812a082a143c5a3050d140e2ce85c2886b168421a44c18b3e140a21bc5a1086d10e62d0843888671684219432780d60c9a086c0670219021e0328086813f024404f409d81220272051c091014512ee2b084ba897f158426044618ac212fa1f3c56307cd10ee2af8590851b168c14642898b460a22142c5a305090fee0498df282a3024c0a8414f8126053a0aac09302a90dae2d0843a80ff0d2c03f435380463b721a8c04d1c290c3e0118b248533008c591429780462c82149c023163d08360118b1683ff008c58a41cd80462c1a0cec0231619055e0118b1c8253008c5954121943a01d208dc6b70c6503ee0b28061048620ea057c679077101fe004854d0a8601fc0e6829880ff39fc057811b001201fc15c85a10b3e23c4004859d0b460ac40c08128815f002415c8b8900fe002405782b9041902be004859d0b460ac40c082b9025101fe004854d0a86055c7478265036a) (q (ReplayFast.packedGroup 6 0x643c087a303ae100c0788bb10f351e8e033806518a601a463e87a304860ae4649475580d601a4032875518ee32845e981f1174e31b25e9c06500d6043c01280190ea6100c078876301ce31023aac10f00d601a4033833d00e636dc3aa8d5c8f8301ac032875d1bd60cf464f475d86660cc465544158f2e1054087806900ce009400c857708061f043c280f101ce1d746744415821e01a40338065004a00642bb840308761f043c280f101ce1d7461c8115058a10523aec7850eba019400c802703ae1f245d087c7039206f461b81f31a1d2f3607383dc8f031e040eb878c979718f411c4bc38222312a5dfcbbf022a045c6764bbf99f6044c69e476b977e10343b58bc28cbb19740f14bb9989e04446224ba5804a0064078476b88060fc40878ba50ed62ee43ae4bc388062f0a5e2c0b5032d2f0e2bb843b081a2efc2bb806b00ce0ff42a7806909b22f145e1810f004a00640788bcb179a044c08a8d029797019c0328c511796319a5e2cbc3021e01ac032802500320aec13680f117aa327c6558bc517a52f560358bcd0226348469a8d2b04862f4e26287a2979b01ac0338d611ab60cd40f9875c979704446234bc580ce0194628824319212f0e087806900ce0194012801918f6353c08980f11a2d2efe20886ec977b045408b8cf097770cd46af4bb98ea61bcc035802500321d8c07880e71a522ed619a8d328ed71d74035806900ca00a400c8c9d195231e419684c5192e100c3b58ba106192ec60738c488eab09b43aa86f3004a006408a81130486100c0788d050576348a5d2c019004e070c5d24baf97421c125c3cb870dd92eae3448f0c974f006401381c2974b01a40328ba5174e2ea66c581f318dd2e9e034806503e207d463c4ba580d201946548db903de36825d1c1ef19512e860358069173f125c26c45c58bc619a41998315000e01da0eec5c503b92e7602380848d4301343504b9b87560c9a5cbc2d106cd2e5606681449727175c0f34149883e052232dc1630cb50f261e482dd0aa92e4611081e2971f113c1ae87a48d2f058c06781110d2d2e361d384fb05ba0da25c5c5cb0c1e13ca5c4c7d71c3517f62fe863695f70a3c57d48039112200c07388e2970f1c64073872c970b1afc34e84ae9707168c14785b6970315a42c34b7f87822dee2c1855496f3124c2574b77820a160c2078b7096eb149c2948b5a96e715f4153850296e30f1c2198af307f90f4e29883d309692dbe29d86a896db0d8c1c84b6b892e12ea571c4bd09760164571469b8d3617f42794b6385de0bf401b4187803a061a5a7c55d16c52cd663a8da9065e36aa390c4970642136238bc5750875046608c87248d9f11142ad8215845a0a5459a4119842a04643a544f9837612da08cc119086f15dc21d4215842a1c8210bc45316ad085638b8215086e183439b873308a2085c2b585570b36046404b809516ae1cac22185cd0d7e161c27c873d0d522dbc3a244f9842e155c2cd84430d9e17f427c84e909b62d3c3a244378e2e08545b687370e6210dc5ab872a886f085c11685570b36112436785fd16d61d140fe8b35052a1d3421b8e010e652dae10b85570b3611242d5862b012e02543548b6a96db046438b8215012e025439b844b08a62dc40fe873316da1caa5b8c717042a1cdc225843d045a15ac2ab859b012e025410b87310e661d141df84c1091e380a5b7c1fd16db0d3c6df4b1b8c3e0f5a10ac7170e422c6c10a4b6b8e7a1c740e0859296371834399843f0aae166c58d8217812e0254284850d0e8a1aa439e421582321c842b585570b36024404a8731088a1c7472486bf1caa17342c98217042a33523e9c50f0fa52d3e04b80950982127c3b647e3889610da3d0c6bf1caa3c3208cc1190e2d1d6604b80950eb11e0e11d877d8c561b2472447598a16141c3bc86a90ef91bc6258863d8c0218f2324c22904750466392878302321c44016801b0386192404a802d03ce0ae4378464983721c720e3c557052a192208cc78302321d2c01680970122006c04a81fd05721d1435481c70a221d6413b87a10fc61da426d876c8fc7138c27487e28f4333741098d988eb300b400d81c703ce02440498b4f0eb21e8427481bb1ad12d3e5b58213169e359a5b5ccc91996090c6674b638c76164a378c6f10e412d7635f8e550b252d5e04b8091071d2d1e24984b0886f025c0498467086d1f4e04b80950a1214343e946f19b22351c1218d868c870efc1ec411988060462306c097012611345ab411984e2091c08c8720848f1bc438e80e70e61046604b87310232110422287330f2a1cda08cc02b04e2006c075802d03ce38cc3c180b1012a024c39286f10e3a08b411d86370c7e190c30f8119082a091c61c8c35048630f41ec82b1077e2d1c3994247845a04545ae82470a4e0f6220accf919ce090c15c8cfc823308b438e823b0c7e183438882710de200ac00d80eb1c6602c40c282bb032e046403984150e51046608c8c3d048630e25aecceb04ee339227cc49303fa0d3c27c4b5b87b22d6611d86898c561a225abc3c308712d4600d802d03852d3e6b282431a711e0e3c1802b01620434208874a969b172c30084ae8f6f0e743db4b49892e1552455c01b005a07223eac8ab09e91f4e3ea86a90fa52d1e04b8093078e11d41b54b458b36173259ac59b16691e0e1f983f90e4a) (ReplayFast.packedGroup 6 0xccc0118667004e0ca43b18be90dee2f9c05b88308def0ccc37b4667978a1bda30cc3ff170d008e01382bb0ec6008c30c8667026e043c06586f702ba031c1d9818d1db5199e09b810f019601a40328ca318f231941ce82cd02ba3b6c305866d063a1314654461997b20ca401480190c321014184461997b2008c3b18137021e0aec065806506e20e1c5ff861918ca057433346198576010c0118763026e043c06086f702ba0ecc30c4bff8046009c0328c31066230ca333c66717e114fe29f853907f92fe60e184608d331a640c54bef889e054234cc15d01961a625eccbd90047009c3b18bef06520cbc1998bff00461b5a5f7c0270ec60cd419981371b0a009c19a83330576032c1948c0707c62fe4329802900320c241b8803d0c0617ac5f78ce2980f009c19a8333160d301634083d697ff2f9c607476380ca2ffc3b18c8898070dc41844c018c36062a5fcc02900320e245fc4bff804e0cd41998dd697fb05745fbc0cb1db52fd60b0818a97e705ac76d402797e601ac0138dd3067a3742013c2c5004d20c616085b68ce319c419c833b1bd119c66f0833d1bc5009e5f9802700d6360c19e8d80876711f41d9402797e60aec08b802717ee2fd2013c06700d635640348db5022e030c00c80270ce220c40e18d9c8ce3032c3384bf987c60c225fbc40b0dd92fd61d9873497e701ac03282bb190e0b146318bf3193a11f4032806b00ce31340ae80cb02223b6c758861b018e062a5f9c06500d6019c62682bb190e0b14631815d0196044476d8eb10c363274063818b076711fc1d94bf180862fbe05f809a97d300a400c845117d12f8e2a783e697a71424417475588321a5e22a83c107cd0aee34b82bb00d601943aa8be3190d1d5615d869717a61d525f2c06b00ca3184632832b18c52f66035806517b2325464e833719412f663d98c99065632a25dac06b00d215fc26c47b386622f623aac0650eaa311234bcbb506761ecc15d806b0d2e01ac5e98d2c97c315fc1fe4bb580d60aec3d98dcb17a634923d9c2bb00d61a5c15d832f066a1ecc0988d268f670aec19783350f66349a5d2c4630bf6182a02dc0c3022a1c2c02d864b0e190aee15d802500322f945f08ba5176a01946224be1974a0194199833118912e960358be1174a0aea5f6c06b00ce153c2a283fc8dd318ac11f42bb80d6019415d83e509671ba461d42bb80ca0aec2598c89066a375a259c2bb00ca0ccc2598c3a857701ac2598d1a816f02dc0148ea10576002241fc83f10612fae31e84b68dbb1b742df4be988a60c225f3c0290032158c2b0830c853301fc14c46438882190a3bec77d1e192e961f2813117492f961f2813101d92f8e645832d19092f860328c411a520cf46964bdf8b0e14dc35e4bdb8cd23b1c7138ecb00163b6a5ecc32d192d2f5e249850509612ebe3858e491cb216342b2870709ce2eba5eac49709792f4e09887b2974f124425746e7844a1b9a583c32f1bc92c0e72a823e8dd3346c19a8d1e8d2f1a5c19d832f1ba51a5e6e583351b9d12ce012801901e50ece03580650d2e0ecc643833d1ba50ece37483390d2e0ca420a806b00ce0ecc08784b3178a2e9c6ab81151afd1f062b085b689670ecc08786e90d2e02d403387c1032e12ca3e0c117022a2c1a259c06b00ce35040898cfe87671ba434b83b30f8212cc19e806b00d2019c00c80271b6e357469681370196360c3298e270bc620c40e18d9e89670ce419e869707620ca420a806b0e161bf42c686bf0d8a1af434e86071bea12cc581870497630f04538c45514e12c0e6f182ff08311bce2bf8ba0896712cc38385170e1a132e2b385ba896715a424884cb096607bc37947c182621bb2375c243044a2c0a374c69700ca01ac64f86eb075e0ecc374810f026204dc6208c6300ca01ac0338c4d02ba032c0348c770cc6089415c8c8c8dd70194035808f0116326c62a842f0dd51ba6035869700ca02d4374819718c51ba6194841500d61a5c032841900ce31341d88ca1066e32545d38c4102221c2c37e84e705fe1c1234bc33306620ebc1d883b30652105405b80b500d201943e08c8b0df631f43748419021e1a5c23d86eb0b82316432b8c928dd310543e0806506620ccc202832b19320ca437d8ba71892032c0348c7d016e02d45e286f702ba04443748697044a11ec2e08c928d2f0cc41998065082a0ca41958c99174e312437d87c1016a1a5c37b8137032d2e9e09883e508311a5e0ae841b01961a5c76d8c590c0610bc59f87a719491ece012801901d51e9e16683548dd702d43d3405b80b6090c11286eb16051e8e35f87a19caa08e23c0c7a10b191dae0e0850d096d1ba633184050dd11d8e0358065190e0cc46454005802a00143d946fb80d6019c0328c530662313237bc06b00ca31a41988c62882b105421b82710dee103437d46f7886e09c420a86f70de61c0c3b5855f00d601a4032802500321f041d886fd057e2e9c75486f50b6e06e422a80f1170e30dc19e8d0e89f3143427c475580d61d5419983391a491d56035806518820cac61f44158ea6103420a47538af209b421d4415821e1dac03280250032105421b875506660cc43c08753080603c45d887628f03019c3aa833300ca0cc4629832b1932163c01480190f022e8418683e5189204441628c688f0301943aa833100d20ccc63e810f004a))) (q (q (ReplayFast.packedGroup 6 0x165c30e855b1996168c1a58cf90b96183c57d828f01020e0c48284f70abe30344808427085215d4145855107a72e4c26c40818ab6165c66a85c90c66235446e86b3112e124c0e083d30452020267cc55b069631bc4384cf3838233c6114823897f3165c66a8cdc8c3b218430e8a43980e1bf61d383688c3b2234517834b110222241c1c2e70a0e156c2e785c914861874319838304261bf2374c6e90b552e461478c0c8d67156c2cb8cd507b3173c30f85ab0c560f62312c55b18dd13de24a84f287031424283899c843b0d2c0fd8cef17f213dc5c8888311ce16a443588cf11c6070441386af0d6618cc3128b1f070208725c8c4f7087a2eec22488db172223625ddc55f17052e461a581fb19de2fe427b844911aa209c357844911022b163608e45089221a40e08dee89ef33bc5fc84f711ce07ec1a58bbb11c513de6778bf903f6168c1a5855b051e2b1427b890d13ae22344878875120630342ca81c1085227b44518ae195c216aa27bc55b19aa13da562c55b19de2fe40fd8ac513ae22344878875120616540e085ab0c4a086a562c1fb069633542cb8bbb0ab62e4448349ed851e08bc14f828693af27b4286850b13ad27b64f6850f158933be018820a97f320c4677803505ba0b445fc4cef86d206c47124ced99d6233c22388e099d7112422288d299d313a44284ce780a2027a672c569199d338e35186a50c56187c671823c9703136c5c04c2596ea3092671c53507b533762ad85ab0b9e1734417862b0c3e1afc29385670b1a37bc1eb84ad120d3356283850511a9303e1e7814d086918e62d182a3181e140c21485470c710ab6156857d0a05333e2ae882e99970b5c1d1836899930e9c29047638ec6140a64bc59709261414648ce230961321611487a298df165c2498505171531b63ec872298cf125c630c57f0aa908ee786823b045228ea4c5c4ed09c2262a581cb031c91314672b858c9897155c2ac8a268f9700643e54c478172043261fc0e5047530f60fd8a428b17039c2c548278a0a209a61ac56b0b0d2f7e2cb84950ad22f7a603c2dd05a212ea0d8c1b1034612f2371cc070dc530c63248e4d0b7930b617c8b6a9857098c613c17701b20542612ce4918471afc72a868107b11c362b3870d0d5d0f261d383c906dd308620880ee98371abc722823e9833039c4054c17821a0ff2581cb030d7d304e1e5855498230f2c0848a5881c7153c08480e2839300840e44c0f8a0614e42db4c0d8abe16da34ac6950b1909f613e8e4b0b25302e0d184608dcb183c37285bc980f1b042df4c059c8a08ea50cc5570ab628625ffc16f01752fb62708aee9003039c4004be98b2a173435f85be8f0b00643c24be78d7e161a5f2c34702752f6600c8726978b0f74344823e977715645214bb58352083a5d7c5730a05290e2cb850514850f661ec85350475290e2498a42974316545c8c567105d2e16313858c9403159c2b58a00940f166c2cb8a0689ef165c27b4a2f8b2a165c517475b82ca1d6a013c4db004d171606285c4964f0184593465582d6195237ec5050df91ece19a87b28293059c0a44b6d889e2db25bfc56316fd1a9e06086a68da70304369434d818e0d320efc1ab03bd2c7e2828b1e960305f475b408380be020a31cc28f0c7125762d085a302aa00cc2cf815301720dbc0bc80088eb3143c3ac4047808e383a216c17b0859164627e85909063007c10547d98116023413e478d8b2a172a3b1c54705091c3636085868e1708bc130470789be06ec28680f483bf09240f54005800a077a382c49909791b9e08a86e68e073a0403b41dd800a0772380c3ad0302170423d419f833e2e4237fc05501e51bee22086fa8dfb0b9c58f46fb8892234237bc3330ce11bd617382e512b9076e0cd822503b51bce1e184348ddb05ec0694667894600da30cc2b1051e0a2a2fdc1a90415118e23185fb10c206f443845fb837206ec4444463908a215c0e088468577008407540b780a6027205ac50b095d009e2b48491170a161a011c50b1bfd006600c802300ce019437d8c4e8047009c00c806706662eea00cc02700460cbc19983350032379202dc45507cd008e15d80230032118c0888619016a065c5f2402988820efc1eb4019816e0ca401180270576019402d8463022600641ff8bc518c900660148019061a1bcc03480650bf6199c2628c788ccf1f64073878c8bf70194654446380461bb202dc0b705be008c15d80cb01ca0ca4088815d08c611f42fd84190e162ebc35f86c51db61a743028e270bc6016c5d8870509ce0cfc01e80c300ea13e437a405b88c60aec08880230bf62ebc36386210d8a1814385847d065210641ef80b705be009c035806900ce1bf4223848108b20e845f683fd176a160c2bd870709c20cfc02d8db88bf7008c2018b870575118e15d811100461c0c20482bb0222008c381832902ba0b7c06580270052006438583ff061a1bfc76d860b0bf61bdc3338e490742118c35f8441077e301237bc5650ad22e8438346678652008c15d81110e160ffc37f802900320c345f482df1c921afc35e86811bea199c2dd870c8ccf01ac033857b08da2e841fe8b71077a1c0422083d6876716ec6fb8e48816f008c15d8029003202dc08883b30e062c0401182bb0cce0bfc5c34667857602dc088802306520ecc381802900320ffc18640b7804e) (ReplayFast.packedGroup 6 0x13ce24984f2952f0b9c54b45cf8382173a4cfc2a30da90f561ea899e952f0b9454b4e2185c613ac27c4d3d9a7a12c2333c57f0aaa128433342f785ee0e2a55ec56b1579385617883e6861701641854e058a1a381255ec4930a0a2af2708c0c70245382e0e0860e9c0b15640e085c90c6718cc722823f047203942998e0507cd2af62748abc93ef143428289f69313136c27489889a4f33ac678470b845e349c385462f838218ba11bc2371a4918be31789ac84df09bc21d43d981ce0f62704c44501ce1ba2702c2df09691b963728e03892613d25e9c59717a5203e0dd880e99ab16642cb89e4979707045a3cbcb168d13260eb84c88cff01ac33f4ab981ce2ae24ebccd513ad325e2ac8c9696b308a45ac469b81ce1a6a700c4bb1bef01640e14d698b4635a260fce491bee16f25d0c55717411c361d28c1e883b10743864dfd8a6a356a5acc0e716b2190a6f9cb63097537be02c8de39cba0c226f0c5fb1b7f092c1424d7f854635fa57fc5950b2e2bfa6b0c3a506d12bb60738642957308a46c34ab1892e1182509c26b147124ce4998ab093bf15ec6b349cf9c7e39224d4c9a90a1e141c4ef49a9957214244e743818702284c4d44ad595f617ec14f8d609567007c01a830895632acc223843f15612ace559844315a90e0e2b0838295332a342238a989087165c576482f908618ac11c852f0a5220ba528c56b0ad229426cfc44507b9366611a828494d3159c2b5856914d136462ab8b849427143c5094287850e0a2404a82349b17024c04a8288846b08d411b80369aff0a2404a8d7e9b0f157471048438d92210a6bfc2a31c8d35a614285910aa9359e15185029acb0bfc168836895a32b44283850913b52b464fc850f15a12b3e56785070a122762567c9f70a1e2b3a6b0c5830e1530fe1de8535187d356e0dc8238883b13842df8be90d7a37d420e8b1e987f30fc1f34d57834e070a576c5950b322bb26a7c1b919e1333e2b58cce904f2bec14f88269a8f0b441b64c05980a148c29787829a8316fc3d0cdff0d7e14cc3d04d3d8a522f2a55bc50d156d34e6481850d10e9345e2d18d169a6b07040de89209a67116c58f4ab783822ada251c58109461552696c1c1037a249a695c8fd087e23ca693c5fb05093496105828a9a07221c21f88848103340c6928080980b155c6024d259582348e2b18455170534862ab882e89030ec42404d1b8a12278a2c4c5570b11345e1178b7e9a07020467fc44d19fb158c5c14cfb89d2217a386c4e10e1a13da67cc0e50c91301666785c90a523012675c1b9130d33a6282850910e11bc6378823e99bb236c22388fc990b23dc22388d498df37c45334b49910e111c4404ae1889a0f0c56bc05900aa0f9a55bc55d15c1210656b8443156d1ce65a4820a8103020439c88411c5e025c1d3836f006a0b74290820b15f6079c637854709b131be14780bb187b082c1508284983715742e64c0f83821c4a58dc45b16352fe65fc88de981738fc2df4bf9887e2382590c50516422de258dc4f71cee2c7a3b1c50d0b991ce604087388d472c6c3514739851e0a8c3b183a70e720dba5e9ce2316f12d2624e8c0a94ff18ac53f4b1f8ada16ea562c2e715052b061d38c1e957b06ec6ff4a7f8a5208e251ac441088a23b2499c4410892111455e47a381ce309239cc03504151c4e0dc89768d372d641ee46398452118c11c45f58bea19aa317c1bd12510876222889c81030874040421f892215a477d4099845215c429b40818102113c60785a3043e0264475886b11ce220c284862f0c7223a2317c72d06ba0d8404b862e8c730d2c2b38e490d7e395435684f711ca2f540d982390a6613ca04cc21f0102113c1a5888310d6239c471850903820262317c61d0ac2113c1018521072615d41818037078e069a30ec4bf097a0c0c51a45cf837a24721eac1bb1265087e040821f089e173a1c1c5831691087e040844f0b46087c1c183d50c3a07043178b91121918be286834b0133124c04c46258ab62b0230ec5a3172221da1eac5a31722223a1c1cbbb12090c4607387fa843f087c1c1890f10ea240c2ca85670382143466e8e490d7e1a7472a823f04720f54188460f990a37c21c1c21f0102113c1ae80970706123430784930a0a025c1a5861d0382026634d80988c3b1c4c30e460f891a1ce430e4383843e02041c1844f0696183c312844511fe21bc44e8567038208a43d18e488c1f156c1a5860f038218bc2228b8315f60a7c31c85390bf61c2c13588008c5f14142cb85cb0c020262307c55b10de2bec2228c3c8707165c2ad88f7120e21c42228382843f2234040844f06ba087c24680970e32187210fc889110e111430740998926141458f82df07260264279862f043d290e2228886904f17ec38546b381de2d2a31ccafb03f6306c413461d832602ea307c55b069631ba1c1c56717a50206040821d851e18e2040c081087a173c10e8081070623ac441886b11ce10f42d485a311c6124c0e08afb051e303444c88e90ade33a46ff4383887a112444083830b9f15845c1438399d6112446c834b0706102446d43838892235424985a9158a1abc27940818102220c1c18a4311c50e0e1a588e70aba31ba040c61d0102236448788750706290c48143838b2a143c0e082e70ab6173c2e4861f0c6629fc25a40819486087430e8bf919aa)) (q (ReplayFast.packedGroup 6 0x20ba123c71d048e1dbc3988737812e1ccc10b844305ee1caa398c60d042f1cc422484450e56085c39b476f8ede1ca23bdc443087e1efc10b87c48edf1864276871087231dbc7748768848f091c30686190e7a3ba41c887330e8a1cac2cc85070aae20bc67281b317aa1d0239ec6190e7a13a438842478c32091c61287308723115417f83908ef31de43e8843f0f9d1de622184470fb51d4630c875109d2138c3bc8bd50ef52d5e22a8b569e13025c04882f9071939d61478e749e0f0a9c36a474b866a19c230cc74b0ea604640588753012a024c77b82a30c32151c15c843a9e0b08bc73a4f03803600b40e18bd49e03070c2a884bc9dff32cc2568cbc9b1f07f46c74efd812e025426046738ce6184c0a34efb88060c3277cc1191def0254049828f05113bd61e3836a9de716d417c8393040612fa5f1c45505fe2f8c51f48ad916211144564ef191d2111447e4eef8b523b362748ecc9dd711144714ee9812a025c3544c29965230a41998c1c9dcf15042d98e7502313b9628587a09dc715ac59c8cf09dbf0e1c3ef4d35926a287c0dd89a299d734d467589e69dbb14cc11c4c0f981e15842b18edd1239303e2b08563181d3b760de89dc8f571eac39346278c4e2e025f3c50d17cd38361cc8e0d0e4d3b5e0b48bf68f5f03143d74bd38a0a2f4a769c0b91c393b3e47480e7111d35a6086803103d513262c08268885b06f43eb442b8ae21322141c283085a35a216dc2db08560dba3c0c0e50f011f863f086ed8dda10ca5f3c1c10f412a0e5418be69d9b06f43d04ec9875a1d92762c57b08f2140a2ecc2950ad6138c12285d90b7d39661e38e58848b075c1224ec380ba017c0318c4c97270fb45c94d418ace14346a04ebf8ac6168422685b69d7b116c2654999938626640de891684f3396c1688008845b0a54116827894fb07ec09e8277051229f2493c98d127607044934a27837206ec51347e58fca27ec0dc89b48fcb06f40dd89968f231f943bf81c10f2109460f681e904a2175a75dc3a5085e2e5a75cc3a5172d3ade20d81509a2308941118d109a77057c69d4eb5807601da69ec34b086509ee116827a999f05ec0a7418d811a022c66640f982ba17dc0c680f88bef044465c45f18bee17c261cc1a903cd2cf602480f093ab07d461c49c986c61f823d0c7a10a4a34f23d0c7a10b0d1286250891a8f970c8c7218e348f9301640e544a18942276427184e909da27544e989c90f8f0c842bf849716d61f1c5ea44a19236100c20684a08f8f0bf477384d88943272427284eb13aa39ac4e9432389420c8c26c47bd8ab22cf4292852319211e6e2b485ba8f2f0e941b34785832e114c36d41d180ba07423bac16b17ed1c9e1ce82cd06290ade15b85b681ff05ac07f408397e21ec404146f3889a1bca37cc4470b99091611682448d2f0bec25d40278df2009c2bb84010f95009e37c857f0032009c20087c8804f160c37c87270032159420087970452009c3ba869701ca1e0a3bac6f90b0615ec393801908021e5c3e687350f7a111c3ba85950a1e333a013c0190af610043e685950b061e5c39a80270f7a111c66787bd0a1e1dd2013c2df00320bfc3e380270a1a1dd2393c4010f091be62bb87470e321cd42c180190e4e1e5c3cd840f088a1e8c37c47278aca392435f8e55003219245c3840f0e4d3ace089811118d130fe72a859b045614dc2e6843d187d3abe2c08c5f0aa209a2756c2fb16d53aa60d7820a9d4f13540f445c5873217125fec11117f913ce28284f29c07141470142f788aa0bda5fcc59d0f8128d651a8bf896f314145bc4bbf88962efa544c5951511312e2ae8c4a8dd701843754ea180be3ab25edc05f17b51ebe19c804100ed194e08a85c50666389c329801300061eba74fc04b1ca51d8e2ac87629677156459d4e9d88861722747c44b1d1d3a6e71e80ec9d2b01240424e9388e21232748c51b01750aa615480ba9d1f119c2464e8d809a02121c8c091012e0e42745c093012e10e2742c10904c93a0e2a98a489cff126c17a84ba9cf312fc25e849b061139de15e80089533134c2aa4a91953211142248a9098bf160426c4c3b86da00220d8c1b1041d2f0e24e84bc977f11944a842139b2e336c1098dc0970b2efc62f8bc3187517f62768b8489eb07f472885fd09e92a262cd8597151129ee287850914f5304e2bf8c129ceb024c04a828a9cc3025c7304e6f8b4239ba738c4ed09c22652737ce4316f70f1c5bd4e6b96d637bc5ea4e4b893212f47258e6780b212ea353c0450d4d38062a881a51c0139960bb80d90219398e01887ea9cc30b4401b4be98aae2fa272ec36d09360b442304e5b9d42002272cc2db06cd28662ae8a1895bf358421c4aad8b02390c2aa4a3194622f1456f4967955a138c4b341f7837207da728c1b90b2537b613280dd0aa926164be8029130937ae6f5875d1bd9321e198833d190d0fc61f483f1034d393e2c18c129c9b08242604e4b8932130457884bc9c8708c47214e4787f20fb42aa4bdf8aae2f7a721c233006d307e2b38c1e8767159c1d94485888e0ec424243cb8b060f2c11985549c7f11643714e378206060a71ac5831cb538ae082825e9c4b29bc20c4e2380ae03c270dc10b14b1035e06a80d70aa91f5e5ae85be8dc71b8c26546f183821bc21adce1b0fae0d6c70f4beb97d608e26a0c1c11a81) (ReplayFast.packedGroup 6 0xe842fa8cad06ee0c6a314c17f030205d4656805d19610c666638e330d42012c5588eff102501ee0f38101195a331c12081e90986056407e860b1c4e19b42f18731185e0cd403d80070631171e65981f5198d0b6e305866d063508160078cb7063a130c59b4199998e017661780c300ba07d46598e6916661cf412084c3197e0cd432e8cc502f632bc2e3860b1c4e19b42f18077000e18b4661405d985e030c65d8159017201745978b2d0f8609047348cb3007e07b40f38c3900ea130c26984d5033232dc2ee85e10bae32fc111876f0c521edc1d08cc1198a0b6c0bd84f1040a32ba3e1cc2f018605643e28cb3007e1f0c03a47c5985e030c39e8cbf066a197403e8cc50bba05ec75187658b8e32ba39ec4d51665197606183a10ca6330a2f9c24103cd04fe06281d0800b0cd40f984c5000901be656873719621f1412081e9098601bc7198e0f021e0ca409f8be5068a32f46618cbf05960e6418b83778cd2389c07e406f995a1cdc65887c5198e008401c804b009a3bfc65c824b197604e465e8cc719860cdc39b8cb1018e017c0438345197e0e6416587650cca19a476385d10be61dbc1758cb706e20ddc27f8d6106da331420d806e83c71cf40fa8cb3197200461278e68801b05a402f8243001a3b2c7558ee10022078a006c00b001a19723e2c15d02be32b412b8cba8f873a0474347bf821e04540868cac8f6b2cbc596803101be1ed42aa8e4f0afe07aa3dac031099e1ccc0f5478f873629823bdc06501751dbe04682231d950b5616a8b0c8edb32e41278cac8ecb0c5c26184c5196a07a400f8e328ec303b465c475f865632f402683290e6202123a8c3170e8b13146634741803a2c2a39ec0c500f113be27783168e6f0b1465c45f5849e32e2277c5f509dd1cce1258cb88e6304e465c472b82ea331238ec217198d1c261cc8cc2824b049465c47018a1a142c4ed43f587ea0fac2aa418382aa060a373c0c31db11b0e7218a488d571fcc43580e710c10dde3558d2f06ee330a355c37d06e63302102c27704091aa62f686739d622ff2338c8c50cb713a442640f380ae03ca32bc10f01dd18662078e0e8c1317945fa45798e120eda243c66317b6004c18a4425884a365c6d981ef1915109621281f303e231aa212cd8903ea31d2211c80511ca039c44543f182f610940a9426f983222420cfce010389051e6ba81f318b503ee0fa81f118b9033e222885080cf037c0a740198af209ba00ac01508b2104420180190a26233445f85110ff6033c03385ba819f1b8434088c115da21fa00cc5850c3211dc00c40678ada15bc3a98a44802b051c123851107de033c0a3842301f60cd419883f1030205ec6478c570806019c63c84c5044a090c32d86090c1639ec336819f03c6320400a84ff063a0e7465143f1828e0fc400cc515003202ea211c3f307de033c21183350662313a211c3f307de033c211833318a503ee00c83ef019e051c1f88423066603ec35c8c9281f70fbc06784230666322c28883ef019e006428a814707e21d94211833318d2031c1cc80fb18fa195c62c817b0175108e00c85150a22051c1f887651952361470e86b902fe05ec6ef8d5f1ae627f4120824303da36e20a3c3ef019e051c3d984151bca0cbc654441586660cac64c414787de033c07681471bae0cac6e74147865a0cc46e640ed8272021a067c0ed003214540a38ca10ce20fc406780ba87e3006c0178ee91df5033e0768de9028e3284338851102fe06040ba817b1aba35c46e980fb019e36da07dc59f0abe019c1ef8250819f03140ac8ddd1b060454067808b044a090c07d8ea11d620ebc600414781da021c09c8dd281db03b40438147048f013470741478272372c19b8dd081db006428a82170eca144428980ed193a318c19b8c95048e1024063847b0e0205fc0bd8403191a313462a8067019e31dc0a38243072e196c64d860309fe3a643618c7e848f144c28a8511193a00643b28c63048e0fc40bd8e1c87e32d041b18b8d08060b265718306848f031c27883e3090e0fc40338c9b18ee0e5c0a3841b089e10941838c550e0a1aa40ad80590a760c2413a82c90ce60d620a3c47b0e0205fc0bd8c8d189a195c62a40ed8032145410b87650a22144c2cf855f0ce20cf46c080c3048e16dc1f1848700ce36d40f980ed08f61c040ac817f1bb61b9c6ac40ed87e2030c20d844f084a38f41838d6f0e0a1aa40ad8059040614ec66f82750076051c30885e100ea043c08b80ed1a510fc61c284231d71091e19e8671080616d400c8515042e1d946c0851100ce36d4123830706e20fc46ce84150186015c0298d2919be045c41f8bf0882b0c1c18682d1013a0e3a1f8c059061a00d43e442478abe1c1402c824703861c12123c7050b3e0fc2033c59f16661c1403381eb03bf007c01a830c80cf157c2bc843b03d2077c00f86aa804f329c19a8de6803310242898027082a116439a806b00ce00643e6845b07fa0f1c3e14217848e1cf41c8811904d6085c774801b012a00b40e18bd50ea21db43f4878f0f6a06e46c74391803600b47808e74842f1864271873d09560e4410b84e10ebe3c243b0834f0a0e125438e85990aae2e2a394c3c118c11c7620d87370ef5085e399873d0e3a085c30c871109c61d0210bc6191dd2183410b855717aa06cc3a2871109da1ca4616872b0a0e))))) (q (q (q (ReplayFast.packedGroup 6 0x3b1c09140d981b232bc07080df00c232b402580c900622cbc59680ad015603dc0f582411d5605a43da8cba801f00c40a08cb50be6050465a814900c232b40b580a7197e036465780e101be012c0648031165e2cb407f860b0cda02b4755808d011e003c65b8cc1063a0a042618bb503d6140412c8554829332ec0538cbf01920184656814901fe182c3368eb1028232d40b5805f009602b4755876f040905260a08cb504820184053845901b232bc070803117c207aa0a0c061195a05ac02580c9015a03dc7558141048632c415e8cba81ef03646578033006202340478cb701ee33020a0c0ad00c232b40b5804b0192198c75585f704860ae465d41238356021207bc3a709fe083c0a6836e81b300940158001015a02ec0308cad02c6022c0538cbf00be012c1ca83a71bf23304661866d059a048c18a40a781b232d40308cad01ee090c0538cba81b3036407bc061195a012c06480f7072a0ea41d18cc51982330c0b5808f00f63aaa06cc0310be5018601580250002018405d40a7857232e2030c061075632fa030ccc3014e32d4056839500c20364657808b00960eb41d38cc51982059c091814081bb0dbc1b4844f086902b603d8cc2814f17d4056406f89a2135c2aa404b814e0374025823300de2cbc5968223196e13f472740dd814e02b601881e680df029c064803101ee0eac1d683a7198632fc6628cc1015a07ac120812300de32b407f8e290e4d01be01880a7015a07ac5978b2d01ba097412b8cbb1d5201ba091c3330ebe30ba056c0f7075632fc1d38cc1059a0eb46628cc3014e02b40648033003a00940158b2f165a130c6638331062e199474c812304ea08d40a480ab01c232ba091c0f70a3e130c1d38cc1075a33141d58cbf014e03240188001041e32dc1118cbb05622c0412080f98caa32b207bc0250056000405d40ab899e2a62054c5fb0519029e000802b014e009405d40a7996a330c1108cb7044a32ec05380c9006200045978b2d075a331407b80a905620af41078241046632c415c84fd08fe37b412d80f9195902a61d38cc1075632fc16683ad198a00946618221196e089465d80ad015602a40648033003a00ac13a8235050209fc657841f0292184430a8ec704220d642788e3b1966066c00b803f185e1d7c3a840f7844232dc018851d041501d61d384fb166101be1118cb680230c5c006cec70cfa0d32005c3ab00021c743bd4001801630bc00083290ec1002e0008cc3067a331a000ccc300020e6c66281a907de32fa000ccc302b21cdc6588001185e002c65d817d02f206046568b11198a003476d860b0bf20d32006c1a9197e17dc1a280ec8017330c03d807500161cdc6588011196a01840ac8225001a32b40bf878f198900360088cb5198601ec112800c8017330c03d8011196a022c0548caf02ee05e4656800d1975000639b8cb1198601ec0088cb500de022c000800b195e05dc0bc8cad19760454381879880df330c03d8075002232d40ac8cc703e601bc73e407b818e03da03ac4c3035232fc03a8c2f068a1cdc65881a9197e330c0088cb501720c9c5798021059e0b64660838d010a023c58e810f020632b43758cbb02f20604657836b198a107c5474075898606a465f8cc3002232d40308159017201d40d6832715e60b3c660808f163a048a03ac011196a08940ec81d5197601ec0cc8074835b130c0d48cbf002232d40ac80b90682331c65e81f300820744046808f011632dc6608caf09fe05e476285208353004465a81a9195a05f465d822502b205dc657808b198605c465880c702fe331403081ad185e0ccc3c741ad835232b40d68127010d079619586b6835b330c0d48cad02ee32bc0458159002232d403081711962031c0be8cbb044a05fc66283290f1d06ae1948347198e1a3465e41a98356330c39b8cb1035232ec0c08cc508fe0e6406381ad06520eec18d41ad99861cdc6588399018e194c3b08c2e835700443a28cb48353330c39b8cb10732031c0088cb5044a1d14006406f844a32ec03d806f03333a0403e407b82e605f46588115195901be0ac817d02f201bc656407582e605f40bc8cb10eca32b2008c011165e2cb465c824f03da134c5c9404b8e6632ea008ccad002201d40f4807b1d4e130c65f804b185e049608a80f78e6e32c2025ccc7021e38cc043804b009a0ca465e8eff0596330c1cc84ee80eb007c1258c2f00ea32c407b872a80eb01d465640f7834232cc01f81a9196e02340088159196205cc65d8223198e330c19e80c50736074203acc2f0022030c08a807b034232cc01f80750bba3a8c0cc815901ed01be5888eda80bb007c30c8e32802301bc656801100ba06ac0f3801f024a38ca0d5c06f0ed900460378cad021e00446178e33003e17d40f3401180de32b465c80110b8d01be0d5824100de30bc02e811500e632c42e3816f02ea06845998b11198a3a9c2618cbf01fe0e8416d41ab83ce007c0d081ab021e38cc2e38c2e8357079c0d581ad165e2cb41fa81e7003e017470783290e6e32c461c8cb7011a07b42618159197e330c06383990636121c33482231c4e32ec07bcedb02f22c42037c31903ca03dc037431983d2007c125c7311c6501766638c2f03ea32cc65c8e69049e092c656805d058a32c203dc1e9198e3a9c65f81e70482130c0ac807b063230bc19a8629198a) (q (ReplayFast.packedGroup 6 0x144c3b74773953e2a5c554476f8b2e23223b6c57b12a21d1e7328b708e331c642068bd88e6b0b2c174472d81ce1df238ccbd90802101c20787350e8e2e1c3968445184a1c623b2c11502222c123b0c44d14ed1d7e1698a588ea30e6418a47458b323a72052c0a500ed121e28584868def141c6c8454d8a9a1bdc57a84eb15551bde27284df155115364b2898d09ba264a20ac41519522c1c6f445478ad215ac4a343d38aa2151c2a6855307a5105637b84151941068624e81a109790abe1578ec48e7b2de4279caeb09e51cde77588f68e6733ac69a473181262ffa1e6c5a10aaa0f3c1e6803682d3111c42a41658b2a166c545416382ca058c0ae81691ac50596398815b02ca34fa398cd3b1a6d1cae04a8e1c8e530a3c142471d8102156a384c70910ba136c42c470989be13a4484470382c205ac6a246f58c5e24f4376c1bb037a26b2373c449117d1b96474844911b51b760be8171058d1b660be810c8d27114c05bc38f016e0e2a346c68d158e143c4f7468d8a1a142c4ec468993ee27bc2848af88943143428584a08d070e9c5cb44cf85be12fa071c4cf01c519fe34486428cd716642cd8a0281c305540a98c2701c200cc05c832707f902b62da80ac8ccb05ec0a9465d880203ba267c15501c200cc2c184cf02a6309c05c817b1c3605e40378326894f390c01b84a716fd19562b484e30b0d194e67d89068c77231c271884c88571254215462d874e0d9a137c26f11d5038e2a880e28c53233427389068c332eac32146159d9e2022308cd551a9212b46a844a99a0a3acc6a242d58aa20b52033c0670952053a28fc22b037a147a305c4990a4117f65ce8e8d072501be2d985af00de09a22fbc4650919088e11282231b4917d62f88b708be72efc2328773091917c61f9879d12a117be14a8c308337066c21c44cf81be05521ecc15b099d0b7628583d880eb0b7403a4415866210522ebc5630e5110b6274842c8b97057437345c7873a1e9a0f2c39903c9001e0978006814f025c053457588aa38522b8c0bd1d690c8e2bf832280d301a4760455b889a28720c6c089031910762ab841c80cb019474f452b8a0a1b9228fc505168d14762ae882e8a0314245e544fd8b422dea251c28f1afd08c611884a289f7139c4c544ef974a2fda26bc28f050d134e02a8e52899f02fc0c544b1870e1eb215ac2b50b6d12be2178e1e890f111c1738a82848b15c4122448183d22ccc5e1445d8aea2e7c7348bd4886b125c51f43d988922b121ddc45309190ebe1c08d2087430bfc5b5437795c21a4a00ac0150a410d6611780df0ee50d560b0815f0db90c6e2ac855b15350c662af85771cb2155218bc2f909750b6e73186fe85b3015c1f28e9a85ab004413242cf9af2353408a8c748577156c34141a98352140a158c29f045e28e2146c56b0b1109fe14a89c684eb06f412b425d889e2dda12dc475078e28da022c04505d217c404d42578aba172c2d586010c56095a12cc50d03821a7472a82579dba12c2007c00f0a9e2722126c55d1c11092e5ae8a2c848711142ae83d884230d1c183420f888e1202102c3990ca507d62a88233046237ca0f5c22b17d5078e1e183630fc20f9a0eec3af08ba302a0ecc04b04062db20eac2a91d8a3a420d6c2f9097d06ae26d85691da106a676482c68337053c0aa817b086506660cc896f12be0664170896083331bd44af41498726113c1b7838c828f172429584ae828b1bb45a04141889a210c4878141080223320a0c4031222155c22a88dd0a0e10f42fe885e824b08ac76841238e0a016436640fb824603ec0a3812508fe2ea2092cd8d03e631c207dc0fb03ea07c463d847f18f1048e0918d771b4611fc6d04123824604940f78d7b08fe36ea092cc6908fe32aa091cba31b7103fe2cf85b681f314ac6ff40f79c1e04a206ccdc91b8209dc6b640ad87260e3c168836e80f717ec264407980660aea035cd531a3a044c64440618c76353a02fc1fd045900961488c1e801f0d8c260400b8aa21514130400780921b62002c39b01820dd420f81450c2a184c10885ef06aa001c04d400383422ccc0e28df716d50006663800b185e085c00184c3001e000465a805f166602b4659803f00c232fc19a8079074e17740128cc08003000c10b8001098a19fc65f40039972000c15c800b185e01a465a81f300d632fc0568cbb044a1c2400240118bae07a2002c33503b9000e10b800b185e000466180bb00f60cf41ca83ab074e0eb465f8cc1198a0934047866b1d8e19b473d85e70006003c3db803f19662ccc0028cb4801f002c61781f303ea32d45998cb28007085c661800b185e0e9c66083ab197e093433685e70cd639ec763808f075a33141ca833d00f6001465a84d30006078c03b81251959000e0058c2f001e2cbc5968003008200fc65e8cb31cd2068416a824104aa03e2002c00b185e003c00081f3164e001403e8cbb04821efc15e8cb0801700040328cc7042e002c28c80ba8017002c65f8cc7063232d426282170e6e32c40328001014e330c05d8cc107320cc41d682cd00223312053c3a70ef501865978b2d07d6094465c405f800239ca025c49908c1009674b8726801f029c65f87091986003c0258cb0801f00ac012800f1d923312025c0f7015a036465a80a7197e0184656805f0096032400e815d0ca6198c7658c2f021e) (ReplayFast.packedGroup 6 0xff2080c98f09c62bda069c4db09d22652056c4e315dd029e27d878f09f61efc4b0405b80b60a9428c807a80b7144428b805b04d6160410b82551512034c0808195058e16d420b848d0c520eb422c82ad08d208c405380ac846316144eb8619063504062c0805b04d6144412a80d30a2e2a242c282170462146431480bb031e040416382631d06097c2da84d504660bc473680f307261fa44eb8e2508b20c6a178c1010ace16142ab813b1c4a011c123845908ee0e4c2dd893313ae176a12ac28f0e1508c6207805a81a7101402dc0d301de016a069c3ff00b603bc0698afb053e08bc2c085110ab617ec38e818387e609a2069c0d300b603bc28c807b054a085c22a81831cda0e4a0c1c4550ac6160402b83e105e209e430e86d701560982069c05b0a22145c54480e50aae275c0c186290ace034c72486bf0d821a0412a84ed09ce06644c38d9f12ed034e0c180d30a2e18a42b3851101722a2402d89d700f213341b48145878611340a2418380b6034c08f832108020d240c3818281a7016c07783c100b608c428b86290ace14444eb8a8901a601e42658d610a4e1f2c23d452788e61332265c05b01a608c428b86290ace14444eb8a890de6133212aca910b9108c632e805a8307388c59e834880f7085c05d405b80f6085c28885190176016c2298193091a11a41ad80a78f6a1a4a02dc2170a3202ec288805b13da052c2ad405b80b6161420c82170a3202ec15285810642042c75780a702ea0b1412a8262814f146410b80bb054a0c8428b80a708b20ecc32940a7814e042c6088182814f0f1c23b8e1a80f714440538231045e0a7c265846500f5132e04087950ab508c611885110a2e2a2405389d7080e18a42b384cc8637155c2e686e1099508c6053851108961e542328ccb182217ca053c05b0a2e029c288855b13ae24cc2a984e90a4e2144173884e814f085c18d83c70b4214442c080a7045e2bec04085911045029e2c2805b078e10641908e1b182208c41a4814f014e3bd2118c05b060e101c11846198df62ad422188de8aa7200c5d0880515d22a1c30c8a288a4f210c2a985270dcd154e5d08cfb0f9908c602d82310a2224cc4eb85170aa51b9e2b386251009154e5d086528463016c1838511068208c457d85fb0b22317a118c21704620c6e2398477017508c602d83c7060e0d040c38e1b0a22053c77a82d1105d016e2c082310ec21b9c02d854b0a9e154c288831a8dcf08c43b0851113ae145c20086290ace1654266455b845e0a7c03d42318462144420083e30ab60bc428c836f016d156e28885170c52159c2ca89d7099b348437383cd89da139c42b42318802145c314823108b20eca118c55b05a2144441e855b05a216842b183c30462160410b83010c3a0f3401b84cd182120f62ad882f8a320da203dc9ed15f6309c03d4823886616c42aa480592fa13a456d42558aa609541fe47e9990a139c1e447e189da215a3c2c78507751d163a288de8fb7159c21f845b139d134e26983e686ef0f0c1bb47d1875a2dca3e7c22f053e30ac4f644a78b3e129a3e6ca2915b620f43968a868f33110447741a9854e06a21bbc5630b420dda395c59715091a8e35188be8dcf1cac46046418f321b9c546452b8a562314454887f085a2132295c019119909ee0fe852a82ff0a546fa8ed50c82116413d813d0de502a6117817f02f602a41344253984e09a200cc0190806094c46547cb889a10e2129c8c510fe219c1298be68f7f138c55347b783fa380a0d4c57d04d606a2395c44311790f26461844711790e2e23a87be863711542b1855507920f7c1c54275854e04641544243925e070448c41d588e21dca03aceef04e9019e28d81d4803322fc1218067063623143db86a30ede1724722887f00ea213400c81bd19e2225238cc7190e551cc638c8730879b1c641e644a78e32129a269c71909a5135e38c84d683531c640d441f58e3207d2333c7190ccd1f2638c87ca8d6b1c6435a41d58e320752361c7190d851f1638c8aac8f871c6451247a78e323b4a3d1c7191b310aa638c82a88ee71c64748476d8e323b2236cc7191cc11aee38c8e6e8d731c6435d461d8e32390a11ac71904690a1e38c82868ae71c6430e44ad8e322d8a233c7191d810f3e38c882286331c6435c42ad8e32387205dc719017500de38c80368487232c033831b118a1a8c3db876f0b921b045c0824284a7136c121c517118d019e204840b0ff6019c12188cb0f4621fa121c43d0f4e119c28b82ad0ed901d63b7887f1186090c3fd4067895a1dcc2b9851b0abe16741e7844f078e11d42898baf0a2e019c1b5807519960da418c83fd0066104412986d8879f1f0c256406782f2053c1e780668ee712b43b9844f0f8711d43e24773917e1e643e488c50a26145c3b7831b0f86172436087cd06361dcc557854d17a51f365c08a93154a258c27480b48f9312b4233844b0f8b145c3df47c38a16141454a47bf8af617d23ccc44911791a8e22288c2890f18942938d20816b112417384870a4a149c35180b4895b1c64256875302321e62256c8bf118a230425687b78a0a144c46444ad888212b23dac09d0042387a3d3c441118112b61df887f0ede232c28e8d91095a18923ccc51b03a91e3e27484db12c51cf61a7873c8efb15a42c4476f8ede1654466409f813e1f7c028804a8edf))) (q (q (ReplayFast.packedGroup 6 0x3e2102c0c30409154e24d8552878b0f142ba46278aba30fa141c55d0c4d0a061408282828f15640a347a3888a16223c7c29114f903e62d280f883c7113c0f1400582ce001204cc55d01311e162cd8b4e8f0702cc3d347219b161e8a0bcc5a1168605e2358ca891b2113b621f88ee882f239422288f887db10fc46943d39106112444042fd91ce112446c42f785f612fa12ac56b0ad2298a0fac54107a505262cd859712ad046e0d682f9062e080c24d8148804b009410b8066815b1424565402589da0fb408d84ed015a07d429083ab05fa000c2908417074e0eb42b0858504e607b4719829907c216d42458025058d07d608d84ed015a105c0018585038a104c1398254815b02b427683ec815b1c8408d80ad05f612fc34b849d09da0bdc0fa843d0d6107d60fa81c28e43046c27680ad05ee1c8435842f799920bda056c4ed015a0fb211bc14d046d02b627680ad19da1ac65d086b109c61a8e427850710b502b6276811b0a420e9c05b8783089e02b41d9845b0d4502b64c480ac8f0706b417c820307191d7e4ed844713d11d2e475844911b9087610e88988e433214274816982d2213a385c8e308922352384c709136a14144db47098a12143453246a390a613a4477469399d234e2338c897088e227232ec5950cb9199e2ca859714d519762cb890e89db046c3e384ec8cb722642248896895b12b4428463b8afe1c82276c65b09da13a432e8df10d7e395431d465d8006227a276c65d10ae382c42340cf89da033c4ba465d8006212232dc84509d221c231dcd4f111111ee287850713e5046e23d811b0c7511ee08d847a890f0b7c243411b8236000c32d8497097a06cc44a860f10fd196e08d86708ca31d2c3d98c95066e3272320cc8719120cd46e843cd880a09ca08dc3cd02362dac1828bd5042e158c00183c10a3239a40388d651c02398c14c86668c4b23bc22188d48bb7159c2de44878bb6121a154c2a90da918664a4860f127917ce50d860f14ad176e29683d689db111442a42a18c1e266a10dc44511fd05e61e386668237156c5ea81b30a2e15840018557023605e45508a41153a272c10d8a4119e2282a10dc5090ede18dc3158ed50b56017c21e8b8314d905e62ad8bd516d6016424b82a10ab62f545b5811b0ede06cc16f84970006155c28c85f30d46176c307888d13361424243411b8ab618640bc84ed0ab62f5428b8003036625f449f897b123a253c02f850903fa194408d821a82f313b40bc461997aa2dac02c8497054315845c1828f1cc62bc47008e5f1c761ca432e82a117dd176e451821d0c3105e62ad8bd516d6176c02c828f0b46158410b8e6315e23804333828b0e520f1c0bc83fa8c33218c284889310c607f431285310fa9176e2ad84970a322f5400188490bb617ce7318e5f0cba1a4c22985f306dd176e2ad851717aa06cc307888d122624f449686cf126915ce2b5822901ce1e0a2adc55b09ce196a2adc7e1118904c6163818f017504ae0958131058d0f7e2b084b907bd0abe521888280f70abc3b940038006146c157807a89c30bfc25d44d38b2a165c57e44cb89ee116469e44ad8892213a159c1b90495016e15985b68007000c203805a87db217c271890a85fb007417e878f0692105c100405b80060ffc02d43e18db612320fac01d060a07d42ed432189c62a4a0face7f0ac2085c25d854f0a92151426940658662311202dc05b00061584256810502160fb41908065006a1382032c05b0ac2000c256810502160fb419083e103ea0b7c32e8b8d09321e542658a2d0d7e16542ab806517410c8619083f30b3e1e120fac00300b612b41f683e1020a1b3425f87390a420c840d983a715f61e5426581f489c300840e18e788997190437d84e1108112b602d800307da12b4348855b0e0a01642cf85830ac2070c72f8e011c960c240d384cb070a0fa4162848c8ab71484190846b0ebd12b62c184bb0ab60ae42b943ed97aa397c5ea82030a222dac02c84970a32158410b865d0d762e221eec5610b3e12641e5406580ca1aac284868a83eb07d45d083811352092c0738a7b10310c7e28a8b9683eb159c5d08b030701019634085cd07ba26a2001c7090e16016c0018619095a0c7c2c18e631cbe2ccc10083a703ea0a641f68064895b016c3c780b9042e0c7c1568c1080cb158410b81a700ca12b41a4478f842e12fc5e184ac8c33016c001870b0f1e160c10b8e5f03ea042c05d41f5842e07d430c82b909951e3e38285208e5707a4005470b80b6000c5b582fd17aa16040e181a10e411c2620780028dcf219c28788bc8d6321cc28788d68cbb12ec35884bc87bf0f7c2aa4003800611ec31d46539ac20202314c61d16fd186610b85730976016430e848104d115ce2a885728ab715442ad45db842e12fc25e83050f8513362a884cc8b232c8c74684be8ae712740f482688ab71514265455385e612ea293c149074e0e3226ac4bf05e615ca266ce010979132e240826488f713b4270885887c339c44b340038b0a016c5b58bd500b2125c2b082170a32000c20c8e7f07821f1413c82a50175000e5ea826b0b02085c5b5805900061f22190ccc90d250c6e2738bec8463112c2db405b80b608c442b810189c62402069c0d302010bc62cd872a815b02b44c342639ca2260212ac0ef0462200c2318d088463161438441958782) (ReplayFast.packedGroup 6 0x2f0c129855110560b1a240c40f0015094e25e8bc30e55084e077821304a50b66203800a84a71aac68f414d860a0bd431440e3958239da005cbd504a606fc2b080e30b3a0a9c25f84bd0902002c1f186d681c7196c04382530e0a06fc4b18561029a1534163843d01420ad436d80e2858f121c35840e392c61c1432d81bf04a61a8c0a6854d090e158425f82c7060a0bd42d785b505b21b0c07186290ef217d2361c60d0be21b0a0a6c56105720afc75f8ac1108600242db843d029a1c742b389888e3b121c2c4414d857e160c0a646a387fe094a243cc51090d0ac613582b08cb71014129454d851e0a7c57d89ed1d7e151e2fd82b3984e097a129c4bf0a8e06fc559854d0cb6094c38289630565196e15381e9001612f22a6c547037e161432d44878d46121a159ca8919da36442a68381090e0fb41598ad084a71c140df8afb04162acc416414d845e0a7c7828afb13da262c129814d1a2e20c43e146f98ac212f42a485b68d470e041f685090a1e39444b9465b84d610622facbe90e99151e38281bf1e0e15842fa884305be258c32d874b0816151c2b485870d7e1a044e5454788462b742a38a2a8cb7159c2df86bf0d0224ba2fac5830462112c232828f0be918162b086ba8a9b12b44ca895a899f0a7c4f68267984e099a107c6f9126106fe10781bf17aa29444b184cf0b0d14763e4888c899f1afc72a89bf10a10cfe3ef84be841f0cfc0df820f0cb62f544b184cf0a39151e5ba8c230b0d147628e86bf0b0e15a4450451d9caa1a041eb88491bfa218a19fc87b041f0cfc4f4820e8a0f143c440420f837e0cfc1e9856b12c6161c35f8681041e012c16f83d70a5a3642107c33f12c606fc1e9820e867f0cfc38289630ad6161c35f8e550d46353c243c54d10e90cfe0df833f19da258c2b585870d7e1a0424384be867f258c2b585870d7e395434084bd097e0b7c5c680290f2a0cfa242c47513bd0cfe4368d4f10a506fe17b81be841f1ecc44641bf837e218c4b181bf07fe0cfc4e489f310d2258c2b585870d8e1884223820f08b2258c38e828c867f06fc2838868837f258c4fb81bf13620ffc28e850f0a121c1452641bf908a21241ff89f712c62f542a385870d7e27f472a864901ca33c40df86c70c421b1430281691b2227242cc859b0b2e260c16f8953067e25ac67f894c867f0ec4242820f067e058408b812092a7166c2cc897f19fe254a4fec50f109d27de4b183ff169227a44fb46718b0e1afc72a8d4f1ab619c429785888e3b1c142cb859b138a1c7466a451d8b1a395c28e49f78aae163435f85cd0b2e1c1444645078a0e1c1443a49f387fe21ba4f4c7050701274659c8d4e8a3b06e46a786710a39260e02587611305273e5f488908327064c3b9495b97d236442cd895a9397202c4488bcd11d527263b783c91b2126fe441886b1a9e22624d8c1b91dc52656427850f1089264e2cc88f493172cdc6df492f85fa24bc4d4802913a2141c4f2498995a236424bdc50b0a1a26c24bac50b0a1a246a312c5bf0d7a159c2ca86250b12259c0e389b50a1e292a312c62511661c2c0bf889e92cf29e428789c292cb12844b047d58ace16542df85890d7e25843b1850b12350fb61f68a7b0fa9258e382802492c3248c287896e92bf17644d849579c661092277c16b09dd253e56e8adb12fa1c1c4f04349882a0d2400c4949804a1632281c57d04d20fcc28140b590ae215442880b5109d24fe0dd88fa8237146c08d49338b32166c4e0414f8172053a497c9a90a1e14240148abe92331b3401244ed89da23da3e9c30308c11d1600f809c8cef156433b46fb977a2ee20b9c1730a050bf62ab85890b0e0bf437d86c10e891c0638087d2921f243c77e40e387961004071421b843623aa487c54f1d151106435844110d9078e16f81e291b3142c2d548cf83f604f400747d39592143c4f844a98952236462447b988aa03fa3aec50f11a912965798b9b006a12947264027804e0cf43ae8c9e8667324c6ef83331bb90b863dc82e115b11dde46788e88eb31f4c3ac877691ff10f407f42e185c20b9456347b985c60b9455d477f8efe07f43dc40dd86d60e9c06e42318b4208c247dc55919211ff63fe84410ffd1e961b287a491f329a42c348e58ad61e8a066c5090b1100166248ca91866316465280cd00091fe63fc82951015238e6c283331b0512a62548117022a33d22ebc59f093e175a46ec033061923667598c52905b127423041d1905a31d209fc13f03a202f466c482d9b560ccc6d7482b8572082c3944829905620a440b882d0a122fa246bc2051b5d19466c983331b2913ce2798bd6882b194420a46418c82322c6eb83331ba5233e22088f28c531f0c3144443888e110c47647458e8a233a469c8850882220a468c853088221423ccc79911c521061e187cb05a210e241fcbe710c520f6473844511f520be43a8d4f10b5208e5f38874828f161c35f86c10d3a051a298c59b05190f6e29883da900b011c63a47e98a1236423a2c5070e891f8622385888fab141c4df47798c1a1de23e6c881088622123e5c3c315be1bca3e4c5970b111f1e0de8cf08f8b353c43c47bf892e175a3dace1f01011ece2cb8d908f4f0cbc6454311862221fa2bac44705191536283886887db29ec4e242ab87da2342054c2ab015109d61518274814f029c2a640f98a46)) (q (ReplayFast.packedGroup 6 0x218443e887b1106221c286859b11c90b662ac85cd167619ac0e089328557064c7474147828e16fc35f869d0956118c5eb882311190a06140889c850721b421f886e850310fc44d41478a220a0c255828108c635040a3428d9c7e28da141c4ab0a1a0a064318861043f118c771418780660542011c023030e136c27480250a2225c20c3c187004601d40d98ee3112d061e0118880828f087c44540b587ce015433a80ea804702d401184e901ea217a011c02300ea06cc7724023816a224407a80b5112221ec2b580750366144c4468493004502d62b385950a1601d40d980b5004a16fc6ff86bf09261a7444684b7030e0b8c4738401119102d605a84e90a1601d40d9821f050102d603a81b30a1616fc35f869d096e0b8c2dc87a1167602d443f8413169102d628583d317d202d40a342818a2221620a3c557028e14942918b4c8427110c15541a9889a21020ccc44d0f9505262b187b8815315bc2f7406f8b0201ba03ac075015203d62898024815301d400581a901ea0664289851713ae02a4109816902920a045f3828312490a063be89388427144c4eb85171d9a2d24503828d0efa269a054c51316e615f41478f0501521dca0ccc0751e0e03d60cc81a900ea002c16e821301ea0b1c0b4828081eb03d4766421380ea002c0cc82dd1692084c163892d0a6224aa109c19900ea2d2400581a905ba03d4109828d83761ef2109c9970ad6084a140cbe7122e14c448a42138b121ef42cd81bb133103d607a863912f506a603a800b05b2084c0d485130a2e215c64289d705020bc42ab85890b5614a42b4862b1ab627aa140c51d0ad2288a0d4cb730afa0a3c7828afb13da06a4140856301de200c5af421380160b64642807505ba084c16389550a622512109c00b190a0bdc109856b149626d43f28a3b0a1e1e12109c00b190a0bdc1098c850b1219c41464213990a084c17bc9a5142227ec502850f0a610b761518ef700cd0b6603a8f07033301d428b83ff00161614205840704e60c1c0cc428d8b36270a109c9670b0e08ac35f8e551ab621c2107cb210d7e1af416f8626830f11242858c1a816b0b9c50d4075801601d405a8187041e1c040018be71d9a24a2107c891030f02d403a800b030e083c10980031a82128443480030a160f72109c00308a235042b18213123610b4718848105b9084e6a088450a16350416e420f80ea02d41078213000616fc17b86be842701d405a8187041e000c44085bf0d7e1a744238e21082621fa107c99d0a160b74489418780ea02d40058003095a061c6a082dd0a1621a20c3c187000616fc35f85950ec6218205ac00b120e002c03a8871016a000c2df86bf0b2a155c3ae83ff067d02d6001800b05b101d605a807501f314440124075842602d40058557051a01d4163854d0b2a16fc35f820f0b2a248448d8575122901d600580b504260a3403a87010dda03e4223cbe7112103e607c875f04ae26b203ac00b016a084c03a828d0b7e1afc6a082f78b2a2d243b14075801602d4109828d0b7e1afc72a80f50b2a0bdc03a899c85ef002c05a8213051a16fc35f8e5501ea159c2ca87e10e661e844d1428d851a121c2a6428d8cb616fc35f8e55051a0bdc4e9428d8b7e1afc72a85670b2a0a3428787e10e66287c6788a5e851b279c22389b50b2a0a3428889d6842717d400582130a99189631e876a895b12b43ea45f58bea1a8c43c862504b22242312c6bf0c491a8e2fa800b0cb728a453389b113e118e62b58b388c4b161c5f38a008beb0ffc00585bf0d7e39542fa887101ea061c5f445f58b7e1afc2ca82d9030e1d8a16cc70b0eba2fa20c3ceef07a502d60058585016a0b6406980a70826061c18f81690b2a215c2d7c4db12722adc4a3431f9246136c49241878b2a002c2ab84e909c632144f58ac30a1e1724722818685b3002c16c831f09421532107cd41041e24d22a6c929131e2f9c49e44a182d21f52243c98712de111c3ea448181fe275a18fca6900160c7c38084810dda087c5158be713e912065148a6713a227c218fc5bf0d7e395416c831f01ea0f7218fc31f0016189218fc0b500160c7c67e43dd97d23b345a4433f990a173218fc5bf0d7e39542ca8557087a0c7c07a85cc863f16fc35f8e5517d221c428782f79422353c52542138b7e1afc109884504b2211a16ececd10c10b661ff80b4842716fc35f8e55113e18e4444418789d2138c4f58a231a9e298a05ac00b030e02d207ac50d12f6142c16c40b599da02d40698a2d17421afc4b28e55042502d66768a690b0e1afc72a80b504262fa407a421384262354286897b05b31f1c4ce40f58d3a253c48382dd0dda03d456642d5978e2f740f78b28858f25d44b041878b0a002c0c3840b04e6102c203819981de029c6cb8d1f1b9e200c35581bb033108465f48906830f002c183840705aa16141398a69001633b40f682c70016061c71182df0b0e1afc34e82111a3e10944018423132a2e9a163c0d3058e2e8216ac00b081e0c1a163c965042612842718ac28427142c2878870837f167c774804b07ba05320d8c499063e13020c1c54908c1002e00582f70902060c15c81bf053e1c144b1833f0362084a159c54f0a920b520c1c00b05ee060a129cafb13da2cdc159418397aa06fc1298b730afa12f45e1855103d2060a129c2d919da1c140df8963097a) (ReplayFast.packedGroup 6 0x31d2036ccd306fa0b7c0068d79059e0af403642cf801a35e4022837d01820edc33d85eb0d4d01b66d38093012a025c77b8d6b1b4a0e3413b87a8808b0e6c3b68db0801b043c0228c75001a353408886611a2500366d9810f008a31d46d783f70d420fcc6d58da91b620cb400681e4809f170c6694045830a01b416783f700da061408b8d13059e0344061810f1b5603bc1e883e51b522cd416580eb009e334c022837d1b5d0abe76386b685270fdc6a6428787de36aa102c3ef040a36aa13dc3971b5908b61da867d1d8e079210ecd6b1d7636b2102c3f3040a353210dc3311b6506866d4833b1b6504f60d081e6819f2d845af85b680bf0a1c02f873700463bc4067821b043a28d42d0843d027a20f417b822d0ade0a5413d413d850e017c39b80231de2033c10d843d146a08742d08ced027a08b65c888ac827b15bc14a85bd0dc2193411688cf0c9d017e143821d019e086c2b78a3519da10f42b082f7170622b414a85bd0dc21934116864f00be07ec09e800f1079096e0d98962819f10f451a85a1019e1cdc3e0828f019e1cdc28b843d146a16843e08ced1de60e2a067c2af05ee0a1c10e822919da145c20b8a3504b620f428084df019d0a1e51a85a1087a0a1c6068ef100060bdc149821b17f20b6a149c2f7146a168421e8287181a3bc415787c105250b6e39b8be7055d0a6621e85a909961e6a149c1f50e6d0a1e149828f055e22b4067822b05ee105c6ad862b0d9219541434293851e0abc149851704350a4e45682f70ea63bc400187d70372033a143c7531de109fe18888be847b0d7c1c7420d847a338c31f84b50c3e0f6a103c803004618520e4c3a7171a0d9c25d81c883ff10bc3cb41fd889e1d1c595418d831a07f419a833118c907f66c0833d18c5075e1178e7513da14540eb814b0175075e57d8207045e14440f484ce82af392c27f8afa826707145e380f7924e03dc5138d2d135503de4c68a2713dd01fe01080351c1e01fc0f38299004200cc01a834b0db20d4c149832d025101fe0108e0f0142008470785a3006a079c0ff807f04fe075a03fc0211c1e00d407b81e703fe16842a485430b3e0ae4510829900fe055c1068e2f06a609dc26c84c5026607f44e6427f839e0c8a07bc02101ed075e519894b03ae29ca12fc5ab14fe1622110c3ef08b9080628484f483eb000c6a0413f941e164c53a413b8dce2fa4466406b980e18b4603806b0a221bf2035c13f036601ac214843108d207d42d08561166604ec5c186d70db6067c16d879d171a097c25d8ae30aaa110c16f8201081a2e142b28ced0b3620241bf87f4827701ac2148561170604ea0c6c8e318d104ee09f806b085216842b08b8d09761a5c34880710dae1b6c3ce83e502762e1432087fa827f2e3425e406b827e12f409f806b0b6a16044a8413f980e153c24c8d6101b901ae6038097097601641d383690b023afc2888ae30176181403585af180e01641438ce702b20ca4599853b031a0804206827304fe320c6e38dbd1b4e335c6e2822100760e6c09f427f9906369c0f98dc880d7025c1d380bb1d7e2b8c2d085610b6e301c1b4842711fe160425d805905be07d414381c3034e103403540a9978a23aa035c56505b614ec67381b30b5e080413986dd0b3601ac054827f06ff092c307889284ff18545e28cf70f1e3462054c0a914120a544ff40a98a0e2e82035c2730d5602a4000806b04fe2e84581837f133909fe13f89b88b5f063c71b459b84de22445818a308b0311dc1d28097017515f6225842f0e621232234cb8d074e12ec5cb8469080e2b8a234c3a7012e11a43b687310de511a604b844b074e123423480ba8153207440b881501522062128c7f90fed07d6289894108ea1c32055c251015609240fa43d393ba1c4c50b424387a6090a2bac0250ace16222a6c499062d14c62ae86e88a5700942c345298d7a37d475e452581ae2c5228ec39706e61962274c33d06623232273c01d11b9136e61e81511a4913566808c650226350a25bc00b095b0bfc25f44a188a21232243c0030c9512063bf87ec88872f9425d423383d2160c119441386c6392a028c09d003a014426a40e38ac21b6c2cf85a101c5009e0138dea87bb0f0c2d0856315c2355a129c29f04a616043e7424d838209321e9c1bd0376266a1e2c1bd192d0bde17b886e863f0c7c40681bd102908ce1198e8480f301e41e2433f8a1a070447d431f8382203a183cbe910490bde222886a855302e429041c9806a07220d5c1c500e9051e286893e8133124404c40d38956118a011c14701ea051c27380230956034c69184010a55034e0a38025095606ac28880d28357051c2ca81ab028e00940118363041f113c05b41ab804a13a42558511063e23442d74147828e008c69182a917ce06ac2b58862835706ac1548be7028e21942498505041e161a0a3c14703560c1c154c1ab10f6218455e8846828f0aa40a382f10045051e17b814685e30a3c1518d8b0b4637ec29c81d51acd051e0a382a9133e2242154c1ab05520bc4183c5050b2e20fc2b582290a0221bc3d1886a85e30bc4154c119060e146c1544307828e0cfc44842d99a060b620d5c1ab060d0bde0a382f70c5e3b8a0d5c1ab10450cfe5f388788357051c28988790a26051c0e088a7045206ac288890a860f051c446851311210bde5f389ba85e3)))) (q (q (q (ReplayFast.packedGroup 6 0x1c689800d04ee050a036c3ad0b821482027cd4d000e344c065800d009d015e0038d13019600343348e27009f2fcc3438ed71b6235ac6d380930631010e6a68dab007636b40038d13001a31d401e81d10e4e19a43368e270bce02945fb402b9b5e0dc401d8dad06ea0dcc66987df1b51004e0098cd3009e36a401583710fbd00ae02b8d4d00860fdc015801319a636ac03681d1024e2e72036c03b1b5a0b3476387511b5d010e0218daf08fe031c01d8dad0cfa386202bc0071a26010c6d7847f018e00ec6d6839f077219cc33e404f8056004c66980431b5e11fc01d8dad001a0114402402b808636bc23f803b1b5a00340278dab005636a4022834518e900ae0278dab0026334c0218daf08fe00ac3ef404f8652004c66980431b5e11fc063803b1b5a0b3402b8da90ea23b1c0274057807636b416680431b5e11fc063839f06e60ed433e8ec70ea1013e33e80bd0fbd010e6d883ef009e010c00981d1008e334a021cdb107de36ac01d8dad000e010c689404f87de36ac01d8dad000e344c194804387e61c9c04d8d4c807700ec0098cd2807701b46d7804f1af2010c6d8847f0736031c1b8803b015d010e143804f1af201b46d78371008636a40648d6b0116056c06a80a300ae025c05d81811b4e088c27f874504150356195839900c63842064c0a300ae025c0bd80ba814701b46d780431b520cac1cc804f1af2031c1b88db108fe08b202bcdaf009e35e4063800d074a36c402b816108fe062a04dce2917f901b66d780431b5200343d68c750f5e00ec2ee40578076185a027cdaf008636a4006803b0bba1ebc63a8135009d00ee0218da91d2e3a8c0f2803b1b55013e009804e8087004c76f8cd280831eac03b403b87de00ec6d840139b5e03040038d13008601040368dab00ae36a41a886a1002635e40938dad1a9a0dd45fe87b10135015e1cc805680db03040038d13008600341a283ef07ee36c46a6803b0196180c2f585ff0d4e026c0748da906e20f44026869e80af0df419582ce808336bc0038d130086003463a86d31b5201040518375002636b2020cdaf001a31d43698da90182074402083ef1b5a36c458b85ed1d6200ee0038d13001a0fdc06a401385a2025c006806d06520d041a38dab18ea36bc06285710732015c2ee867d1d2e0c5400980d7074e35341f98db1007606246bc406d85a2001c689800d00da01041f783f71b6235340b58bf70c06389c2f585e30ae231d402683510d4235e42028c0317e101b66d780c918ea01b420286a0819303040648dab0732001c689804305a200342e280770c2617742ef85e71d2e17ac2fc83150026035c6a683f31b6203cc6b58167172a026c20d83710d0500ee23f803a81e70b446d580c9018200340038d13008601dc2f385f90732177474b83150026035c6a68177012e0e9c05d40d7801a171471383990d0e2fcc6b58db103c207fa036cae519a603241688dab07320134042830906e2001c689800d06a2049c6bc8d4d17e2057403685e881930b440038d130652074402684b106a21a84202830919a635e4093837117e21aa46a6404187de0ca46d880c9048e0102064c3a30192381c20d8daf000e344c006839b07ee353427783b101ae014a064c32907460dc41c38cd301ae353412380c881af001c689800d02d62fdc30187310bd62fc46bc404198ea0fbc19480071a2600f40068d6b01ae0dc41c38daf0192334c0608d4d0082026a06bcaf305a20e8c598849f1c0e1bcc16440d58eea3532068c071097901f61a28135010d01163d78b670a3900ae0068329068631d406280bd0cfa1784022807c800f001c205802a817b0dc41c3827b076900ee05e800d0ae200ec2f186091b6103261fb81d0814715c405e86d080db3a5c751831500263b6a01dc0c7001a00ec2b885df0bc617ac2f2809b162e0f641b8821c80831ec434340078082103c003405798ea00342f0857100fa334c022c2030849001e00380ee808301040038c20808301146d480070832384c0978d7918ea01040038419025e31d402281a080830104061800d00ee179c2fc8daf040a0d346d84045808a001c07940538fbe334a022c0d11a9a001c27380451b56014c20c8e13025e35e446b8c7480a700345e78bd1082215dc74a80d718ea12e46d98425066a2042022c057000e2f3c5e8866f01e6035434884971825001e2008daf000e100c2028044800f10146d783e51b52001c1e8800d10663a5463a80410f5e17742ef8ea30ba21cd417482ed1b56004c255801907de20dc1fb8db108be3b6c6a6400786560ce46d5800718e901161f28da901ca00341bc837d06f6334c5ce8c750672207c6028834801b00346d7402b87fe03ba006c00d08fa01146d583990056174c63a81d1018a028c04e837100a60ed46d482af0cf90036015810f0b8600346bc810f032e05c46a6802b18ea044c03640458056043c2e1802b008a01b67528d12808b31d40898292805701140158d4d00da36a463a81131a260f9432b404580da36a408786a080570fdc669800d1af205c408782db021a00ac02280c11b56018c0068d7902e2043c7328d6b021a0324019801d00620af46d3875b1b4a135c10442db85b6344c0068d7902e2043c0cb840907fe18540018db285b701b46d48057001a38b46bc42cf818215e404d406d821e01b41948339010e) (ReplayFast.packedGroup 6 0x61a045c04d038902261058089043a022c012808d03fe30d43cf408d8416022c01282230112008c10c80c702921fba045c2230112082c045808d046e008c03080c70a26023a11bc21d0112082c288873f0caa1d9a111c21d0416088c01182370fce144c10e820b0446008c3cf856b011214aa11bc21d0446082c01180890b7e0094288873f09c61d9a111c0890416031c0ff82230f26052628b814883ff082c04480c7000608743f3851703fd088e0de81c10e9d0876044820b043a37c4516875700f61dc210ec0890416195439f85111291086e1248de083ff161c2b4873e82932e0439f408f8f2609f43dd40898d7e0224356873b1076023c111871a811f082c03087428113086c11b86bf051e191c72a808f0112003c0a4821d0e3e33c404fc1b30e09022624c85611706022c044808d013e392c603823d03fe10a4666423d89fe392a047c20b014608f40478e390015023e2b08b830416028c11e8025011e022467083890e7108f61058025011e02346e140a3980e028a11bc29f13da2bec1178157041617ec116800b001e099a116ce3915f5086e39186bf0c9a086a10ec08b011e0872111c64d18d908763c384210f1108665eb8aeb1075082e3a48089011a1c5410e872f0e361c3c0dc82190c623914105823e843b100c3a4421b8fb21c6a105c0e70415083e2ac88d8841b10443fa420b88221bba0fdc16f03f6008c001844682df05bc03a84ab038905be0118003041608341e1828d0046031c35f869d03ea12ac0b7420d804607d406386bf0006082c2868d2305b105be231816e8417008c001805f03f614345f389ce83f7008c0018be70a2622342c686bf0d5a380c3db81fb15f621f2104c6fb09a9061e390818705110816591812883ff18b4260417182e2221a03dc07b0a2e0a9c01681e916a212f42a8850283e316ac6c3862b045608fc4ac81b9138d0796001858c828f124426f814683c3004c40186ab037605720e8cb5316aa16da0e4c1f113a906863128cf283371fdc44c80e710f5062e28582e7041906261b4819a80ff01fc72d417b8b2e0352097c22f105604ba0b9c47102e63a4a0bbc84f076221520bac5ab0cee18ac76e41718b2622c20b7c88d004a2f5a0b5c491067d059e2b58e450d8233c412d858682c314142ba415d90a2039c423415b8dae19020a5c437095a2ec47318e88828719fc32440a38146194a022ce75008904be0eb8ad481d3151407440f383ae209a070c66501c103a629e82b281af167c2d0807f187503562ab825e8193013446240c7800616fa062c65118d501b60368b6e816f1f8c15540af947e002a052c37100e9028e00787b48137126434b409385f62462030c1d700450136026809b00c101f60888c4c809b102403e80a30126029403e80a3018a102c04d80b701261234228861501de101c02680af1195031672e8d47039102be6988d2f067a310a052c90d11e60d3c46d40938126146c04982750da9024e04980af14d201f405180b7018a031c0058843036600942c386bf1caa035405240c781361282062c093015e29a4051800b0366102c03e83ff0ffa00942c388290d7e39546788381060d02be1ff80ae814b009405280c6815f125c05e8b6b0146002c2038de28127101c051800b015e101c051800b00fa38e457d840b07fe002c0d980c51086009404985690b0e1afc72a80c9014a035617e89a901ce0e02064c26f018f08fc44840c5804a1fec04987f30ffe202c4038509083902be0578b6a817b399c25e404d880e02dc051809b00e212f425f849b009a128418440b788d611b403e852116d62f540518407015f0ffc6f740a58b7e1afc72a823f0f9a0e045f440a380fa026c1dd8453016e028c1d2809d004201841b740a381360eec03e806106b5026e04d848b0912158415e83e108d2002204dc48b0912026c2b083e104060e4c15e8009074e09e204dc2c309161be203ec09b00fa114c2cf85610db5026e24c807d0136080c23083030139026e03e83bb08a63ba411e846f0175024e45a888b0fae242a040c50f0b9101f6725807d08962efc3d2857c80fb3ba4036c06d00ef02e435a406d980e0d9a030c44b0bed015e018823680a7158463340418fca24ac48a81c1128900f637a898f13e206e4514400f889e00f4007820f01020d8425780411705013e07b8bb680270c7c00940458d721ca2021c0f71b2d003e227890f001e052c35a40418b661504145403d841e0d8c040835d08ee119a01dc33309d2376c19a8c8e80672dac5ea845d00b21a7a015c55d00c1004e40d88210372204a006c0b30a41001e6d7802b052600340198c751b660cf40038d13007a031403b85dd1d4600ac0098d7917ee1a1c0b58d6b1b620ea439840338056004c03e8d78805700ac6d580131af200ec6d680071a2600346d780331c2e31d40e8803d018a0102019cdaf1b5600ec6d6847d0066174c66980c106ea086c70640339b5e00ec6d68dab073a31d40e8803b1b5a001c689800d007a031402280771b52179c2fc83b506e20dd4029402b808600ac6a6803b1b5a36ac02b8727009e180c59f85c7083600cc6d8841f1ad6004c6bc816f06521d040a840339b5600ec6d682cd073a35340158057063a013c3018b3f06ae13c42e3841b0986004c6bc81750e3236940368da7012635ac0a88665003a00cc14787208127)) (q (ReplayFast.packedGroup 6 0x4462884d0e0e1a943158e511152006421e8bba80c7000446240199196006403180650192155c3b7802303ca1afc03f85cc80cb21fc465806500fa2312032c04d00c70194462808500be232c04681e50d7e395443f83c910ce2ec40728063047d023600c8065118a02144658025112a15ac2c386bf1caa017c43f83c919f22ec2042c8cb0032155c3b7808503ca1afc2e688c90a12219a042c8cb003200943b788950ad616242c386bf1caa219c284888d1a9e2132032c0191196155c3b7802303ca1b0403285c900ff1414464406580fe232a00cc065118a232c00c802280ff21fc03eceef1099006646580650032231403e806103ca1afc72a80030486046a03ec1e50d7e000c462825910fd019646580650006219c289804d10fe01f41e4813a80fb144c46581e50d7e39544268e51009a01f400788a880fb232c0f288cd118214a4461406580ca225404f82a1119501964658513112a01340328079110e283c2098df10a52283203cc499097a06cc3074065893212ec46580650592392a032c895009a12642ab876f015e06cc27083c910fe059c7718081109a1444190406383722132029c5a50b2e035444640518882234c5f38798809302dc28983cf1711010e011888880770714021402f82ba1fc2016c88d0a12244c012888d111610ac4cb40218a12356c4464017803a005a00dc6950905005e289802105ba00cc2dc80170652018c2cc85570036079435f8e55005e10fc01d401b805a00cc28b802505ba16e400b832900c6008c12a80490046161410385870d7e3954340823b00350126200801680771a4c2e6402f8e6605c2016c40f002d008620380168037190c50b40178036005c17881aa802f006c00b811903aa005c08c801b0326006c1dd81aa8037005c01188890a2e005c01182550032006c72486c109f6087c01980230aae296c0c885130e11006e0118255110e0c6c4f38a5f0b0e1afc72a8d26802f3c1c3e880030a2e16140d5801b0042005c16b868f013a0e3200bc019002e09ac03c84188037006428b87d103563c1c0018585064e005c135801b010a3a3402487548037006400187d10a2e0c9c2c2801704d606ac00d8f0716e60a9c2ce8c2906920fa420c80ab060218742814017802e190200dc02d003600bc0488097039601d41c68b57061900ce23a8b73090a061a013c8b70a12219200ac88d0a122182004c02500be1aac3f4868a800b11341e18e5f1cc602340a7819880031d4c2068001003a0884002800901720052004c001009a3bb2002c001044200742398014800310442068753003a15842c88219099a001442687fb112a00cc77c84370b1e0b1415f840300a611740f6800906e207f40138ec307fa152c2a780bd097a12ec292805104fe2bc407f80010a420824394839501820edc070867902c604d40e98d111a29009e21b82bf00661d4c01387c10df201fc7318c46804f1d4c10c84cd009a00cc029845d03da10dc1628005109a16442b085ad1c8e126401380b9021a398c07d88c2804f1d4c0198219099a014c22e801d0a4100263a98219099a01340198053080610dc2c785910ac2002403582d30dae392c0134005800a00ce15c8436800b10dc3a98005099a08642c8801d0b1e00cc029845d03fa019405c803b082a0c0c03e8e6507f60ff203ec4d704a101963a98219099a00cc0a5805308ba0afc2c7801d00ca153c25d80ff0a41019610c8e5b0ea61584266805308ba163c00e860b0aa9014e5cd832507d6396c029403384321d4c0358e4b00ca2e6c201803280cb15843a9859100121b5c2c7804d08060b4c013c3fd1cca0372002c4030009002605082b901ad001626682190ea6158421b82b9000a125c22e85191cb60fd2002c06504322e6c0268437057e0b142c782b90b221d4c00e8561004e105407f852105520e9c00486d702460c0c1c480ef00fa399426b800510be216c424884b108a21443678854800b01cc272800482470b4c71e8c1680cb08645cd804d086e0afc2c785910ea6007420a80ff043a01cc07784231892019462040ff899a15842cf81231c9603fc1c286de843b134c02f8947132225e449c89250a122ae210cc0211cbe39fc2a98e7881bb115c06e8c0706d5082e0f288f883ff08e4114822b112506de2c988ba817f017c05f40d5800603520c8c5990d9502fe0e080be831b361c29a82ba83130dd4167407d841212a40c6833d066201f4620401d8a26007403d81878232019a092c3af024a0fb46c8417b8fa6002a0a8c1e50d7e000c2ab85cd17d2264a0a4cae10c51035606a85230a5e3b4200ec28f13be128c151848508f20544677801c81130224375413f8112198a09ac0890321046e4cd813f0fae26f207acdcf0f4e374a063c28f033e0a1205fc50d04ad018e47a80631182103447940639182031c07a80bf00c601d410985130366019c3c587dd0eb205ea063c0bf01ea23bc28981fb0506268448f83c513c902fe02684070031018e2a6811a8073161c35f8e550b2622ba00bc0171bb2383c0248d1f010e011c66d8127026a35543818d7d017e043c34c847f1bad005e00b83ef1ba5005e6eb8089048e373c16580631c1e012468f80711b2e00e4043804719b60df4353832b0bda213432f82eb024e18440db80cb002d023e30a8003040d023672f8e63031100760a98151003a) (ReplayFast.packedGroup 6 0xe2010c01d007a0094002804d00862f545b58e6b1cc601640cf82df00fe00842c6407f800e113c0bc4043807a00740128005002e013453485870d8a181c0218461036601fc446888b108e10ac43d407f804a005c53485870d7e395403f8cf1109101fe012801714d2161c362860700fe009400b8a690b0e1afc72a805f1a9e199c6c88509114501fe43a807190e610ac43140218d7a37d435f86811caa1b042ab8039005223840c8807100fe1424010888d0452294a021c2df007a0134002801d004a005c53485870d7a37d435f8681017a08641848043002e2e3c290407f802e3af44f040718072005c75e89848087005c01c802911c23af4021898513c206e450d401d8a22001c01e86cd003a12642cf80190d220344027815a8087005c01488e11d7a17ca00ec03d000a002c6f786cd0079001601e84cd000a125c288802501a204a43df4005807a39fc2c28019096e010c0128b9b000a01c425c83cd01e9001601e801d096e010c71c8025036629a402684e109760344094807f018e00145448213024901fe00383e30569010e003859f09321b3472584e1017a01ac57881b1089a0ad201ec043007a01fc0118017011e1afc72a88030c92227a03fc3ff004601fc01c88f7002e008c04786bd1bea3af4483407f807a01fc007808c811f28b4637408d8046005c483808d0d7a28b2046c8b3113e05fc483407f8786113403a830b016900f601e807f0356156c00b8023001e22cc0e3890680ff005c011840b120e01fc01c808588b60eca03fc02311ed01e617a83050c39018e172801880bb028c720404192c61e045f14039807223b4026806309e20174479801711ea0104001807f02a20ffc02840678346398c26d4063910a01744798041002e23d4026806703ae018c0f286bf1caa07d41318a8080cf27940fa8ae680c7278c4e0842d123d00e6442804100ce075c02e88f3002e23d42b3800300c600e2033c88508fa0174479801711ea0104033815100be084c691828300f207d4276407f8b5216540b08d1a80f30174479801711ea159c0208003007206cc25b406791e21424436405d8ea6010602088f300ba008c477405d808223cc00b88f50ace1654442804d00ba00940338025050226cc0668a5c80cf3b8c031c86d0372214a02ec0791135013e36683851c95010620484110806017c3ff8885081a006444d88df04521a6c172800111dd00fe0d6831705f2154c24c82030a4d00f6011889e806b0b9c33b401391c220044434007806a14e400980070a7a0fdc26c4013806a004c00385390a82099415c84c8806b004c0e782410abe00d415c82c504d6093c01e8c09175a2df40af803f10121fc407e81e51d621b1430d85d50b9607e201fc5b10b6604540888b29025a033a01ec013006a093c13582c50ac2157c0018809038a03dc5cc8b69022a0444589812d169500d60098bfb000615842af81c5009d004e2b081c5000e157c0098bfb176e03e407b40139dce001c28c80bb002605640338561038a16c42d9855f0ac60ae41628273021e102c207805f0032144401a8025178e2df45d68c09008200f4399812b01da0a6c0ee80cf1652032c061813e806b15840e2855f01ee00d45e08019067a03b458940358ac2157c09940078a7a001c77e8063002e0032003c007006a00fc3bd8783075614fa01fc563000e04742d885610abe071409386a10b860e4c0d580f7178e023c5a54035800e16c42b085b30abe158c0098035007e047c0e8808f17f500fe03380b90b6604c435c81810a7e103c2528520806b001c00980350a7215042af82b904d204e413940138b66157c081810b04e61b72003c5610a7a15042af81c5000e005c03380f7012a3bf473a84811765001e2af803f0ac207142b18007101203dc5898bb7058a2e6408b86b2800f00d401f805d0ac207140018bc7006a00fc02e85610ac600f403f8007181e0f52003c07f007e000c12080350a721504594808504c2001c15e8012810b000c1208035058a2f74009c5610026159c0d581ef0dc6307c22c816d044a076c1dd862302de20e4489872d053901fe2b0803f0026158c1e985670006071401a85390a8201fc15c826902160b542b081ab0ed224dc05d858b171e260203fc0030a72150413082910c9501762af8561038a158c1398b19176e001c07b8041002607bc01189770ae624da01fc0350ac2157c087805d1dce019c0e2840f014e2ca416a8bc7007e03dc01e8bfb058a2eb41aa812080c715842af821711561e445e3405d8a8200d41358e34806b017459985610ac607b40f4801f006200d4031840f01e201fc5898b190026093c1628b090eca2c3a03fc40f010a000c03f40858ac2157c07b8809176e2d2c08b8113058a093c5b2407f8ac22fec5e3824f058a12a400940638ac2157c2b18019014e0c3460a8b2917360cbc60e405d80ba07a200cc06308120062032c50d0499018e031801904da00640328717118d018e00c84110032018c00c8403109a21fc0de84ab0ff6157c13f80ef010a22f403f85a1089e071436b8d0880ff017c03f884d037a1dbc29885050a22291c54e8b591545021642681bd047e18ac02f876f041d01fe4638065909a01fc4628085133601943b78146810b213400c800100ca1dbc46284df02d6219a03fc001003101f672a82271ab50196433887f0032))) (q (q (ReplayFast.packedGroup 6 0x6e00480050006002c0268011002e144c1058051110d000e00288610006002400d81d7002e001400485130022013410586bd1bea221c448800916de0d8c75e80388037002400b80050a2601345a488910a0e2fa2001c0090022005c289820b0d7e395400180611c9601ac148864b0041005e00280110006138c44540058022000c0118005038a007401381b90036040400b401b804616140778803047e342431582730d92079200bc10f0006009c0dc801d002e00140e280a50046103c00c803d0142090435f86c51caa1754020823f003604146bb8d4b010633440238c730816030c02f88f703ba121c04481f6804f00140118870803b00140118871000a071403a840101421afc72a80230006394469188b2800b014c001802703720024289804d000a01840f286bf1caa05c420980390a5206da002c05300123ba403a806d1cbe398c002809b15c2129c00e4005809a017c03a80091dd2014c0368b6f0a26000c01381b90932015c00284bb00d60b7c14881ff0c6e37d42ed840f04de02a202bc1e5012a01f435f405380123ba40ab806100ee392c35c806a804f009c00b800900c20794026887910de0146294803f882600e2013c0110006009c2718872804f01d4026803f004e017a01fc07503660024008851304161afc72a8681047214d401380090a26126425d82df1c9601ac148864b07ae2782013c1b300220024289820b0d7e395411c82270932167c04d8b7f00090096229808e8043008445340118a22002601280110012009c01f8497015e398c5a88b6b1d5a0344094814c807f002401f801100a601440054053801218342d080270022398c72f8148807f00e401381e50d7a37d404080170006021401f81e50d7e3954360855700ba14240c881710372221a01fc027001200441178afb051e27b414f82531bc2309c134854500ce02ba013c06f001300440138009000a04f431d4027804e00240308010804f005c0138a890012020402f8025000600fc02987e900be2a24534802500ae29ec6c84057804a1624568850f0bb22932029ca89004a014c4fc89b70bb22712029c20b0d8a181c02f80530dee257c4ed4053885626ba01fc8731512017c0128d9108f602b2013c081051e00240088025000a018404783290016339c22b83911c72015c06386ff0d72028c1ca82b919b62c946ea81891bad00560188232801300440f286bf1caa020402f80170006005401f8e510372014c11f81e50d7e017c048802700122bec4f6829f001e09ac2a3403f802a00440f286bd1bea1b1430386bf1caa020402f8017004a1614048803f10ea165c04980270b2608ac0d98bd510f221cc2b38495163e2f7c2638459077a0c4c71240938022005c0f286bd1bea0204116800f17aa021401c40278aae009c2e6409183ca1afc72a8557001606cc116859315120fb42e6401583ca1afc040805f002e155c51780150b99021643c886f1a6621ca040c04d002101be200800480bb21d44468e51116d01460088401000a11342d0858307ba28fc21a805d0be2023407440118046005c4838903004a1a4c5f4801100a20ffc2764051878216fc35e8df50d7e1ab40118299120215fc1bb8075001e22cc44484630fad0046012801700460144108801700a202040128023087a1c2c3cc89070b4211945df83c70b7e240c35f86bd0d5a37d414c840b080e027c00783bb1202006401e85fd0be20274160835900de0042040c02500be008c1084051804621c428489028083008c4834003818a000c02080ab010a0142020c051008228b436084450b2a155c4228081109d010602080bb00a211f40b48845109e2144287809317d101062ca805108fa155c00c8a2d0d82010401c809100be25a4040891c812302ec00580050b060f72020c05108fa05dc3ed40038046215c4238003012200140f286bf1caa212c2c981b300810246001884700a211f402f884b018a092c5168ba10366002c002871101921264025817b0a520bcc04880388193216c2848844818b005c42f4003908e005c42580c50006258c0d9824b0c3103162c686bf1caa164c0d981ad0015014602880bb8046215a020c0410015018601f800480a3013442a40238176008c0f286bf0006005c25580610a1a07ec12c81ab111a0ffc51e805080c302ec43a84ab08c62184030802303ca1afc72a859310c902ee011800303ca1afc34e80d317ad01a6219803880a3000c02881508037102c06282b1026e0af40c780c9080a03140828003030a284c7158e8306b2006c22c8a6f064a02ec03480d90e49032600b80c50356032c22c825d00720324483845b11ed03260fd80c908b621e2065c405018a07943638621030a03340fd80ca819b017c0f286c70c42120c47b40cb80be120c437401b80be000c00d88f7019307ec43740c5881e00f2060c1a90ec102d62d0870d036902ae0078038814307940024011838a03bc06281e10965001e0038010813f001c118405b800e016a04ec007056d025e00383ca812b001c27e4091800e1aea047c0071705023600386d680ff001c0d74071800e069a02cc0070b6d00b6003855480431f144484005807a0134002801700be0074012858d0d8a181c010849700b228bc0168d9080b300942c686c50c0e1afc72a805f004a005c32e8d9100b220bc45140598a1201c44224043889e) (ReplayFast.packedGroup 6 0x732001c005001a017c0058a190012001c001801500ee011c010800f04d6010400b8053168a0a5410a8645048a004200ac01d0012027c001800d00be28640038094801f014c023800d0372003a006c0030012031402680910106001c055400b802a007400681b314320024003800300150056006808b00bd003600e8053001a06e4023400d801a000c007c05f000e1e14013400d80a60134062806d1a12102c077400b810616ac3158022800f001c2878046800f014400380030016003c006400b8006009c024801d008e1424005804d0a22024c0258053002a3944023401588b615b431b8df50b75003e24c80890071000e00c8025003201340018009002a00742ae8005018a02742cc800f00c2019c01e805704520efc2b786370a6e0264249801181261444005400f809a011c2cc807d0006003c00281c1002214cc1148035007d004600181c1018a003c002818b0021006600c8005003601bc03e808f0176011200dc01d0012005400b809f0035006600e8015002e006414785a300b2010c2cc801b801e011c01580528033168c1478059008e14342848003009e002a00ac5a30b0608bc14781d713da2bec079829f043609a4084810b1d6e022403f807a801b002c2848046800f006c00140058806001c001840100d21014201800504e6001c201803a800f10040028e7f000e101425f8b6b09761b340358545093a02cc05c8b9b055a06543f5810c800f1004201800707fe0014202800d002a026c7468273032e2e1200ac401080610141fc83f7001a001408680db002a12f42a48bd507c60c146b4808d12ae014a00ac4b907be08140688018801b0f8c20283051cfe001c5d88401080600141e080b1017200341fc817d020e396c3e18037097a0694016400d9d1a026c13980e31709001e00383e500aa12ec24e81c2800f0f9425f4005800a00042028005003e00cc00382fb05fe0bd4746800d002a02044ae819d016e02d431a400d80123c0c0064015800a0bd42c183c100f218a41c18031021200541f181e900b609a2003c3c10b06001400f807107fe00cc230849d092e024c03a80a500f6001c02e4075800a0f042c1801f00e2118424b818307ce03ac3e082bf002901c673181c301d601c42d683e6806700142c183c10b3e06fc03881c2803f00140198005060a2dac04983ff003e01ec1e08ad7014a001c366805d88aa0294004806f0282002c028804b01462c6a019c305097d00162018004800f16b42c1803300f60fc4056879d14b2037c04b826909a2001a019c29f054a02ba002c00508aa01f4001801d008e01440e080a50b3210f401980a8800b100c00283c100ba011a002c401003a0f04002848f045e312c06380e5008e002400780030782143437881c1014e18cc2eb8074818f0f0420183e70006312c16f8009018e1434007805d000a123c00e81c1096a18043c6802080bb003c00e800901060172063c403008d00ce2008032813b0274047407580ea1722062c40b07fe102403b40bd805e200c061812880330a5c00c830e8157003c298801c815315640ba406d80da000a034c0c300a500e605580431c9a00e40348031199d01160628ee9093202f425d82ef046a12f47258af101520112002c5830009031624c84bb017a12f472581c301562acc052808e80330cc400c407380e60062061c4eb0031030619b80188177106c22b40b788360db2057c41b02a502b620d8154807310e401c40ab86c600e2054c365007102962268038813b112c01c4089878e00e2040c5a1007101ee0eb812e80d7002429040578c92015a02ece050005003e00783ff00b9003e029805d013a01ac007800a80db06ec023406b8102017451e8088801f02040448493001e009c02382010039017602e806d00d6017c17f81d900160f0c53880e50b52003c1d08027028a024c1a584f70d5e3914786801c80bb01ac036800f000601ac02f806d0b52009c029801d0802006427581bd0a3e07ac0f1800a80930024010403385c60062011c593004d006e286804680130b740c3807b05ba061c3a9804900ba017c28980330072166416e81870a2e024c005800300120244011801b192d01762898403000600cc28b804900160244036805d192d006e26f801a80bb024c02e8002810b30dc0f98d0680bb137c0294049809210240288513081202dc01c800b069e1024005804d0006101c28b801900ba024c26e84f280bb002c00c84ab016e145c1ff80390126137402480850e7a015c0e0805c809315ec28d845302e60122051c37106960d3c01c8145018102861d88018813f1654010402384ae1e1426f8022813b0134001c003120900ee001803a8137000c4044095800607c2049c0031211024600180f68113000c3bb408580060b82041c00302c9020600186e480fb000c34640778006185203ac00315fd01be0018ace80db000c695406b80063372033c003157501860018a4e80bb000c4ec405780062852029c00310b9014600188da8097000c47e4047800621da020c003141100fe0018a54807b000c5694027800622e2011c00312b100860018910803b000c447401b800624ea00bc0031149004600188e88017000c4864009800601ec34440058b4608bc01640038046001444480050012000c005804b0932004416f80af002e144c10586bf0d02006c50d8029007d)) (q (ReplayFast.packedGroup 4 0xc0048011038a09c400280ef000e003400580c11a1900360018011038a09c400280ef001e2f2468780c5100602fc3554009800600440e28271000a03bc136800f08c6002435081df001a343c0cd880303421aaa006c003002209c400280ef000e09b400581e700190026001801104e2001407780071a16002c6cd40078006102400180170022000413887f104da003c002800912ee2514003896e8013000c002801104e200bc00480150025001e5ac8043000d004e001801104e200140178009002e004c4b640158006004413887f1001e0014017801900ca2112004c003000a017c0008009001e25f42e780150b2a14c200bc0030036003c00882710fe2039c00c844906e2000400b401b800a2142003c0070021004e0018005002209c4009826d001e250c0a18043000d00662d3852f0a5a2d6c0074017858e063200ac91d0a1a25da007c0030812221c20680170142220400a800f0032020402180588033211c002888300061034061806300521a1430084f910c1003e0018577001e10ea00ac0150005005e001820d082210340438017108e01cc6544017800610340018847018600560008888802310dc001400f8b6a001a006c1c90109002e00180c30002200a003c08d000610340018543087609c40438003000a03bc0008005017a) (ReplayFast.packedGroup 0 0x61034001800108c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27333 : (runProg 6 (evenMask 217) (s27333,get4 s27333 0) p27333).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h14 h28 h30 h64 h78 h84 h90 h96 h104 h107 h108 h116 h118 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u119 := (R (R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120) u128 128)
  have u88 := (R (R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120) u128 128)
  have u87 := (R u119 (R u88 (R u71 Z1165 71) 88) 119)
  have u24 := (R u88 Z1182 88)
  have u86 := (R u120 (R u96 (R u88 Z1223 88) 96) 120)
  have u72 := (R u120 (R u96 (R u88 Z1228 88) 96) 120)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s27333 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4744 u14 14) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1044,(R Z5326 u90 90),Z1044,Z1044⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6576,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3422⟩,⟨⟨(R Z189 u72 72),(R (R (R Z4941 u14 14) u78 78) u90 90),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1487,Z5560,Z1487,Z1487⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z6824 u104 104),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3708⟩,⟨⟨Z525,(R (R Z5042 u14 14) u78 78),Z525,Z525⟩,⟨Z1756,Z5890,Z1756,Z1756⟩,⟨Z2764,(R Z7077 u104 104),Z2764,Z2764⟩,Z4018⟩,⟨⟨(R u71 Z751 71),(R Z5166 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1942,Z6236,Z1942,Z1942⟩,⟨(R u121 Z3059 121),(R Z7469 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4254 u90 90)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4793 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1141 7),(R Z5399 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2320,(R Z6656 u104 104),Z2320,Z2320⟩,Z3501⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R (R Z4961 u14 14) u78 78),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R u96 Z1582 96),Z5671,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u121 Z2547 121),(R Z6867 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3780⟩,⟨⟨Z577,(R (R Z5066 u84 84) u86 86),Z577,Z577⟩,⟨(R u107 Z1799 107),Z6004,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u119 (R Z2877 u87 87) 119),Z7142,(R u119 (R Z2877 u87 87) 119),(R u119 (R Z2877 u87 87) 119)⟩,(R (R Z4064 u14 14) u78 78)⟩,⟨⟨(R u65 Z840 65),(R (R Z5200 u86 86) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1995 7),(R Z6312 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7559 u104 104) u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4348⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4899,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1341,Z5444,Z1341,Z1341⟩,⟨(R u62 Z2354 62),Z6741,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3570⟩,⟨⟨(R u7 Z338 7),(R (R Z4994 u14 14) u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u96 Z1644 96),Z5731,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2612 u116 116) u118 118),Z6895,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3860⟩,⟨⟨Z618,(R Z5094 u84 84),Z618,Z618⟩,⟨(R u108 Z1846 108),(R Z6084 u104 104),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u121 Z2953 121),Z7195,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4104 u14 14) u78 78)⟩,⟨⟨Z882,(R Z5227 u86 86),Z882,Z882⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6382 u104 104),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u119 Z3257 119),(R (R Z7650 u28 28) u116 116),(R u119 Z3257 119),(R u119 Z3257 119)⟩,Z4474⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R (R Z4921 u14 14) u78 78) u86 86) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1389,Z5490,Z1389,Z1389⟩,⟨Z2415,Z6785,Z2415,Z2415⟩,Z3641⟩,⟨⟨(R u65 Z431 65),(R (R Z5014 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1723,Z5817,Z1723,Z1723⟩,⟨Z2674,(R Z7025 u116 116),Z2674,Z2674⟩,Z3882⟩,⟨⟨(R u7 Z714 7),(R Z5132 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1902,(R Z6164 u116 116),Z1902,Z1902⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7290 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4148 u84 84)⟩,⟨⟨Z942,(R Z5276 u86 86),Z942,Z942⟩,⟨Z2171,(R Z6456 u28 28),Z2171,Z2171⟩,⟨Z3353,(R Z7798 u104 104),Z3353,Z3353⟩,Z4648⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4749 u14 14) u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1070 u86 86) u87 87),(R Z5338 u90 90),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6594 u116 116),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3428⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4946 u14 14) u78 78) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1497,Z5583,Z1497,Z1497⟩,⟨(R u108 Z2487 108),(R (R Z6843 u28 28) u104 104),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3715⟩,⟨⟨(R u107 Z535 107),(R (R Z5049 u14 14) u78 78),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1760,Z5962,Z1760,Z1760⟩,⟨(R u62 Z2781 62),(R Z7085 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z4035⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R Z5173 u84 84),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1968,(R Z6256 u28 28),Z1968,Z1968⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7491 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4809,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u57 Z1239 57),(R Z5407 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2330,(R (R Z6682 u104 104) u116 116),Z2330,Z2330⟩,Z3517⟩,⟨⟨(R u7 Z309 7),(R (R Z4967 u14 14) u78 78),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u96 Z1589 96),Z5696,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2556,(R (R Z6876 u104 104) u116 116),Z2556,Z2556⟩,Z3799⟩,⟨⟨(R u108 Z582 108),(R (R Z5072 u84 84) u86 86),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1818,(R Z6022 u116 116),Z1818,Z1818⟩,⟨(R u57 Z2941 57),(R Z7153 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4076 u14 14) u78 78)⟩,⟨⟨(R u65 Z849 65),(R (R Z5204 u86 86) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2021 71),(R Z6332 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z3191 62),(R Z7589 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩,Z4380⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4906 u14 14) u78 78) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1369,Z5456,Z1369,Z1369⟩,⟨(R u62 Z2365 62),(R Z6746 u116 116),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3579⟩,⟨⟨Z387,(R (R Z4998 u14 14) u78 78),Z387,Z387⟩,⟨Z1659,Z5742,Z1659,Z1659⟩,⟨(R Z2635 u55 55),Z6901,(R Z2635 u55 55),(R Z2635 u55 55)⟩,Z3864⟩,⟨⟨Z625,(R Z5101 u84 84),Z625,Z625⟩,⟨(R (R Z1867 u104 104) u116 116),Z6112,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u121 Z2958 121),(R Z7205 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4115 u14 14) u78 78)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5247 u86 86),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6395 u116 116),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3320,(R (R Z7739 u28 28) u116 116),Z3320,Z3320⟩,Z4494⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4926 u14 14) u78 78) u86 86),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1393,Z5502,Z1393,Z1393⟩,⟨Z2431,(R Z6791 u116 116),Z2431,Z2431⟩,Z3647⟩,⟨⟨(R Z462 u14 14),(R (R Z5019 u14 14) u78 78),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1734,Z5827,Z1734,Z1734⟩,⟨Z2681,Z7040,Z2681,Z2681⟩,Z3895⟩,⟨⟨(R u7 Z722 7),(R Z5138 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1920,Z6178,Z1920,Z1920⟩,⟨(R u57 Z3020 57),(R Z7318 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4168 u84 84)⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R Z5297 u86 86),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6472,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3372,(R (R Z7825 u104 104) u116 116),Z3372,Z3372⟩,Z4696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4756 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1075 u87 87),(R Z5367 u90 90),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z6612 u104 104),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z3445⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4951 u14 14) u78 78) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1553,Z5656,Z1553,Z1553⟩,⟨(R u57 Z2509 57),Z6853,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3756⟩,⟨⟨Z547,(R (R Z5056 u14 14) u78 78),Z547,Z547⟩,⟨Z1764,Z5972,Z1764,Z1764⟩,⟨(R u120 (R u119 Z2852 119) 120),Z7095,(R u120 (R u119 Z2852 119) 120),(R u120 (R u119 Z2852 119) 120)⟩,(R (R (R Z4052 u14 14) u78 78) u84 84)⟩,⟨⟨Z791,(R Z5183 u84 84),Z791,Z791⟩,⟨(R Z1975 u118 118),Z6272,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7503,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R Z4308 u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4822,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1276 121),(R Z5417 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2339,(R Z6726 u104 104),Z2339,Z2339⟩,Z3530⟩,⟨⟨(R u71 Z324 71),(R (R Z4972 u14 14) u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1605 u87 87),Z5709,(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨Z2582,Z6886,Z2582,Z2582⟩,Z3806⟩,⟨⟨(R u108 Z588 108),(R (R Z5077 u84 84) u90 90),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1824,Z6036,Z1824,Z1824⟩,⟨(R u57 Z2945 57),(R Z7161 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4084 u14 14) u78 78)⟩,⟨⟨(R u65 Z856 65),(R Z5211 u86 86),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2041,Z6352,Z2041,Z2041⟩,⟨(R u126 Z3205 126),(R Z7594 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4396⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4911 u14 14) u78 78) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1376,Z5468,Z1376,Z1376⟩,⟨(R u126 Z2386 126),Z6761,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3594⟩,⟨⟨(R u65 Z415 65),(R (R Z5004 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1692 65),Z5749,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2655,(R Z6957 u116 116),Z2655,Z2655⟩,Z3874⟩,⟨⟨(R Z647 u78 78),(R Z5107 u84 84),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1885,Z6124,Z1885,Z1885⟩,⟨(R u121 Z2962 121),(R Z7249 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4124 u84 84) u86 86)⟩,⟨⟨Z919,(R Z5260 u86 86),Z919,Z919⟩,⟨Z2136,(R Z6412 u28 28),Z2136,Z2136⟩,⟨Z3326,(R (R Z7749 u28 28) u104 104),Z3326,Z3326⟩,Z4528⟩⟩,⟨⟨⟨Z159,(R (R (R Z4931 u14 14) u78 78) u86 86),Z159,Z159⟩,⟨(R u96 Z1439 96),Z5526,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2437,Z6803,Z2437,Z2437⟩,Z3663⟩,⟨⟨(R Z490 u90 90),(R (R Z5032 u14 14) u78 78),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1743,Z5839,Z1743,Z1743⟩,⟨Z2719,(R Z7048 u104 104),Z2719,Z2719⟩,(R (R Z3976 u14 14) u78 78)⟩,⟨⟨(R u71 Z736 71),(R Z5143 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1924,(R Z6196 u28 28),Z1924,Z1924⟩,⟨(R u57 Z3033 57),(R Z7381 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4187 u84 84)⟩,⟨⟨Z974,(R Z5302 u86 86),Z974,Z974⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z6536 u28 28),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3380,(R (R (R Z4733 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4770 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z5380 u90 90),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u108 Z2294 108),(R Z6636 u104 104),(R u108 Z2294 108),(R u108 Z2294 108)⟩,Z3470⟩,⟨⟨Z247,(R (R Z4956 u14 14) u78 78),Z247,Z247⟩,⟨Z1569,Z5665,Z1569,Z1569⟩,⟨(R u121 Z2538 121),(R Z6861 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3763⟩,⟨⟨(R Z567 u28 28),(R (R Z5061 u84 84) u86 86),(R Z567 u28 28),(R Z567 u28 28)⟩,⟨(R Z1789 u43 43),(R Z5990 u28 28),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u120 (R u119 Z2857 119) 120),(R Z7108 u28 28),(R u120 (R u119 Z2857 119) 120),(R u120 (R u119 Z2857 119) 120)⟩,(R (R (R Z4058 u14 14) u78 78) u90 90)⟩,⟨⟨Z811,(R (R Z5194 u86 86) u90 90),Z811,Z811⟩,⟨(R u7 Z1984 7),Z6294,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7537 u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,Z4328⟩⟩,⟨⟨⟨Z35,Z4879,Z35,Z35⟩,⟨(R (R Z1310 u28 28) u30 30),Z5424,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2346,Z6735,Z2346,Z2346⟩,Z3564⟩,⟨⟨(R u71 Z331 71),(R (R Z4977 u14 14) u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u96 (R u88 Z1637 88) 96),Z5713,(R u96 (R u88 Z1637 88) 96),(R u96 (R u88 Z1637 88) 96)⟩,⟨Z2596,(R Z6891 u28 28),Z2596,Z2596⟩,Z3833⟩,⟨⟨(R u108 Z592 108),(R (R Z5083 u84 84) u90 90),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1831,Z6056,Z1831,Z1831⟩,⟨(R u121 Z2949 121),Z7174,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4098 u14 14) u78 78)⟩,⟨⟨Z875,(R Z5220 u86 86),Z875,Z875⟩,⟨(R Z2054 u56 56),(R Z6364 u28 28),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3211,(R (R Z7625 u104 104) u116 116),Z3211,Z3211⟩,Z4416⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4916 u14 14) u78 78) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1385,Z5481,Z1385,Z1385⟩,⟨Z2401,(R Z6777 u116 116),Z2401,Z2401⟩,Z3613⟩,⟨⟨(R u65 Z424 65),(R (R Z5008 u14 14) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1700 65),Z5777,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2663 u116 116),(R (R Z6996 u28 28) u104 104),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3878⟩,⟨⟨Z705,(R Z5113 u84 84),Z705,Z705⟩,⟨Z1897,Z6144,Z1897,Z1897⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7273 u104 104),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4132 u84 84)⟩,⟨⟨Z935,(R Z5266 u86 86),Z935,Z935⟩,⟨(R Z2159 u44 44),(R Z6432 u104 104),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3339,(R (R Z7766 u28 28) u116 116),Z3339,Z3339⟩,Z4570⟩⟩,⟨⟨⟨Z164,(R (R (R Z4936 u14 14) u78 78) u86 86),Z164,Z164⟩,⟨(R Z1469 u30 30),Z5536,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u107 Z2446 107),(R Z6813 u104 104),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3689⟩,⟨⟨Z514,(R (R Z5037 u14 14) u78 78),Z514,Z514⟩,⟨Z1750,Z5858,Z1750,Z1750⟩,⟨Z2744,Z7069,Z2744,Z2744⟩,Z3990⟩,⟨⟨(R u71 Z745 71),(R Z5152 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1935,(R Z6216 u104 104),Z1935,Z1935⟩,⟨(R u121 Z3048 121),(R Z7413 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4232 u86 86)⟩,⟨⟨(R (R Z995 u24 24) u28 28),(R Z5309 u86 86),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z6560 u28 28),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,Z3386,(R (R Z4737 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4745 u14 14) u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1046,(R Z5332 u90 90),Z1046,Z1046⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6580,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3424⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R (R Z4942 u14 14) u78 78) u90 90),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1490,Z5565,Z1490,Z1490⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z6839 u28 28),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3710⟩,⟨⟨(R u107 Z526 107),(R (R Z5043 u14 14) u78 78),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1757,Z5918,Z1757,Z1757⟩,⟨(R Z2770 u118 118),Z7079,(R Z2770 u118 118),(R Z2770 u118 118)⟩,Z4022⟩,⟨⟨Z754,(R Z5168 u84 84),Z754,Z754⟩,⟨Z1949,Z6240,Z1949,Z1949⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7472 u116 116),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R Z4256 u90 90)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4795 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z1143 7),(R Z5403 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2323,Z6664,Z2323,Z2323⟩,Z3503⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),(R (R Z4962 u14 14) u78 78),(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨(R u96 Z1583 96),Z5683,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u121 Z2548 121),(R Z6869 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3782⟩,⟨⟨(R u108 Z579 108),(R (R Z5067 u84 84) u86 86),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u107 Z1805 107),Z6008,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u57 Z2938 57),(R Z7143 u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4067 u14 14) u78 78)⟩,⟨⟨(R u65 Z843 65),(R (R Z5201 u86 86) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2016 71),Z6316,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7564 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,Z4350⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4900,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1358,Z5447,Z1358,Z1358⟩,⟨(R u62 Z2356 62),Z6742,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3572⟩,⟨⟨(R u7 Z339 7),(R (R Z4995 u14 14) u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u96 (R u88 Z1646 88) 96),Z5738,(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨Z2613,(R Z6896 u104 104),Z2613,Z2613⟩,Z3861⟩,⟨⟨(R Z620 u14 14),(R Z5095 u84 84),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1848,Z6092,Z1848,Z1848⟩,⟨(R u121 Z2954 121),(R Z7197 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4107 u14 14) u78 78)⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z5229 u86 86),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R u121 Z2115 121),(R Z6384 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3260 u128 128),(R Z7676 u116 116),(R Z3260 u128 128),(R Z3260 u128 128)⟩,Z4482⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4922 u14 14) u78 78) u86 86),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1390,Z5494,Z1390,Z1390⟩,⟨(R Z2423 u43 43),Z6786,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3642⟩,⟨⟨Z436,(R (R Z5015 u14 14) u78 78),Z436,Z436⟩,⟨Z1724,Z5819,Z1724,Z1724⟩,⟨Z2675,(R (R Z7029 u104 104) u116 116),Z2675,Z2675⟩,Z3883⟩,⟨⟨(R u7 Z716 7),(R Z5133 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1905,Z6172,Z1905,Z1905⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7298,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4150 u84 84)⟩,⟨⟨Z943,(R Z5286 u86 86),Z943,Z943⟩,⟨(R u108 Z2173 108),Z6460,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3355,(R Z7801 u116 116),Z3355,Z3355⟩,Z4676⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4750 u14 14) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1072 u86 86) u87 87),(R Z5353 u90 90),(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z6596 u116 116),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,Z3430⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4947 u14 14) u78 78) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1498,Z5586,Z1498,Z1498⟩,⟨(R u108 Z2493 108),(R (R Z6846 u28 28) u116 116),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3735⟩,⟨⟨(R u107 Z538 107),(R (R Z5050 u14 14) u78 78),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1761,Z5964,Z1761,Z1761⟩,⟨(R u62 Z2789 62),Z7087,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z4042⟩,⟨⟨(R Z780 u14 14),(R Z5178 u84 84),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R (R Z1971 u104 104) u118 118),Z6260,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7496 u104 104),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,(R Z4284 u90 90)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4811,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u57 Z1242 57),(R Z5411 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2332,(R (R Z6684 u104 104) u116 116),Z2332,Z2332⟩,Z3519⟩,⟨⟨(R u7 Z312 7),(R (R Z4968 u14 14) u78 78),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1591,Z5700,Z1591,Z1591⟩,⟨Z2560,(R Z6881 u116 116),Z2560,Z2560⟩,Z3801⟩,⟨⟨(R u108 Z585 108),(R (R Z5073 u84 84) u90 90),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1819,(R Z6024 u116 116),Z1819,Z1819⟩,⟨(R u57 Z2942 57),Z7155,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4080 u14 14) u78 78)⟩,⟨⟨(R u65 Z851 65),(R (R Z5206 u86 86) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u119 (R u71 Z2022 71) 119),Z6340,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7590 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,Z4390⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4907 u14 14) u78 78) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1372,Z5458,Z1372,Z1372⟩,⟨(R u126 Z2377 126),(R Z6754 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3589⟩,⟨⟨(R u1 Z389 1),(R (R Z5000 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u1 Z1663 1),Z5743,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2637,Z6919,Z2637,Z2637⟩,Z3866⟩,⟨⟨Z641,(R Z5103 u84 84),Z641,Z641⟩,⟨Z1871,Z6114,Z1871,Z1871⟩,⟨(R u121 Z2959 121),(R Z7213 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4116 u14 14) u78 78)⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z5248 u86 86),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6396 u116 116),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3321,(R Z7741 u28 28),Z3321,Z3321⟩,Z4506⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4927 u14 14) u78 78) u86 86),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u96 Z1426 96),Z5505,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u107 Z2432 107),(R Z6796 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3649⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z5020 u14 14) u78 78),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1735,Z5833,Z1735,Z1735⟩,⟨Z2682,Z7041,Z2682,Z2682⟩,Z3915⟩,⟨⟨(R u7 Z723 7),(R Z5140 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1921,Z6180,Z1921,Z1921⟩,⟨(R u57 Z3022 57),(R Z7322 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4170 u84 84)⟩,⟨⟨(R Z967 u84 84),(R Z5298 u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z6476 u104 104),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3373,(R Z7830 u116 116),Z3373,Z3373⟩,Z4714⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4762 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1082,(R Z5369 u90 90),Z1082,Z1082⟩,⟨(R u108 Z2279 108),Z6620,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3446⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4952 u14 14) u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1564,Z5658,Z1564,Z1564⟩,⟨(R u57 Z2512 57),(R Z6854 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3757⟩,⟨⟨Z548,(R (R (R Z5057 u84 84) u86 86) u90 90),Z548,Z548⟩,⟨Z1765,Z5974,Z1765,Z1765⟩,⟨(R u120 (R u119 Z2853 119) 120),(R Z7097 u28 28),(R u120 (R u119 Z2853 119) 120),(R u120 (R u119 Z2853 119) 120)⟩,(R (R (R Z4054 u14 14) u78 78) u86 86)⟩,⟨⟨(R u96 Z794 96),(R Z5185 u84 84),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6276 u104 104),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z3124,(R Z7524 u28 28),Z3124,Z3124⟩,(R Z4311 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4842,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1277 121),Z5419,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2342,(R Z6729 u116 116),Z2342,Z2342⟩,Z3531⟩,⟨⟨(R u71 Z326 71),(R (R Z4973 u14 14) u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u96 Z1633 96),Z5710,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2584,Z6887,Z2584,Z2584⟩,Z3809⟩,⟨⟨Z589,(R (R Z5078 u84 84) u90 90),Z589,Z589⟩,⟨Z1825,Z6040,Z1825,Z1825⟩,⟨(R u57 Z2946 57),(R (R Z7165 u104 104) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4092 u14 14) u78 78)⟩,⟨⟨Z864,(R Z5214 u86 86),Z864,Z864⟩,⟨Z2048,Z6354,Z2048,Z2048⟩,⟨(R u126 Z3206 126),(R (R Z7595 u28 28) u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4397⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4913 u14 14) u78 78) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1379,Z5469,Z1379,Z1379⟩,⟨(R u126 Z2388 126),(R Z6762 u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3596⟩,⟨⟨(R u65 Z418 65),(R (R Z5005 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1694 65),Z5752,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u119 Z2657 119),(R Z6961 u28 28),(R u119 Z2657 119),(R u119 Z2657 119)⟩,Z3875⟩,⟨⟨(R Z649 u78 78),(R Z5108 u84 84),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1888,(R Z6130 u28 28),Z1888,Z1888⟩,⟨(R u121 Z2963 121),(R (R Z7252 u28 28) u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨Z922,(R Z5262 u86 86),Z922,Z922⟩,⟨Z2145,Z6416,Z2145,Z2145⟩,⟨Z3328,(R (R Z7752 u28 28) u116 116),Z3328,Z3328⟩,Z4532⟩⟩,⟨⟨⟨Z161,(R (R (R Z4932 u14 14) u78 78) u86 86),Z161,Z161⟩,⟨(R (R Z1444 u84 84) u90 90),Z5527,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u107 Z2438 107),(R Z6804 u116 116),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3666⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z5034 u14 14) u78 78),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1744,Z5848,Z1744,Z1744⟩,⟨(R Z2740 u55 55),Z7050,(R Z2740 u55 55),(R Z2740 u55 55)⟩,(R Z3978 u84 84)⟩,⟨⟨(R u71 Z739 71),(R Z5144 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1925,Z6200,Z1925,Z1925⟩,⟨(R u121 Z3045 121),(R (R Z7390 u104 104) u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4197 u86 86)⟩,⟨⟨Z980,(R Z5303 u86 86),Z980,Z980⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z6544 u28 28),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3382,(R (R (R Z4734 u14 14) u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4778 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z5381 u90 90),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2295,Z6644,Z2295,Z2295⟩,Z3471⟩,⟨⟨(R Z269 u14 14),(R (R Z4958 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1571,Z5666,Z1571,Z1571⟩,⟨(R u121 Z2541 121),Z6863,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3775⟩,⟨⟨Z573,(R (R Z5062 u84 84) u86 86),Z573,Z573⟩,⟨(R Z1790 u43 43),(R Z5992 u28 28),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u120 (R u119 Z2859 119) 120),(R Z7130 u28 28),(R u120 (R u119 Z2859 119) 120),(R u120 (R u119 Z2859 119) 120)⟩,(R (R (R Z4059 u14 14) u78 78) u90 90)⟩,⟨⟨(R u1 Z814 1),(R (R Z5196 u86 86) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1986 7),Z6296,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7544 u116 116),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,Z4330⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4885,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5425,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2347,(R Z6738 u28 28),Z2347,Z2347⟩,Z3566⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u87 87),(R (R Z4978 u14 14) u78 78),(R (R (R u71 Z333 71) u72 72) u87 87),(R (R (R u71 Z333 71) u72 72) u87 87)⟩,⟨(R u96 Z1638 96),Z5715,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6892,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3854⟩,⟨⟨Z593,(R (R Z5086 u84 84) u90 90),Z593,Z593⟩,⟨Z1834,(R Z6064 u28 28),Z1834,Z1834⟩,⟨(R u121 Z2950 121),Z7179,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4099 u14 14) u78 78)⟩,⟨⟨Z877,(R Z5221 u86 86),Z877,Z877⟩,⟨(R Z2055 u56 56),Z6368,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z3232 u55 55) u64 64),(R Z7630 u116 116),(R (R Z3232 u55 55) u64 64),(R (R Z3232 u55 55) u64 64)⟩,Z4419⟩⟩,⟨⟨⟨Z88,(R (R (R Z4917 u14 14) u78 78) u84 84),Z88,Z88⟩,⟨Z1386,Z5482,Z1386,Z1386⟩,⟨Z2404,Z6779,Z2404,Z2404⟩,Z3620⟩,⟨⟨(R u65 Z427 65),(R (R Z5010 u14 14) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1703 65),Z5778,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2668,(R (R Z6999 u28 28) u116 116),Z2668,Z2668⟩,Z3879⟩,⟨⟨(R u7 Z707 7),(R Z5114 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1898,Z6148,Z1898,Z1898⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7275,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4133 u84 84)⟩,⟨⟨Z938,(R Z5267 u86 86),Z938,Z938⟩,⟨Z2161,Z6440,Z2161,Z2161⟩,⟨Z3341,(R Z7777 u104 104),Z3341,Z3341⟩,Z4624⟩⟩,⟨⟨⟨Z165,(R (R (R Z4937 u14 14) u78 78) u90 90),Z165,Z165⟩,⟨(R Z1470 u30 30),Z5538,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2451,Z6815,Z2451,Z2451⟩,Z3690⟩,⟨⟨(R Z515 u43 43),(R (R Z5038 u14 14) u78 78),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1752,Z5859,Z1752,Z1752⟩,⟨(R u119 Z2757 119),(R Z7072 u28 28),(R u119 Z2757 119),(R u119 Z2757 119)⟩,Z4002⟩,⟨⟨(R u71 Z746 71),(R Z5153 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1936,Z6224,Z1936,Z1936⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7421 u116 116),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩,(R Z4236 u86 86)⟩,⟨⟨Z1023,(R Z5321 u90 90),Z1023,Z1023⟩,⟨(R u107 Z2233 107),(R (R Z6562 u28 28) u116 116),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3388,(R (R Z4739 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4746 u14 14) u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1049,(R Z5334 u90 90),Z1049,Z1049⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z6584 u104 104),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z3425⟩,⟨⟨(R Z191 u84 84),(R (R (R Z4944 u14 14) u78 78) u90 90),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1495,Z5573,Z1495,Z1495⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z6840 u28 28),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3712⟩,⟨⟨(R u107 Z529 107),(R (R Z5045 u14 14) u78 78),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1758,Z5958,Z1758,Z1758⟩,⟨(R u62 Z2777 62),(R Z7080 u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z4026⟩,⟨⟨Z758,(R Z5171 u84 84),Z758,Z758⟩,⟨Z1955,Z6244,Z1955,Z1955⟩,⟨Z3071,(R (R Z7481 u104 104) u116 116),Z3071,Z3071⟩,(R Z4266 u90 90)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4798 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1146 7),(R Z5404 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2325,(R Z6668 u116 116),Z2325,Z2325⟩,Z3505⟩,⟨⟨(R u7 Z304 7),(R (R Z4964 u14 14) u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u96 Z1585 96),Z5688,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u121 Z2550 121),(R Z6872 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3783⟩,⟨⟨Z580,(R (R Z5068 u84 84) u86 86),Z580,Z580⟩,⟨(R u107 Z1808 107),(R Z6012 u104 104),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u57 Z2939 57),Z7145,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4068 u14 14) u78 78)⟩,⟨⟨(R u65 Z845 65),(R (R Z5202 u86 86) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2018 71),Z6324,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z3181 62),(R Z7568 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩,Z4354⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z4904 u14 14) u78 78) u84 84) u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1363 u28 28),Z5449,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2360 62),(R Z6743 u104 104),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3574⟩,⟨⟨(R u7 Z341 7),(R (R Z4996 u14 14) u78 78),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u96 (R u88 Z1649 88) 96),Z5739,(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨Z2623,Z6898,Z2623,Z2623⟩,Z3862⟩,⟨⟨(R Z621 u14 14),(R Z5096 u84 84),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u108 Z1853 108),Z6104,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u121 Z2955 121),(R Z7200 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4108 u14 14) u78 78)⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R Z5231 u86 86),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R u121 Z2117 121),Z6392,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3318,(R (R Z7736 u28 28) u104 104),Z3318,Z3318⟩,Z4488⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4923 u14 14) u78 78) u86 86),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1391,Z5495,Z1391,Z1391⟩,⟨(R u107 Z2428 107),(R Z6788 u104 104),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3644⟩,⟨⟨Z440,(R (R Z5016 u14 14) u78 78),Z440,Z440⟩,⟨Z1726,Z5822,Z1726,Z1726⟩,⟨Z2676,Z7037,Z2676,Z2676⟩,Z3884⟩,⟨⟨(R u7 Z719 7),(R Z5136 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1911,Z6174,Z1911,Z1911⟩,⟨Z3018,Z7307,Z3018,Z3018⟩,(R Z4160 u84 84)⟩,⟨⟨Z958,(R Z5288 u86 86),Z958,Z958⟩,⟨(R u108 Z2177 108),Z6464,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3357,(R (R Z7810 u104 104) u116 116),Z3357,Z3357⟩,Z4688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4751 u84 84) u86 86),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1073 u86 86) u87 87),(R Z5355 u90 90),(R (R Z1073 u86 86) u87 87),(R (R Z1073 u86 86) u87 87)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6604,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3437⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4948 u14 14) u78 78) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1499,Z5653,Z1499,Z1499⟩,⟨(R (R Z2504 u104 104) u128 128),Z6849,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3752⟩,⟨⟨Z540,(R (R Z5052 u14 14) u78 78),Z540,Z540⟩,⟨Z1762,Z5968,Z1762,Z1762⟩,⟨(R u62 Z2790 62),(R Z7090 u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z4046⟩,⟨⟨(R Z783 u32 32),(R Z5181 u84 84),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6264,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z7498,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩,(R Z4294 u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4812,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u57 Z1248 57),(R Z5413 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2334,(R Z6704 u116 116),Z2334,Z2334⟩,Z3521⟩,⟨⟨(R u7 Z316 7),(R (R Z4969 u14 14) u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1592,Z5701,Z1592,Z1592⟩,⟨Z2576,Z6884,Z2576,Z2576⟩,Z3803⟩,⟨⟨Z586,(R (R Z5074 u84 84) u90 90),Z586,Z586⟩,⟨Z1821,Z6030,Z1821,Z1821⟩,⟨(R u57 Z2943 57),(R Z7156 u116 116),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4082 u14 14) u78 78)⟩,⟨⟨(R u65 Z853 65),(R (R Z5207 u86 86) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u119 (R u71 Z2023 71) 119),(R Z6342 u116 116),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R u126 Z3198 126),(R Z7591 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4392⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4909 u14 14) u78 78) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1373,Z5460,Z1373,Z1373⟩,⟨(R u126 Z2380 126),Z6757,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3591⟩,⟨⟨(R u1 Z392 1),(R (R Z5001 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1672 1),Z5746,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u119 Z2651 119),Z6920,(R u119 Z2651 119),(R u119 Z2651 119)⟩,Z3868⟩,⟨⟨Z644,(R Z5104 u84 84),Z644,Z644⟩,⟨Z1877,Z6116,Z1877,Z1877⟩,⟨(R u121 Z2960 121),(R Z7217 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4120 u14 14) u78 78)⟩,⟨⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R Z5253 u86 86),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨(R u121 Z2126 121),Z6404,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3322,(R (R Z7743 u28 28) u104 104),Z3322,Z3322⟩,Z4510⟩⟩,⟨⟨⟨Z141,(R (R (R Z4929 u14 14) u78 78) u86 86),Z141,Z141⟩,⟨(R u96 Z1427 96),Z5522,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u107 Z2433 107),Z6799,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3651⟩,⟨⟨(R Z488 u78 78),(R (R Z5029 u14 14) u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1738,Z5834,Z1738,Z1738⟩,⟨Z2686,(R Z7043 u28 28),Z2686,Z2686⟩,(R (R Z3974 u14 14) u78 78)⟩,⟨⟨(R u7 Z725 7),(R Z5141 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1922,Z6184,Z1922,Z1922⟩,⟨(R u57 Z3029 57),(R (R Z7360 u28 28) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4172 u84 84)⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R Z5299 u86 86),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6484,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3375,(R (R Z7846 u104 104) u116 116),Z3375,Z3375⟩,Z4716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4768 u86 86) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1083,(R Z5371 u90 90),Z1083,Z1083⟩,⟨(R u108 Z2285 108),(R Z6622 u116 116),(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3449⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4954 u14 14) u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1566,Z5659,Z1566,Z1566⟩,⟨(R u57 Z2518 57),Z6856,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3760⟩,⟨⟨Z551,(R (R Z5058 u84 84) u86 86),Z551,Z551⟩,⟨(R Z1787 u43 43),Z5980,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u120 (R u119 Z2854 119) 120),Z7098,(R u120 (R u119 Z2854 119) 120),(R u120 (R u119 Z2854 119) 120)⟩,(R (R (R Z4055 u14 14) u78 78) u86 86)⟩,⟨⟨(R u96 Z803 96),(R Z5186 u84 84),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1977,Z6284,Z1977,Z1977⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z7526 u28 28) u104 104),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,Z4316⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4847,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1279 121),Z5420,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2344,Z6731,Z2344,Z2344⟩,Z3534⟩,⟨⟨(R u71 Z327 71),(R (R Z4974 u14 14) u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u96 (R u88 Z1634 88) 96),Z5711,(R u96 (R u88 Z1634 88) 96),(R u96 (R u88 Z1634 88) 96)⟩,⟨Z2585,Z6888,Z2585,Z2585⟩,Z3823⟩,⟨⟨(R u108 Z590 108),(R (R Z5081 u84 84) u90 90),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1828,Z6044,Z1828,Z1828⟩,⟨(R u57 Z2947 57),(R Z7170 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4094 u14 14) u78 78)⟩,⟨⟨Z866,(R Z5216 u86 86),Z866,Z866⟩,⟨Z2052,Z6356,Z2052,Z2052⟩,⟨(R u126 Z3209 126),(R Z7613 u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4404⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4914 u14 14) u78 78) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1381,Z5471,Z1381,Z1381⟩,⟨(R u126 Z2391 126),Z6772,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3609⟩,⟨⟨(R u65 Z421 65),(R (R Z5006 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1695 65),Z5761,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u119 Z2658 119),(R Z6972 u28 28),(R u119 Z2658 119),(R u119 Z2658 119)⟩,Z3876⟩,⟨⟨(R Z650 u78 78),(R Z5109 u84 84),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1893,(R Z6132 u28 28),Z1893,Z1893⟩,⟨(R u121 Z2964 121),(R (R Z7255 u28 28) u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4130 u84 84)⟩,⟨⟨Z924,(R Z5263 u86 86),Z924,Z924⟩,⟨Z2154,Z6424,Z2154,Z2154⟩,⟨Z3331,(R (R Z7757 u28 28) u116 116),Z3331,Z3331⟩,Z4540⟩⟩,⟨⟨⟨Z162,(R (R (R Z4933 u14 14) u78 78) u86 86),Z162,Z162⟩,⟨Z1447,Z5531,Z1447,Z1447⟩,⟨(R u107 Z2439 107),(R Z6808 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3670⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z5035 u14 14) u78 78),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1746,Z5855,Z1746,Z1746⟩,⟨(R Z2741 u55 55),(R Z7051 u116 116),(R Z2741 u55 55),(R Z2741 u55 55)⟩,(R Z3982 u86 86)⟩,⟨⟨(R u71 Z740 71),(R Z5150 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1928,Z6208,Z1928,Z1928⟩,⟨(R u121 Z3046 121),Z7398,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4206 u86 86)⟩,⟨⟨Z986,(R Z5306 u86 86),Z986,Z986⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z6548 u28 28),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3384,(R (R (R Z4735 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4783 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1101 u30 30),(R Z5393 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2297,(R Z6646 u116 116),Z2297,Z2297⟩,Z3472⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R (R Z4959 u14 14) u78 78),(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨(R Z1574 u32 32),Z5668,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u121 Z2542 121),(R Z6864 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3776⟩,⟨⟨Z574,(R (R Z5063 u84 84) u86 86),Z574,Z574⟩,⟨(R Z1791 u43 43),Z5996,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u119 Z2865 119),(R (R Z7132 u28 28) u104 104),(R u119 Z2865 119),(R u119 Z2865 119)⟩,(R (R (R Z4060 u14 14) u78 78) u90 90)⟩,⟨⟨(R u1 Z817 1),(R (R Z5197 u86 86) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1990 7),Z6300,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7547 u104 104),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,Z4340⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4893,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1312 u28 28),Z5427,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2348,Z6739,Z2348,Z2348⟩,Z3568⟩,⟨⟨(R u7 Z335 7),(R (R Z4991 u14 14) u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u96 (R u88 Z1640 88) 96),Z5725,(R u96 (R u88 Z1640 88) 96),(R u96 (R u88 Z1640 88) 96)⟩,⟨(R (R Z2608 u116 116) u118 118),Z6893,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3858⟩,⟨⟨Z599,(R (R Z5087 u84 84) u90 90),Z599,Z599⟩,⟨Z1837,Z6068,Z1837,Z1837⟩,⟨(R u121 Z2951 121),(R Z7192 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4100 u14 14) u78 78)⟩,⟨⟨Z879,(R Z5223 u86 86),Z879,Z879⟩,⟨Z2083,Z6376,Z2083,Z2083⟩,⟨(R (R Z3233 u55 55) u64 64),(R Z7643 u28 28),(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩,Z4470⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4919 u14 14) u78 78) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1387,Z5484,Z1387,Z1387⟩,⟨Z2409,Z6780,Z2409,Z2409⟩,Z3633⟩,⟨⟨(R u65 Z428 65),(R (R Z5011 u14 14) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1704 65),Z5782,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2669,(R Z7007 u116 116),Z2669,Z2669⟩,Z3880⟩,⟨⟨(R u7 Z710 7),(R Z5127 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1899,(R Z6152 u104 104),Z1899,Z1899⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7276 u116 116),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4142 u84 84)⟩,⟨⟨Z940,(R Z5271 u86 86),Z940,Z940⟩,⟨(R Z2162 u44 44),(R Z6442 u116 116),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3351,(R Z7780 u116 116),Z3351,Z3351⟩,Z4636⟩⟩,⟨⟨⟨Z166,(R (R (R Z4938 u14 14) u78 78) u90 90),Z166,Z166⟩,⟨(R Z1472 u30 30),Z5549,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2454,(R Z6816 u116 116),Z2454,Z2454⟩,Z3691⟩,⟨⟨(R Z518 u43 43),(R (R Z5040 u14 14) u78 78),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1754,Z5865,Z1754,Z1754⟩,⟨(R u119 Z2758 119),Z7073,(R u119 Z2758 119),(R u119 Z2758 119)⟩,Z4006⟩,⟨⟨(R u71 Z748 71),(R Z5156 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1937,(R Z6226 u116 116),Z1937,Z1937⟩,⟨(R u121 Z3057 121),(R (R Z7451 u28 28) u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4240 u86 86)⟩,⟨⟨Z1032,(R Z5323 u90 90),Z1032,Z1032⟩,⟨(R u107 Z2241 107),(R (R Z6564 u28 28) u116 116),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3390,(R (R Z4741 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4747 u14 14) u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1067,(R Z5336 u90 90),Z1067,Z1067⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6592,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3427⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R (R (R Z4945 u14 14) u78 78) u90 90),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1496,Z5576,Z1496,Z1496⟩,⟨(R u108 Z2481 108),(R Z6841 u28 28),(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3713⟩,⟨⟨(R u107 Z532 107),(R (R Z5046 u14 14) u78 78),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1759,Z5960,Z1759,Z1759⟩,⟨(R u62 Z2780 62),Z7082,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z4030⟩,⟨⟨Z776,(R Z5172 u84 84),Z776,Z776⟩,⟨Z1957,Z6248,Z1957,Z1957⟩,⟨(R (R Z3092 u44 44) u64 64),Z7489,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩,(R Z4275 u90 90)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4799,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1235,(R Z5406 u90 90),Z1235,Z1235⟩,⟨Z2326,(R Z6680 u104 104),Z2326,Z2326⟩,Z3512⟩,⟨⟨(R u7 Z305 7),(R (R Z4965 u14 14) u78 78),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u96 Z1586 96),Z5693,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u121 Z2551 121),(R Z6875 u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3789⟩,⟨⟨(R u108 Z581 108),(R (R Z5071 u84 84) u86 86),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1814,Z6020,Z1814,Z1814⟩,⟨(R u57 Z2940 57),(R Z7150 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4074 u14 14) u78 78)⟩,⟨⟨(R u65 Z847 65),(R (R Z5203 u86 86) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u119 (R u71 Z2019 71) 119),Z6328,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R u62 Z3182 62),(R Z7588 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩,Z4356⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1364 u28 28),Z5450,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2362 62),Z6745,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3575⟩,⟨⟨(R u7 Z343 7),(R (R Z4997 u14 14) u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R u96 Z1655 96) u128 128),Z5741,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R Z2634 u55 55),(R Z6899 u116 116),(R Z2634 u55 55),(R Z2634 u55 55)⟩,Z3863⟩,⟨⟨(R Z623 u14 14),(R Z5097 u84 84),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u108 Z1859 108),Z6108,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2957 121),Z7203,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4114 u14 14) u78 78)⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z5233 u86 86),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6394 u116 116),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3319,(R Z7738 u28 28),Z3319,Z3319⟩,Z4490⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4925 u14 14) u78 78) u86 86),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1392,Z5498,Z1392,Z1392⟩,⟨Z2430,Z6790,Z2430,Z2430⟩,Z3645⟩,⟨⟨Z456,(R (R Z5017 u14 14) u78 78),Z456,Z456⟩,⟨Z1729,Z5824,Z1729,Z1729⟩,⟨Z2680,Z7038,Z2680,Z2680⟩,Z3886⟩,⟨⟨(R u7 Z720 7),(R Z5137 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1919,Z6176,Z1919,Z1919⟩,⟨(R u57 Z3019 57),Z7311,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4167 u84 84)⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R Z5292 u86 86),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z2187,Z6468,Z2187,Z2187⟩,⟨Z3359,(R Z7824 u104 104),Z3359,Z3359⟩,Z4691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4752 u84 84) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1074 u86 86),(R Z5362 u90 90),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z6610 u104 104),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,Z3443⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4950 u14 14) u78 78) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5655,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2507,(R Z6851 u104 104),Z2507,Z2507⟩,Z3754⟩,⟨⟨Z546,(R (R Z5053 u14 14) u78 78),Z546,Z546⟩,⟨Z1763,Z5970,Z1763,Z1763⟩,⟨(R u62 Z2792 62),(R Z7093 u116 116),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R (R Z4051 u14 14) u78 78) u84 84)⟩,⟨⟨(R u96 Z790 96),(R Z5182 u84 84),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6268,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u108 Z3107 108),(R Z7502 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩,(R Z4296 u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4818,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 Z1274 121),(R Z5414 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2336,Z6713,Z2336,Z2336⟩,Z3527⟩,⟨⟨(R u7 Z317 7),(R (R Z4971 u14 14) u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1598,Z5703,Z1598,Z1598⟩,⟨Z2581,Z6885,Z2581,Z2581⟩,Z3805⟩,⟨⟨(R u108 Z587 108),(R (R Z5076 u84 84) u90 90),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1822,Z6032,Z1822,Z1822⟩,⟨(R u57 Z2944 57),(R Z7158 u104 104),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4083 u14 14) u78 78)⟩,⟨⟨(R u65 Z854 65),(R Z5208 u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2035,(R Z6344 u116 116),Z2035,Z2035⟩,⟨(R u126 Z3199 126),(R (R Z7592 u28 28) u104 104),(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4393⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4910 u14 14) u78 78) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1375,Z5462,Z1375,Z1375⟩,⟨(R u126 Z2382 126),(R Z6759 u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3593⟩,⟨⟨(R u1 Z398 1),(R (R Z5002 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1689 65),Z5748,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u119 Z2652 119),Z6923,(R u119 Z2652 119),(R u119 Z2652 119)⟩,Z3873⟩,⟨⟨(R Z646 u78 78),(R Z5105 u84 84),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1879,Z6120,Z1879,Z1879⟩,⟨(R u121 Z2961 121),Z7224,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4123 u84 84) u86 86)⟩,⟨⟨Z917,(R Z5258 u86 86),Z917,Z917⟩,⟨(R u121 Z2128 121),(R Z6410 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3324,(R (R Z7746 u28 28) u116 116),Z3324,Z3324⟩,Z4524⟩⟩,⟨⟨⟨Z158,(R (R (R Z4930 u14 14) u78 78) u86 86),Z158,Z158⟩,⟨Z1430,Z5524,Z1430,Z1430⟩,⟨(R u107 Z2434 107),(R Z6801 u104 104),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3656⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z5030 u14 14) u78 78),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1741,Z5838,Z1741,Z1741⟩,⟨(R Z2689 u56 56),Z7046,(R Z2689 u56 56),(R Z2689 u56 56)⟩,(R (R Z3975 u14 14) u78 78)⟩,⟨⟨(R u71 Z733 71),(R Z5142 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1923,Z6188,Z1923,Z1923⟩,⟨(R u57 Z3031 57),(R Z7378 u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4176 u84 84)⟩,⟨⟨Z973,(R Z5301 u86 86),Z973,Z973⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z6488 u116 116),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3376,Z4719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4769 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1095,(R Z5376 u90 90),Z1095,Z1095⟩,⟨(R u108 Z2286 108),Z6632,(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3469⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4955 u14 14) u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1568,Z5661,Z1568,Z1568⟩,⟨(R u121 Z2535 121),(R Z6858 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3762⟩,⟨⟨Z557,(R (R Z5059 u84 84) u86 86),Z557,Z557⟩,⟨Z1788,Z5984,Z1788,Z1788⟩,⟨(R u120 (R u119 Z2856 119) 120),Z7104,(R u120 (R u119 Z2856 119) 120),(R u120 (R u119 Z2856 119) 120)⟩,(R (R (R Z4056 u14 14) u78 78) u86 86)⟩,⟨⟨(R (R Z806 u72 72) u78 78),(R (R Z5193 u86 86) u90 90),(R (R Z806 u72 72) u78 78),(R (R Z806 u72 72) u78 78)⟩,⟨(R u7 Z1981 7),(R Z6288 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7529 u28 28) u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4848,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u121 Z1280 121),Z5423,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2345,Z6734,Z2345,Z2345⟩,Z3563⟩,⟨⟨(R u71 Z329 71),(R (R Z4975 u14 14) u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u96 Z1635 96),Z5712,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2586,Z6889,Z2586,Z2586⟩,Z3830⟩,⟨⟨(R u108 Z591 108),(R (R Z5082 u84 84) u90 90),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1830,Z6052,Z1830,Z1830⟩,⟨(R u57 Z2948 57),Z7173,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4096 u14 14) u78 78)⟩,⟨⟨Z868,(R Z5218 u86 86),Z868,Z868⟩,⟨(R Z2053 u56 56),(R Z6362 u28 28),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z7616 u116 116),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩,Z4408⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4915 u14 14) u78 78) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1384,Z5472,Z1384,Z1384⟩,⟨(R Z2396 u78 78),(R Z6774 u104 104),(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3610⟩,⟨⟨(R u65 Z422 65),(R (R Z5007 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1698 65),Z5763,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2659,(R Z6992 u28 28),Z2659,Z2659⟩,Z3877⟩,⟨⟨Z651,(R Z5111 u84 84),Z651,Z651⟩,⟨Z1894,Z6136,Z1894,Z1894⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7265,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4131 u84 84)⟩,⟨⟨Z926,(R Z5264 u86 86),Z926,Z926⟩,⟨(R Z2157 u44 44),Z6428,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3337,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3337,Z3337⟩,Z4552⟩⟩,⟨⟨⟨Z163,(R (R (R Z4935 u14 14) u78 78) u86 86),Z163,Z163⟩,⟨Z1461,Z5534,Z1461,Z1461⟩,⟨(R u107 Z2440 107),Z6811,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3677⟩,⟨⟨Z493,(R (R Z5036 u14 14) u78 78),Z493,Z493⟩,⟨Z1749,Z5856,Z1749,Z1749⟩,⟨(R Z2743 u55 55),(R Z7058 u28 28),(R Z2743 u55 55),(R Z2743 u55 55)⟩,(R Z3986 u90 90)⟩,⟨⟨(R u71 Z742 71),(R Z5151 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1931,Z6212,Z1931,Z1931⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7409 u116 116),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R Z4212 u86 86)⟩,⟨⟨(R (R Z992 u24 24) u28 28),(R Z5308 u86 86),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R (R Z6552 u28 28) u104 104),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3385,(R (R Z4736 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4787 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z5397 u90 90),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2310,(R Z6648 u116 116),Z2310,Z2310⟩,Z3498⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z4960 u14 14) u78 78),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u96 Z1580 96),Z5670,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u121 Z2544 121),Z6866,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3778⟩,⟨⟨Z575,(R (R Z5065 u84 84) u86 86),Z575,Z575⟩,⟨(R u107 Z1796 107),Z6000,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u119 Z2868 119),(R (R Z7135 u28 28) u116 116),(R u119 Z2868 119),(R u119 Z2868 119)⟩,(R (R Z4063 u14 14) u78 78)⟩,⟨⟨(R u1 Z823 1),(R (R Z5198 u86 86) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1992 7),Z6304,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7550 u116 116),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,Z4347⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4894,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5430,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u62 Z2351 62),Z6740,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3569⟩,⟨⟨(R u7 Z336 7),(R (R Z4992 u14 14) u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u96 (R u88 Z1643 88) 96),Z5728,(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R Z2611 u118 118),Z6894,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3859⟩,⟨⟨Z615,(R Z5092 u84 84),Z615,Z615⟩,⟨(R Z1844 u44 44),Z6076,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u121 Z2952 121),Z7193,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4103 u14 14) u78 78)⟩,⟨⟨Z881,(R Z5224 u86 86),Z881,Z881⟩,⟨(R u57 Z2089 57),Z6380,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3234 u64 64),(R Z7646 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩,Z4472⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4920 u14 14) u78 78) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1388,Z5488,Z1388,Z1388⟩,⟨Z2411,(R Z6783 u28 28),Z2411,Z2411⟩,Z3635⟩,⟨⟨(R u65 Z430 65),(R (R Z5013 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1712,Z5788,Z1712,Z1712⟩,⟨Z2670,(R Z7017 u104 104),Z2670,Z2670⟩,Z3881⟩,⟨⟨(R u7 Z713 7),(R Z5128 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1900,(R Z6162 u116 116),Z1900,Z1900⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7285 u104 104) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4144 u84 84)⟩,⟨⟨Z941,(R Z5273 u86 86),Z941,Z941⟩,⟨(R u108 Z2164 108),(R Z6444 u116 116),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3352,(R (R Z7789 u104 104) u116 116),Z3352,Z3352⟩,Z4644⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R (R Z4940 u14 14) u78 78) u90 90),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1475,Z5559,Z1475,Z1475⟩,⟨Z2463,Z6822,Z2463,Z2463⟩,Z3696⟩,⟨⟨(R Z519 u43 43),(R (R Z5041 u14 14) u78 78),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1755,Z5871,Z1755,Z1755⟩,⟨(R u119 Z2761 119),Z7075,(R u119 Z2761 119),(R u119 Z2761 119)⟩,Z4010⟩,⟨⟨(R u71 Z749 71),(R Z5165 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1940,(R Z6228 u116 116),Z1940,Z1940⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7461,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R Z4248 u86 86)⟩,⟨⟨Z1038,(R Z5325 u90 90),Z1038,Z1038⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6572,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3413,(R (R Z4743 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27333 ok27333)
