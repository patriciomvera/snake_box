import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def s40839 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408183) (lf 57349) (lf 57349)) (node (lf 6375596055) (lf 123153356161035) (lf 6375596055) (lf 6375596055)) (node (lf 1153027620231119008) (lf 8043699256020504772672) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 53332287299617) (lf 828759097586614280) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 9739988966106397196292) (lf 3424615) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11544076450) (lf 8265060162915189489688) (lf 11544076450) (lf 11544076450)) (node (lf 129206509478091) (lf 9371999954911015813216) (lf 129206509478091) (lf 129206509478091)) (node (lf 130857655943338) (lf 972878684514615316) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 5436219409) (lf 83572212826136) (lf 5436219409) (lf 5436219409)) (node (lf 7449468971) (lf 1144037459110920232) (lf 7449468971) (lf 7449468971)) (node (lf 12396644407632502292496) (lf 1103473178237517846) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8523800679) (lf 882806693175001126) (lf 8523800679) (lf 8523800679))) (node (node (lf 48930482233353) (lf 100064618659894) (lf 48930482233353) (lf 48930482233353)) (node (lf 7010591510958326464662) (lf 918839882200645684) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777817) (lf 1103512761998884906) (lf 1777817) (lf 1777817)) (lf 3195149))) (node (node (node (lf 1597573) (lf 3211591) (lf 1597573) (lf 1597573)) (node (lf 53330676293657) (lf 139646433280011) (lf 53330676293657) (lf 53330676293657)) (node (lf 1613893) (lf 1053947873035321408) (lf 1613893) (lf 1613893)) (node (lf 123709622460577) (lf 6493920523659648335884) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 9887652990688889487364) (lf 3391859) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 819750800901554310) (lf 1143997876692353048) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388921869) (lf 1103469878763061256) (lf 44535388921869) (lf 44535388921869)) (node (lf 13503584176538449985582) (lf 7969930271034297679894) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1812127763) (lf 9328967720) (lf 1812127763) (lf 1812127763)) (node (lf 26941189365801) (lf 1144008871808237612) (lf 26941189365801) (lf 26941189365801)) (node (lf 15101206673) (lf 765696607303057434) (lf 15101206673) (lf 15101206673)) (lf 2105589)) (node (node (lf 119307817394325) (lf 105559827677195) (lf 119307817394325) (lf 119307817394325)) (node (lf 12013887643) (lf 119854821228596) (lf 12013887643) (lf 12013887643)) (node (lf 999920078253801626) (lf 134705074077790) (lf 999920078253801626) (lf 999920078253801626)) (lf 3277079))) (node (node (node (lf 4630585349) (lf 3293521) (lf 4630585349) (lf 4630585349)) (node (lf 15100813457) (lf 1053925882802274328) (lf 15100813457) (lf 15100813457)) (node (lf 1630403) (lf 1008918474770874444) (lf 1630403) (lf 1630403)) (node (lf 106993846205060452603936802) (lf 7231862344203410636812) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 385035) (lf 3473789) (lf 385035) (lf 385035)) (node (lf 15772000427) (lf 105557411659816) (lf 15772000427) (lf 15772000427)) (node (lf 114912724033677) (lf 1103464381473275916) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040730801) (lf 828753601907441700) (lf 16040730801) (lf 16040730801))) (node (node (lf 3556941829) (lf 94567060504620) (lf 3556941829) (lf 3556941829)) (node (lf 3691421747) (lf 918828888695078956) (lf 3691421747) (lf 3691421747)) (node (lf 6241689621) (lf 1103503965234642976) (lf 6241689621) (lf 6241689621)) (lf 140203773386943)) (node (node (lf 10671579283) (lf 112156897542155) (lf 10671579283) (lf 10671579283)) (node (lf 12953575599) (lf 139646433427508) (lf 12953575599) (lf 12953575599)) (node (lf 53332690034767) (lf 1103503967784779846) (lf 53332690034767) (lf 53332690034767)) (lf 3326241))) (node (node (node (lf 13221798021) (lf 3277151) (lf 13221798021) (lf 13221798021)) (node (lf 11476983971) (lf 83569595023384) (lf 11476983971) (lf 11476983971)) (node (lf 14564237449) (lf 1053962166686482522) (lf 14564237449) (lf 14564237449)) (node (lf 1925227) (lf 828750302298767380) (lf 1925227) (lf 1925227))) (node (node (lf 1433735) (lf 83571943833624) (lf 1433735) (lf 1433735)) (node (lf 97318390292645) (lf 105561169854504) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448523) (lf 1103469879568367636) (lf 14027448523) (lf 14027448523)) (node (lf 13651140118577370775602) (lf 7305766427282834440228) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 10268893331) (lf 123154631229492) (lf 10268893331) (lf 10268893331)) (node (lf 11437512784544503578662) (lf 94566053871660) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14966907031) (lf 1103478676869480486) (lf 14966907031) (lf 14966907031)) (lf 3252619)) (node (node (lf 14832377997) (lf 1053962168632688730) (lf 14832377997) (lf 14832377997)) (node (lf 1581121) (lf 981884782378696758) (lf 1581121) (lf 1581121)) (node (lf 140202833862863) (lf 8191020976244990836744) (lf 140202833862863) (lf 140202833862863)) (lf 3375405)))) (node (node (node (node (lf 548869) (lf 3244351) (lf 548869) (lf 548869)) (node (lf 12819112095) (lf 128649974808583) (lf 12819112095) (lf 12819112095)) (node (lf 4765294659) (lf 918839885153534016) (lf 4765294659) (lf 4765294659)) (node (lf 12986944728738332016672) (lf 855785093397463048) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 10268844169) (lf 3441003) (lf 10268844169) (lf 10268844169)) (node (lf 30239321546787) (lf 9371864807339775852568) (lf 30239321546787) (lf 30239321546787)) (node (lf 120410416439491) (lf 128650914381924) (lf 120410416439491) (lf 120410416439491)) (node (lf 7315742797) (lf 7674755343157132083220) (lf 7315742797) (lf 7315742797))) (node (node (lf 14026940557) (lf 9060122664) (lf 14026940557) (lf 14026940557)) (node (lf 11879702699) (lf 8053899304) (lf 11879702699) (lf 11879702699)) (node (lf 123709085573325) (lf 1103486372377247766) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114783927) (lf 972878685722574886) (lf 17114783927) (lf 17114783927))) (node (node (lf 88520954929301) (lf 100064618807350) (lf 88520954929301) (lf 88520954929301)) (node (lf 9076653869361651826838) (lf 105561169854516) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357961290) (lf 1103490772168654896) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3326221))) (node (node (node (lf 1597575) (lf 3342663) (lf 1597575) (lf 1597575)) (node (lf 10625756967207516225552) (lf 128652189565034) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 6778560517) (lf 1053947873974894656) (lf 6778560517) (lf 6778560517)) (node (lf 9445746397716005191840) (lf 7305577262904345001996) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 112709673787525) (lf 3408249) (lf 112709673787525) (lf 112709673787525)) (node (lf 26940786647049) (lf 9371999915328597213208) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928820162629) (lf 1103478674856214536) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943823) (lf 6493992592248802672672) (lf 16040943823) (lf 16040943823))) (node (node (lf 10403094675) (lf 8053391371) (lf 10403094675) (lf 10403094675)) (node (lf 91880723694654925561987088) (lf 819749696892747820) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 745555) (lf 1103492969715548186) (lf 745555) (lf 745555)) (lf 2089087)) (node (node (lf 101715631349897) (lf 1053947873035026443) (lf 101715631349897) (lf 101715631349897)) (node (lf 11946770586) (lf 1053965465221333044) (lf 11946770586) (lf 11946770586)) (node (lf 761947) (lf 1103492972131467326) (lf 761947) (lf 761947)) (lf 3490073))) (node (node (node (lf 2483200005) (lf 3424597) (lf 2483200005) (lf 2483200005)) (node (lf 123708011454617) (lf 7527046284777389129752) (lf 123708011454617) (lf 123708011454617)) (node (lf 1630405) (lf 1144026463994675276) (lf 1630405) (lf 1630405)) (node (lf 59930162520133) (lf 8191120057635816423436) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 647199) (lf 3383707) (lf 647199) (lf 647199)) (node (lf 8633859947400709554314) (lf 6711312424) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 990906280989720716) (lf 1103473177566429196) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 17248690353) (lf 7969741127546529169444) (lf 17248690353) (lf 17248690353))) (node (node (lf 83572884127876) (lf 1053936877918584839) (lf 83572884127876) (lf 83572884127876)) (node (lf 12282388643) (lf 8265123224305089069100) (lf 12282388643) (lf 12282388643)) (node (lf 1531274456344330260) (lf 1103478676735262756) (lf 1531274456344330260) (lf 1531274456344330260)) (lf 1153061708313116862)) (node (node (lf 14698111123) (lf 1053954472319729740) (lf 14698111123) (lf 14698111123)) (node (lf 106115691372703) (lf 9371810780636921724982) (lf 106115691372703) (lf 106115691372703)) (node (lf 69825364451407) (lf 1103500669920936016) (lf 69825364451407) (lf 69825364451407)) (lf 3227943))) (node (node (node (lf 188423) (lf 3440993) (lf 188423) (lf 188423)) (node (lf 15235113123) (lf 1143997876691959832) (lf 15235113123) (lf 15235113123)) (node (lf 1712265) (lf 1144034160576086106) (lf 1712265) (lf 1712265)) (node (lf 58830516477995) (lf 6493992585651732906004) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1695919) (lf 864774695634010119) (lf 1695919) (lf 1695919)) (node (lf 96768634470564) (lf 1053954470104891432) (lf 96768634470564) (lf 96768634470564)) (node (lf 13893198023) (lf 1103478675661520916) (lf 13893198023) (lf 13893198023)) (node (lf 2007219) (lf 8781505953182282924068) (lf 2007219) (lf 2007219))) (node (node (lf 12282224791) (lf 128649974415371) (lf 12282224791) (lf 12282224791)) (node (lf 101717107957927) (lf 1053936878858616876) (lf 101717107957927) (lf 101717107957927)) (node (lf 999917878626533526) (lf 1103490771497566246) (lf 999917878626533526) (lf 999917878626533526)) (lf 3416479)) (node (node (lf 120957017735308) (lf 119854821228555) (lf 120957017735308) (lf 120957017735308)) (node (lf 1441187619047604256) (lf 1008906380142968886) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14967070879) (lf 8191029983444245594120) (lf 14967070879) (lf 14967070879)) (lf 3522861)))) (node (node (node (node (lf 286739) (lf 3350935) (lf 286739) (lf 286739)) (node (lf 14966579355) (lf 8053882891) (lf 14966579355) (lf 14966579355)) (node (lf 13356277955) (lf 8634058116775067467840) (lf 13356277955) (lf 13356277955)) (node (lf 123710025212065) (lf 7969930263337716285448) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 221195) (lf 3211631) (lf 221195) (lf 221195)) (node (lf 56628540203047) (lf 9371927857734559154200) (lf 56628540203047) (lf 56628540203047)) (node (lf 8043708269824413548682) (lf 139646433427558) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315497005) (lf 7969714098252183502870) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879587985) (lf 105562176487464) (lf 11879587985) (lf 11879587985)) (node (lf 11745452199) (lf 864785690750517292) (lf 11745452199) (lf 11745452199)) (node (lf 15101206735) (lf 1103496267982045206) (lf 15101206735) (lf 15101206735)) (node (lf 206716307161176) (lf 972878686393663536) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 88520954929289) (lf 918839886160166976) (lf 88520954929289) (lf 88520954929289)) (node (lf 12886417590) (lf 112157031759924) (lf 12886417590) (lf 12886417590)) (node (lf 104576584825607806998102042) (lf 1103503966308384816) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3260687))) (node (node (node (lf 1335443) (lf 3342667) (lf 1335443) (lf 1335443)) (node (lf 12953329823) (lf 774702701744554008) (lf 12953329823) (lf 12953329823)) (node (lf 112163408068740) (lf 981896875664425036) (lf 112163408068740) (lf 112163408068740)) (node (lf 1859683) (lf 8191020978444014092300) (lf 1859683) (lf 1859683))) (node (node (lf 11610988677) (lf 3506553) (lf 11610988677) (lf 11610988677)) (node (lf 10994466657705893576714) (lf 864785690750451752) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 100344827939109294114947140) (lf 1103490769484300296) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203773485263) (lf 7674584212968361459744) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12013723795) (lf 94561490010123) (lf 12013723795) (lf 12013723795)) (node (lf 11879702701) (lf 7527136367765052981292) (lf 11879702701) (lf 11879702701)) (node (lf 14698569923) (lf 1103473178908606496) (lf 14698569923) (lf 14698569923)) (lf 14093884496544902529086)) (node (node (lf 7969714099905612644488) (lf 1144019866924613643) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35738356211743) (lf 128649974808628) (lf 35738356211743) (lf 35738356211743)) (node (lf 761933) (lf 1103490773510832196) (lf 761933) (lf 761933)) (lf 3244315))) (node (node (node (lf 10000343173) (lf 3359067) (lf 10000343173) (lf 10000343173)) (node (lf 2617548835) (lf 8633850929201975492632) (lf 2617548835) (lf 2617548835)) (node (lf 14027382921) (lf 9371999943915899535436) (lf 14027382921) (lf 14027382921)) (node (lf 1603340847750594596) (lf 7674737324360576057356) (lf 1603340847750594596) (lf 1603340847750594596))) (node (node (lf 1187975) (lf 3506559) (lf 1187975) (lf 1187975)) (node (lf 24741897609229) (lf 864791188308672552) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 1103489670241091596) (lf 6376005711) (lf 6376005711)) (node (lf 974931) (lf 828759099465662500) (lf 974931) (lf 974931))) (node (node (lf 30238650327059) (lf 1144008871808172039) (lf 30238650327059) (lf 30238650327059)) (node (lf 29140480991253) (lf 9371927868729675431980) (lf 29140480991253) (lf 29140480991253)) (node (lf 16577716441) (lf 1103489671851704356) (lf 16577716441) (lf 16577716441)) (lf 17249067201)) (node (node (lf 10805797013) (lf 1008926172358901850) (lf 10805797013) (lf 10805797013)) (node (lf 12819292335) (lf 918834386387435574) (lf 12819292335) (lf 12819292335)) (node (lf 12913288357382577569822) (lf 1103512765488545886) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3457321))) (node (node (node (lf 1237127) (lf 3228003) (lf 1237127) (lf 1237127)) (node (lf 29140078370853) (lf 819738703118647320) (lf 29140078370853) (lf 29140078370853)) (node (lf 50033081294923) (lf 123152148234336) (lf 50033081294923) (lf 50033081294923)) (node (lf 109412288167125515646877738) (lf 6494001592850987663380) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 2214731789) (lf 981868290710913048) (lf 2214731789) (lf 2214731789)) (node (lf 96768634421388) (lf 119853479051304) (lf 96768634421388) (lf 96768634421388)) (node (lf 16040714439) (lf 1103490770289606676) (lf 16040714439) (lf 16040714439)) (node (lf 1859795) (lf 8781559996377811468324) (lf 1859795) (lf 1859795))) (node (node (lf 13745439023113) (lf 9329115188) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802505339063) (lf 918834384642424884) (lf 135802505339063) (lf 135802505339063)) (node (lf 1108007568218308758) (lf 1103503965637296166) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3383707)) (node (node (lf 2214846491) (lf 123154362826848) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389089) (lf 100063612010550) (lf 106115691389089) (lf 106115691389089)) (node (lf 9371954918371161129118) (lf 828750301493461000) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3309873)))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 1106053) (lf 1106053)) (node (lf 8191210140627843104918) (lf 128649974824971) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13624729795) (lf 8634085138372831739968) (lf 13624729795) (lf 13624729795)) (node (lf 123710025113761) (lf 5903624713299868942348) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1269899) (lf 3309935) (lf 1269899) (lf 1269899)) (node (lf 819750800901554310) (lf 1008889887468552216) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634058124478159274122) (lf 1103458883646619656) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826438324271) (lf 7674638250666331865110) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1204243) (lf 123154362794024) (lf 1204243) (lf 1204243)) (node (lf 16040452263) (lf 94564711301164) (lf 16040452263) (lf 16040452263)) (node (lf 15101206733) (lf 1103469879971020826) (lf 15101206733) (lf 15101206733)) (node (lf 1007707) (lf 1071964475802632260) (lf 1007707) (lf 1007707))) (node (node (lf 119307280507017) (lf 1008911876090232839) (lf 119307280507017) (lf 119307280507017)) (node (lf 12886417560) (lf 1008926169741606964) (lf 12886417560) (lf 12886417560)) (node (lf 122610245066955) (lf 134703463465030) (lf 122610245066955) (lf 122610245066955)) (lf 3277077))) (node (node (node (lf 1089541) (lf 3178833) (lf 1089541) (lf 1089541)) (node (lf 10805780625) (lf 918817891967893528) (lf 10805780625) (lf 10805780625)) (node (lf 1468229558381068294) (lf 9371927886321861476428) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 6778806307) (lf 6051252709085342334988) (lf 6778806307) (lf 6778806307))) (node (node (lf 7527046280383705464964) (lf 3375485) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11745468587) (lf 94564711235624) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082885) (lf 1103503963624030216) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958097) (lf 828753601639006240) (lf 1958097) (lf 1958097))) (node (node (lf 7748434236364146507923) (lf 918828891312324652) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686289) (lf 864785694508711980) (lf 11879686289) (lf 11879686289)) (node (lf 5570600981) (lf 1103486373048336416) (lf 5570600981) (lf 5570600981)) (lf 141304358887615)) (node (node (lf 7969822190145161560200) (lf 1008918473160097799) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11732417495893667069982) (lf 8053899316) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101305037) (lf 1103503967650562116) (lf 15101305037) (lf 15101305037)) (lf 3178785))) (node (node (node (lf 11074117765) (lf 3490139) (lf 11074117765) (lf 11074117765)) (node (lf 11208532131) (lf 864774695634239512) (lf 11208532131) (lf 11208532131)) (node (lf 14564335813) (lf 8634085152666482901082) (lf 14564335813) (lf 14564335813)) (node (lf 56631493189671) (lf 8191029990041315360788) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1302667) (lf 9060532235) (lf 1302667) (lf 1302667)) (node (lf 11068532859376786292772) (lf 1053942375476805672) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7449731147) (lf 1103500665357533196) (lf 7449731147) (lf 7449731147)) (node (lf 1007667) (lf 891813892295540772) (lf 1007667) (lf 1007667))) (node (node (lf 10256632915856673923078) (lf 112159246352436) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 169328347742228) (lf 1008900882584829996) (lf 169328347742228) (lf 169328347742228)) (node (lf 14967005383) (lf 1103500666968145956) (lf 14967005383) (lf 14967005383)) (lf 3162371)) (node (node (lf 14832328853) (lf 119856096378970) (lf 14832328853) (lf 14832328853)) (node (lf 17114325151) (lf 8265123229802647207990) (lf 17114325151) (lf 17114325151)) (node (lf 123710025195679) (lf 6124985639985762959368) (lf 123710025195679) (lf 123710025195679)) (lf 3244331))) (node (node (node (lf 22541129293829) (lf 3457381) (lf 22541129293829) (lf 22541129293829)) (node (lf 55528894275589) (lf 864774698050256920) (lf 55528894275589) (lf 55528894275589)) (node (lf 99740291179273090748661770) (lf 1053965465221382240) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411765419) (lf 7969786154746709934100) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3288473609) (lf 83569729011723) (lf 3288473609) (lf 3288473609)) (node (lf 4228259887) (lf 123152013983784) (lf 4228259887) (lf 4228259887)) (node (lf 53331750412365) (lf 1103503964429336596) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023543) (lf 828755801064947750) (lf 2023543) (lf 2023543))) (node (node (lf 48929945346057) (lf 918834384642424839) (lf 48929945346057) (lf 48929945346057)) (node (lf 100617327796375) (lf 100062403674164) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120901657) (lf 1103489672254357546) (lf 8120901657) (lf 8120901657)) (lf 3260681)) (node (node (lf 2080595991) (lf 123154631278688) (lf 2080595991) (lf 2080595991)) (node (lf 106115288670369) (lf 1144014369366786102) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332690018385) (lf 7969732104954111623176) (lf 53332690018385) (lf 53332690018385)) (lf 3473717))))) (node (node (node (node (node (lf 90117) (lf 3424567) (lf 90117) (lf 90117)) (node (lf 6375858207) (lf 123154631426144) (lf 6375858207) (lf 6375858207)) (node (lf 1153027620231053472) (lf 8265060184905422045248) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 12986944728738600517712) (lf 7305703361494888349704) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9740061023700435124228) (lf 3457383) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11074289796) (lf 918817893578801176) (lf 11074289796) (lf 11074289796)) (node (lf 120410282221763) (lf 1144037459111116896) (lf 120410282221763) (lf 120410282221763)) (node (lf 129207784521898) (lf 999900282278887444) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 9731940489) (lf 1143997877296545816) (lf 9731940489) (lf 9731940489)) (node (lf 4228243495) (lf 128649974808616) (lf 4228243495) (lf 4228243495)) (node (lf 1513262256791076880) (lf 1103475377260806166) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 8523800631) (lf 891813892429758502) (lf 8523800631) (lf 8523800631))) (node (node (lf 10330573015638421454868) (lf 100062403674123) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 9076653869361651925158) (lf 1008911876090232884) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272217) (lf 134702523875376) (lf 15101272217) (lf 15101272217)) (lf 3244301))) (node (node (node (lf 1138823) (lf 3227975) (lf 1138823) (lf 1138823)) (node (lf 53330676293649) (lf 128650914381831) (lf 53330676293649) (lf 53330676293649)) (node (lf 5167947843) (lf 105561170149440) (lf 5167947843) (lf 5167947843)) (node (lf 141302345441441) (lf 828743704692031500) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 9887797105876965343236) (lf 3424627) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 26940786663461) (lf 83570937610264) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928551710789) (lf 1103472077786349576) (lf 59928551710789) (lf 59928551710789)) (node (lf 13503584176538181550126) (lf 8191327228716233981974) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 3422740499) (lf 128651921014824) (lf 3422740499) (lf 3422740499)) (node (lf 35737416622125) (lf 7527091331768779194412) (lf 35737416622125) (lf 35737416622125)) (node (lf 1712273) (lf 134702523695130) (lf 1712273) (lf 1712273)) (lf 2105565)) (node (node (lf 101715094446217) (lf 105562176798784) (lf 101715094446217) (lf 101715094446217)) (node (lf 12752142506) (lf 1144034160575987764) (lf 12752142506) (lf 12752142506)) (node (lf 990912328639266970) (lf 134706147819630) (lf 990912328639266970) (lf 990912328639266970)) (lf 3293463))) (node (node (node (lf 1409392645) (lf 3342673) (lf 1409392645) (lf 1409392645)) (node (lf 15101075617) (lf 83570937102360) (lf 15101075617) (lf 15101075617)) (node (lf 1695943) (lf 9371954907919625748556) (lf 1695943) (lf 1695943)) (node (lf 15772442819) (lf 7674584201973245181964) (lf 15772442819) (lf 15772442819))) (node (node (lf 647179) (lf 3506557) (lf 647179) (lf 647179)) (node (lf 11745452195) (lf 112155286732840) (lf 11745452195) (lf 11745452195)) (node (lf 990906280989769924) (lf 1103466580496564236) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2105553) (lf 7010510435711887654948) (lf 2105553) (lf 2105553))) (node (node (lf 10182836929063844724740) (lf 94564711235595) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3691405347) (lf 8633995055385167888428) (lf 3691405347) (lf 3691405347)) (node (lf 1531274456747098180) (lf 1103512761327796256) (lf 1531274456747098180) (lf 1531274456747098180)) (lf 1153061708850118878)) (node (node (lf 1302683) (lf 112159514984524) (lf 1302683) (lf 1302683)) (node (lf 12953575583) (lf 864791190724673590) (lf 12953575583) (lf 12953575583)) (node (lf 69825498701915) (lf 1103496271471706186) (lf 69825498701915) (lf 69825498701915)) (lf 3195173))) (node (node (node (lf 7231862348606289805445) (lf 3318163) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12013854883) (lf 83569729241112) (lf 12013854883) (lf 12013854883)) (node (lf 1613961) (lf 119854821310554) (lf 1613961) (lf 1613961)) (node (lf 59930565173323) (lf 7969714097152671875092) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 1695879) (lf 83572212269080) (lf 1695879) (lf 1695879)) (node (lf 97318390292621) (lf 981896874993221672) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448519) (lf 1103472078591655956) (lf 14027448519) (lf 14027448519)) (node (lf 2023669) (lf 7453340379872779288612) (lf 2023669) (lf 2023669))) (node (node (lf 10671562903) (lf 9060515892) (lf 10671562903) (lf 10671562903)) (node (lf 11437512784544503578646) (lf 1144008871808630828) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16577716375) (lf 134702523793446) (lf 16577716375) (lf 16577716375)) (lf 3260675)) (node (node (lf 14832279693) (lf 1053962166686400523) (lf 14832279693) (lf 14832279693)) (node (lf 35738356162593) (lf 1008906378800791606) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202833862815) (lf 6493929528659879837704) (lf 140202833862815) (lf 140202833862815)) (lf 3391789)))) (node (node (node (node (lf 155659) (lf 3277119) (lf 155659) (lf 155659)) (node (lf 14966595743) (lf 128651921014884) (lf 14966595743) (lf 14966595743)) (node (lf 5033730115) (lf 9371864829330008408128) (lf 5033730115) (lf 5033730115)) (node (lf 12986944727638820388896) (lf 891813890416492552) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 684626317392527492) (lf 3457387) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 30239724216359) (lf 981868288362102808) (lf 30239724216359) (lf 30239724216359)) (node (lf 129206509461699) (lf 1144042956669141092) (lf 129206509461699) (lf 129206509461699)) (node (lf 7315742765) (lf 7969930269934786052116) (lf 7315742765) (lf 7315742765))) (node (node (lf 10805715081) (lf 3489988619) (lf 10805715081) (lf 10805715081)) (node (lf 11879702695) (lf 128650914381864) (lf 11879702695) (lf 11879702695)) (node (lf 14027448525) (lf 1103489670912180246) (lf 14027448525) (lf 14027448525)) (node (lf 2023607) (lf 999900283486847014) (lf 2023607) (lf 2023607))) (node (node (lf 84122774184073) (lf 100063611633675) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653868811560468630) (lf 981896874993221684) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357961242) (lf 1103492971191943216) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3162383))) (node (node (node (lf 1204363) (lf 3162443) (lf 1204363) (lf 1204363)) (node (lf 87046201075363972919787536) (lf 1144042956669141003) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 11953940561512599404548) (lf 9371999937318829768768) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9445746397716005126304) (lf 7453151215494289850380) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 11611021453) (lf 3424633) (lf 11611021453) (lf 11611021453)) (node (lf 1333091880732508196) (lf 1143997876692516888) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 44535388872717) (lf 134702523547656) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943791) (lf 7010501426313609642016) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013707411) (lf 139647037456424) (lf 12013707411) (lf 12013707411)) (node (lf 11215841098488869093392) (lf 8633895976193365557292) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1794259) (lf 909811795379175450) (lf 1794259) (lf 1794259)) (lf 69826975227999)) (node (node (lf 119307817394313) (lf 105562176946240) (lf 119307817394313) (lf 119307817394313)) (node (lf 104465551409306) (lf 123153356161076) (lf 104465551409306) (lf 104465551409306)) (node (lf 6241869901) (lf 1103496270666399806) (lf 6241869901) (lf 6241869901)) (lf 3522841))) (node (node (node (lf 4630683653) (lf 3473749) (lf 4630683653) (lf 4630683653)) (node (lf 123708011454609) (lf 8043555118842196099096) (lf 123708011454609) (lf 123708011454609)) (node (lf 13356277897) (lf 112158239932492) (lf 13356277897) (lf 13356277897)) (node (lf 59930162520101) (lf 882806691430170636) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 647215) (lf 3408255) (lf 647215) (lf 647215)) (node (lf 1417261) (lf 128649974415400) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 1103475376589717516) (lf 1695823) (lf 1695823)) (node (lf 140753461969072) (lf 8191102056431446442020) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 1237015) (lf 1053936877918584843) (lf 1237015) (lf 1237015)) (node (lf 12282388627) (lf 981879283478380588) (lf 12282388627) (lf 12282388627)) (node (lf 1531274456746983444) (lf 134702523777060) (lf 1531274456746983444) (lf 1531274456746983444)) (lf 1148553160883421374)) (node (node (lf 1794203) (lf 112159246712908) (lf 1794203) (lf 1794203)) (node (lf 140200686117047) (lf 8043699250522946633782) (lf 140200686117047) (lf 140200686117047)) (node (lf 69825364451359) (lf 1103503968455868496) (lf 69825364451359) (lf 69825364451359)) (lf 3260711))) (node (node (node (lf 319495) (lf 3490145) (lf 319495) (lf 319495)) (node (lf 8338730055520019054755) (lf 8264961083723387158552) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1777801) (lf 1053962167626055770) (lf 1777801) (lf 1777801)) (node (lf 109412288176133265261609034) (lf 828752501322055700) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 7600842271574581133446) (lf 864774700399067160) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 792728653582860428) (lf 112158239719464) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972619) (lf 134702523645972) (lf 14966972619) (lf 14966972619)) (node (lf 2023651) (lf 7453376408669798318116) (lf 2023651) (lf 2023651))) (node (node (lf 6715326495144419672198) (lf 128652189450292) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107957911) (lf 9371999926323713490988) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568621060246) (lf 1103492970520854566) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3449251)) (node (node (lf 120956615032972) (lf 119856096542810) (lf 120956615032972) (lf 120956615032972)) (node (lf 1441187619047604256) (lf 9371954895824997842998) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 140202699612367) (lf 6051252706886319079432) (lf 140202699612367) (lf 140202699612367)) (lf 3178801)))) (node (node (node (node (lf 548883) (lf 3375425) (lf 548883) (lf 548883)) (node (lf 12819095703) (lf 9329115236) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 981890279936835648) (lf 13624713411) (lf 13624713411)) (node (lf 123710025179345) (lf 8191327221019652587528) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 352267) (lf 3244399) (lf 352267) (lf 352267)) (node (lf 88858040197222780681601030) (lf 1008889886126374936) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8634004080183119200394) (lf 1144042956669255786) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1957999) (lf 8191075027137100775446) (lf 1957999) (lf 1957999))) (node (node (lf 14027071633) (lf 105557411561483) (lf 14027071633) (lf 14027071633)) (node (lf 12819226795) (lf 918828887084269612) (lf 12819226795) (lf 12819226795)) (node (lf 15101206733) (lf 1103500666028621846) (lf 15101206733) (lf 15101206733)) (node (lf 25233924184) (lf 972881985465417790) (lf 25233924184) (lf 25233924184))) (node (node (lf 101715631349911) (lf 981890280943468608) (lf 101715631349911) (lf 101715631349911)) (node (lf 105565532897432) (lf 1053954470104891444) (lf 105565532897432) (lf 105565532897432)) (node (lf 122610379350219) (lf 1103512762401538096) (lf 122610379350219) (lf 122610379350219)) (lf 3293455))) (node (node (node (lf 1597587) (lf 3391821) (lf 1597587) (lf 1597587)) (node (lf 15100813471) (lf 83566373699608) (lf 15100813471) (lf 15100813471)) (node (lf 1630279) (lf 981896875798642764) (lf 1630279) (lf 1630279)) (node (lf 6913040483) (lf 8781316788803793485836) (lf 6913040483) (lf 6913040483))) (node (node (lf 13758472325) (lf 3539321) (lf 13758472325) (lf 13758472325)) (node (lf 90068884478223274941366282) (lf 918828887084204072) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939109294114947084) (lf 1103492968507588616) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203773485231) (lf 8191093047033168429088) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14161207443) (lf 819749699241558060) (lf 14161207443) (lf 14161207443)) (node (lf 12953460911) (lf 8043645201829859950636) (lf 12953460911) (lf 12953460911)) (node (lf 14698569875) (lf 1103475377931894816) (lf 14698569875) (lf 14698569875)) (lf 14093884496544902398014)) (node (node (lf 7969822190145161576596) (lf 981896874993221639) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 69823350956087) (lf 8053882932) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305051) (lf 1103492972534120516) (lf 15101305051) (lf 15101305051)) (lf 3277083))) (node (node (node (lf 11074084997) (lf 3391835) (lf 11074084997) (lf 11074084997)) (node (lf 2885984291) (lf 774702706844860440) (lf 2885984291) (lf 2885984291)) (node (lf 1777863) (lf 1144026463994839116) (lf 1777863) (lf 1777863)) (node (lf 1603336999258325028) (lf 6493929535256949604372) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1302673) (lf 3539327) (lf 1302673) (lf 1302673)) (node (lf 26941055082509) (lf 918834384642424872) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 1103490769752735756) (lf 7449747535) (lf 7449747535)) (node (lf 974899) (lf 7674638258362913259556) (lf 974899) (lf 974899))) (node (node (lf 84022336846697872777953286) (lf 100064618266676) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 169328347856932) (lf 1008900881242652716) (lf 169328347856932) (lf 169328347856932)) (node (lf 14967054487) (lf 1103490771363348516) (lf 14967054487) (lf 14967054487)) (lf 2105569)) (node (node (lf 10805797005) (lf 119853479051271) (lf 10805797005) (lf 10805797005)) (node (lf 12819292319) (lf 8633995060882726027318) (lf 12819292319) (lf 12819292319)) (node (lf 15101321435) (lf 5460866824533992112136) (lf 15101321435) (lf 15101321435)) (lf 3522857))) (node (node (node (lf 1368199) (lf 3375461) (lf 1368199) (lf 1368199)) (node (lf 55528357437477) (lf 9371765728147973521432) (lf 55528357437477) (lf 55528357437477)) (node (lf 50032947060803) (lf 1053965465221365856) (lf 50032947060803) (lf 50032947060803)) (node (lf 109412288176132714901618730) (lf 828753600833699860) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 3288473613) (lf 1008889888475185176) (lf 3288473613) (lf 3288473613)) (node (lf 1433647) (lf 1053962166686400552) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 1103492969312894996) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 8191291207615796346916) (lf 1859763) (lf 1859763))) (node (node (lf 48929945346069) (lf 139647037456436) (lf 48929945346069) (lf 48929945346069)) (node (lf 101717107859607) (lf 981884780365135924) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 1103512761730449446) (lf 1777753) (lf 1777753)) (lf 3178761)) (node (node (lf 2214846487) (lf 123154631262304) (lf 2214846487) (lf 2214846487)) (node (lf 141300197744825) (lf 1144014369366769718) (lf 141300197744825) (lf 141300197744825)) (node (lf 1843297) (lf 7969714090555602108424) (lf 1843297) (lf 1843297)) (lf 3375413)))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 1138821) (lf 1138821)) (node (lf 1318945) (lf 9060679782) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 1008911877701107776) (lf 14161633475) (lf 14161633475)) (node (lf 141302345490593) (lf 6051198665889813790732) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 1400971) (lf 3342703) (lf 1400971) (lf 1400971)) (node (lf 95668720124038) (lf 9371954879332323426328) (lf 95668720124038) (lf 95668720124038)) (node (lf 1679437) (lf 1103463281693196296) (lf 1679437) (lf 1679437)) (node (lf 69826438291535) (lf 7969786155846221561878) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1543675923) (lf 6711214087) (lf 1543675923) (lf 1543675923)) (node (lf 16040583343) (lf 94564845518892) (lf 16040583343) (lf 16040583343)) (node (lf 123709085556881) (lf 1103472078994309146) (lf 123709085556881) (lf 123709085556881)) (node (lf 1007725) (lf 936857586492899398) (lf 1007725) (lf 1007725))) (node (node (lf 119309428007063) (lf 1008911878707740736) (lf 119309428007063) (lf 119309428007063)) (node (lf 12819259563) (lf 119853479051316) (lf 12819259563) (lf 12819259563)) (node (lf 122610245001371) (lf 134703731900490) (lf 122610245001371) (lf 122610245001371)) (lf 3162391))) (node (node (node (lf 872488965) (lf 3211601) (lf 872488965) (lf 872488965)) (node (lf 12953329817) (lf 981868287690604568) (lf 12953329817) (lf 12953329817)) (node (lf 1468229558850871302) (lf 1008918473428697164) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 7181492323) (lf 7231844329804901122060) (lf 7181492323) (lf 7181492323))) (node (node (lf 253969) (lf 3391869) (lf 253969) (lf 253969)) (node (lf 129204361732267) (lf 94566053412904) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912724082829) (lf 1103512759717183496) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958065) (lf 7674593220167616217120) (lf 1958065) (lf 1958065))) (node (node (lf 1220629) (lf 981879285827190828) (lf 1220629) (lf 1220629)) (node (lf 12953460881) (lf 9371810775139363586092) (lf 12953460881) (lf 12953460881)) (node (lf 6241853509) (lf 1103489671583268896) (lf 6241853509) (lf 6241853509)) (lf 141304358756543)) (node (node (lf 1269787) (lf 1008918475777507404) (lf 1269787) (lf 1269787)) (node (lf 96114251527134608588390430) (lf 139646433280052) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1843421) (lf 1103512763743715396) (lf 1843421) (lf 1843421)) (lf 3211553))) (node (node (node (lf 13221601413) (lf 3539291) (lf 13221601413) (lf 13221601413)) (node (lf 11476967587) (lf 918817891967991832) (lf 11476967587) (lf 11476967587)) (node (lf 1712325) (lf 1008926171352268890) (lf 1712325) (lf 1712325)) (node (lf 61029808136231) (lf 828747003763834900) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433739) (lf 83571943735320) (lf 1433739) (lf 1433739)) (node (lf 11068532859376786292748) (lf 100063611633704) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6375989319) (lf 1103503963892465676) (lf 6375989319) (lf 6375989319)) (node (lf 811091) (lf 936849888569327652) (lf 811091) (lf 811091))) (node (node (lf 10256632915856606773254) (lf 119855827861556) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1499191) (lf 9371954890327439704108) (lf 1499191) (lf 1499191)) (node (lf 14967005335) (lf 1103503965503078436) (lf 14967005335) (lf 14967005335)) (lf 3187075)) (node (node (lf 14832328845) (lf 119855827959898) (lf 14832328845) (lf 14832328845)) (node (lf 140200551833775) (lf 981884781036519478) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101321423) (lf 6493920521460625080328) (lf 15101321423) (lf 15101321423)) (lf 3260715))) (node (node (node (lf 22541666164741) (lf 3506533) (lf 22541666164741) (lf 22541666164741)) (node (lf 88253503491431971867082756) (lf 8633941001194523066392) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99740291233317385788735498) (lf 123153356210272) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 129207851638955) (lf 891813891221798932) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5435957257) (lf 1053925884748972056) (lf 5435957257) (lf 5435957257)) (node (lf 7449485359) (lf 123152148201512) (lf 7449485359) (lf 7449485359)) (node (lf 53331750395921) (lf 1103512760522489876) (lf 53331750395921) (lf 53331750395921)) (node (lf 8523817079) (lf 828759099599880230) (lf 8523817079) (lf 8523817079))) (node (node (lf 18143619751945) (lf 918834384642424843) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015642742935) (lf 1053942375476805684) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769369) (lf 1103492970789290026) (lf 66526963769369) (lf 66526963769369)) (lf 3293449)) (node (node (lf 4228112411) (lf 1053965467167572064) (lf 4228112411) (lf 4228112411)) (node (lf 141300197630113) (lf 1053942376416755766) (lf 141300197630113) (lf 141300197630113)) (node (lf 53332690018337) (lf 828753600028393480) (lf 53332690018337) (lf 53332690018337)) (lf 3506485))))) (node (node (node (node (node (lf 155653) (lf 3522871) (lf 155653) (lf 155653)) (node (lf 10805829787) (lf 1144037459715145824) (lf 10805829787) (lf 10805829787)) (node (lf 1153027619828400288) (lf 918839883811356736) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 12986944728738600517664) (lf 7969786148149640167432) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 9740061028098951421958) (lf 3359083) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 11544076420) (lf 8633995044390051610648) (lf 11544076420) (lf 11544076420)) (node (lf 129206375243971) (lf 8053899364) (lf 129206375243971) (lf 129206375243971)) (node (lf 1071985919098699946) (lf 7969849205141493235732) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10805715085) (lf 1143997876691730443) (lf 10805715085) (lf 10805715085)) (node (lf 7449468967) (lf 8053882920) (lf 7449468967) (lf 7449468967)) (node (lf 1513262256791060496) (lf 1103478675795738646) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 7986798647) (lf 909828290939273254) (lf 7986798647) (lf 7986798647))) (node (node (lf 10330573015638421454856) (lf 1053942377423388726) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 9076653869361651925142) (lf 105559827677236) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 1103486374122078256) (lf 1794139) (lf 1794139)) (lf 3260685))) (node (node (node (lf 1204359) (lf 3260743) (lf 1204359) (lf 1204359)) (node (lf 10625612834976808763408) (lf 128651921129578) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 6778560579) (lf 1144019866924908608) (lf 6778560579) (lf 6778560579)) (node (lf 9445746397716005191888) (lf 7010429357724455305228) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 81000834017446539126980612) (lf 3252619) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 22542605918217) (lf 1143997876692369432) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336231399437) (lf 1103473177297993736) (lf 42336231399437) (lf 42336231399437)) (node (lf 110621361574202983892762670) (lf 828753601236353050) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 3422773267) (lf 128652189450280) (lf 3422773267) (lf 3422773267)) (node (lf 35737416605737) (lf 8043600165833586163756) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101206673) (lf 101165405528090) (lf 15101206673) (lf 15101206673)) (lf 2007261)) (node (node (lf 119307280490633) (lf 105559961894923) (lf 119307280490633) (lf 119307280490633)) (node (lf 12752142490) (lf 123152013983796) (lf 12752142490) (lf 12752142490)) (node (lf 1810525) (lf 1103489673596534846) (lf 1810525) (lf 1810525)) (lf 3326231))) (node (node (node (lf 2483134469) (lf 3375445) (lf 2483134469) (lf 2483134469)) (node (lf 106113677861009) (lf 1143997876691861528) (lf 106113677861009) (lf 106113677861009)) (node (lf 14027382981) (lf 1053954470105088076) (lf 14027382981) (lf 14027382981)) (node (lf 15772442787) (lf 8781388846397831544844) (lf 15772442787) (lf 15772442787))) (node (node (lf 385031) (lf 3539325) (lf 385031) (lf 385031)) (node (lf 15772016811) (lf 119852807651368) (lf 15772016811) (lf 15772016811)) (node (lf 990906280989769868) (lf 1103469879031496716) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2105521) (lf 7453232293481722200100) (lf 2105521) (lf 2105521))) (node (node (lf 10268876947) (lf 94567328940076) (lf 10268876947) (lf 10268876947)) (node (lf 3691405331) (lf 918828890037256236) (lf 3691405331) (lf 3691405331)) (node (lf 1531274456747098132) (lf 1103473179177041956) (lf 1531274456747098132) (lf 1531274456747098132)) (lf 1153061708850118846)) (node (node (lf 14698143899) (lf 112157031759883) (lf 14698143899) (lf 14698143899)) (node (lf 17114341567) (lf 8633941017687197483062) (lf 17114341567) (lf 17114341567)) (node (lf 69825498701903) (lf 1103500669518282826) (lf 69825498701903) (lf 69825498701903)) (lf 3162407))) (node (node (node (lf 1105927) (lf 3342687) (lf 1105927) (lf 1105927)) (node (lf 15235080355) (lf 1053925882802372632) (lf 15235080355) (lf 15235080355)) (node (lf 1777873) (lf 1144034160576069722) (lf 1777873) (lf 1777873)) (node (lf 61030076801099) (lf 8191075026037589147668) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1433759) (lf 819738704125280280) (lf 1433759) (lf 1433759)) (node (lf 95119232770189) (lf 1008918473160097832) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966989007) (lf 1103473178103300116) (lf 14966989007) (lf 14966989007)) (node (lf 2007267) (lf 7674701308757696561188) (lf 2007267) (lf 2007267))) (node (node (lf 12282175639) (lf 128649974415367) (lf 12282175639) (lf 12282175639)) (node (lf 11437512780695877238806) (lf 1053936877919060012) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16577519767) (lf 1103486373450989606) (lf 16577519767) (lf 16577519767)) (lf 3318163)) (node (node (lf 87971266199692) (lf 1053962168901124186) (lf 87971266199692) (lf 87971266199692)) (node (lf 175926223028272) (lf 1008906378935009334) (lf 175926223028272) (lf 175926223028272)) (node (lf 14967070927) (lf 828744803935240200) (lf 14967070927) (lf 14967070927)) (lf 3440941)))) (node (node (node (node (lf 286731) (lf 3309887) (lf 286731) (lf 286731)) (node (lf 10671579287) (lf 128649974808587) (lf 10671579287) (lf 10671579287)) (node (lf 6644342851) (lf 8265123235300205346880) (lf 6644342851) (lf 6644342851)) (node (lf 123710025212121) (lf 972878683709308936) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 1138699) (lf 3506539) (lf 1138699) (lf 1138699)) (node (lf 56628003282983) (lf 8634058094784834912280) (lf 56628003282983) (lf 56628003282983)) (node (lf 129207314800843) (lf 139646433427556) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315693645) (lf 8191327227616722354196) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879456905) (lf 100064618266664) (lf 11879456905) (lf 11879456905)) (node (lf 12819243183) (lf 139646433427496) (lf 12819243183) (lf 12819243183)) (node (lf 15101206735) (lf 1103490770423824406) (lf 15101206735) (lf 15101206735)) (node (lf 206716307161176) (lf 1071957877524906022) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 101715094462613) (lf 100064887242806) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719513) (lf 1008918473160097844) (lf 106115288719513) (lf 106115288719513)) (node (lf 104576584825608357357895706) (lf 1103496269726875696) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3211535))) (node (node (node (lf 1335435) (lf 3195211) (lf 1335435) (lf 1335435)) (node (lf 10625756967207516176400) (lf 139647037456504) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 13758931139) (lf 1144019866925072448) (lf 13758931139) (lf 13758931139)) (node (lf 9445746397715736690848) (lf 7674512144379207122956) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 13758505101) (lf 3449251) (lf 13758505101) (lf 13758505101)) (node (lf 1333091880732491784) (lf 94561490010152) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 51132727140365) (lf 1103486371437723656) (lf 51132727140365) (lf 51132727140365)) (node (lf 17114718415) (lf 7305649331493499338784) (lf 17114718415) (lf 17114718415))) (node (node (lf 14161191059) (lf 94561490010119) (lf 14161191059) (lf 14161191059)) (node (lf 11215908654132681310224) (lf 819749698234925100) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1728707) (lf 1103500666297057306) (lf 1728707) (lf 1728707)) (lf 69826438225983)) (node (node (lf 119309428072601) (lf 105561169854475) (lf 119309428072601) (lf 119309428072601)) (node (lf 1564735) (lf 1144037459110920244) (lf 1564735) (lf 1564735)) (node (lf 794717) (lf 1103500668712976446) (lf 794717) (lf 794717)) (lf 3162395))) (node (node (node (lf 4630814725) (lf 3490133) (lf 4630814725) (lf 4630814725)) (node (lf 8265006124671624741008) (lf 8264916047727113371672) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 14564335815) (lf 1144026463994691660) (lf 14564335815) (lf 14564335815)) (node (lf 59930162274341) (lf 909828289194442764) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 81605370723245044590002182) (lf 3441023) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131685) (lf 8053489704) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 1103478675124649996) (lf 5436465227) (lf 5436465227)) (node (lf 1007735) (lf 8781397866791225835556) (lf 1007735) (lf 1007735))) (node (node (lf 30238247673875) (lf 94566053412875) (lf 30238247673875) (lf 30238247673875)) (node (lf 1466531) (lf 8634058105779951190060) (lf 1466531) (lf 1466531)) (node (lf 14564352199) (lf 101166076616740) (lf 14564352199) (lf 14564352199)) (lf 2105599)) (node (node (lf 14698143899) (lf 112158239719435) (lf 14698143899) (lf 14698143899)) (node (lf 140200686117039) (lf 8265060179407863906358) (lf 140200686117039) (lf 140200686117039)) (node (lf 12913153249393756454942) (lf 1103503968992739416) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3309863))) (node (node (node (lf 581639) (lf 3514795) (lf 581639) (lf 581639)) (node (lf 1351717) (lf 819738701776470040) (lf 1351717) (lf 1351717)) (node (lf 972891882010476680) (lf 9371999951612480929882) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 109412288176133265261609002) (lf 7010501419716539875348) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1187857) (lf 864774700667502616) (lf 1187857) (lf 1187857)) (node (lf 96768634470540) (lf 1144026463994478632) (lf 96768634470540) (lf 96768634470540)) (node (lf 16040714443) (lf 1103486372243030036) (lf 16040714443) (lf 16040714443)) (node (lf 2023635) (lf 8191246171619522560036) (lf 2023635) (lf 2023635))) (node (node (lf 1253401) (lf 9060679732) (lf 1253401) (lf 1253401)) (node (lf 105015777091751) (lf 1144008871808794668) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108004269683425430) (lf 1103496269055787046) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3514795)) (node (node (lf 120957017686156) (lf 1144034161180262490) (lf 120957017686156) (lf 120957017686156)) (node (lf 175926222913568) (lf 100062404050998) (lf 175926222913568) (lf 175926222913568)) (node (lf 17114587343) (lf 6125039683181291503624) (lf 17114587343) (lf 17114587343)) (lf 3211569)))) (node (node (node (node (lf 548899) (lf 3408193) (lf 548899) (lf 548899)) (node (lf 14966579351) (lf 139646433263623) (lf 14966579351) (lf 14966579351)) (node (lf 14161584323) (lf 1008911876358930496) (lf 14161584323) (lf 14161584323)) (node (lf 141302345490649) (lf 5534689831825006821388) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 614411) (lf 3260783) (lf 614411) (lf 614411)) (node (lf 88859811084653856798556166) (lf 1008889886260592664) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634058124478226456714) (lf 134701181263908) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 69826438324327) (lf 828753600967917590) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14027202705) (lf 119855827861544) (lf 14027202705) (lf 14027202705)) (node (lf 16040452267) (lf 981879282806980652) (lf 16040452267) (lf 16040452267)) (node (lf 1712333) (lf 1103503964563554326) (lf 1712333) (lf 1712333)) (node (lf 1040507) (lf 909834889216999492) (lf 1040507) (lf 1040507))) (node (node (lf 119307817394327) (lf 981890277923356683) (lf 119307817394327) (lf 119307817394327)) (node (lf 12416630936) (lf 112158239719476) (lf 12416630936) (lf 12416630936)) (node (lf 122610379350171) (lf 134702926594110) (lf 122610379350171) (lf 122610379350171)) (lf 3326223))) (node (node (node (lf 1597603) (lf 3457357) (lf 1597603) (lf 1597603)) (node (lf 106113677910169) (lf 819738698689347608) (lf 106113677910169) (lf 106113677910169)) (node (lf 1468216364241534982) (lf 8634058123372137234508) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 7181475939) (lf 6272586616372495335436) (lf 7181475939) (lf 7181475939))) (node (node (lf 112711552835717) (lf 3187075) (lf 112711552835717) (lf 112711552835717)) (node (lf 10994736874783114616842) (lf 981879282806915112) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 100344827939107644646129676) (lf 1103496267042521096) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1144045712696787118) (lf 8781388857392947822624) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 12013756563) (lf 864785690750451723) (lf 12013756563) (lf 12013756563)) (node (lf 106114751766673) (lf 8265006130714777223212) (lf 106114751766673) (lf 106114751766673)) (node (lf 5973368853) (lf 1103478676466827296) (lf 5973368853) (lf 5973368853)) (lf 14093884496544365527102)) (node (node (lf 7969822186296669536392) (lf 981896878013235276) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 69823350956079) (lf 139646433263668) (lf 69823350956079) (lf 69823350956079)) (node (lf 14832853197) (lf 1103496271069052996) (lf 14832853197) (lf 14832853197)) (lf 3293467))) (node (node (node (lf 13221568645) (lf 3440987) (lf 13221568645) (lf 13221568645)) (node (lf 6644080675) (lf 9371720692151699734552) (lf 6644080675) (lf 6644080675)) (node (lf 14564253833) (lf 1008926170010091610) (lf 14564253833) (lf 14564253833)) (node (lf 13134568224772871192612) (lf 828744804740546580) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 1433745) (lf 9060024331) (lf 1433745) (lf 1433745)) (node (lf 59926672416805) (lf 1008906378532012072) (lf 59926672416805) (lf 59926672416805)) (node (lf 5302214727) (lf 1103492968776024076) (lf 5302214727) (lf 5302214727)) (node (lf 1007715) (lf 7969786163542802956324) (lf 1007715) (lf 1007715))) (node (node (lf 10256524826167014998022) (lf 105562176487476) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 169328347856916) (lf 1008900881376870444) (lf 169328347856916) (lf 169328347856916)) (node (lf 16577667271) (lf 1103492970386636836) (lf 16577667271) (lf 16577667271)) (lf 2105537)) (node (node (lf 14832378011) (lf 119855827943514) (lf 14832378011) (lf 14832378011)) (node (lf 17114325175) (lf 918834387595395126) (lf 17114325175) (lf 17114325175)) (node (lf 123710025195727) (lf 7231754255613330292744) (lf 123710025195727) (lf 123710025195727)) (lf 3162411))) (node (node (node (lf 1630343) (lf 3391845) (lf 1630343) (lf 1630343)) (node (lf 55528894308389) (lf 8043645190834743672856) (lf 55528894308389) (lf 55528894308389)) (node (lf 58829979623499) (lf 123153356193888) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411962059) (lf 8191102047635353419796) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5435957261) (lf 83571944226840) (lf 5435957261) (lf 5435957261)) (node (lf 3288719403) (lf 119854821228584) (lf 3288719403) (lf 3288719403)) (node (lf 8781650092566125297862) (lf 1103496267847827476) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1728691) (lf 8781587017975575740452) (lf 1728691) (lf 1728691))) (node (node (lf 18143619768329) (lf 864791193073483830) (lf 18143619768329) (lf 18143619768329)) (node (lf 135802102669479) (lf 1008906378532012084) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120967257) (lf 1103478677137915946) (lf 8120967257) (lf 8120967257)) (lf 3211529)) (node (node (lf 4228128799) (lf 123154362843232) (lf 4228128799) (lf 4228128799)) (node (lf 106115691323553) (lf 1053942375477198902) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690051161) (lf 8191075019440519381000) (lf 53332690051161) (lf 53332690051161)) (lf 3391797)))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 1204357) (lf 1204357)) (node (lf 53330676293663) (lf 8053899275) (lf 53330676293663) (lf 53330676293663)) (node (lf 15235375299) (lf 9371954901322555981888) (lf 15235375299) (lf 15235375299)) (node (lf 123709890961569) (lf 6124985642184786214924) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1663115) (lf 3482023) (lf 1663115) (lf 1663115)) (node (lf 100066766635142) (lf 1053925882802765848) (lf 100066766635142) (lf 100066766635142)) (node (lf 44535388921925) (lf 1103464381204840456) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438291503) (lf 972878684648833046) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1812111379) (lf 9060515880) (lf 1812111379) (lf 1812111379)) (node (lf 8781505959783715651750) (lf 1053936877918650412) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027432081) (lf 1103473178505953306) (lf 14027432081) (lf 14027432081)) (node (lf 893021) (lf 936859785516154954) (lf 893021) (lf 893021))) (node (node (lf 88520954912905) (lf 1008911876090232843) (lf 88520954912905) (lf 88520954912905)) (node (lf 12819259547) (lf 119853613269044) (lf 12819259547) (lf 12819259547)) (node (lf 999920078253867210) (lf 134704134553680) (lf 999920078253867210) (lf 999920078253867210)) (lf 3211543))) (node (node (node (lf 1409359877) (lf 3244369) (lf 1409359877) (lf 1409359877)) (node (lf 15100813465) (lf 1008889885857480728) (lf 15100813465) (lf 15100813465)) (node (lf 12027736546106338197510) (lf 1008918473562914892) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7181459523) (lf 6125057699778824273932) (lf 7181459523) (lf 7181459523))) (node (node (lf 385041) (lf 3416479) (lf 385041) (lf 385041)) (node (lf 11611234467) (lf 1144008871808172072) (lf 11611234467) (lf 11611234467)) (node (lf 121509793849541) (lf 1103463281961631756) (lf 121509793849541) (lf 121509793849541)) (node (lf 17248936145) (lf 909828290536620064) (lf 17248936145) (lf 17248936145))) (node (node (lf 3556941843) (lf 981879282806915083) (lf 3556941843) (lf 3556941843)) (node (lf 864788446912544912) (lf 8043699245025388494892) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6241853461) (lf 1103496268653133856) (lf 6241853461) (lf 6241853461)) (lf 140204310388959)) (node (node (lf 1270031589404983306) (lf 1008918473160097803) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 11732696719070564040734) (lf 128650914381876) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1810637) (lf 1103496271203270726) (lf 1810637) (lf 1810637)) (lf 3244321))) (node (node (node (lf 11074183301) (lf 3162463) (lf 11074183301) (lf 11074183301)) (node (lf 12013838499) (lf 981868287690702872) (lf 12013838499) (lf 12013838499)) (node (lf 14027366537) (lf 9371954915616207143002) (lf 14027366537) (lf 14027366537)) (node (lf 13208400242012121219110) (lf 7969687075554907602964) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1695883) (lf 83572212170776) (lf 1695883) (lf 1695883)) (node (lf 11068532857727317475340) (lf 918839882200645672) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449731143) (lf 1103512759985618956) (lf 7449731143) (lf 7449731143)) (node (lf 811059) (lf 972878685588357156) (lf 811059) (lf 811059))) (node (node (lf 87421443301523) (lf 119856096297012) (lf 87421443301523) (lf 87421443301523)) (node (lf 34638307581975) (lf 94564845912108) (lf 34638307581975) (lf 34638307581975)) (node (lf 14161600663) (lf 1103512761596231716) (lf 14161600663) (lf 14161600663)) (lf 3195139)) (node (node (lf 10805747853) (lf 119853613269003) (lf 10805747853) (lf 10805747853)) (node (lf 140200551833759) (lf 981884781170737206) (lf 140200551833759) (lf 140200551833759)) (node (lf 17114603743) (lf 828743704423596040) (lf 17114603743) (lf 17114603743)) (lf 3309867))) (node (node (node (lf 22541666230281) (lf 3539301) (lf 22541666230281) (lf 22541666230281)) (node (lf 88255274378863047984037892) (lf 864774699392434200) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 113813212455107) (lf 1144037459110969440) (lf 113813212455107) (lf 113813212455107)) (node (lf 130857656139978) (lf 909828289731313684) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 3288604689) (lf 83571944390680) (lf 3288604689) (lf 3288604689)) (node (lf 3154468903) (lf 1053965465221333032) (lf 3154468903) (lf 3154468903)) (node (lf 12396644407632502292496) (lf 1103469879702585366) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8121147495) (lf 7969786164642314584102) (lf 8121147495) (lf 8121147495))) (node (node (lf 48930482233365) (lf 981884783385329718) (lf 48930482233365) (lf 48930482233365)) (node (lf 135802505322647) (lf 100063611633716) (lf 135802505322647) (lf 135802505322647)) (node (lf 1843417) (lf 1103496269324222506) (lf 1843417) (lf 1843417)) (lf 3326217)) (node (node (lf 6375596059) (lf 1053965465221333003) (lf 6375596059) (lf 6375596059)) (node (lf 869299194036617376) (lf 9371999931821271629878) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 53332689952801) (lf 7969741112153366380552) (lf 53332689952801) (lf 53332689952801)) (lf 3522869))))) (node (node (node (node (node (lf 286725) (lf 3211583) (lf 286725) (lf 286725)) (node (lf 10805829783) (lf 6845923339) (lf 10805829783) (lf 10805829783)) (node (lf 1597507) (lf 8633995066380284166208) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600452128) (lf 8781442887394336833544) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 10268778629) (lf 3391851) (lf 10268778629) (lf 10268778629)) (node (lf 1368103) (lf 918817894920978456) (lf 1368103) (lf 1368103)) (node (lf 129207314784459) (lf 139646433280100) (lf 129207314784459) (lf 129207314784459)) (node (lf 7315742821) (lf 8191246162823429537812) (lf 7315742821) (lf 7315742821))) (node (node (lf 11879456909) (lf 94567060045864) (lf 11879456909) (lf 11879456909)) (node (lf 7449600047) (lf 139646433263656) (lf 7449600047) (lf 7449600047)) (node (lf 14027448525) (lf 134702523662358) (lf 14027448525) (lf 14027448525)) (node (lf 2089207) (lf 936849888703545382) (lf 2089207) (lf 2089207))) (node (node (lf 10330573015638421438472) (lf 1053942377691824182) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 9076626847213796245654) (lf 1053947873035026484) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909840411) (lf 1103489672657010736) (lf 52232909840411) (lf 52232909840411)) (lf 3293453))) (node (node (node (lf 1335431) (lf 3293511) (lf 1335431) (lf 1335431)) (node (lf 10625756950164884619280) (lf 128650914381835) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 6778626117) (lf 105561170165824) (lf 6778626117) (lf 6778626117)) (node (lf 8302034753247350751392) (lf 7231790286609372577804) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 9887797121270329483274) (lf 3375481) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 26940786663433) (lf 1053925883742339096) (lf 26940786663433) (lf 26940786663433)) (node (lf 51132727140421) (lf 1103475376321282056) (lf 51132727140421) (lf 51132727140421)) (node (lf 17114718443) (lf 6125057710773940551712) (lf 17114718443) (lf 17114718443))) (node (node (lf 10134659219) (lf 9060679720) (lf 10134659219) (lf 10134659219)) (node (lf 35737416605713) (lf 8264961094718503436332) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728595) (lf 1103486372645683226) (lf 1728595) (lf 1728595)) (lf 17181868252)) (node (node (lf 119309428007061) (lf 1053947874981527616) (lf 119309428007061) (lf 119309428007061)) (node (lf 12752076954) (lf 123152148201524) (lf 12752076954) (lf 12752076954)) (node (lf 6510321755) (lf 1103490773108179006) (lf 6510321755) (lf 6510321755)) (lf 3408153))) (node (node (node (lf 4630618117) (lf 3391829) (lf 4630618117) (lf 4630618117)) (node (lf 123705863905425) (lf 774702702281457688) (lf 123705863905425) (lf 123705863905425)) (node (lf 14564253893) (lf 112158239916108) (lf 14564253893) (lf 14564253893)) (node (lf 128658095751330) (lf 828753600296828940) (lf 128658095751330) (lf 128658095751330))) (node (node (lf 385055) (lf 3359103) (lf 385055) (lf 385055)) (node (lf 15771984035) (lf 123151745187880) (lf 15771984035) (lf 15771984035)) (node (lf 990904631520952460) (lf 1103472078054785036) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1712305) (lf 7674593222366639472676) (lf 1712305) (lf 1712305))) (node (node (lf 10268876933) (lf 94564845453323) (lf 10268876933) (lf 10268876933)) (node (lf 1499315) (lf 9371864818334892130348) (lf 1499315) (lf 1499315)) (node (lf 1531272257321074708) (lf 1103475378200330276) (lf 1531272257321074708) (lf 1531272257321074708)) (lf 1153061708849987774)) (node (node (lf 1269907) (lf 1053954470104891403) (lf 1269907) (lf 1269907)) (node (lf 106115691372719) (lf 864791192066850870) (lf 106115691372719) (lf 106115691372719)) (node (lf 69825498701855) (lf 1103512764146368586) (lf 69825498701855) (lf 69825498701855)) (lf 3211559))) (node (node (node (lf 73735) (lf 3408225) (lf 73735) (lf 73735)) (node (lf 12013887651) (lf 83570937200664) (lf 12013887651) (lf 12013887651)) (node (lf 14564335753) (lf 119854821326938) (lf 14564335753) (lf 14564335753)) (node (lf 61030076604459) (lf 6125057704176870785044) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695903) (lf 819738704393715736) (lf 1695903) (lf 1695903)) (node (lf 97318390243469) (lf 112156897542184) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730831) (lf 1103475377126588436) (lf 16040730831) (lf 16040730831)) (node (lf 2007251) (lf 8191210142822503530532) (lf 2007251) (lf 2007251))) (node (node (lf 12282159251) (lf 128651921014836) (lf 12282159251) (lf 12282159251)) (node (lf 11437512784544503480342) (lf 94566053888044) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1108007568621060294) (lf 1103489671985922086) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3350935)) (node (node (lf 120957017735316) (lf 119855828107354) (lf 120957017735316) (lf 120957017735316)) (node (lf 175926223028256) (lf 8634085132875273601078) (lf 175926223028256) (lf 175926223028256)) (node (lf 17114587355) (lf 7969669054559328321544) (lf 17114587355) (lf 17114587355)) (lf 3457325)))) (node (node (node (node (lf 548875) (lf 3326271) (lf 548875) (lf 548875)) (node (lf 12819095707) (lf 128652189450340) (lf 12819095707) (lf 12819095707)) (node (lf 5033746499) (lf 981890278594658368) (lf 5033746499) (lf 5033746499)) (node (lf 123710025212113) (lf 7969849198544423469064) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 106507) (lf 3162479) (lf 106507) (lf 106507)) (node (lf 56628540153895) (lf 981868289704280088) (lf 56628540153895) (lf 56628540153895)) (node (lf 129207314768067) (lf 128650914381926) (lf 129207314768067) (lf 129207314768067)) (node (lf 7315693613) (lf 828750302432985110) (lf 7315693613) (lf 7315693613))) (node (node (lf 14026940553) (lf 100059182333963) (lf 14026940553) (lf 14026940553)) (node (lf 16040468655) (lf 819749693805723692) (lf 16040468655) (lf 16040468655)) (node (lf 1712335) (lf 1103492969447112726) (lf 1712335) (lf 1712335)) (node (lf 25233924214) (lf 7674638261661448142890) (lf 25233924214) (lf 25233924214))) (node (node (lf 119307280507029) (lf 1144014369970962486) (lf 119307280507029) (lf 119307280507029)) (node (lf 105565532897432) (lf 112156897542196) (lf 105565532897432) (lf 105565532897432)) (node (lf 104576584816600607743361050) (lf 1103500667773452336) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3244303))) (node (node (node (lf 1597579) (lf 3244363) (lf 1597579) (lf 1597579)) (node (lf 10805829785) (lf 139646433427467) (lf 10805829785) (lf 10805829785)) (node (lf 13758931077) (lf 8265123241897275113548) (lf 13758931077) (lf 13758931077)) (node (lf 9445746396616225063072) (lf 7969660049559096819724) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 112711552868493) (lf 3473785) (lf 112711552868493) (lf 112711552868493)) (node (lf 1400875) (lf 819749693805658152) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 1103489669972656136) (lf 59928820162573) (lf 59928820162573)) (node (lf 17114718383) (lf 7453223284083444187168) (lf 17114718383) (lf 17114718383))) (node (node (lf 10403111059) (lf 94567060111404) (lf 10403111059) (lf 10403111059)) (node (lf 106114751783085) (lf 9371765739143089799212) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728659) (lf 1103472079396962336) (lf 1728659) (lf 1728659)) (lf 14093884496544902529118)) (node (node (lf 119309428007049) (lf 1144019867529101376) (lf 119309428007049) (lf 119309428007049)) (node (lf 35738356211759) (lf 6845923380) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510321741) (lf 1103503967247908926) (lf 6510321741) (lf 6510321741)) (lf 3195163))) (node (node (node (lf 9463472261) (lf 3539285) (lf 9463472261) (lf 9463472261)) (node (lf 1335331) (lf 774702705502683160) (lf 1335331) (lf 1335331)) (node (lf 1712327) (lf 1053954471044661324) (lf 1712327) (lf 1712327)) (node (lf 1603340847750594628) (lf 936849886958714892) (lf 1603340847750594628) (lf 1603340847750594628))) (node (node (lf 1187979) (lf 3473791) (lf 1187979) (lf 1187979)) (node (lf 26941055131661) (lf 139646432870440) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 134702523580428) (lf 5436465223) (lf 5436465223)) (node (lf 974947) (lf 7969759141945038684196) (lf 974947) (lf 974947))) (node (node (lf 30238650343447) (lf 94567329103916) (lf 30238650343447) (lf 30238650343447)) (node (lf 1466515) (lf 981879284820557868) (lf 1466515) (lf 1466515)) (node (lf 14967054535) (lf 1103486373316771876) (lf 14967054535) (lf 14967054535)) (lf 17249067233)) (node (node (lf 14698111123) (lf 1144026464867303500) (lf 14698111123) (lf 14698111123)) (node (lf 140200686117023) (lf 918834386253217846) (lf 140200686117023) (lf 140200686117023)) (node (lf 12913288357932668928030) (lf 1103512765085892696) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3326247))) (node (node (node (lf 1122439) (lf 3539297) (lf 1122439) (lf 1122439)) (node (lf 29140078338083) (lf 8633895965198249279512) (lf 29140078338083) (lf 29140078338083)) (node (lf 1663051) (lf 1144034160576233562) (lf 1663051) (lf 1663051)) (node (lf 109412288176133265261412394) (lf 7453223277486374420500) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1140957193) (lf 918817895927611416) (lf 1140957193) (lf 1140957193)) (node (lf 95119165653132) (lf 1008926169741606952) (lf 95119165653132) (lf 95119165653132)) (node (lf 14966972615) (lf 1103489670777962516) (lf 14966972615) (lf 14966972615)) (node (lf 2023603) (lf 8191264186018032074788) (lf 2023603) (lf 2023603))) (node (node (lf 18143619768341) (lf 8053489675) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015777091735) (lf 864791188308672564) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108007568620961942) (lf 1103500667102363686) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3547567)) (node (node (lf 1302559) (lf 1144034160575987723) (lf 1302559) (lf 1302559)) (node (lf 106115691389105) (lf 1053942375477182518) (lf 106115691389105) (lf 106115691389105)) (node (lf 17114587295) (lf 6493974564656153624584) (lf 17114587295) (lf 17114587295)) (lf 3244337)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 14966841503) (lf 139646433263627) (lf 14966841503) (lf 14966841503)) (node (lf 15235326147) (lf 1008911876493148224) (lf 15235326147) (lf 15235326147)) (node (lf 123710025179297) (lf 5682263784414951669772) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1155211) (lf 3285391) (lf 1155211) (lf 1155211)) (node (lf 88859811120685952352403462) (lf 8634085116382599184408) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8634058123378647646346) (lf 134703328747588) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 69826438324303) (lf 7969759134248457289750) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7674638256168252833928) (lf 119856096297000) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819226791) (lf 1008900880973856812) (lf 12819226791) (lf 12819226791)) (node (lf 14027432081) (lf 1103512760656707606) (lf 14027432081) (lf 14027432081)) (node (lf 1007723) (lf 936856486981271620) (lf 1007723) (lf 1007723))) (node (node (lf 101715094462601) (lf 981890281211904064) (lf 101715094462601) (lf 101715094462601)) (node (lf 105565532897432) (lf 1144026463994478644) (lf 105565532897432) (lf 105565532897432)) (node (lf 121510733373595) (lf 134703329247300) (lf 121510733373595) (lf 121510733373595)) (lf 3227925))) (node (node (node (lf 7158066364012550996100) (lf 3490125) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123708011454623) (lf 864774695634141208) (lf 123708011454623) (lf 123708011454623)) (node (lf 12027736546106338197510) (lf 981896877006602316) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 6778806339) (lf 7453178237092054122508) (lf 6778806339) (lf 6778806339))) (node (node (lf 13758734477) (lf 3219847) (lf 13758734477) (lf 13758734477)) (node (lf 10994736874783047434250) (lf 1008900880973791272) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 100344827939109294114897932) (lf 1103500665089097736) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2105583) (lf 6494001599448057430048) (lf 2105583) (lf 2105583))) (node (node (lf 14161240211) (lf 918828887084204043) (lf 14161240211) (lf 14161240211)) (node (lf 12953460909) (lf 864785693166534700) (lf 12953460909) (lf 12953460909)) (node (lf 6241804357) (lf 134702523744288) (lf 6241804357) (lf 6241804357)) (lf 141304358953151)) (node (node (lf 7969822190145161576584) (lf 981896874993221643) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 69823216672799) (lf 128649974825012) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810651) (lf 1103500669115629636) (lf 1810651) (lf 1810651)) (lf 3326235))) (node (node (node (lf 10000375941) (lf 3473755) (lf 10000375941) (lf 10000375941)) (node (lf 2886000675) (lf 819738698689445912) (lf 2886000675) (lf 2886000675)) (node (lf 1630345) (lf 1008926170144309338) (lf 1630345) (lf 1630345)) (node (lf 1603340847750348836) (lf 7969669061156398088212) (lf 1603340847750348836) (lf 1603340847750348836))) (node (node (lf 1695889) (lf 105562176487435) (lf 1695889) (lf 1695889)) (node (lf 11068262641749675245580) (lf 100062269456424) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6375989323) (lf 1103496267310956556) (lf 6375989323) (lf 6375989323)) (node (lf 1007699) (lf 855785095276511268) (lf 1007699) (lf 1007699))) (node (node (lf 10256632912558071889926) (lf 105557411659787) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1387137825643986964) (lf 8634085127377715462188) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14564253847) (lf 1103496268921569316) (lf 14564253847) (lf 14564253847)) (lf 17248821441)) (node (node (lf 10403094669) (lf 119853479051275) (lf 10403094669) (lf 10403094669)) (node (lf 17114325167) (lf 9371864823832450269238) (lf 17114325167) (lf 17114325167)) (node (lf 140202833862875) (lf 6051198663690790535176) (lf 140202833862875) (lf 140202833862875)) (lf 3195179))) (node (node (node (lf 1122313) (lf 3424613) (lf 1122313) (lf 1122313)) (node (lf 55528894341157) (lf 8265006119719660945432) (lf 55528894341157) (lf 55528894341157)) (node (lf 99739700883462732043010058) (lf 1144037459110953056) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411962027) (lf 7969759133148945661972) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 2214731785) (lf 83571944243224) (lf 2214731785) (lf 2214731785)) (node (lf 3288719399) (lf 1144034160575987752) (lf 3288719399) (lf 3288719399)) (node (lf 1712209) (lf 1103500665894404116) (lf 1712209) (lf 1712209)) (node (lf 1108019663920054450) (lf 8781650068370359042084) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 48930482233367) (lf 864791188308672523) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015642841239) (lf 100062269456436) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510288921) (lf 134702523826218) (lf 6510288921) (lf 6510288921)) (lf 3227913)) (node (node (lf 6375612447) (lf 123152148201483) (lf 6375612447) (lf 6375612447)) (node (lf 141300197744801) (lf 100063612026934) (lf 141300197744801) (lf 141300197744801)) (node (lf 53332690051105) (lf 828752500516749320) (lf 53332690051105) (lf 53332690051105)) (lf 3424565)))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 1335429) (lf 1335429)) (node (lf 53328528744465) (lf 9329115238) (lf 53328528744465) (lf 53328528744465)) (node (lf 8338874188302428700867) (lf 105559962189888) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709890896033) (lf 6272559594774731063308) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1155085) (lf 3359091) (lf 1155085) (lf 1155085)) (node (lf 100067236438150) (lf 83570937593880) (lf 100067236438150) (lf 100067236438150)) (node (lf 59928820162635) (lf 1103466580228128776) (lf 59928820162635) (lf 59928820162635)) (node (lf 13503516619794991923246) (lf 7969849206241004863510) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5570207763) (lf 9060532264) (lf 5570207763) (lf 5570207763)) (node (lf 1450033) (lf 94566053478444) (lf 1450033) (lf 1450033)) (node (lf 1843409) (lf 1103475377529241626) (lf 1843409) (lf 1843409)) (lf 208915397443676)) (node (node (lf 101715631349909) (lf 105562176782400) (lf 101715631349909) (lf 101715631349909)) (node (lf 12819194011) (lf 1053962166686400564) (lf 12819194011) (lf 12819194011)) (node (lf 999920078253867162) (lf 134704671424600) (lf 999920078253867162) (lf 999920078253867162)) (lf 3227927))) (node (node (node (lf 2483101701) (lf 3260753) (lf 2483101701) (lf 2483101701)) (node (lf 12953329809) (lf 83569594925080) (lf 12953329809) (lf 12953329809)) (node (lf 13893165251) (lf 8634085144969901506636) (lf 13893165251) (lf 13893165251)) (node (lf 7181459491) (lf 7010501415318493364236) (lf 7181459491) (lf 7181459491))) (node (node (lf 647185) (lf 3441021) (lf 647185) (lf 647185)) (node (lf 129204227498147) (lf 100059182432296) (lf 129204227498147) (lf 129204227498147)) (node (lf 112713566560397) (lf 666609718919331852) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248936113) (lf 972878685319921696) (lf 17248936113) (lf 17248936113))) (node (node (lf 3556974613) (lf 1008900883591462956) (lf 3556974613) (lf 3556974613)) (node (lf 1466419) (lf 8265060173910305767468) (lf 1466419) (lf 1466419)) (node (lf 5973254165) (lf 1103500666699710496) (lf 5973254165) (lf 5973254165)) (lf 140204310388927)) (node (node (lf 10404368998033136959498) (lf 112156897542151) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953575607) (lf 1144042956669141044) (lf 12953575607) (lf 12953575607)) (node (lf 1826911) (lf 1103500669249847366) (lf 1826911) (lf 1826911)) (lf 3277089))) (node (node (node (lf 13221666949) (lf 3244383) (lf 13221666949) (lf 13221666949)) (node (lf 15235063971) (lf 1008889885857579032) (lf 15235063971) (lf 15235063971)) (node (lf 1777861) (lf 119853613351002) (lf 1777861) (lf 1777861)) (node (lf 13208400238163494748198) (lf 6051252713483388846100) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1302663) (lf 774702708119928856) (lf 1302663) (lf 1302663)) (node (lf 11068532859376786243596) (lf 105559827677224) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7449862223) (lf 1103464382010146836) (lf 7449862223) (lf 7449862223)) (node (lf 679987) (lf 1071957877390688292) (lf 679987) (lf 679987))) (node (node (lf 100615582834835) (lf 123154362794036) (lf 100615582834835) (lf 100615582834835)) (node (lf 11437260579116744491030) (lf 1053936877919043628) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16577716423) (lf 1103475378334548006) (lf 16577716423) (lf 16577716423)) (lf 3227907)) (node (node (lf 14832378005) (lf 119856096395354) (lf 14832378005) (lf 14832378005)) (node (lf 9371810785588483047582) (lf 8634058111277509328950) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101321375) (lf 7969660047360073564168) (lf 15101321375) (lf 15101321375)) (lf 3326251))) (node (node (node (lf 79790579942186610048679940) (lf 3408231) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 94569074278532) (lf 9371810764144247308312) (lf 94569074278532) (lf 94569074278532)) (node (lf 120410416455883) (lf 1053965466160939104) (lf 120410416455883) (lf 120410416455883)) (node (lf 130857656139946) (lf 936849887495585812) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 5436088337) (lf 83570936971275) (lf 5436088337) (lf 5436088337)) (node (lf 4228243499) (lf 123153356161064) (lf 4228243499) (lf 4228243499)) (node (lf 1513254010252525584) (lf 1103472078725873686) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 8121147447) (lf 855785095410728998) (lf 8121147447) (lf 8121147447))) (node (node (lf 48929945329673) (lf 1008906381149601846) (lf 48929945329673) (lf 48929945329673)) (node (lf 135801968320663) (lf 1144014369366392884) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101272217) (lf 1103500667370799146) (lf 15101272217) (lf 15101272217)) (lf 3178765)) (node (node (lf 4228112407) (lf 123154362990688) (lf 4228112407) (lf 4228112407)) (node (lf 1153027620231119024) (lf 1144014369366933558) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 53332555800609) (lf 7969759126551875895304) (lf 53332555800609) (lf 53332555800609)) (lf 3359031))))))
set_option maxRecDepth 524288 in
private def p40839 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa12854c33901d53f7e7ef879aa14f03343c5878f116a22943b988230102002421a4499813a126240fc81f116a429641c8502a14701cc18580eaa143406c115509d83f6024484e509f86ba1f3284ec12106ba1d8284dc6650ee142368468498a13300ec052509790c622643514437899a019c2078436a12b019c21b509381560bc2844d0890199424645a883909fd423e033843aa11b00a4075508b8a3a03aa844c78f2032020a3cac79501990556033817502a9421e14f833d06b60f841dc50858cce11ea82ec5fd20b9420e80c883ca1031e2c0664285850a0a52450c8bd11421b8283fc2f7065941f603382a5007e01fa83dd0190fdd41e60ba80f7054e0bdc3e6507787c60cb2802c5fd0a053f4605b82ee8f9b019c3d188630f9a0a4c00880071fa11e8e033877b0f46401283ac06702ea0562839c72d0775202e44b880a9fb703347ed822aa0e30b2c19e506fa0021ec27f0c017019a3f843ae506d90c61f7240ec8a5103941ae140828320d3096c1765067824e409a414c811105141961c58394a0c70164830c2e520bf096c13f478d8f1a03327f1c0cd1fc606f27a5c0cd1e9613f282ec0cd0a063d2e7a5878aa0b7041c19e5059a036089282bc33705d93fc612c8ff0a09705d48255055833e0e62829c06701de02840409051a0321e0a827c12102a53f060398fc08563024c158504d864a0fb2825c06701ee07cc1128153209340043de5047908620443c447878fba218c3c35045820e0b9c19e50439156205a820c05903d50a661858298a07f1c3c81ec71f115222f445d47d1913a1f4281dc04f03d940e611d8400a06f14a42bc85a90ed93f061858fc0a06b3ddc30250338df61c3a818c8cb10a722f442948ab915a22aa3c9c793019940be28f862e908f22f442347698ed21c7a463c8c9118e3ec2816c10b0322022a815c4e701d540a627985f0a04f01c4109836f02d51f5e0668fe10fad1f5645a87d4a04b1bfc809502388d615b2810c1030115407e07c8760a03b095c32d82968f9322943e4501b8f7a406645287769f8b01ac1538fc4a02f01a40aa501582ea08923b0c0690ec1188608986210499404e1a990119f5e1c3a7e2c03d00fd1e0645b87809e773f1419547718dc21c7c79d889e8e671dc4399500f8ee23ec2803c8b70fad3fee12184048f8b01ac8034767809e01440f54765905203343b387948eb71f143e6875b0eca1dcc4138ffaa01b1e3c0664ffb9ff6020a805c8a5104540263e68863104d401e12b8294a00b01fc0028152a007027427080ea9fff3ffc0664ffd9ffa0332800c8a50f3d3ffe3cf88a50f1d3ff63c88f6102a51d86066878f0ec21e7c0ad47f18eca1fc27fdc009086d3fe645a879a9fef05b40454ff580d200fc07b81751fe701fc7e1c0cd1f861dca7f8c31700e60db414c47b3912e1eca7f7c1970ad93f367e687c49fdb07e40a94feb916a1f127f4c06f01151ebe45b87ae9fcf22d440f4fe5819a1e3c3b0882308693f8e3d78fe1916e1e327efc75b1fbb1ee41134fdb9f861ee27ecc0d306793f5e066878f0ec21e7c0aa4fd5824e05aa7e9c7a1112e1f2a7e8c15300fe3f3e3cd8fcd916a1dca7abc09d1ead3f2e3b287cc9f93232c443c8bd110d0a163e680cd0eca1e4a140c281003e0a127e3c25705253f1606687eb1f8722d43c54fc184b20a627dfc6fb1f5a1cc27dec7011f771cc43b8c8c70ee222e645c871e9e571bec79548058e160e340b2834907091dbe3b788049f73098c13286f69f0316f47c0476d8a8a1c4642687110eda22c27d6c8c70ee23eb27dbc165070d3ed605684c89f671bf43864fb18df63e727d7c8a90feb22f43fa476b91561dac40b83e49f5b229c3864f9f863e0f92303c71f0c0e3e7c45d4fab9eb200da7d4c7030e653e9e11083e69f4b0f9c1b18fa390261ffe46487fe9f43211c7cfc8bd10cd3e7638a87328fef1fdc1f3876b102d3e6e46388c90fe53e661aa8f5b8e3e3d6c3fb4f978b6a1c9a7cac341051e0d82451c8a30dc13e4e28e86ca909322b442447a98eda1ea27c8c84510a323244284f8f90a223244534f8d848618ba7c5c3a5074e0d341644f89915a1fda7c3c4031f0b0cec19980ea9f0716f4056824103d13e0611f80ad03d13dfe3728f409efb0c441644f7b8b6a121c2614f798c063dde45588ad10d13dd638183b306c13dce12e825b07513dc61d283a90136096c18982c89edf0f141d24f6d8ac2156409c4f6b80de0434045456f883215ba7b4c09d09d2106424c4f678ea21c9a7b2c009000a0004267843502aa3d8e4128f61912e1e827afc0dd01c600da7aec71f10ee3d6e45688be9eb3097412f86f69eaf13ac24c4f5589e603aa7a9c5b909893d462e186069e9f042c03781a90115217645a885c9e9b16e42644f4b916a20e22b7c09d09d212422b4c56f0dda15a27a4c09d082612e427084909e8f1c7c1f288bb117a20523b4c8bf0ed61fdc45d876911523c927a2c6ff0af61c427a1c6e71e8316f43934f3f8b561c6423a86890b123cf638f88511e77232445c4f398e321a2423a866e9e6f1c3c3288f35915221d645e88749e670b6438f87e7113a2302798c7190b5611d42c74f2f8b4e162a09bc12d026e079a286c50d1e5b14840754f2b8e1e1cc44538f299192231a793c6ff0e213c963888f238da60d4a790c26106220a8278fc28f0555) (ReplayFast.packedGroup 6 0x1c9a8b7c1e1228145b63568742a2d70c3408883f506793f367b982829ddf094483e8fcd05253bae77784ef1dd545a6268886ca2cf01c410980eaa2cb1c1c3a785dd0e8d458e01d84ab0102458682880a2a2bf02048aec77d22b7210c2815159842a05aa8abc6c50e4d1afe35f8726a2ab043488e5153832e409c00e8fe8a2a31a9c340511d80a244728a7d14507bd4536269878aa1ab01c486a514b8b0a06fa8a4c7510e89451e0fd81bca28b0d1c1d45143878603aa8a0c6c90e4d44fe1868217217944f610b8f54a277180427e5139881210d289bc6a901d544d611380a30f021eea899c5b10e3d3d5618d8f54a26312ac051512f9ff24422896c035050544ae1a987f5102a0f92894c601044d449e80b8f61002d44960f186c2a24721b43ca87731052020c890c009086941262fd82272092405a88fc0ff0c023f764368fdca23b068c7f4506fa0de06fa88dc8630d410e263ec81f902420e223c3c787014109fe013827ea2330784361c6c30e4d445e0f0872687ef0fdc3935115a032020a311c6230e4d444e07c90bea223014c7f4438f87e20e3a887c7070e854436109910b824e05aa884c1f90242405a883c8190e3d441602180a0a2071d0418d83dea2033d7432a50ff87c20e42260c109098202e287ed001202d43ee3f5832a882f1c7c40c83e6882b105c20a86f6a1c307f443650db80fe3f3c7f650bf89a613fa39cc31b0e720f7a85bc74f0e0e17743a1509d80fe1dcc7fc9016a133042c0ce909580a23fa2843c8bb10d6180a842c7cb1ec2056a840c1751fd941e6385838aa0ef1c2c1c14389a002056a1c0c3810dde0e22804d0090879414e01d80a0a03b04840ad500f80e6421a142c06b05091cce38a8732a00b040427f476589aa1d923adc06d0eb53fd60f98ff49f7f03ec27e4fa989a24012797c2f920ed3cae04a90849193025485b48c586064272461c06d2039230638a900e917f023c82948bd8e2a3caa45bc1f321c122d603a90be82ab07cc0aa48ad83e641e2452c4cf2129228e0479098913f1c547df489d8e2a3ea2041c067010501fe033807e8103019c040408580ce0212339c7170ce519be38b866e8ce31c5c338466d8e2e19b2335c7170cd5164638c85908b1b1c642c645898e3216220dec09103790a4e0358292814b023c05242b381260aca0dfc091037d10e603684388143023c0504479812a11e221ac06d086910f6036843c887701b421d429780d60a5a14ac06b0529056e034815a82af01a40ab415980d205620a9c06902a511de04a84768147023c05140a7811e029a15bc093056d11ee04a847a8e5f1c54397458f8e32163a2c5c7190b15226e38c8f2e8e631c5439847358e2a1cd215ac0930569022e038808a9133064c86d4897915a228a440c8ad1101200e456880290ef22b443b488f917a227a419c8bd10651f8e45e87e28c832294320475f914a1d7a3cbc8a50f2d21b645a90808eb322d43ac482b916a223a40dc8b51055206640d88188ffb206c3fe47e990361fa23e9c81b0fa51eae40d87aa90d721b4435485990da2162426c86d109920de4368836911722744454883913a220a41ac89d106921e644e88788dc32324370488591922212408c81111352196408886490872044421486390c62262430c89710c11efe44b87be8ebb22dc3ae47c3916e1f0a38fc8c50e3d22ee461871e913f22ec38f487191821c7a3b1c8bf0e3d1b8644f86e08c8321c432040178ec6005a3afc75f002d1d763ae80168eb31d6400b505981ee019c82c4fc780d63f1a7f6c12100d23fb287cc1f1218543de081804f1fd10a6603982989efb026c7be4491813a124205cc0970171124e04e8492892f027424b42a180e60a8214ec07305390a7e039829e8593026c164416b80e205aa833c18d20cd3c860398f20a05b01c4027902ca1eb01c4103819302d5416682c807e9fab081c03881891fa9430e04890c2a1e7190c01b47778eee22943f7832ca16b1fe43f3c89d0fcd3f1607c8fc4a11f1d4c312504f8d6e1c9a810c071040e06440b54ff785f203f41f18328904701c41038191211d1f76027807120411f6e151832a8f4703f441147a1809e040c0378ff68f3f07ec035835d209d140641c85008f3707ec07c806701260be4827879b0f421e7c45a8897114a1dcc3d187db10120ad419283b88f47019c04987a310c61f7485a82b6a1e3400440450ef8be243b629585a2a1d71a9c874c74d0e912036431880c9063204441850e780a63daa045c0510115439628a84c28f5b22d43d650e3811e03cc16980450141438608d816f02a5437e228856ca1bb09d479b50db80e6081c1b9816aa1b3096486bc319053701cc14d50d5840e03aa869c035086143460c5856c8f23057c09c40cd819a1e4444b88610b991f5e3eb82b6a19f0c5435a50cd89ca1b2a865c04f1e9d43262b0838aa18f1e440665021832e4082862c0531e9d430e08e81bca183160c31750bf822a138c07550bd822a42ee27280eaa11f05ac00e902c8117062c0454799912e1e62411c3e304491e3e066878f114a208c84750919fce1dca3c5c0cd21221e2a3b2c067012a1d9421b50b98f5e208285bc40f210942d6003807e9f8f0bf47e350b38302089a858c115215942be410882d916e20b2856c09b061203aa24ac09d092942ae03380cd0f1622d43b98083000e)) (q (ReplayFast.packedGroup 6 0x196c21d526b892612642da91a0a4d3025426b886ca4cf0c0c101900c9da703e407d8ed2a4cb05e40ac52638bf2173a930c7010e61497e088925d841203aa92dc11124b3082c075525782164442463c8c7114d495631a8f36a4a73cd4387524580e24912928c6350ca9493e91980eb01320ea2926c4a1093a389a925d03d1e4d49268c18434a48f38bc0bc8e14a48b01d42b4436782260414716435f86be1b4c1b352438076128405152418b0e11da91fc05d029148f63bf80a0a4770c3419e52398f02028a91bc81910b548d643588baa467026c18980eaa1fb048487e52318cfe3da2917c317054148b608d81211c2d48ae1a78036a453164c0f54fd780d23f5a913c061050543f60fc90fd0f6206f2912c061006d488e12982d1056148863a78742a43f0cd490ec0af05d9486e17a8253059a0aca7ffc1f31ffe056290cc66d075a485e15783a2a42b1b3c3975213873a453a908c3bf068e0e8a907c5bd016e07b2906c405227e18ba902c6330ca12876302886b11a1151e2a38a1ca4070c4c1ef51c190ee22228d5c0b705e13ce636e86549443042405c4a0786821ff41a949dd909a22ea4e2c835096923e62e185a70c09151e2a388a911f1251e34391aa8a8f2774503868f128e1a344e288530a8e48144fbc091012a46724eecf3914421c5444789f70b5227724fbd20d13ee1d4c503885323821c9c37392030b622712906c5ad1e72288438a888ea417211c43a864f0db6150a904c5b1240f109c25a51b1816e46c2902c9dd23ff16d405b91fb839607aa8f1c8b9110a19ba8e1c70b0ae140be385838491f323e44fb8f3914421bec2ba870c91f316ec81791e3238615e447c51c3847a2862817cf3914421bec8e14a198ea640ba4c1c34107660d8a460c8710c4f222c3384547940e260c2938627118216c44e285ad13ee47ec4ee871d027647fc4548847110e151c8d584211432144c7bd5203910e46ac50c81cb090e168a4c1c8c10b5a27dc8fd89dd0b4a3ce451091ff114e3ca40e589830b3e48062df8fb0a3ff478c313c8c10b6227142d689f723f627742d285730af223e428985d3047a189a8fec48722f147ee2d488c19182277479c8a210df6024404a919d23f321548fbc8ab0e1d269628c862e91b31c2c0b28384918314ac4d288d9118227da8fac2c1075123062d98f391442260c0e588c10b7e167a8f9c5730c49269629588d913ee16cc2e9859d134a281a8f8c7530e4d2696343868d138a121c50c4983875a16cc79c8a2103960e9437483470e4e260c3ab83b3134947be1218400a34b0eb41d248d98aea04ec8ed813b11b215d48d291eb13ba180c8f6c5bf239d479e2da84870b3946968f5852b13b916362e1858c91b33ce451086fb0aea2364434d1a510d1236609d857523d6277446c91e6a3d7024404a919d0a5247a642a88490a8923662db85fd043615d479c8a210df6072c0f480570e1a04ec79c8a210df623640468095012622a44538847110e3ca42a2854b1f3a149c36d83ad0b460e94095834d006e123c2418a19138a12a433851e78aea3ce451086050b7e170c4ee91e58a56473e2db91cea3c73ce451091e18df61c328efc8a90e1947763aa8726a3b7219c434884711561514368870ca3b308843054f398e9a3ce28ebc4f70c0547462ba85450a8604ec21091b183da132410d84f70c154686295859e9e73474450c91b113ee3ce44ee85b30bae46848eb51d1a36227dc79c89dd0b66175c8e990eb0d4e167c3a186eb073e19fa79cd1b113ee177479c50a9866242a279cd1d110ae222c8d889f723b216e44e2910f01261a4c3538f39143147668eb86a7234228628ebc74323ab1b8c39351a1a3a2215c44591a10d0e281a8e9c6e70e4d47468d889f711b2023404891c10bba474429386ed0e861abc35686a71432474c4ee8f31138a14648e2862aa3a714ac8e8c091012a46748e889dca33b16a48ce51d1a36227dc2ee91c1239f072c2cf51cd8d5e1ab407591c50a4a18aa8e5c6af01d5472638691c7a0860f9a8e2c241046603aa8e1c5730e19470604880950b4a16cc8e051b1a362281a8e0d19d13b946fe1d683e6a36346fc8d8868d0b7a27128dfd1b10e4e1b9450386870d1e28644a386a7236f0b0433f51b18b5a46c48db89dd0e4e1b9c0e585e70b3d46f60d381e6a3771c7c366870ca373179c3a351b78e32024404a91b59e7a46728d9c2c1074546c60488095011e16dc2de89dd138a467442b8835096a109c50351af8d4e1d128d6c25b059146ae04a8093234546a681e870ca34f21548d2c8ab0e193cb62728f2ca343025404986930d4e46828d1c6350ce146863378a18a33f1d5c393519d8a52163a8cdc06b104e402c7e5900d001a0a528ccc097020a03aa8cbc5b50b45465624a849908263d328c9c05d050546463c08820a31f10f48488082a177082c08990baa31b010c03480f1014222dc7fc877ea3171e4c40683b8a31303cc25280470149461e2dd81eca30b010421e9183a1220202810c12f204146062f2917f8a561672307c7230b2a183c2f887070e8945f62c1862d8c5a1c8c313517b83fe0d740a951798a5616cc2e9859ca2ef05ac2a981b8a2eb03d402384ab014945ce10383f5049943ce32290f2a2e317743124fe3905210d27e9c09305fe3f8a3ebc09305fe1f5a3cfc35d0f3e3f4c14943fb87f6) (q (ReplayFast.packedGroup 6 0x1804281541d84a20c0c149541b85c2417a7d6c6fb1f5950663aa86caa82f102c24e8476a4d719e493554158bb647127bec2611ef93f7e0fc81751fbe4202a09c4eb0b3617c2a08c12f204d503e32184850cf90dfe08893d304990de604e807106fe0de47dc86f7083a00daa06c0210291502e10983dea8130964150540785820ba2a02c23b0ea21002a01c6eb0dca1bc47dc940186160a6a9ffc4ab01ea133c89c900b107a15dc27e4fe1812204840fc8fe0a7fb402c21a53fb8d1a193a983c6fd0c664c1c38753f986821dc29fbc68d1e6d4fd6319870f115221d4450871b0c9d4fce479857511f94d0e32d9342a7e316f40f653ef8b5214a42a14fad9f5a1cba89ac04322694d261289348a7db1dac38953e783e64f9a9f5c5bd098d4fa63a68742a7cf03f47eb53e583aa1c9a9f1c6f507154f861219364a7bf07cc9eec11b202d4f6e0fb8226a7b3080480b51578b7a455a9ebc5b509894f5604f81e4a7a716ec8f853d180ea006401382831aa509fe00c827e8ebb024c12b875ca79f010c07880a2a79b0d6c0ac53c3a78615c29e5c35d11594f263838902a78f0b4c05253c5915e1c4a9e1c70b07254f0640c83e4a77f21942e653bd84a20a4a9ddc7fd06b14ee637785709f5f1c3c7d78354a76f03e415382f7276b21b47eb8773000a01fa3e2c2fd0f893bbe1528eeea767231c819534985464d229d8c17703e608aa9d7d01125854eb60e59346a6b71c249ad53ab8b524aca9d4c27512bd4e9e3698354a74b22a43fa92c2a7471c3437088a6a74320948058f61201a002c80b539f8c6a1a1c328539d8de21bac2b6539b8606427a9ccc7f506b14e3606f80d127194e5e37d872ea72b121c33e53938e9a1c9a9c8c74d1e814e3e05b84c8a71b06b4126538b8b5a1c4c345903ca71322a49c3c7f506a54e1613b868f0cad4e0e06f80d102da09349b2538182924d929bfc5ad0c09463e00a8007231d4df624d8430a5cf1a3c973536580e201bc9b2537b8b4e1cca9bcc7731fce10d28c8d19101454dde1ae890ca0fb41f43b9829110d944ae1a0912aa30b10248c2495592aa09d44cf537580ea01c42b6537385460a947025371a58a0d4a9b7d07b06554dae07180df00ea01c49b585f0a6db25fc4fa828f12314d7e46d935f11c94dae295856ca6d338340bb8de4a6cb42149b28ddd00e201bc9b3c16f1bc94d96038908500de37c2842d08502ea05ec72a50859cc205c47474df5a10a0a5a6f4c025003205226f0c07100de37a46fa816f1bc14d8e1d9889d07ca234e40c88d2a6c316dc0e581e6a6bf0a3c47b530b85c20cf24a0c3c5080524be985892f04e209d44a0535d8b6e1c9a9adc07300e20f549acc34707154d5e039806f1bf63bec1548ec09da30a9c1528ed0a6ab0a1400a843c9c0f006401382829c07381c32d8e02a6a701cc03883cb0701165e2cb8490a6a31de4412934f886a4d360048080a6973f3c0ac534985ee0a123adc75b05293e960fc81fb1f494d1e1a383a4a68b09449a1c30505294d0627e9115a22a20f299fc81d105d45b63a6916ca67b104c248533b8e121d1299cc2fb01e6403299bcfb905414cd67a080b8a667161c0df501d83f24072998c06904021e4a997c3f107454cb6296841d0ded4cae2cd856ea6530bf414b532783fe056a992c5b508fe4602991c2b30fbe204434f447388e61a7a990c221263f471c389531da62e1bda98dc57d0c4a491428653198496146c315531789da19d420e8492a62b146c989d1c525f94c46438888b0cd54c3e4458856a61b46547a9530ba61624741388962a61709dc1398908a61301cc14d802d01d54c1e45488750c9d4c1638586f6a6071b741ab53018c6a193a97fc1650e164b52957c6d10da64aba97ec5bb0c554a9e38483cb254d4bee1049232a5f319ac7e4872e8a731b6c29c8654896f21c441a84b6a5ef1c2c2b352f58b4e170c2c452f3816e0bb2978c68f04e60c9416f52ef87660f9a976cef91e0a199c78652eb8ec63e241a952e98e0a18ec3b852e784e6195a972c6330ee14b8e04e809925c316dc2d052df805a0a8291ad2350c094af62dc92bca5bb21342a152db812e00ac00d8099029207aa96cc5bd09894b5e2138542a56f1a4495b52d58b0215aa969c4ab093a3932968c13f25994b3e1d69164a59b0d543fe88b30e194b2e8ed8604928b1a344a252c9812e026c17652c78ca24b1643c87f8a5870d041aa52b9812e026495c52c1827607aa95fc6ff0e1d11ce431879288e311c42398fe0a57b027404b851909894aee31a8650a57316ec12181e8a56f1a3c4e152b58aee4ace2948544a56311d433852af8a8a0d543fe884ea55b025c015801b013205240f252ab84760e52954c09701360bba953c7510e8d4a9604b801b013600b4951c28305dd4a8643888790c9d4a7e445866ca53b0bbc94dc01b005a0a0a82bc0970136415a94cc09d0136454294bc5290b863cfa94ac3630ede22ca949c5dd0c514a462e1858aa51f027404c90eca51b00ec040905111454a2e04b80990b7608f40f45289912e2332943c33708094a164ee8542a5071a9c36552818e1a22a443a888f0daa194293fc31124fb098414d527b9f9e054a93cc30b24e549de02d80b89f7b1a547de527590a6219c302527384b20a6a938c4d5081e10f4857847a8eb301ac1288758a4df04441fc833ca4db) (ReplayFast.packedGroup 6 0x11bca7e94b918e953f661185290b86530442a885910a62124468886728ae2fc4a7f8577153e538e0b2943ea93351ec64646bd857212e415794e32a0a1bec2de94b9016e0abc237947b181e31542ba94f90e1a09b445488b323a20bc43fa88190dbe0c7c1aa94fd07d912e635e8337097252640148498aa0b11bca3d8c64a9c711bca3d8c6293c3479415c85bd016e532c15e89e10d7a16f47b494b929c5540e0dd919ca9c714a42de80b708de2894a8086fb29de53ac4fd809d0ae615e428a8a97271e15a4209842f29c5540605b8c8129cb15d48e88712944b14a42378c7f144a324c2e192f50972215442c885318522124468886728ae2feca7294ff8c0a1514a7ec21b0276483aa72c5730aee539455349e185721af42de80b72996258c4f08c6118da31ac25c86fb15e653e462c8519293e1d4c365823d0e4e0b84a7dc3991a9553e62ba870d115247443fa86df06a52bce13a8af2a9eb14a405b85bd013a11bc444888d109221648ce81bb03d604ec2a48421271e138424c802900660084a7a54f78e060ecc39854f583d607a40a4811329e708bc075462797662f043138baa8d7b02dc2de809d09da12640148413271e147435e80eb0e4e070c37481e904120e92a65d49d296a529c1cf8499299607ac0f48033004253c611c8148a9d71c34454884710a615148ce813b037607aaa74c0e3093146c68d88b9ea3a316f445488b1108e21ac8e84963816e16f4157846f29d253aca3d8963176a2ecca7794b9174953be29485bd29822154429884910ce4742a76c85911a21cbaa75c46f055e53a44b185bd08de46c4a5cc5190ea6526e9c7845f0c4946c65de8bbf0b7a2ea4a5c85752982534421088530276219c8d844b9816e16f404e8337290a526425c851d2936070c07554938a2a4e3a4b1c46f055e258c04e94eb0b7a1d34a5a94a7292642a436554eb88de0abc4b185bd09da1264209938f29275274a539492a9d32e7ca3d8b9aa9ab1c5c31d86fd11425352a73c84d10f5469e8d394c0a913522446654e582ca15a2a71c161006d52363808695292a538444583ad2919538629487170c761c04a4a8889111a225c42c833f29924672a6fc3b316f553762ba91a8a8ff1c3445487f5108e51faa6dc6df0a8953669c48712a9af1c54a4054d591521c3aa69cc9318d61c54a6354d1a98214a42ba91e8a3ef47dc44446278c4e5302a67c8a90e255336447876311523e249d3d3a70e1d532e24c8029246553260dd83a493bb27742a454c79e7a5302a62c7f306a548de631852907da48dc97a54c3a73222a2a60c52925e947e629492f50df647e2a5fc70722d952f601b834f297714bc37b54b78a5252dc8ce54b9973e2ea45de8bbf0a5215d497a94b79f22150aa5ad16d0e9a4752a59c3ad276552c690588a8a95f14bc09c54ad8b864ecaa54d4a918fd52ae4689456a953170c63554a787b25272a52c1010f15528e31a90dca9430084141549f8ea618aaa4ec74d23aa1d1a313c6350c4e215aa4dd1dd09921ba428e91430749526628584ed28314c5618993152465525e2ba854aa20f0cd417843e9a20e0fa27bbcf770e25231e463870ca92b18ec34a8672a9271474919549180c21322a47c42f09914e969d28f26a91b233c398548ba38e3c9aa44c8ab2065521e10280eaa90b0cdca0c548384da0d62a40c88f115240ca7ffc0691ffd230638b88c09cc339fc73085fd1d05258e4b1947b12cd51bea3785f90c023502a3dc7170d0e51eaa3fc54528fb1b7c1aa547b8c6a2302a3cc71528ef1bec8d4503da07a1c4aa3ac6fb0dfe2dfaa39d1e128e33c9c5bf546f9a7e17f46e651e38e2e478aa36c20d0ae151ae1c88d9ea8d31c5438b8bbea8cf15d42bb8a66a68303ec9a053218af64c82a32c061086145de10a9176a09307dc8244fd383f63f4a3ebc1fb0fad518e07d941ea4d713b49354fdf81ee3f7a89ac0f122694d4607d9350a8c314ac97f5339811e4ce2a2fc1010659499e0359266a16703dc859526389a2498a307c2110c1d517617f83bc8f3f0c0c3cf545b89a640123b2c0fb0ec950a634394289eab025c7aa5173822245ca9e3c045278d1d76035875ca56b16a495a533383fa4cca936c4dd24d944c607a9130a4bf0c3492f52938e9e4a4a2c6c5a70b19458e07a9162a8b30bfc1584fa981fe3ea2797c0fd1e5d3cae26c8f2a9193135446448c38602230a45fc03b117d3d462d38f50a2ff16dc8bf541b80c2506aa0bc4cd282d504e1089412a71f16f49c752878eaa4a1a928c68724a1515e1d9889ca207085c88151eb8b5247aa8a9c10d22a522de03488b6914703bc45154418ea251024a2c6911289514ea2980b9003e008416480e909251d6e32d875aa8ab072c2cf86f50751514e06a80d7059200d4249545189e60c54075544f873e100aa26c71510e1512e37783a2a89309dc16e544782760d62a22c24325f9510e1a38382a8830f2c99d543f8b0215a2a1ec2730d1e4812a1dc30b053d50e6018801d0505429e8538003001e49228a4c707229150de12c829ca86b21b4a19c00f086950c607c875aa85f1bd41c34609843618228c7cfcf01013fde1668ff68eb7463c3ad542d89e6085c3a085f0a653095c994542b8e9e1d1aa14c42724a1509e1d482e11ee150963858561070d508e2138c4aa843240c44f88fc9eab01bc0818f54a83f)))) (q (q (ReplayFast.packedGroup 6 0x54e438b8c5d18de31945a885750d0e09dc3b44b7faa721c5cac18bb517462f04a3d8b7f11720abc1a388512a051e1e3c38770a11f2e6c5c59591162922466468b6d2b22314a25cd58b164109e68f282790eaa0cdca95849525e60ae425c46278d7a4bca13cc71723ca11bc448862704f2423c8fb8c1b18ea316c34385a90a521af498888b925e6214418f95950b1147de8f2846f0b5a1af405b92f305de0c7c13695131846318c91b94c1043621549078f89288d423e8f2846f0df64a5c847871d0b52315431a94d5055e47dc8d154d5816e0bbc1368f36a11f4a5c8f2846f0d7a02dc177826d2a261bec62a908f0a521a5445e94d5075a0cfc1d152978df616b435e80b705de09b48d3c5ad29f109e6165846f2772469ca9a929718ea09e46205297aa6a0b2c38b9297298e4bde13c8c36a52f318c94b8c46a34f4ee48d3953729ad469e37d8575234e4bdc3439478a5ef30c434494788c4f22448f2846f0c4e502c35e92f7016e2ecc5d08bab05de5304136885510ee4944a25c4212925502e2d485ad17314bde37d91e508de1af405b82ef04da502ca7792f71749502e5cd92f78d0e4952313cf6908de125424b953d01d2106c9dc92f717662e545d085290c4e5694157944aa77316a42d885ad185d4bdea748ba5171a2e6429495a50ae615e452f943f25ee4ee4a0582af29c22e9aa74c6fb0aea53a431a91a72a3b2e2c2139532a9d315d437d91a71735224638b91e508de569c44895390d7a54749798c8d185a31bc18f86870ec6223c45c8f89102a2144ab494e8aa7316a42d68c5caa3b479435e80b705de09b4a8e951318ed54762ba951d0d0e1c5c3b4551d98ca14a4a7248918e2e3da42378495092e132c20d8891191a31bc62995350b521d8c43b953928512246448953718ee310c2d8954e912316b42ba88912a3a3c9609f92ae91230b2c34385750b5a1c5ca3d876326223e2445583011f661a8c44890070562094c792551d8aea16b438b8c4915421a248d486f92a39569e8f2846f176a2e8c5e08bad0b5214a42ba95a5172e02dca7255a58d0e109c2a1884b10f220d44459429096a468c136809f055e0bbaad1c0350591568628c8494a9a31c54ad08b4d29a22d5aad0c2770d1e4eea911c2af2445567e0dd83a6ab3b15d45f1559b969e53045ac55998e2e31d45b08c630d16531aacbc2772a2555b638b956ca3c751ec38b9535188e52646118c6323c614a479f95958e5a3d1aab3c5b92acd540ea8183a8a44706ec3c3c33f07511a6615791a284f3109c2d88717262221c4a3d869910f220d4a1484b5096209e491180f50f0d564e13a8abcab2316c438b8836ab1f0f4c919558d8b6221c2ac5c717172e2ed42d88836ab13086c8df55878c661bf479b558586821c1437055838d0e1a2c58c55818aea2e9aabfc3ad1f3d19be34586fb0e1a22a4459888710320fb418f86cb0d2619ac33786dd059a5362abed2c506b155ee29592f6aaf32fa4aac8b58aaef18d438b83410e06555c3fc87f310f21b8429b9250aaeb09dc9c4d3891e4d150638688a910ea1fd4928854106b1474e0e591d296ff2dfc5d686ff29bb16b4a6e54f1815a07a4a7881eaaae71c5438f55718e1605942b5556f8a3218aaab6c687299955ae18f8f46aad3086c1f655678a321892ab2c3ad0745558e5e08695177155865d68695174d557e43c9300aabb1bf4387555b89ee1a4c365555984ee555e1a08352aaab14fc9284837884e1a2445d876328f620dc43b84b505a250a2a2ac5b728a94eee9dd871eaaa709dc1ac55458d0e5512aa1c0e901ae550aaa8c63b0d2a19aaaa7c4270c6a1c5caa6c76310ee4feaaa5c1150679474e8e9859e940f281c38f5549868e0efc1d25547aa8e1a3c3468b42aa8f2d7c3488c44aa8b1a2c3448b40aa870cf4a9555418766105aa9fd2c506ad54e613a8b0c90fb21ec43e87fd109a54e41ab547f8aea4abe957947eaa7b1a243438b8eaa771a5463d544b8ae64bdc9dcd3b90ace0f7ca2555398dbe1522a9bc6890d0e30eaa9ac6890d0e311aa99d3fb2a633cd48f0552f875a0f92a96c6fb29b954ae27084ed0d9554a613a9204aa4f138424955258ff61ff4426871f0dae1522a91c4272a431a34983551f87aa1c243a3547da8fa1522a8ec5810acd537ea6f8bbeaa3710642748492a8db512c3a34f8f9f1e46729dcd3b928d954661028209074d545e1a383d307454ee6107821327720ea2a36c3a3074e1bbca3655158df61c0464255138e2e18d434395119eba19429c4c341271102d605a82eca6231c5c31a868726214876854921d01d5543e24c850b0991543607383deaa171b447ce486990d21812a84c7070ded541e4448877260154161d9948aa9ff0ae4a46916d0e8e12641cd83d90836107420986f7249e1c94057851d09915036019940c985730aca778c18a9fb15d438954f586820d5aa74c0b70b7a483c0f4813b03760d5436f858ea9972aa409f857929f952e609f8354a91b00a4a7449e18a5a00da4b1c31f07d91af68f28963057202dc2de82af2996278435e94b929fe1bec05b846f29ea5234a7791a3211f16f4a75857318e2146484754eb8a5253aa81bc13f206d53fe05b846f0a5216f4a3d94e518ee1464a4f8753047a18945508573027e53f69579036a97311bca4c84b908de53d4a5c91a38d0e468aa5cc5bd1ed2) (q (ReplayFast.packedGroup 6 0x1ba48ee4af38d16223a558c68723c52a3618f876b8ed61c3a512c693063e1b2a448c68724a64c023d5c31f2ad11e5eaa88fc9246d189e347888e8b974b7443d45c984ee09d45584123a3ca048c2e487ab0f2e172ca468499006a104c31386af05921d347a085bd28da1ba4a53924f109f147433747ab8e9a4794a46809d0b7a1c9ca5a949d294e1b8c1eb94ff24391e5e3a683c50e9251b427686af2b461262337c5bd1f69189e3a687430dc63d022e5c74d2a85172609191e5297e125225cc5a90b6230c21f4cf5d26010ed64318826830f18d438b93f9164d048e1f491e50246061a13cc13f0a89061e24b8753288a1d4c24b81870b72527caa18796830f1d4caa184948247479413c83e90ea6125c25c86270a5216a48f284970ea611bc3378bbd144e16ec97e94450c4a086c11e8c290ae62a9c09f8545108a213c42888190f561ff42c483ed07ce060c0c383550b9617241da83b30246407a337c5a923ca125c3a9846f0df619bc81b88910b7202dc312857329d5224624b87530b764bf4312823d0ae62a74542868d28f119be29485a9176216ec31285730e1a53ac45480b7108e4b5c5c946278ea612e45cf8c6118d61bec2dd92fd0c4a08f42b98a8d027e1c3445487f515e60d6225ccc6d177e324c2d492fd047a532a1f4c27923ca12e42378c2b07d21da438a88910cde189c63f8b570df6534434782770e3e21c48d487fd10f214fc79c83528c4f189c34791f916d122466158b4d18d631643478b7e8ed330ac6368bbf16d6324c64087190d1e09dc2ba87688d7b1ff47914627a3f2534a25ccf1b23ca09e4615948d013a12e42de86270d7a1c9c19b86e90752070c854850b271e28946368891192512e623784b907d13c6e3aa87230e42479413c8c2b08de0fa478d84b9144a189c8a0938e985716a42d68c58944b4794209849909da03a42378279211e02dca468f69013a189c35e831f05de09b4a1c8061006e0d347b983a303760eb48d38a25185646749e0885aa34f31ac62c86fb234d423ea0591b09e37479413c846f07d212e46368c932a7222462949500897311bc9dc84b911223c6c63f86a3187d3c6e25c93b923f2313c34694d291234ee461a8c6b0d471a34a6b466f977a47e45d444b9a77231b46498c8118a21c6429485750d1a109c94243e998c2322c64491f918e509e68f28279092e1a8c1f484b8892f1384ad043e98ea60fa42dc908e87d31d4c2378495092e03a4a958035063e0b2444883e90b4a16a42d8949f0c4a2cf461b821b048615cc3378c0087d30c7c3a988911e365114aa287170b764bf4393821b0dd20e8c1d683e91846565c59c4f1baa8a1d4c78d4891912247ce2d485b1187122463a992fd0486535444844b98d4609e43a991e5097216e428c908fa93e1e5c07480d72a56090c19e4797a91a027424c91950042041499a81d30dd20ea41d28233262912e6351827923ca11bc24a849701ae13840198021017212e48478797163e2ecc7c7d59117291e5e3a985bb25fa08f431281490ae607ac8f081bb1f1d1a8e13c875323ca4e8c35194e10f2d478e31a82750ca11e5e165875308de125407480e709c213b4a95831f0f2e1c742d485b123e62b8c61886fb29451e5ea4282cb0f2e47cca9a87171176531c8f151f3aa6a4bdc63147978ea61bec3cb8f1ba8f215cc705c5bb0c491e5e344868718624bf481b823d15051a8e9d182790ea64794351871d0b4a16a42d88b9b17422e2c05b85191e9a189421085732a624c02351d3a304f21d4c8f294e10ea63da42378495092e54f406b84cb09c213b40108407290a16ec31285730f2e2ecc5d08b950a521a8a3cbc5f323e614a437d91e11152211c42992230a8a150c2c4919d023a012c2e581bd0f621edc8058797108610f40a1816d1fd20e647058f1b01f6140a8f9c753173618d42dd91f32a394e8e13c875323ca4e8c2d285a90b62526c61c53a384f21d4c8f293a329c316e4a4dc51929354e8e3a9849509c213b4a959485063e4e8ca6a8c8d2a9e314aa6ad3a30e2e223c40a88a929aa302caa78c24a9ab1c4c1f68573043618b2a63c2af10b246740dd914f074d4e8e344868718914c462de91dca52f1a2c45d52238c7614a438b8853110e22848ce92232929495615783a8a46f1a54380872ea3ef14a494247b586824e8a3c3c42724151cae1398f368d47109caaf884b0a8509e613c91e508de1a8c3da91f70a5216a438b92372b321a1c31a931128f622e415788510b12467439581bb0f0d48de29485a90e2e1bec8fc92550d0e18d4ab6876328f21dc429f8877246d495638b8b530d1622e4442955118e114e629c8770a3ef11bc8fb871d0b5a316c5a48c550df609dc92a51f7a3ee2d3cacb9598a3ef1c5c37d91f70d0e18d4ab6876328f214d443b88970a7e48de1a89250a3ef2d2c62a868b16ff15d4a3c47b5a8161ed4ac1871716fe531c5d54b7f8a52560c38b86fb23f22e9431a88c111721dc41578851067e540a3dad40b2b061c5c5cc952d17411a8e2378b7f23ee54e438b86a3191a2db4a4c868704ee0abc3b188b91f122144aab919d17fe06ec8a246a38a5254e438b92370d0e4c44a3d956d0ec622e4180813d115621442c4919d09be07f40de87b510c6557435152378e2e2d8c63b868b0aea22e48d488510d9e1bfc8ce88c117e606ec1579144a3ef) (ReplayFast.packedGroup 6 0x57a4a228b2c830719bcae2958b0b5a1c1c34781830ec622ec7c4884910b21e9c41b9597172a1d349c887470dd216fcb2e83a48f4f2ef495a9559154e57a45fd41838d1e5714ac585ad1742594c60994c7111e57a4aa887a7151e052c09f85770305594eae289eb13ce1c1cab687512ca519beae2958b0b5a0f543378b1f16d22cb434387631f125116a2295568cdf0f54ae2958b0b5a1a3ca6387631f1219bcb34cbbd2ab22fea337c3d52b8a0f641eb868f2b1616b43b18f89106e59942de93910dd256c4acb83e912da1084b0f90e50cde17b49275667a9ce4fbaa63c68f17423d6ca635665972a55645ea566388f2598640d877eacbf1d343a2565d8376573a9e2c8792789596e3c388a8acb31c1caa785ed078a1d443a2956d038602649ad9648acaf1d3499d5507aa0e58ca79acf350e25595642988870b1658cc3a5c5bf0d261d2ab29d54f03861d142f696488f6b1bfc3da508f8d2619b22a0c5410a7614f48475651a4a214fc1ac564f855e0b62b26c70d1e6b3cd495d564b8aea15dc5385615ac2a4942b24c6af1f0a591ea9980eaac8b0d043b18f892a5a2be241bc717106d4f061a393c12885568601895a0ac8702cc9f8508d813a4232b20c5b70396120cb15922aac7f0934b0854b9868252e27e4c2771f912ad613a8ab49e4709dc79155938376079a50eca1d1f393f26ac98b208e6b58cc7e48734a42b4854336563d88ea5642b1dc277064a0b6241bc475106d58e62e185a707460ea41d681bb0e6658de368889aaa7b170c447953d11964852a6dc577027e1d8c7cc884929b554f62e185a7111e22e44658851110a1cd4948866d075a54f2b1ac5ad027e4eea93ad2752b9d0b7613b82dc9f37515c7cd9556ac6718d433656318e661b4c7cc562f831215b2b16c7010e650fa638b83e8ac57051c05981ea946709cc5195629aaae4b1495d56278e321c5c5a656258e321c5c630529f90e218d494f5623851e1972b10c18d0326079ab0fc50721155876987866aac371524a739300ac3309dc975561784e22c0a258c475096157ae2fc84b0a96f04fcaf5484b839656a234cc475084e4fbca5b884b0376222c34c83a8aa8f5514aa3561590a221ca7aec7171eba50a2b09c56b0ada13bc2f85603803e00c4b0149c5938a215ab08c1e703d2583e02b8148a52f1c5c94b560d8442292aa84c52d2a11107e2968441083d582e2758494ac1314b437b560788de1084261560590a2162a91ac2212469580e0a495ccac03215442493eeabff016c0f555fd88424fbaa80c5452a0248d2afdc36d0745480e1d49203074946f60d691bcabf3223c465872eaadb0f14ab655f787be3e2aafac7150e2e324aaf9c88f11961cd2af8c4eb092555a638692cd116604ec40c956903cd57be2df91e4abdb22bc441865c96f3492c5bc52b5827e4ad2af5c3411f3157a60b29550abcf2da41a383a5075a3e74369835304e22c2aaf2c5791e49578e1c688d8abc316fc3a355dfa49651e45f555dd84420fb2aedc5bf2bb31c1caa755d7a4962dc27c3c1c303aa3e1aaeac83510951c4637f871127dd574e0de87b3002d3de67bc870caba33cf4ae7c529113557360f381eb020a02e283cc16520f154c61df9530ab9714a479855c98e321c5c62c52858da24a12ae3c47523f14b0638b92c0a37746ec3fe83530db21b4c8d452918a524a42ae2c5e723c9570e1a683a2ab830d0437f8360ab7f16b42d48c5a97771bf45dd55bd864a0f92addc52918b556e62d685a9181956de06c951c8047026401195a4a96f16a4a5b55b5a4560e8aad9c02704d60b0c07555b1813200b49d155af822619ba872c12321c92fe637d86ff0dfa2fe225bc09f096d56b65df85c3173d56ae38c8717173d56a6aca83a52b4f08240f355a5874a0e9c04d922aab47026404d83a6ab43071c9d1522b869a48aaacfc099012e07aaab6c3a7074a026c377956cab330f14200559583ce07ac082824cab171c6438b8c6aa37722cc8dd550faa1e131aab6c751078a3e2c1d3955f862a1d12aa8c34707aa1c249e0838aaa9f1d441e28746aa8711d4a8152198c761a5490c9260aa7b0abcacf5533847e100aa98c70b288554b61388352a90704eca415217868e485aa8ec0e5042e3e2aa81c5a70e2e22e442888711116170c2c692f503761b6c36886710e664b5e15792d6a02709b4809458f8376163a960c7150e3231b216ec76310e23e243f3835705ba027c96055018276086c0f354ff868e0f541d254f9868e0f541d154ef84e2555a8fbc71923ed2fd637e86ff17e953ae37d86ff17f953a681994e19e6e22a436e9386a6e31b4c9b854d5a9861c4aa69c8b31e4d53465b5868f1915532e13b8275156d531e5a7955917c152fe31d8c84a96b52d42d585a7188152d662d85af186d529e1ca8400a9472f8460983b318dd527613b8a06a937075c1d4548d98c6169c63a546d84ee511613a8abaa7833df41d153a387520e9418982c8a66b1d54a225315a4962fca97bc6df25e92ad613b8ab4a5bb1d4c7a048c1874e0abc46052d7875a0e9a911d0dd15dd487637983a2a3c73cd438651b182764b0a0c1c2210305469e1388af8a11f55f492845ff868e0f441d145f58766423c2ff85f507ce234c44e508f87663c9ca8288a70bee3ca444e501f9f6206ec8d24fb587663d1a79cc3251e8d3c8e7c495569e37))) (q (ReplayFast.packedGroup 6 0x2e8429485c3112e21542c4847526222e5234bcbbd039616dc2d1846f26223e3a29cc33f0b5a57d4b0c8bc088ef0b742d6840d028657d43b8883708ee31ac2e1888f1172232c4289291037655241d28bfb075a227223bc40d106e57d431a853924220abc34b92e908ed1a5eaa481bb24220abc2d68ba12522215c44595630cd914e631a840d106e16b4afa8a4b04ee1c7c45c887125d21ff4428887908ee0abcb1c8be106821c0c29c835688ef09dc2d6887110f24944214842511722214428871f0ffa1fa431a947b0cda512416c869701e6028c3bf87890f5a206c421847709fe170c948860721f20d62525c5ad081a2e8452581bb2522215c42c888b11a248645dc4a4b8b860e941d483ad055e558c39a48378b5a57d45e08c6f04ee1c7c3b187e90ffa212495a8aab0476555c5ff9211077e0e3415783fd063e0b623b8c1cb07523df49d18f710b6e56c43b89603047607a4a2990ec8ee3072c1d48269074a0f0c2db8f812b6611fc2d186e726210b762d6840d028657d452582dd16da2da45a7953d0d2a2d9a16eca4b028616b420695f50e3e1ff45ae833f068e2dccb3485ad298e22e44289291037614a438f87fd0c6a20dc3b885bd2a0654f4381866705ba2df25b9cbc12ab22ffa5aec40d028657d42d688b910a21c7c3fe888f1196292c5ae8c93177a31acaac85c325222fec0dd95e696bb050c20685ad14962dcc9748b5d081a050c5258b732bea16b445c885116f206ec948959717412de60a18a4b16e61034afa8b78a5d316b4aa18c2b9eba09dc5d04837a98e20dcb324b798c6a16b445c888507520abc336888f11960e941d692190b7a319c2e187330da60b74ab14b73881a57d42d6887110f222e4428871f0fd22f046168c6f04ee20dc9288c53084216f45b981bb2b9e16fc8724b73881a0ea4157963b1619292e2d681cb0b6e2d941d48a4b055e2da4a3d846f21d92d962db81cb02861bd43778347069e473c2d1928f0bca17a4afb80e101aa58fcb2084932a360084ae680b903d20684b174a4b828657d420685ad0e3e1fa40e583a9055e292c5de8c292c762c2a525c1cb07524e8c00f82af074a0eb420681432bea16b43b188490b6e292c59291e52b9a16fc09d8b5d084e1ccc368854896bb565c5ca4b25828656c4ad081cb074a0ea49d1801f04d23df47b885b729e22c941e993252b652c96ad885b70396480ca8e8b1b82461682525c1cb178209dca4c8f5d08de314c29591969417145426449318fc62052206c68f0d0e2da21d7c5ad0b864a44818889c868b170c547426f84ee55641a087031f361fcc37085bf0a4e473a0a1c14304de2d4c4988ba518e61a2c38b95c518aa16a42948707075e2f8c1ea94ff29f257a40dd82af15260d143679036875f31cc38b8b530d1616a4b22426f9262050c137956d0376072cb12857514160ebc2068b5f16962ca458c8b5d0a5218ec3da4a0bacb209ba206d56d038602641e287512a8e1a2c9c88a0b0dc61d143569648875f16b4383954f0b7e537437f95d117b509be49881430b5a15d41378b5f16324abc09f8a4f2b8a2d2c29483af0e2e1ed431d8b5c875f57a4594426f9262050c2ba85ad14965714b128b1b176228245068c61255e04fc54e826f2bd22fba137c5290aea16b4957813d02821bfc793834124961ed445488b32a8e1fd44238853103216f4aab93ef05aa09bc20683ed07ca55a43af8223043a0ebc0dd900d0b82573a58dd6250aea4e2a525c5750b5a2e1461087170d16492c45d8bc3109a53fc0e58c0f256a57a453c493182862d845d98c890d161c5c63a85ad11762134ae28c63256a2a7caf48b61191216b4ae28c630a521c5c3458bf106824ba4642492d9e8e060e1928b048287060cae281432b9224b45ab8b1716921a1c31a85a90a52223c3b188a91f124e9c09f8a4d2bd22c9c37f93f8925b1a3c0a181832b8a57244968ba9185609dca4e91bb17ce15e4af48a96925b24b42d4940b04ee150437e8c56925b1a3c447876311523e2443b87992aba2e9a3ccc68f04ee554caaa91ba8e97411c27e4183ab8a050cae4870718b656ecadf818318fe2eac5ac86350d0e1d8c7c4957929fe53e40dd82af068b4a5c45c8859110a162c3a5866c8307050c63f86872b8a56fcae483d517563d6cabc4143ab8a060c5b981432c4e15d42d687070f324abc09f83450a520fac3438a5116ca57a431987b516550d1652595e906891e66b1385750b5a2c5458e85290d0e1e6458794ff29f206ec157965511523ecc58d47998c6a1a1c37f8f271152228419f83a5074606ec15796548287589c2ba85ad075a0f141ea8143068a14a41f5868716560d043da864b29b10fae2ba85ad20790d16b138b4d164a1a1c92543438a521ed20a1d6270aea16b458a8b1d126224b45888b0f0a5218d437f8f27115222c44598847114221ac40c93ef0a8a0d0c1a28427084a10a43af8017107a1e640a1822107d6181430585c120092dce0c185750b5a1a3c5bc87a70d1e15d42d695c50e0e56ac45d8859288a2dcca7f81bb2b9e16fc3a6874696e71a3c2ba8b72a88b1a3cad5888f11523ecc5ce4b798d1e060c2ba85ad2b8a0f5433787a70aea1c643478b738b5a223c4548fb316f119be347866f0f4f09dc8dd466fab56492c5b941838b5a5714ac58183163e2da45a786870ec63e2442492b514a6) (q (ReplayFast.packedGroup 6 0x228479486690cca4852579c75508050b762d68143068609a40c3877105ba0efcaa4870b278206ec1c6857516ae1bec38688a910a64a4438b8af316952d5e5da8f2515410b761a18771028609a40c382dc92971c5c5a5868b129519be2ba866e965f4c44aa2494ba4962f6a337c71716c61a2c98a434384d2061c0a1866f068e2d9438b85ad06861a2cac18b2916c62d2c2ba852923f2198c3da466f8b5a050c134818721ca19bc3458b63169615d429486fb1293170c7c0466f8e2e15d4a3b8bb516c646ec1388b0685bb1c5c1a1868b16522d8c5a585750a52170c16e43438aea09ba16ecb791e4d09be925947917e5061e137833f068e0b740c38ba918fe2d5c5f382772049061e337834304d2050c16e826f068e25240c395390df64e2a0c3c687288a2c9c5a486ff0a52061a4a4c66f068609bc19f8949288a14ec29e9470929316dc13786f50396168c2378143239e16fc13482dd16b64b5c819466f84d20b741378347162e2dd437f90ec868709a40a182dd04de0d1c337894b0c6a1c5c1a1827712924e244b2c5a917b10d0e59383431691252e337826902860b7413783470dd21bd40e585b716ca473c2d185bf08de252c13b93892b224c445e6494b964e2d6c37f93a692931a1c38b95de8cdf09a4343871705ba09bc1a38b750cde502c925466f84d20b74137834716ea1bfc0a18bad0c6a1a1c37a81cb0b6e473c2d185bf08de558497c463997be55d45a642dd84d215d4137834704d20b740a194eb12ca16b433792c1165e2d345b5894b12922cac29485c30f6a1c3431b86391152229c42388531e524fbc2a292911f6210a409e94a6965f4b04347949d17fa2cbc5ef466f84de19bc37494738b6e47724b4d64128a519be4b2826f068e09a416e814329d60cfc5b2870d258216b445491a90fea211c29c83530cde19349f7496584de0d1c13482dd028653ac19f896912ca2efc58e94690d1e16b4a4c8b9f2b5a14a4a3988a9114e211c42988a124163ca42a292910c6e18e42148fb1023a529e0fd95d2a93309bc16e85ad04d2050c1a38b1d0d1e2efc4b3896b0dea072c2db91cf0b4616fca4c96411726596ca3954998b5a0d3cb0891e1206b086c81a547184ee54fc9284b5d8b862d729e2c7551f0a10129d3c70d25af22a445388871e52468c96b8fb0a6e3134c18090c685bb09bc2d6814304d20d1c2ba86870e2e51dc38b82dca447492c4a95219817207a27ccc13b1f31407e9b8865084df407c137921916ae09dc34782690286320437d94e8a43348649e286350d0e09a40a1901f04de4e9c37d90dd244616a455b94458d0e1c5c13b87631f1221dcb2852238d0e18d491153c5a43209a480f826f278a1bec343871723524e2e2d4938aa78b48640a1901f04de2d6ca9c9596a4331dc4137901f028609a490c93a70d0e18d437d94cb1e6d4e9e343871716b654e43b18f8910ee1e629c5cb4925d309dc2a052198286439284dc70b0e69407e1378ba904de2c5c80f909b0df643b65b48ac6a1cb2c9439a509b84de050c5d6501f975609be134857504dd1fa61a981bb0dbe162a137c7e904d209bc2e186fb0b4e3df43864b2f8b4e2cba7c7c8430f813e065bc870c9efb14a45bcc8a9114e214c794901f0b152dce34382732c992da631a86870e552d763aa88a711623ca44358fb10c0a0eb410d94a6918f1bec4634a4ba78a19423f4c2690aea09a43f4826f0ee2292c2d68b4d165f1a3ca3c4a4b84d209bc3438b2e8fd3292c134826f164a1fa42ba868f165f16b4a3c4b25ab42072c29591e50b6e0e949d185a30bd217941e8801f004e00d424994f1249d292e134826f0e521cd43374a038df61a3c44bc27729d119be33787e9969a1a1c3b4c5ad16fd19be2d685750cdd1cd60e591e50bd2480a34bc6872c9914e634394d084df09a40a1826f25821da434383ea88ef145487284c30b7e11bc2c442dd8d0e21c443c871f0ffa223c454947124961e64597426f84d2050c2d6857504de2daca6887a7177d09be13485750b5a072c1d482af0b6e1c5c343876328f6212423785a322fe149c2df950084d3050cafa8269191a31d45b08c890b5a1a2c13786f5067e0d1c5f88703111e232c16e8c630a52540c84d953c85bb32248e785bf246e3212137c269028657d46468c7519122d8434585ad111e22e4465888524323212134c1432bea103416e8c8318fe2d645d5826904ee0d1c5f49577140d09a613482dd16b22eac13b8c7f04de280c29c426985ba2d645d5827718fe09a4137d5bf2a2509a616e8c1b0286568463f863517562d645018c83081a57d40e585b704de0e941d48f7127462fa41d683d3055e3df400f826908ee16c462094f12b6611fc8bf85bf2a761cd223bc2dd16b22eac13b8c7f081a2c947ae8c4085bb10340a195f505ba11dc5b68b1f16d218d434b86f50dd20d1c59687e9169e14a441b88552b3611d49888b448fd32da45b6840d039616dc8e785a30b7e11bc3cb8b668d2f2da45b685ad2bea1a5c5a785290b861fa40dd929110ae216444588d124322d9a41bc3410e06225a3f4d549074a2cb41d683410e064a2444e4697929e14e60e583a91ee24e8c7be81cb075209a401a83a5078616dc8f2852b0bca168cad98f81092511de16e814308ee0d1c374833f0dea16b420695f50a7258642d695f5177a2df431a87030d2e) (ReplayFast.packedGroup 6 0x14ac9825539a1de1682a81c0e92a055476184830f0cfd3f660728fd8aa07035c19e5131808e44c2a80c20d025e05aaa79c6bb0cfd398e20980369caf55241ca4df39be6398c6ef81751cad3a4619b82f09be737cc6f3817b1d2137ce0b781711be553c633382b2a9d3106c24847f78fee0d4a9e0cf9d113a4f02a68d36b2489531e18b829aa9770c6c35a54a787160e420e0c1c103ce081c09c49838e06260aa4ec8570fce0b5a7afc5b70a6607247af95f10b453d7e2db92f90b3e124c0e48f5ea93307142cf5295aa561252768c6fb252a4782700c03d010137de7008df71da23b02155c2710555522638594ba86930d24a4444c180b61302825c11b2095511606a80d70d693806a228e00a9130d2c01b53b780d64edaa3bc6d10a8551c6621847518b9511615482a31bf53ede3858fb6a82b02dc96c53c18e022fda700cefb1da23802853c06d214d4e9e02f8148a717200c4665389825604b437b531581ae039c126530d847253ca97cc5b70b394ba63688588a5832bfc1478c7aa52f02ac0f451f38a66167a5ddc70f20662eea32cc6590dc12cbe597914323e5488e1d983aea28752249cb50ed81560bb2872c3b3113d42361e091429e6316ec8cf4b7b81560cd41764a51803200a40378075086211b24d2c2dd0ae6050c2dd8a5104861d5c4d24a5185ba15cc0a185bb14a20d1cad88b7b0ea6146431786251e62074c1d493a30586009ca0a4f818df6224429d94d696f70d1c0a181cb16f63e0c1d493a3074a1424013958e96f7072c1d493a316f60b0c5ab4bd988de3d4a23ec47d1ea5294616e8573028616ec3a985191e8218bc31286e904662f64528920303a63cc6262847da32a11f47ab4a5182861d4c7a086e917b208cc12086e30a32252c2f0908d14a2074c7a94b7b828656dc119862c96e714a42d48f8094a30e949d18a5107512dae2b691590acd2da6b058122912f0abc44b4b658396168a528c027246525a654785ab150d24eeb0a8f30912f11bc33847a781aa034c1ef479996ce09dc5dc46998c4a18bc2f091c48a4b1444292924e8cdf18d433542dd82860b742a0c2430b764a3a29cc5a90b622f2a16ec2dd0dd211de9e9814285bb19bc16e847721ca150429c86990b5216c461a4699aa8e51e22a0c2dd0cde11dc87292c102861d4c28c85390df6150458e8b4d206e16a4294870d14a22de411e864a8a831bec34785410b52225c5cf45418d1e51da29cc53916ca2daa23bc2dd0cde1a1c87284770a8216a434c879928f22d1a3ccc14321ca1504343871721d915063438b51162a1beca3c8ab50a8111de33786870e2e1e9c2d485290d324a5c8fb88710e3e1d8c42c842110f21ff445587991f662e440a185bb08ed1e9e33782dd21ca1e9a499c23d251d1e9e34387170f4e1bec5b9947725d22b123d3c6350d0e4c345d1464b8b7e4bf231cc30d07bd0b7633782dd262a24cc31c87190b5214a43d38b1d16564e243da864b24951e9e347924b0f4e2dea31cc639173d24ce98a8b2505ba56c40a185bb0e2e1a1c31a893b0b5214a434c8b6912d21ed449992f892d3050c3a9896896d314a42d486870e2e492c94b876323ee21647c4887708421e6423b8b709277050c5b4893b25f12da65b4897d25f12da637f8f2716d222a43fa9559158925a6aeb922312d14c5696b814292d33d04371894b12d14c3613b8a4aa5f317743838770a5af0f548b252d198da050a5b5cbbf0f4e2daa95dc3b307c919be0a185bb0cde1ba48f852158b062862615c5d7239d19be0a1866f18da2cbcac58c2b189e31ac21393ef10924852947c57d14314856aa38762a2e30f148b24c2b828619bc6368b2f028631b4ac5954718561a645a2876310ee4aec1398aea98572d3c6158c369ee31d3c8b84c6d8ba64792337c66f028614640a18757048616ec2be862e8cdf19bc87281430ea63d046368f712bea1034876c5bb0a5216a445c91f710a2108423b4f71969e2e8413b81430b7615f450c8d5903a63dc2812c23d071d19be0a195b10bba2c943a7866f0b764c6a7c5c1c32b6d3e06b0288b897b3050c3a981cb17b2009c9d14c6d8a323d4c09184eb23292f662dd81cb23a60e941d48f830baa17649194b658b5231b25abd5b10286072c9d18f83004e03ac23f85d522fd2cbe2d485b1186d2c961ec81c3074925a628c87710bc203ac056930c92970f5c3578744929317843a447718e9e16ec8e687428cdf0f5c1d183150e9119a628990c08a370f5caaf83a28687146c28480ea85bb050c0c3c74f0b76175c8e941438cca0b740c3826913e227cc63a81430af216c42d48a93187631540e5852b232e59041a1466585ba061c13489f113e631d40a18c770b6216a437d8c3b18aa072c33286f5067e465c5d2964125a22a4a332c18704d20b742d48c5502860d0e3b890e485bb061c1348c730e2e2d4c3458c750286520463b4269830e09a464485750b5a061c1348c890286322c37d82dd17de0d1c1a18c610a5225221a1c34716490b760c3826919122d7c5d89617271109a62d6834305ba1ba45978347067e09a40c381430cde19a42ba894b0b8614a4332466984d215d40c3826902860b741a3866f23ca16fc2db928f0df61c3437a85b70396168c1a788a711623ca44358f9d0c0a0eb410d83a71f1658440f480e112d1199637d87170e1a47e445488a7110e))))) (q (q (q (ReplayFast.packedGroup 6 0x134c26e8e50a25303fc894405180a20522b1ccc710aea3212b19d19b087a003c00a8284ac5f1a2c34f5627882657c21dac3b50d3d586626f84d30c050d96034806b06c9585e2439196ac2b16cc2eb859eac130c6414f54e182ca06da80fd4e10d9e407aa70d4e10e1d581607c936f0105578626684fea5034a0436786cd2a211076378859f0b461074af85289a5123e72acbc4eb092129362bc85751499525e5ac857714a550c6a9586a90cf94fde247859ca79314bc2b6493f8c6a21e4445893f0ca14ea619b8af2885f145485492f3271e02dc21782f104b600da9c0c0611cc54dde17b9430a6db32248f6c68d189d138e85d84e30acd465616282b90285426e205804d002d422603390889e3f19e40914f139f720a72749c03d023a03dc0df959701013a1e10093dc9ceb136c89c4e65899e44e272cc09b062203aa729c4d5081e10d2701c5fb03ee42ca0adc20102b537860bd81751ca52d761c6935294371a9c33f4a0583ea08924ffc3ad2bc127ee07c808293eb01c46f089f51cca05d472c49f582e205ec74949f183961dae37a83a48cb316b4a3f40e18d8603842ba876b0dde038c06f87070cb2426c2f849d58b6e072c8de49b589a6088c3c540e18ed626d44d580e101be19642a8870b0e0e262451683df07660e4478946598df21c2c3838659248926d63b58025003227544da88eb0e160e4c0a49382936b27c44da49d5936a1b0c4ea89f513f627c62df89f093f723c42e193c893eb1c2c37c86c30e1a22cc40c876b01be0344039807100de05b41108fa7049a0fb41c98df11d723a3c153937693ab27544da49f180ea01c4a1f49d58dda47b24e8c5af111d26ee08083ec936b1c2c06f876b136a1c1c37780e300ea01c4a1f87350be126d6385876b136a034406f824d004a00641c99380936b26d43b588eb118e0ecc38588e4936b1dac38583931bd24e0c9e4484b8b6e212a4cdc1cb074925fe237867c92bf19e4249422581ee089480d8080923316b4422c57510d11dae071870701be2114922876b0be123ce07b81f3044a1ef480c90010102001480b48458e0e1c2c37c855111e6196650d896d13120d043618a2d00ea01cc01280190b0223f40a4865923ca279a32cc13f0e2a170c95a85291cea3a1c32c884491e715442b987070df21bbc36188f312e61c342d691e512b6170c7be48f38df215cc361870d0e0e1c2c3b588f30b0222a44238919256a240a48cc5a716b923ce37c85730e1a22a442386e30b5a1604478813f292e4c444ea842713691dae37194728e571c1c03a80710a56179c2b846c3923227fc4fa86fd13e21cac8ca899b0e1e22bc3e886c3063e1b1435d876b12fe4ea478f476b8dfa1c3c45988191152221c4f889d1140a23cc4af876a91e722f41d6834707460abc16095e713f51b0e4f889f50dfa1c3c45488750c66038c06f96050d864db4701939f0ca64fdc4fd8421137614547bd86cb0e9a17c44794e0380ea01bc15182a51c054db636189f10e5627d437e870f114e3ca445788830c6619744af935b140a3e742df88f292bf0eb49ad8347140a0e8c34a82c113f51b0eb029195133625fc4af83ad076628143a687450e921b2c37786e30d86183c1d2495f93ea1bf438788a70ffe25fc9b695c112bd58164f8872b13ea1bf438788a9115e220c31986932c0a4db432e56058d2654bc4fd86a7140a22f4b01c3ad2c030d1c8d951958e5600640139195050657de05b8e90aa5f1a1c43a8887240a24fe49f95e6a32b27c44dd868d13ea18cc37e9194927f09b415782e88e5727d44f886330dfa24fc347872a93a354bc99d48f380e201d4a1f88f3238614ac4e8903712bd57a68db82c12439465686e895e892f125c8ca5351899e4d42a2fc2fb28bd183e272860ea8bb07eca2e53df82de4f7aaccc7512b31252e3a6894aa7d702dc9f5466f8d0e19ba5b2c5b716c9579e3439632a6031a1c9804f55842e3d529e3c0f3278d44160789104a3e716dc8f9500f8616403a83ec06b20f911c604a8470a39b1d348e64ffd80d23ff27d2c1f11f494e8603493a0abbf196c8049342abaf0104040524982ea4d447b0815500260014924542b866a0cbc075424b8b76092ca1595d38e9e177431555d18b561d8aa15c6b9216d4726360874897eb178c3154985822640aa125c5dd0e0e16ec10d874f130e26143a1942b22da0c6c1d68209049603ac5e281130c4a15cc5fd8bf52391092e12595b6a38f471c38751cb8d5a472aae4c5e122d956ee187925aab6f0f3c1e680eaab67092c2014e818b0206d2706ce811c1a05c474e55b18b862272883c0ab220d56b604b809d098d56ae04c809d0b4552261a49488ab430dc437b40238132026c06c80db229e008aabbd22b006e05140e3852f2aed566e08180b8a30316dc8c051f78b5247da6f1c17b02de378aacbc7af0ee956461219186a5f314a42a45181a5f2168c8c0821101d5563e0f681e9025248fa704ceff054a3822abcc037038e5692abbc161027155d638596088f2305143c8556da7de2e62ab4c39f03c95306b0094c0aac71aaca8e86caa6cf1aac33f5085a10a37c49b38ddc9e9b14647a65561839607a2aafc09901360ea2aaac5ad0b623102aa9c5ad0b62310a731c09d1cc555462f894132a87085c1d2553f8b5a182aa9ec38320f20e62a9dc349260947ce0e491f2a60b) (q (ReplayFast.packedGroup 6 0x591c29f80710e4a44b4b54946703da59b490780b1158e08341548443088250ac2188d86a25b15cc1a8813b130a06c4b4481b9072209a4502964700e21b8c373912d0aea058c2b394cb275250b4a42512d8ae609a44c28351027606e41c88a052c8e09b429f8bab159a44b415282a92c96180419b8d34ac970e446c68d6d07de3c84b4982eeac8f35e42ba8bb3159a09cc58f4d79958e2e941398b16940b09a429f8351027615cc4c281b102da05945028281194634bc6a8803d01ee35e4224845b0102354c6ab87730efa18042678fe710862eac5d2843b2a4244ea6bcc7250e42116c3174a058ae60d4409d8985036206e40b68d791409532e2df8bab0e4217942f3942b175a52cc201512d994232bc300845b1969281629f9689072204ec39281ed2cda483c05580b1140a00f46578ca3225a10c26bcc351027615cc4c281b907220f8429f81b102da1c94b54803d1af207b2a33c5612d6935e690780b11af109a629f857306a204ec4c281b1037205b439281412c8e0e44b4483e103da59b4a3382692996483c05580b1140a35e62b08d79082210c26bccd511b7234ec65782e7050607dc6c3825920b20a9c6b34a0580e215cc37187210dce159c5028d511a7632bc6d8906305ce0a0c07b8d790806361c12c82f5227a359c54a8dba940b0f842188035050628141f79682a9970a046518d2f1aa203dc2608d57089218046a9822d0f7e4d42134c573036259b4106872503da5a240dc839100e21b8c39086e72c96100cb4991a72996159c7c286e509d613cc33e8268a9971584a6556938dd20b8c1d1564b84da0e442b986e30dce0fbcb25856729965a0e1cf82e8a997469c22796b4a34f532c8d38b52ac970fbc13686e5078a0e7ca0982e90d06050aa33d689072201c439287210c5e18a4a3381090bb64232b23c351027615cc4c2951f82ca06c2a33c7210722100c0b1968900e21c9431485db1f0928166518d2f140a353a997c65326371b741a94a95854e1d6a50cd0010f7a44a24c2c3510a7e15cc37186e708ae118c7f78d96885f1b8c373856c86a30d442bc842e8a6b072caa4442f82fe05f4b49813b0a7e10bc1cc8d9708c632aa217c2432b2243dc650435186a204ec2b9968b0a7e14d429e8a67130a2a6454f8a4304ea23f437186e7154618cc329887326365a4450c8567152a0e6498a842e952b1b9454a84e509d613cc33e948502852a5611f86e9085e03ac8ca932e94331ba422196a507324cbc11f919501d526165338a9f148609d447e87250e422614119969e930b1c94390969d085e0e641ca8f85048618bc3148403078e3cb2217cd971a960a04a1c8061050600d4217843086a35a2c2b986e906a2519c4708a5f0a6a14f44c28a692a3e16fc2e98a5d16f240ca1dad42b2c8d0d46b2583b50a6a14fc1a88a94876b15cc29f968b26ea261429a964b076a0d4455246198e4a28621dac5732d164dd412082f30a7e547c29a964b0e4a0d4450c86fb0b7e090c30c83991122450cb528d9d1b32133c1da843aac975a2c2b986e911ea14d429e85751526261455090332a3e16fc2e98b791515547e39286e30e421b9c2b3844f0c494c6e4288a9f0c661c84b36936103762a3c38c889b252256142df8aab2a3e592a848d0911ca51436347968284831434b488241263526163929165216e3dc4949831b2d222612b5cc2430c515ade1609210a7eb1b8c37385e902d215aa1a8c6330dfa1c3c9fa88a906a221d4329531b8e4a1c8498d80eaad6b15cca378d3d0bf618046e556b3897e10c2b55c4eb097e5aaab57d6af26195ac607a8e5309424642b57c72503d61b8c37487210a36504ab56cd9b2d571c94209933d0862166caff56a9889232bab53c1ff27b95a962248d96ad4703ecaeb56a184b64e02b43c02f2d0d5a7e2ef8628ad3b1c9439085db0a2218929b3c6e526cd0fa634383e8ad371b9433f8d791ace36cc6d88dbb0cce196c64756998dfe471ab4bc5ed22d95a5698680eb042259b2b49c577027e2eaab48c6e30dce082c103856aa637176c98d450da6ea1c9439086290c5e177c286568f94ce09dc54f4a958aea15e454a568d8dc61b9c0b1856b041606c2b45c13b0e4a567ab44c6e92abd4dd637186e726e95a1e392801b013a13142185685954604fc5dc56238e0a588a99bc317266d106e20d859909315a0e13b901ead03482c8ef567f857a0ea2b3ec275203d5226a448036ab7713ccadd567b890e45fab3cc7070bde1d1aaa1c2112a8559de29594e8aceb16d42ce56738bfa08a28c9c25923250ca6b1d82a90651566e38581650ad94e5e2e19396a67f102c23c933f08551c46027959a894f15d438843b1801203ec041877d10861dec3f8800f09a6517c802908928c60ec425484a7082d59c6094812d0b3d59be04d8315130959b639281e68eb713743ad566b81de020ab34c1f501fe1e52b1bc5c31e522144b1b872eaccb1d44adb874691a7234c977565d8812095c26e95deacb72c14566827715755966138827317652c3e5878b7704e22ca2587c27504e62c3a96fd2df01d558ee01f963aa6d300fc0404e9da6d206040ba8e9cacab0a7c14d83751f71594e09081beaca313ac2cd933cac9b1614b22c4eb26790ca683d8328ac7f406c03f563b855201fa6f1c03b010137866f08de31bb558c638a96309c6b024c0488e349ca3) (ReplayFast.packedGroup 6 0x34bc69e9045198a45d43c1901901020e160b683991a6d0d4600f90d282c30ce485490ad012e4a720aec33702c205740a2839883830c7c35d912d1a2e134ca31415d82c205740e080f701de34dc0ee8cce8383009401581c121520584094815d2872352c01f87250dd20ce419b82cb06a207a417183a886a3051426581dd049a333c2f98511014236748ad878883830574a1c8d4b007e05840938d07004a00ac01886e30dd20cc416580e7038205d469b925f03ba0e146ca8ccf054203bc0508d630f060a941ae87c9283907060738161024e341c0948d2303f250e46a5815d00ce0464019801d004a00ac01887250dce0cc40e0821724be36842cf8d2301221c940f482e3016e35dc218849104a6365c6cd909b0b0e5aaa0e0cd070dc61ba41c28d950542358c15282510f3d0586012802b0e4a1ba43738339066205840e080ea82c31d64686815d066e05841cc94391a965a346cf86c71b3a03ec1a84759825e59b41038025005642a4265833702c20e64691815d2d1a367c3638d9d01f6019c08c87250dc60ce41988759049934360ae833702c20e64b71968d1b3e1b1c6ce80fb00ce0464012802b0e4a1b8c19c833102e205ec6838d37025e43541038d2309964c543acc6170ee207ac1718d77229e3f4c6ca4621840e18820b0c1610dd21b9c39281c082c3058408c943902ba5b941988025005642a4b7396e9099605b4019801d0eb2355c6718cff007a02043b9877d1ff2210c9ec84ff1ab6126c27584311aaa12746a8475982ba5b941988025005642a4b7396e902da1d641a8c15d007e132c08c8033003a00c4198831f0596114c04087730eea1df47fc8feb108613fc24d84310d760a6c6e88d171a1a340432d83509ba337446b393d9093a35c42758d6a9ba31f0c01f82a504a209f46e884271b6137469ec93431b76374424e84eb1b8d1d660ae803f02325b941988025005642a4b7396e902da00c468896eb0ee63fe42298dbd27b2372c2758dc30536025420787591ad95bae9b4815cadd303ec07b8d3d035a3672b73c02500561b8c37388b5217a05842b856e582da5a340ae80772872046419b8d59007e51ac1ad815f036a344cb7281531ec21de404080fb0d8e3722b72c35b018e02ec0ff8eef1b5a0db46b7568d82ba01dc012802b0dc61b9c19b857302ae5b8cb4681611f8a42a2b71c39919d5457e07d915eadc3055c675415d803a0ce419b96d302ba115c2358161085d5b7e6b796dd82ae3392678c15719e105760ae96db8d8e32d2b4ac19f2d2905760ae833706720cc400e96d32daa057c01886e30dd20a6c1c396d9835a067cb6bccb72d2b055c64d415d866e0ce4b4a815cadab0e446555695803a0514b69415d994203fca1c8ca3066e0ce400e96d30066009401583312daa1aec65d84d302ba20ec27f849b086232bc24e8cb309d65a520aeccbb193600cc012802b0dca1ba437382cb200e1e048828c9905c619fc653830104a60acc3338cb309d63d5c075859b02ba04e2b6acca101fe0074b69816d19723ea42fe883f27b71efc9ed56d39fd25b2ab68d04709fd5b3e93f927905dd5b361cc902ead970e6465552a3806a008495156c99fae4e84b63c01308695b161d4820f07452c9e5ba8b2704ee2f8ab61c6f30cee0ea28f4c52923d21622560c5f12a7203aa2c9cac10b922b7a25ec4bd0b265912499c5bb126555ae1d6956aad8316b495756bf8d1a1a2450756bda0ae557c0a186f32d51234e4699456ac3b11d4344961d0b1154e606e80d9013a0264a9c56bb85fe3ff2011c0970132067c0f4401b805e006c01156b58b76592ab57c7832d5b402c7295145813602648a256ab8f6606fab54c09d01361a0ab4fd00b087959a64149668a17342e499954c384ea530c81951e3a3c64c02b4ec71d2cf9513ea2782ecac7f0cbca15834308fe3d4a887c5e7221d08b6b1f822cad271c9439090c0ad07109c9805665863619fab25c57d1ee1591e240867ca8cf109c5ca4351a25a343468580fb230909a637286e30e421584221966501d63e14ab183ff29761b2a0abc26906a215cc09d86e30dce26140ab81b508ae15b2134c57326e9055e4c282690ae604ec37186e702ae5a442b6844328cd4e1e43a907fa70e1b743294fc5888615b20abc26906a206a44c285730dc61b9c2b681570a7e5aa20abc573130a1b9c371856d0e42113c365844906a205b401e94a701021dcc7fc8fc506b6055c29f8d0a9f8b09a41a8816d072258241f083f120fe3f12a65c3f12205529e07d80f91b1941fe3b9877b1ff21fc4b538d111a02341407d82a720fd3f166c28d6501f20a9c7e282f70eed519e39281112b3e1b8c374925f07f2428ca5341578236055a896cd110d8e3412808cd570d8e3522502c56108d92616b44835104d2064c0c88cab007a26140b6813b0a7e28146cb90111b3a03ec040877d1086140c26585030a0a1344266849b2d5a3682808c45b1b2d28160c98d97140a116c6ce4a0583260644655807102da03ec2fc80811b421dcc2b08fe71b32394c6cd84eb2d565aba4c2c269047a0d4230cc6ff2022555a134c5730c3215cc1a8813b130a06c40b28269140a591c136857306a204ec4c281b100e206e437187210dce0e44b44912d089e058c2b384e52856100c17482f1021248ca896c57306a204ec4c281b12d1206e41c88269140a))) (q (ReplayFast.packedGroup 6 0x331467682ff0126019c36386bb19ea33ec269878d201a401c80c82b32bae199c677909b19e5331607b818f066e04941c8839906b605b401f918f116d330619b812507220e640e0819b034e09ec1ad816d06a20b8c0c7803f1a06339c69988b701ee463a0e0c27b066e04941c8835b07320d44171818f00ee330466281b103ae070468f8d031afe34cc7ef86010d8e35f20e0c35100ee0cdc092839904f6063c1718391198233140d881d706b605b4165825303821f7e69c8cfd04fa34620e0c35100ee0cdc092839904f6063c1718391198233140d881d706b607046848d271b5a3f7c30086c71b5507060c7825306a201dc19b8125073209ec0d881d707220d6c0b682cb0382344c696827d84fa3fb20e0c18f04a60b2c66494590fbe210c0e04cc983ea063c1298337024a0e441ad82cb04fa4992662c35b02da06341b98ce119ce33b467280f705fe3bba660c27b066e04941c8839900ee04eca8f48a581265aea3e1c4d322bd09f63ce900728b109ee13d8350824b0d44092827b85c61ba40e983a8824b0d440c7815d066e34dc07b81252c1e5b8c0bd81571b3e1b1c6ce936904f61df47fc884304fa3ea46d0427d8aa64f7c683427b81ee00fc3b9827b1b3e06049b4427b90721dcc07b80811f5205d46d085531a0d049669b80f7031e0d441718d7704a6019c0b68125054a358c36386bb00e636746d184d304f61dcc9b4427b8602024c16587d510da0acc0f781f70cce05846d084eb1b3504960b68d3701ee063c1a882e31aee094c01f831f059601fc3b987750faa1eb43e1827d04f6229409d81d71a4651640f8905907ca20543fa8355024a06f2452c03f02da34dc07b807f0efa210c03b81b908be365c21386c70d76367485f8da28c431b1c69e4351831e00fc19b835101f6188404087731ff22294667879f072233241ad8cbd19a206b40cd8cc5116e3302668ccc9197a055c66c4cc987220d6c3cf818d20aa33043ac8cc4914b18849be475983e60562310c35101f6063c01f8337059605b41cc879f01421e0c80c8083054a5b3c6b14351866e0d440b683990d8e36721a8c2cb06a10e1626f886c86a322fc6e8418f870a03ec1a8875905c24a8c94d818f06620cdc310879f02da335c4528cd12bae1df442184ff099613442678cdb27a2496a452c3510eb20b8495183850c420cdc3cf8cd702da03ec030828304b2332435d8cdd09a6112427f8cd3107a196c8059019269a229266bc49b28ca126c0b680fb19a21274aeb8cd50ee61aec7f386e50cfe3374a8d84d32272334a310c38506a21d6417092a32536063c0ae833906620cdc1658cd70c4212ac822462181f64a34451816d0f120e6491f862099af03ec030843109364a34451816d0f120e649d38621adc6210c0b884ff1a0e132c86a438586a21d6417092a3031e057419b82cb0c420e1403084310936145466b95e181de4a329bec2cb117d0e161a88dd1066e05740c787590c420b2c0778385251918860b68399247e5b8c6ce817f02e2367c3108d06870b0d441c28dd18d8e335a3cfc399199d0e1624d83510eb20b84951833705961e7c6e88385094a411645f816d0732365a1c2c3850732366a6e8d527117e05b41cc8d9c8f3f0b8437294f28eb30d4419b82cb1ba10e160b688be86a30d443ac838505ce0b8c05b86bb089235446a386e50cfe3574a8d84d31aaa102c82243518d761d641738d53099e0e141718d47031e0cc46ae879f21363554333840f06a2126c869cd0d09fd0d461a8845f03a607746ac829b1a36338c0bf8d45007a0474040875d0ee9426e02d90d28f3f0b9c1718d471aba0c04372867f0eb2354c26784f7070a024c04b818f06620cdc6a88041081241146aa879f0052038c9c784928f3f1e7c275925aa08b127494e86671a1b20ec41684788f3f356c3cf8d4f24be048c27a479f80ce080c436877321351d66173831f20210e16173831f01f640420c7c331066e063c07b80ef1a5e4114662418f831e1b1c0ae8331066e0b2c1c28d571b6a34f482282e100c21e7c66b92a326fa4a321c2c18f02ba0cdc16587591ba20e1469d8d0d19a10e1617092a3066e0b2c030843109365784662838525195786030828304b2009c170815d066e1e7c951843109361c9419b82cb03d222fc6658cc92bc220f43e48ccf0d7611241c88cdd19a60d6c46155e19f5213fc66d84cb042205826e8ccc71ba222fa3acc18f05ce354402d875921a7104cb594759831e0b9c6a882e31a8e024c19b8d2f1ba2019c0ae87250dce355426690d30102001401e8ce3274e075c68d85a31fa607c46a792150eb21edc3ca81bf0602161c6ae942d1ab51d662668758a1a713343be87599086518c22f8d58831f1b1c198833705961084020875921a60b9c6ab8dd1010240643be883d031e456e94e8d54831f0cdc1738dd11aae0b8c0ae88431f52356c275818f271e1b94a798494831f16142cd8d1b03e2020474987730ef2338c3d687bf00ae052489481bf1ab204840c78cfea1a70b2c19b83310d8e1d64020842102ba1c9426490d319ae331c170879f254602043be88431f52336c8ad84f3253a3354248859b03d14a7624e95e0a2b71b9466e867f09a657c427f849d19a9434e0ae8337059601046868d5722ea1e0c80c909b810237460b694fa9a1b22fc3cfc16d02f648fcb7147598082) (q (ReplayFast.packedGroup 6 0x2862479c13b0b7a079a13ec0bd2c12085c13e48a5949e1f7e3488a828faf1a3c3468b468f3f1a34524479b8aea305205ec6b7017915562aa854d0ded197e2ac855f1f710d4675f8df102f23a3a112c01f21ad08667938bf2824b18cc32f40bd824a13c418c819d0d6a19d420c80d900e6435c14f801f017a113428a856f27ea54ea05ec12509e202f424d856f2cee06962f481a4817b089403980d9024a106418c829f02d2435c00f835109e202f4479965508a635fa05ec0bd08a608621c4c0f720290866112807301b2049420c8319053e05a486b801f06a213c44c282cb06320a7c0b4835b21ae09640f780d304221564b2a8dad1ab234b468982ff059a40746c790f1201d02f6112807301b2049420c8319053e05a486b801f06a20d6c12780bd0422153c2ac96551afe36b46968d130712516205ec22500e60364092841906320a7c0b490d7003e0d44385835b04b2098c12784f1033a1ad433a866103de293410c8f4f166a1bdc2a687df02da067c35d87d7114a02f47678e970f36056205ec067012602f40ac8ea11d3e3a8c74d879f09a20be43c548a59c22383c6ff8e131bce381408084d1023622923ebce8b1cee377c7468e851cf2397408084d100ce1f5a59ac4532d2129360e281250ade0c6414f8f4304fb114c13e4a1989a2457a05ec79d0f4a3d8480388430ef20acc05e80cb05fe4da427f8ee4844b15cc112812509e20c6414f898584fa23ce7a196768fbf08c41cc479f81f203ec74c479b8f3a3d84803877926d202f407c80fb05663c3a112c07301b2049420c8319053e05a486b801f06a20d6c12c824f09e2067435a866103de082c10885df0bd215642b796550a2a1aec224845705d2100c1cc816d044a1e7c45b87df1a9233fc6a38d1b0f36353a45bcca907c632b23efd4a726d21dcc3bc8ff90f7e49948948d108f3f34cc47987de844b1e7c45b82251a6623ce69a82cd1a5d22de6548ca7059a328a112c22511e60104685479f966a15d459c4621949a525a1a8c349205d09f60b4870b0ad506962db9498833b1d34b3c418f8b7a130a0b0c1611d1212947164161895612747154125863213c4092874d0d6a1a0c13290d682bb03ec88a929c824b0c6427890d72cf2099434186b4809f0cdc0928023009e5b2c65096d9024a32ac027c04f00460cdc0ae83990352330467081571a7d05760ae846b1b3d0576b70804f8046057419c911d00a2067469b4023824a057419b802306b60e44b6a806f009e01440c5816d034a341ca3581f3031e367407f860122521f044218fa90382140c2828da11b32132c266849b02c2366c0ccc5e90add063e37186e721bd013e19b802306b60e4467582cb009e333c09296d50332341c0c7898528d50666882878320024f7a027c33700460d6c1c88ceb024a5b5419c804f02ae0664a354023866e049413e96cb0b02008a13ec02302ba331419b8023043604943928339207606662c096d28047057419b819904fa008c02883508047066413e83390046022c217d6e11b3d008e10d819900461ba40d996cf05c6526a13ec21b024a0cdcb65842f036d0666011821b024a0cdc1cc839106e60db40b68199193a06c4656919319465b3c16582e3194e075c129827d193d0666363915500460cdc1c883730332337c0f98cf7073205b467a8a1902b106668aa833700460e441b683730596055c68986211b5a22dc17182e70f3a35fc6ac900704a65162011c125066e008c65281991ade358c8aa96dc833333046b1402380460664217c337024a5b2c0b296d48333008c19c83370116063c1a8819719d6008c19b83390116063c1a8819703310d461cc96e30333055c6cf418f84361c940cc90f703d9008e0ae83370596063c1a88023085e3304683918d0f3e33160d28050998306bc1cc479fadc606bc675442f8f3e06bc6674023804610ba1a8c023031e049437186e9066e0b2cb6596d5193a32c464c816d070e07cc078918d1936069c65b81590f4a210cb6d81c1899e507a011c18f024a1c9437186e9066e0b2c0e08399072205b41c58457193a326404780f1231a326c01181a7198232d435d8cbb060a0d42660c0750dce44fcab8462199b2344c8c68cf68383086c092815d0e4a1b8c374833705960e1cb6a8ccf1a0e46346758051034a367c90a8451089636742648d970c0212ac5e6418f831e049437186e9066e0e1cb6a846b08ae10ba0c7c18f05c61aec66086c7024a0ce419b83990c42118c22b81c08c4305b464e8ca7196a024c07f835189a63ffa0e0c16d19821b8c37381c1204632746538cb5193607cc04980ff09a609ee08d8ffc838344740d3846c831f1aec09286e30dce32ec22b9022824b0cdc0c7835105c604941cc839102da0d6c0e0836d06de09ec07b86c70d7618847778cc185fa0c146c0462181ee019c6af8d010c4235b46b9809303e63d849b846219a0222dc8408ce503ae347213dc125066e0e440e0836d04f60d6c1cc816d06a20b8c0c78d331a620bf477780fb0c41070613d8125066e0e640e0819b198a33f40d38ce1023634e40ff8cc107220d6c0b686c70d7634f4b748d4309a62292662ccc10126049419b83990382066c0b6818f007e019c18f80f7198a34240fa82ff0d7644b468b84d3201a40640404cc581ee063c6608253066e04941cc81c1034e05b41a882cb03e6) (ReplayFast.packedGroup 6 0x81c10282091c2a385c712903b1c3a3a3c462505989be41147188215248d411626e84df1c52153c718503b82ea3864034903b1d1f03e407d8e8f1c4140ee1048e25060e082c718872d09be081470b809103de0394863880b053e49fc1ad945d1c3d40be1ad80e5053d3ffe0728fff06b60a7a7ffcdd301ee38940728cbd2046386c1548e210d7638cc183902f1c520a6c93f8e1f0cbe024c71884df1ffd40be18384dd1ffe4096049927f1c3d408e0729272a043420470b501dac76386a80acf210126387a807c6c11c41402607d9088883719fc20d500585f20c1c7108e33022a139c8514fed8382210c3d24fe1861649e414f8e791c3537d608890d49a5b133420584789a4f064470c80ff08d6118c7178e270382208e267883d201644e22a6c2f70ec1064622b8e291a5a38cc3b08d2d1c66064426786b91c5906462318e271a4e38746968e331c1e44e42a688271c2a3f2c411819106b6495c70d825105260a8c3b0c6bb1c410a5e0ff806906ba37d480687610f92004414b4df5801600346fa4fdf9d7e08aa7e7ce1506f63892195c2f5059a0caa7a1c1151c5a133c2688cd11c513b3e0868dd30222386408a8e2d01da03547678e1d1e863c3c14d4f4f9f9e41d27a1c0ed021a374c08a8e2d022238647678e1d01aa3d3c7148f4305353d3e0888e19021a374c08a8e2d01da49227a1c0ed021a374c08a8e2d022238647678e1d04c609940ba81f300ce32f42aa865f1c5e4da471886010ee61de480c8ff910ba1efc74181590b9e4ec4712835b0e520f843d34f0f997a133c2688e290cbe38c2767c09302ea07cc17e82a51dde3fd49cd835b09a2134c7118e251c6238cc1f791029d7f05b40ba8ea382d63852750ce190b0238bc0d886010ac238c426881f70b9d0ac617a82b09d3f08040fe81f71c2a385c70c90211bff37fc6e94e9b89a2417274cc54f1c5d3a5e3638e209d1f1b1c7164e8d813a38ac2348e2d1d17115c7088e289d1301bc08680ea9d0b07d417c886c9d07024c17f900c9cff0bdc17e8e212162387a73cc2a51c460dcc70e4e77882a4892735c1ff1cc3388c1b98e149cbb154c7174e5188d638ba709c6bb1c653846231924d01fe13342358e2f22765ab441e4e0f85e60bd417b8e1f24fa3872702c2a304a20bdc267806d020213cc2768e311c5602547028e1903ee5ab48064e05812a133c0368e53104e402c7e5900d052608040fe835b1c2a408470b4dff9c420404154803f01061dcc7f38e051c3a2a546ff4e059c420404154803f01061dec3f887731fce37c46ffce3309da394c7154df19c420aa408082fb24fe0cac6f3c2cd1c3d377e08583671ba60aa46e8c03f1a6535f61f78e229a87134c719454d9a4e387417b806d08c6389c2048e23218a3d3c70d803908d209441518e2d099e04047328fe11042209c70b90071f960a4c1ae8e250a9a34d61cf8e1e9a4f34b471983190536007c6934d2d8d2634d470a8d7d1c4234b46a14d7d9a5a118c71384dd2272209c7e5810b21ce3fa470d801f280232f470e83050cb6094414b8e2306ba0fe47128d7784120dfa6a1c10b1fd2042c2318e2709ba01bc01080531c36350c70e846b1c5e11a489c8e2d1042402c0809007107a13fc281849b02c217e4718820b09d657c472c86612436387a6a1c2a30c5b18b432d88271f964d1269accdd0322081c65e8d351c420dfc69ec3f91c4534e63969262930b01bc85190ad1c3a261470f4d359c661374085819108c6389c2048435201620f427b820708d604048028e2f1046140c0b085f30bf20934718944109d617c4a0992289a6703ec0414d2d8352388a693cf4f1c45348e08085028fb70b343ed4d1d86e6388a68cc4dd0875345e18093229a130b0409184eb0835340e1b68e2299f7387c1cf8e1699e7154c70a4ced85460a9c70d8dd319cf1fbc66ec4691c591fbe32d84dd02022a546e98e2308d643147178e1903821fbc41e4cdb8cb6137480587c919b310f400a934299af06bc7114a9582020c1454a4cd38cc21a7a668c5611c613326a088e22998b386408b81f5227a3892660ce15248e427a39dc4eb013a3d048e2873b2825327e10d93f0966b0e3c7114a4d8552386a461c3e31c491fbe805843a871f1fbc70c90f5032604bc70b81fb071e38923f7c1f103ee07d470b8e311c4a54040b681970ac2374c71487ef201640649a747ef8ab6158c65e87ef11864cdc70e48c38ac20e7c70f8e292a02065c6e9816d118638cc88183e107de3884153832c918701e49368009230501e626e865b04ae024c182807100d632f4aef843d054e0a944108827201620a47108e1b1f961df4461835b00f24034526816d032646140408e191c4e00e40f881f703ea385c7188e25013204bc2b1855b1eb20e7420a803680f303dc03c8e190eba046487a4a4daa02385c0f881fb1c3238948129172930b118c713845708d238a4728865b081240242318e2701260c14035865b11861374204835b1046386471191531c4a11a421e96691c5923ce0cb8e228c5b196c20484dd0879153612982b1859a0ac213ec74d01d6472c866916c844b147c31640bd817a083c10b82130412034c06c831909e201cc220960906da0f7435a827d0de21534295852f0d0615bc28a8225006e09642b788f3130a115c0db49859fd205248428e6b1bba39fc7418e61007e)))) (q (q (ReplayFast.packedGroup 6 0x3fb404048f3807e49e470d48c589a60c1c80648c380d6387c049877310da388c3e1ce2503fe38541c7836b0745185e15389fa883738a44118fa886f3389c7148409099e01b404e8fed033213ac35d8e330c2e38641bc806f021a3a2485190ad061a387470f8e250cb607d4b4f8e8286f3027427586bb1c66185c70c8e291c4e13dc0cc8cbd1ba611b43c7865b1c3a49e418590a32806386c031927f28760a6c70f80311d9e106c1bc8e148f1f133c7f6878e8c2f38a42678e271fda13dc0cc81910222374c23690a30c2e387432d918502da34f4126478fa30a05d4679475990ca20a471387591cca38a23acc6011fda1d6471884d103ee1d8627e849b0a0a15ba3acce270c02115c3ac8dd31c6601040c087c28eb3180410d8fed09ee01d418f84570892374c08b8e270302575c3bc877d0f7e210c2a6809d198a44f4461822a8a9b3fb427b8e2b02c2133427e45058b0a17321c2c30f20550dee07b81810101056e0ad8203040207dc7128e151c3235f426e837b1fda066465e837f032a38bc2fc88c486f7196c70e837b2875056e7f684dd00da0c0404990c710da1e547b0877310520e1432d8e1d24f250ec70d835b007e020c7f08e152d8e056a1c2c093060213740368fed0f1d0a5e18094f0851b49fc70e4205a74210d20ccc3851c5a08142688e310eb238a474c88f31c3a0e14716820509a238c410b8e25042a38541058e19042248b43ac8e29099a38ac7f6860102ee45ec3d288430a0a126c0cc4205870a38b40f782051c3215346e9828d1c4a084c10782171c2a48b47188297202e1e944218fa8852f1d64714817708aa38ba146c3851c5a3fb41468761040a38644798e1d00d607bc18182971e5e385214bc8f31c3a0e147168fed06060a5a3b0c3851c5a3fb44798e1d0122030470b820d041e385414b8e248a9b081470c83851c5a3fb44798e1d0a9a0244001800b1c2e08341078e151c4a05d48c7917a8a9b23cc70e8e8f1c6615347478e33070a38b47f6828d11e638740f790ab054e1d82747c3851c5a3fb43ac8e2911e6387403581ef1d1e0c1480690192043575c81d4205870a38b47f6828d11e638740f78191040e08141048dd31c2a385c9168e2501220c0c1ae90ab1ffa0a9c7478fff9c2638827f6c0fb01fe408a146c7591c520a3422b8dd2851b3fb44798e1d06060a441468e25210241747ff4fed8eb238a47f69021207711247135021a07623cc70e806b03de0104aeb90590ee60a3c7fc886d0122002c70b8153041a38527f6c75908a638a23acc3851c5a1d6470a820d1c2e02440f788f31c3a01ac1038e1901fe084c71283031e5f085474d8e30918b207c21d4759870a38b44628e19099e03fc9248dd30eb23942462c3851c5a133c47988c51c391d661c28e2d099e23cc70e87591c3223160c882050412374c70b8e2501f623123acc3851c5a03fc7f6817711e638743ac902120891fae1ae941c870b0e142348dd2870b0e1471282171c6242041098e15041e48b41048e1901ee116c7138041231e4f621c2ce97213a38541038e1901ee083470b8091042a38c44798e1d054e23cc70e830300d607bc35c8f2f1c660e143f5509da13a3a3c84fc6b91c6542764798e1d213a0a9c74b509d91e638740f7939b210b03e474b50818412084c70c81751c29416681d88f31c3a01ac0f78ff30122385c106820f19823892822c35d1c4940be07e80f9204738640c88dd2a04307bc109820f208a38527ffc2090426083c70c90211c2923ce47980e520b2388a73cc03f19af49cc70d48f399ae40bc4794cd79c2a064470c90bf1cf20d6c7ff8e1491e7335c7198e1511e607bc6e98e8f213e03dc8118e2f24ca41767b087790109335e84e80d3003e42047f48cd720b942068408dd31c2a05d4842509f81ca0a6c840ce190412081413182610755408e6e988f301ee05d48118e33213a09641308e1b1c3e00fc03f87730ef63fe43f8909f2102389284fc1ef219941169169016a047374c822909f007e408c70d509f82ea23cc81780f703de427c03f800b24f5427e747806711e607bc07b902f21b63fcc70b8307041e389282ec457032206cc0b68e151cf20d6c70c87590f3a1ebc2b48e7906da084491682111c2e451c7124e79832239e410881e49cf3039415080d3003e3fa422b8163287d23ce06980e5213e385482e8e7921aa0a8400f88f31fd1435684f8e60a0bb427c70a80d301ca05b482e8dd31fd2007c68e82a0a0bb427c70a80e51d1e38cc711905d06e6502284fc0e5213e374c73c8e8f1c6649cc82e50cda02e083c91650bf82ee3942858c0fd1d2d427e06980e505360a7c00f835b1fd205b47ffc1911c32118c22b84691c4e38a471687591ec6399273cc1ef01ca374c939829b24fe0a7c70d905d1c3e0d6c1548e791c66024c1808e211c2a388c1b686c71ffe38b470c8f0f01f608149168ffca13b039414d50859ba607bc12c8e1b007e41748428e250412084c1078e191c2a48b407b909ca10b098413183ad210a386410283aaa10b098470f8dd304b2417470d803f01ee01fc3bd87f121033fdc3b0505d9c360aa43b04e8f9d1e40ee71792470302081c70c4e8fa0763a3c70c503b81ca05d470a8e232076387482cc373053d40ee82c81751c2a155c71480f703de019c1098e25060e083470b8091201a402c9364e8fa0b2) (q (ReplayFast.packedGroup 6 0x134c43683b102a21d723f6ce1503fe3302146c4dd05f640bc1468e1f01261fb470e8ced0eb51fb67f894371c4a0dcc70a924703fe5b22146c2fb205e0a3493f8ced1c390a363ad828c8d4b34f470c459580ce3c84a048e1f1c36024c17f803f1fe50eee93f8e1f0cce0c5c3ea829b049e0ada1c2c1f724d10ca608a8384817f38646e98329017e403a194c3bb03320ca418790bc8777027471584d502ab113c71440bf82ea02fc06480c5033201cc03a8e1d1c5222b49e582a709aa0d6c7128e2b010a440c3a0877907c21fb43df922d1c2e3f7c2f98154865338646e98e210d4a132c0cc80eb0b2a3874418832907763cb41ad8e191ba61a9406484cb033217c44318585245a385c8379074865338941f18dd30d4a05d405f80cb2812386c1948f211bcd218e65e8cd0906338646e985951c3a1a9465e87411062218c668d4131c561354714865f0535218e91681551c2d20c60cc8f2c8b2b1a940cc88ad2796388c1ad8e2522060fcc2ca922d1c2e3cb40aac0c9285a161483781548b2b066465e8f2d285a165439347edab22504a352c319063638749e58e24818b03140e38e16818b00ac01280c5037600cc00e922b295d191e0208fed02ba13fc715849b26551746817902087570eac041443d854e185c1d5c007052504ce1268e18818b04cc0628e33062a04bc18d83aa818b04cc0628e21025e0c3418483ab82620eaa062c0c51c3a388c01883730539031606282a719da19dc6e940c5a05e10f40978e170122174471884df018a374c323867788ae38a2323d02f0cb64d246738e1a818b10f4035812f1c2e0244062900d20161e4c7e586471c52196c66c4647887a04bc70b8091018a4224020903a8ba320c4817843d00d604bc70b8091018a40342b08cdb1c5110f609980e901aa04bc70b80c5004a00ac05d81fd03e207ec7188e191c4a44f40c8925f062e38cc6e98e211c3a0a9c2b0875b1c5104ce0978e17026638a421e81fd19a110f60998e29025e385c0488131018a155c7b68449089e115c7178e311c4e38b42a68dd2826704cc7198647005600940cc843d01d603b433b8e1d025e385c04880c50cb613742e88e1903e2466c9aa45d181da06443ad8dd2826704bc0998131197a1a942e896c30ded17462e8843d033204bc0988e7f1c4a1a944318e2b0c8e00ac01280eb01da385c062811906fa0f7c1f08f851c420cb43f687af2666158c71848638cf20ea2352c5d1087a39fca5d8e248ba300ac0128199087a03ac0768e7f1c4a19dc70e806b025e385c0488133026203140198cbd0e521cfc3a086f71c6207f46698e2b09ae161c86388610ba1191e0158025033210f407580ed1cfe389433b8e1d00d604bc70b8091018a191c7148449089e115c2298e271c5a374c7178041054e388c710836f07de497c3d38e1903e20dec2a687731c6221b43a08d428c8f00ac0128199087a03ac0768e7f1c4a19dc70e806b025e385c04880c5023200cc3238e330cb633b426e8e211d12497c08a8dd31c3238b40f88e23218e1e4c3b2836f07de1ecc4318e2b0f4e06fc39485850d4a198424c46478cee387421e8e7f1c4a32f47978e1f0c8e1ad435d86b90cf238847168e2b054e374c0c88e111c31191e0988133006600c439f8ecf0c8e1bda797c12f02624952669c6751e5d14be2758e2a887b10f47f68e2d0a5e42146e9452f9fda38b40c890b11c3110f62658e7f1c4a031421e8e23071f0dbc1c7443d899619dc70e806b025e385c04880c5218e1e4c3d988630a5e38cc21e84e909d638a432d8cd3024510f60978e170122031426586771c3a01ac86387b30a5e38cc806900b023238ac9998e3109de38a432d840f087914be08c84f309da14bc7184f2f8932124c2da859e9cff04bc1d68131074920c6098812f09be13747188f6d1c5119de68e8031054114be9998e2a818b03141798031053503161798025005600c40cc8e1d05ee0bf47108e1f018a14bc85482c88a5f387417e8e1f060638941cf80330056009400e922b060a38cc0188cbd0cee20c4718852f297a158c09c48319c3a0bf470f83051c6619e471583031c4a0e7c70b82f71c4200ac062802524be386473f8e2d0196031c08c85fd0b0e4ccc9df87b6818b38741828e3309da38ac2788e29081e13cc71880251cfe38b417e8e1f05ee38841818e2501960314060811900660074015922b073e385c2c393330f621edc418847b282e198471394271c3609443af803f08c6374a73fc3051c6606642738e7e9d9f1cfc33b86f69d3316fca0890271c2e04642ab8e291d3238ac85c8e529d33409c019836f28223a6471083ef072d3a6617d82f51c6649ac70f4e8f818e080c1c7836f1c4935f62fc84d11a1b210c69145658aca40ea664d0831a4515962b28dd2943308040fe82031c2a385c712856502da33222b2c0410aab17e450c454d80ce17e42688fed10da20e47df854d093615bc2c280cc84c732f432f8e3104c609942aa8e2f0bf238cc1308e1f0602024c2698fed0892115c7138dd300ce33cc918852b1f72159470a924704023f0caeb4cf389a613dc71581610a9a199c2058d0c916b07dc74d480989a6137426c8e2d1c5238ac04e88b487771ca470c81f306b603b40678e210632066403b8175022e388c1b68e25200a0f8c1dd8809203249cc80e48f383fe05d44798f4f198b) (ReplayFast.packedGroup 6 0xd6c3ca88650452388c03c8075018a06640ae8e2b013a03ac1868e2506ba38540b5819b0ac238bc69c8e3082bb38840b0815b1c3e0bf474b8e2d1fda06446e9806702ba09fe114815b1c3e095c17e8e231d2e38b47f68e2100f201d40b0819901921f0c18683ef01d61aec19e809d1c660b2c71586671a2d08a60ad8e1f05fa06446e98e231d2e38b47f68e2100f2058403384cb09de13a42788e311c5638cc0ae8e8f040238520aec667012611ca0adc1911ba6056c71182a51c363a5c7168fed1c4201e403a8067033242b417084ef09d213c41fc83ef1c6238ac7198e191c4a025418281f51d35056e74b8e2d1fda388403c807502c20664711815d215a056c26584ef09d213c470d8e311c5638cc1288095268a0c147e58229050905767118e971c5a3fb4710807900ea05840c88dd300ce066470f809305fa1f143e48fcb02ba248407584cb09de1e4c71882299d1e4cc470a415d9c3e024c7f681911ba6019c187830d1c66389426987c31189056e74b8e2d1c4201e403a81911ba60664856941b09d2389c71581338082057203cc6c7045238a40b081911ba606647168fed099e01e47158437201620f40998e1f0136428c70e86bb09fe38cc92683050e76506c1528e1a826738a40b081911ba638b403c8e2b086e209c7e584cf1fda056c13f8e1d05fa4ca4099876506b62cd470a427f82b60abc114819900e60c2c90892de82b701e47158e291c5a08a40cc815b1c3a0c2c984415b855e05840c88dd3086e208480384cf1fda095c17e87650d76388c71987c3052e0c348384133899e06446e98fed00ce0abc17e8e2307de38943e1835d1d061f2499440798452066404e90a31c3a38b471481911ba61aec71983050e760a9470d8079066e09fc7c240798d7638cc71686c5197a1c9c0c88dd3060a1cec1528e1b05c2387c0ad8e311c46133c7f68161033212f47138409230a01e40b692470c1a1e3c09942e186124c2a114ce2902c214bc35d86c71c6638b411496cf1c3908a616584cb0322374c182873b054a386c1708e1f02b6095c114473b8322374c7f6875a8d4b218c70c452f82c21aec71981911ba61b1c7168fed2a06132c03380c5033214bc70e92791c36388c1fc83ef1c32389441881f51e423afc70f936920323a0a297c1911ba6132c1828e2307f20fbc70c8e2503ea1d9471584eb1c623ea43969097108108a668b8e310cce14ba0b0c6bb1c6608a470e865b02c238a233bcebf1c3115362fc915d1a6505861148e1d0a9a1aec7198305033201d42278453089238b47138677215a058470f8e310126106a0b0c19900ea42b470f81911ba601047168fed1c5e08a470e84d302c202740758561061a491c461808082c338b42698fed0322374c0cc8e2b02c233cc20586670be6180423c8e19105e093480c816d2bad15361148e1d0322374c0cc86bb0d8e0ccc7198e2d060a196c714807508a611247178e27008219dc85680eb1c3e153404e8cf307ea180470c467789de13a47188e2b012a106a2a6c1911ba6113c2298e2d1c5e3fb426988c306f61a9220dc4491c4e114c71781911ba628642a64379a122020a114c19906164c2411496cf2a0508a6a1d927f2421064633b83791c42383c2348e2d1fda064470c82291c2a394426781f302ee106c00796c8883705dc39d437988c6389c2348e2d0322386422b8e290836384471883791c5508a666e81911c3232f411481f703ea07c47188e251c2e15842b18e291c2238ac2758c9f0b3612441ce932c8453064470c8199045238840868e8d103e33043f78e331c6213ac4c2481f832238647458e2a8fdf115c26884631c4e1fbc7f68e290812207c21a4cc189da0c3c74442298cee08a42318e268fdf064470c85fd0c0239747184229899e064470c8fed08121fbc2a98e310bfa08a23f7c409032238642678fed1c5e1804114ce23032238640628197204e389421a83e3104a1efc114473b83e608121d5ce291c3a0eac70d8cc11c662a546938dd287570bdc0368fed09961fbc71984ed09e638ac7188095081e3f94062819903ee080470c8e150322374c729882710523f2c3be8085075605b439d4cc1863e38146ff4261863e38cc2768e2b09e638c4207809500da3fb4265825904c2386c70f82f51fca3a7c32fc20104063f3a2e8c5d109e2098e131829a8ba322640cc930882b3066427781590616226498441598a9e32f471085610cbe385492385d10ee63fe40ac4cbf9fda0c5c18883191c4a387c71981ff012623120acc29d05360d6c18b815903fe3892479c1751cc12266a1d81111c32045471688639c4620c61ad837306da38544798e248b2b03549398e1b0ef61fc43b987d5018a20c471288631c2a0dcc44c859503ea3862431c7730faa20c471280d524e6386c3bd87f11ff207fc9e6859581da03542ca82a11e423c3c70f83671fee3862418c0d524e6386c1b682a11e42093c1588e1e8ebb00fc076837b0106386415481111c411d6615382f7205e03140cc90190f92021421e816d248e1cee1ad816a876340bc28141519c4e0104153815d1c561df442187731ff215cc15382f7205e32f403a84491c4e1d646be8e191c62158470a92470fda38940a883b1202e48b439d932a876303240fc86471c2d054602087731fd61dd415382f7205e019c65f83130636387c71980931f8e))) (q (ReplayFast.packedGroup 6 0x6446e982a7054238720b0c07901da06446e980c503320a5c03f83670ced054e0a880091c2a38940c88dd30552054c70e835d121d054e80a81519c4a05440a98e1c82ab377c03c4153a04a002470a81ff00f203b406a81911ba6019c43687730f7205840a981551c42389c131829682c3002470a81ff00f206446e98e2d06ce045470c8e2107c60e220aac0091c2a07fc0c88dd300ce01e4076886d0ee6034406780c5197a13dc0a98e21022e388c1b4837502aa377c70d415584b239da0a9c0790322374c08886a48017002c4368ffd0ee60014040400b80f2002470a80ed0322374c049800b1c3e054ca0d8f611c4e1de4aeb415180120a1c3859358801301e407681911ba6019c06281990012044470c81511fce05840aa8ebf030223cc7118e2f1c3a0dbc2ab8e251c5207d4181943482c301e47a1800882b717f42e74155801201e40c88dd302aa01e400481151c5a056c71485571c5e158471881910ac9056e0a88fe7001249b4709415180f200240c88dd302a2055644c8e1c82a320e43b980790012044470c81151c5a03b40c88dd302a20a9470d8e2302aa38bc0c095d71c4e506c70f844905fa38a426790a7071e1f0a0aac0790012044470c81151c5a154c7d48e3082a301e400481111c32045471680ed0322374c0a88e2f0aae154c7148e31099e07dc042815b02da0c0c7118e991c4905460c080848013002471485611c62155c71781911ba638840a88e1d00f203b43ac883d02aa38b40aec4d10bf2140a0aac155001338840a88e1d05ee06446e982a700121dcc7f38feb02ba095c14a80150871057600487731fce38840a88e1d05ee06446e98079054e3fac0628e2d022e133c21a801505260d6c87a8e22801306446e98e2102a23874153807901da03140cc800902ba05aa004c1911ba638840a88e1d054e01e407680d1019e031465e835b0e160024718855b0aa638bc3ae8083010a386c02082851eb239dc713400985ee06446e982a700f2136c0ad81f71c320d9c699843d00123f8c3e7415b80f203b40c88dd300ce58cc12b815b1c590546062819902a234740b5415ba246000c699415182ca05b4710807901da03540c88dd31c46502470d82a90b2a58ea03cc2b7051a38b40b08e290322374c03c815b1c3a0a9c81782291c2a0804718854f1c5e491c042844902a108a61468e2d04520584714815b1c3a01e40c88dd30aae15847178e310bf21d6441e83b0856f0a34716822902c238a403a807902b6387417b81911ba60a9c81780c503320adc70f809b05c2389c020829721121dcc3bd8095001a3fac42e87f11c560a4c274835b246603ac712831506ba38cc7118e1528be05ac87a83b31d410b860b084491c510ade114807902b6387417b81911ba640bc0338093201a06446e9807902b63874153828d1c5a406414b8e2702c238a42238758852f0104699428d82c20552142c0c5033205b40b5836b1c4508a60b08e2904520a5c718807902b6387417b902f0322374c1538285051a1fb471281611c5201d426984cd1c6638ac04e913c852f01e40ad8e1d05ee40bc0c88dd3054e0a1414687ed1c4a058471480750332134426f84d71c5a38cc715831b20050a360b08e29051a38c4268844d1c590a360b0854f1c510a160b08e290ac238c426884df213e38b213fc35b018a06640b6814f1d45095e32d909e82c30584716807902b6387417b81911ba60a9c817875b213d0586219807902b6387417b81911ba60a9c8178199152a0eac2678e3302c2387c04d831501d601c470a828511aa09820b0c15b1c3a06446e98079054e0bdc54a8e3308660eac12b81611c4a0c6c13f82851c2a459c04c8e1703fa38c43a0855329761d6433087d9056d0a1665e81f903e6385c70c86b727c909fe0ad8e1d0126133c0c88dd300f20bdc153902f04c3019c891416182b6387412b8093099e06446e9807905ee0a9c81780672246133c0c88dd300f2056c70e82f7054e058414987cf1fd61dcc30b80091fc505860ff8e1500f2056c70e82f7205e0d6c59a415b82b60c647198079050a38b41888e1f01260c5c71282f3205e06446e9827f1c360984269902f0322374ca1b816104b200e4141426180f2056c17983111c3e0a147168093052e38a4130828c852f06446e9841b02b30564718428d9c4e06446e980791c4640bc0ad83191c660c4470f827f1c360a1471684d300ce1024a1b83731c2a4ff465f428582b60c4470f83191c6601e481781911ba609fc70d8e23089e11941468e2884ff00fc15480830ef61fc419542618322374c1548e1b04b2489a0b0ce6b2111056e03980790322374c0cc815b1c5a400c71582611c520584131c2a919ad09860ad8229889e38b20b0c15b1c5a01cc0cc846f02c238c42728e5901d6387c35c8e330cce1ae4340892482c3135404a815b1c5a01e481781911ba61ae471982fb02c239e484441618322374c06281990cbe080c1008e251c2a0eec0b5877302bb05b4042415b82b638a403c831f0322374c0cc92731c3600fc1548d330ef61fc46f8829b04c24c220adc263033213c498440798322374c71080791d2e38b40ad8e1d061617420adce971c5a388403c8075033208a40ad84d3099a38cc715830f013a03aa0adce211c2638840b0815b1c3e0bf474b8e2d1fda06446e9806704fe024c80687c92652) (q (ReplayFast.packedGroup 6 0x18ccb1144e7a63e2e1a005c4e70015176e2be851f0bb61fb63a98e0a8f9b1d4c2dc956e8bbf0f6c99d45db8a3e2ef43a9896712d61f343658bb10ba617742ed85df173e2efc85485a9163a1a3ca6b47cd8d262ef42df85dd22862efa0b0c75502c11f169178f2107451f0e0fb81f5118d1e3e8c0848d034a03aa135c2c704d51dde26994a48ee33ae474a81751bf51d967d183608ebb0efc1a388d88eb71bfc81f4759878a16562ca954e8ca309d4328473b8bce59ea27fc4cf09fd1946438871f10f21ff432847378d1e09dc43a87f50ca34c6c32840c5818a1bc4b0b418580d2019c0c246f98b5a536a35bcf8515e5197e87986828c8f197c0f481cb285a07b432393d326ea15fc6f446a5899e492233bc1f3044d191e18d82170cbe07a40e5942d0c8e07b40e3809927a63cb4b4980510d76045a32fc5b70b7650b2323c741042e0c6c279913d246602648a781e9257216dc814460d82fa44a22e8c17b1d25173eadb819d239516563a8840107fe56ec3a2427f89d609fa2b2c38d207114be3539440897b15bc236849989c21242239c49d0946421a21cce0320360dea21bc4d7248110ce69984cf26f1106e0f4805703cd0fce02e904087771d8c36a864e8763109cb0d43ab825a27821c9d0cf29760e8a1c7c68d0d12322a1c4c6a706eb1c1cb2f436b8d221a345a5428584ea0a141ac4367890e45421a8c64501890c4618883511bde0a9475b435185520a8c6f643119d5237ac1538ea685fb0b0417742e190ea1fd49818650856f1a1c94f42b197362b1458a943d17390a56aa49211077e04bc93f838a85271aac89b428d884e4fea143c6d51e6d0a16962865284c7098c37d86fd18d109fe209849884c71bf462b86fd0dfe2f742ee916507ba276c4ef86f90ee1095e27084bb0929094604e84eb24b108a670682291caa05fc6f2422982f205cc6ee4199950215d454341918eae47ba0b0c33707fd056674e835082ab0b5c85a835282a73d6ca77415181fa3cea068c2c10d05032e1b883f30e6e0f7a062c4870d0502fe38c8b7280f30384a68401189a2080c436400b86364972004c0ff22d1001e00380091c3a0bdc1828ffe8013002470c8007019601e406781911ba606640088e2505f240147108e2d10c6054a004c00700f204447078e20800f002403c80ed0322374c00380bf1c520344005815506ce134426980c51c6238cc70e854f0fda388ca658e248017054471081911ba60a9c0058e1c82ab06440a880790a46045a005c1511c4206446e9800b14990546003807901aa06644048e1281a3001c05f8e290192002470a807901da06446e9835b01a2044470c81750892389c7a795d681a3001c1ad80d11c3a05442688e31017e38a406480091c2a01e407681911ba6388415387cd0a9e491a0a8c0091c2a01e40c88dd31c5a0d9c08a8e19115a3882068c35b0192002470a807901da06446e9800b1c3603147168367022a38647108175269658ea062c0bf1c5206446e984d102b102fe0048e1500f2064426784dd09b638b41b38e33017e38c2005c25900f2035414d40078016001c70e80119a0601e406a829e800f06446e980071c36094403c80ed0016004406287731fd60a4c06887d502aa38841588e1f052a002470a8151073e41f40fc8e1681a3001c70d8251002203143b98feb0526002c03c80ed0322374c033827f02a221b2062c0071c3606446e9803f002201e40768082800f00440048e1500f203440c88dd3018a05840ba8e1906ce08a43b982971c4e001c3e78fcb1052095c04980951c3e5a8471542578322374c03c80091c2a05d470c8367248e03b49988e310a9e38a48908d32800f004403c80091c2a06446e9816102ea38641b382290ee6001c0058e2307e205b4149835b0725001e0c88dd3000e34ca114c00b0322374c0048e1502c2004403c80ed00ce3fac0a8886d04fe07e47e38cfa82c3004403c80ed02aa38840b083e10eee0044114416182aa3884008800b0012385403c81911ba605440b081f9040207cc70b8e311c320d9c11487730efa3fac42182571c522a54719910306b63f1c69a425780f2002470a81f31c320d9c1008e3103f2385c00880d1019e06446e980c5197a156412b86471c4d095e0308411006e157c7ac422980f203b40c880851ba505860aa8e21001238540c893b71ba50556008800b02a2002470a8079022238640f980ed0322374c03393b48023002c0048e1500f203b40c88dd300ce0a9c71081111c3205d40f9815110da1dcc00880051fad0546049809119f5004603c80ed032202046e9400b8012385403c80ed0322374c0338e2503fe004471081111c3205d40a88e1d06ba3bbc0058e1a82a3004471081511c4a054e0c88dd31f82386c01f8079001238540888e1902ea045471681ff01da019c7908e1f1d064064662401182a206446e9801105520a9c1148e1b04b23872008c07901da06446e980670012385471281ff02a640343e4900102aa38741ae825700224c9a0aac1510322374c0aa803f1c36096403c80d5054105560a880091c2a38940ff81911ba6019c03c80ed02a621b43b980d5018a06647f98ebf1c3250240aa8e1a82a7054471280091c2a01e406a80d1018a024c04a8003001a387c71581531c36096c9c08e27045205843b98feb04ae502470e425786ba0a4a114c07901aa) (ReplayFast.packedGroup 6 0x1cc0388e3711fa49142ee85bf12064ecc1d683b313230e04472465980e201bc4cf41b592aa2644038806f26ea491432c88fd036e06d40ef823d2726336a32cd2450b7e01c403786590d8617744c9899f847a06da4c9c07500e6009400c8149120639ec73988f70cb6450a4c8c5730b0215f447e96c10d8525560b6807100de009400c8149045215f49c1491180ea01cc0388609238523ae4aa8ed8843f268c10f807500e623ac70389111db23b044aac65b1dbd24464aa891092eb1d4c28f86ca91d726ac038821f00e623ac1d6838112ea1a4c37e8911133e0a3caae86332bd923ae349821f00ea01cc03888eb12ea0e0430489910e82470a4c8c9ab117a26ba475c21f12220a3c35d8e0726ad087e10f89af26b60e4246bd3950de2479a2a5c2a91bf9087e735807500e21b0c4d58991134e160410f85bf0b86264c29593c2843f26ac36186fb1322269c2b9870d116221ac45488470b5a1604475938d0e52235c07180df00ca231c7d689191ef20c1cb0c81f5043e1e2c2a585f11bd24d822a5c8eb13ea04ec2a58427133d264628a89910b5e13dc37d85751ef216fc2329244934f26ac73586fb0e52038c06f807500e201bc2369245273a10842df85f1133e268c8a188912a421a4c4d39395132139ae4d5807500de147c2be846d26ea10844cf89a32a424b744c84e61847e4a5a72ec6f51c2e396616383a89ca3017caff4739858247d41d386e90de60d1c10b87270e7246da1d0c3a10ded1d661e295a30eb138de0378071036938d693f944293bb54941aa86d90dbe2772718c7091c6138ce1ee819c8b9f173cadb83749c63050c717c3d5197d38b625088a29c574c048e0866e9af3469c6bc4e298132521a713c7210809389663185c318e9388ea6b871518ea194457f4205ad92003c1024e21811e025471b45998b3213aca7443858bfa0e1270fc4cd094213f482380a49c3b11d466248c9a15e232270dd5752911386602982590505385e2998531006d230e20988c29c2b134c281400b8e9e002a709c0d109da46da708c0590505091e12381169c1f191415f867e9c1b0b04176495f89da257a705c09b28a1140604890e0870b133407f83850a01381638a8a069bff3f246f8cacf04e609d45904def828a07926f6c055086137ae295856a9bbf12346ef4de78aee320a6f2c3492b411a1606e848d0b42168c89e86f10d09378e378867c9bbf16cc2ea85a09ba71d14add87469afb3d8c8844d4381260bd48064d3d95aa15d456d4d39a15e394a4a0c751128134d669a8c470d222d8269ac68f0d1a2d12206c40d16c21a2c6444d278e02170c7ce47658eca0f9a4ffc867102a08844ff8fa69a3b3b7478882a31e1127fe4ff86049a2f0eb41c441b3872206ca681c4ed092133ee17b81012d460a9c9b74cf387ce410c8194ced8d0e59f2673c7bd20024422005c7471ee2002c9494cdd9e52498217fc30305fe3be266dc0e126d5336623486ca99af1a9c887492583e224923c3c68d0f0d002e089800a918b080c462429586960a522e8c1f10ba1334e020843899a307cc83a41c181fe0702662c5a923d12b2e0188aca906f1c5441b4cc1893a34b2404c7571011098e2f98262997f1d348d74cbda5725af264fc0ef1bc531a619b82e898af00ecb35417382e63a1a5eec0731cb126162dc8984977f1c1cb4b4bbd811e38d25dbc0972d0d2ec63aa964897531a1c7c04b9f8e2a55025cec7551f0d2e4e2dd91cc970f13acaa84b738a56460259acfb127812c7604e964087d71c641f54af38d1a3d72565c01d1ebd2a5634396288e6b571439a4a658d1e5122334c5b90cd129362de962a94331a1ca8349e18b524a424edc5b723a526163ab931892cf01747d5492581e2089a479c2cf20a5231618390729187166c7ab4845862a19e48d6466582ee4122304c6ed285d176e3a995668b130c5c14f44e78b5e109c2ba968088e722ec8fb885908e61622011cbbd0bb62ea42ba8609075a008c33284e68c1318245df87070e9a008c5de85db17521d1c5db85bf0bce1bf45cf85a7108918262ed8ba90e5218244928967177a008c2ed8ba923c222c4435937e80472ef43328b870bb62ea41108a65124a008c4628023177e18242ed89671751008e01185db17522ec44928bbd118610842138b930a2a23ca011c74d176219945c385db17520884532821b0d1a1a3c5c98b1d241e02dc7a08147004641ac17848c38b5a230a4b5c6030b1213dc237818e918752c438940b5874202d491546658cca16fc2ed8ba911862efc4b3c5c323ca2e7a461d5db0ccb176c49288c30cc924962ed8ba90aea2ef2461c96b12ce26145de8bbf1186176c5d486fb124a0eb49d490350e1926163839697130a276c4efc3c52751276e38396970eaa0fc411896492291261619b875507fe4a1c11f95b6924b231c5df49218bd645b2487c33720d63a42479d38f0cc9235604480ab022d18262df8608918b2e1c5df88c7075a537c456c347115a41e2461c5db0b5a2ea2456d27f074518265de8bbf29662ec44568acb176e176c5d48bbf0aea176c5d48fad1f661a4c45488b110ea21aca1e8b1d290a4ea427b8608915b2efc5c393b3075a537c38583470746226693f953c90c708842bb937e90631d5c2dd920d0321209e2dd8f8c903f14a4959858b0276564a3c3c5b10f0d20262dd96b88fdf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b0e2ba903c8ceb1e1ca674669890e2d92304c0192c2e073c8f38487073e197c340913d0a3a02a49eb45e785824874068449f8cf60ea223dcd3908f511c64f88b6486231bd45b2422989e643ba10fc74d19ad06de00c8e1727ee00da0dac5b30bae1bc4375859d0cea038a0a7c6f7029b006487940e38bae4882070cd1707c901f61eb86b30e8901e6321959680eb02ac70640738bce5762038c3cb280901be0e38dee80530064a2a91cf057a385a013c3f51aed009600c80b723560cc419c85bd241e07ac714850b282a12042758122803300640128de8803300a401288db036a009c9f08027004a00640da807300e20fbc03793d30dd24192037c0270dc64f4a013c6c30b5a00a401288db124e242409f947e804b06d4012807d003200a40da807500e201bc361821f071a0fe40708581004e06c42ba85ad0ada04ec293876c804b092433440198032119401481b500e201bc012823b036e06c44938909071a04ec4868027275d009601489271212236c07186c300f215ec3958025122a009c81b40e38052249c0da875700f6090c4048395080616fc1d683cb276624aa013c6ff121900660148909005201f40da80e30032009c48e8283123e5214aae8693115254bca03892281c7241c286891c81bf1a3447b407d8052249a03dc7571ff5009638581b500ea01cc03880250ada1bd45288608804b05b4038806f004a00640a48df280cb16fc4044029805206d418889af0476255407081b500ea01c40378581036215b40ec86f51edd00a60328029135e0c442d286c3072a23f403d88f127e616f4477807d1206170c37d91f928f2127c7bc407d8a5206d41e592a70b7e3cfc1c488fa80cb00a44d780e102da01941ca407b8b6e0c42032c1b500e601c41a383bf071500a64d780e106221c942d287230d86038c039807100de01940148025003223840b6814926ca075488b85bd0b6e124406f8229131225b44e589e7027e37747398e551cfa01f403d828b051205340a78470845305b4071802909220064012814926ca086c114895312b226044ad422982da038c014849100e201bc00c8025029208a42b99365043601d44728f27115222c4423886b0c0a16fc2b8852704f12396038806f045215cc9b2821b12fa04fc8ed8e7d1cb6161c30248e1935e0c4439285a50e461b0c0da80e30052087c47088fd0aea16f42db88ef0922263c20083ad01be239479388a70ffe4d7cae040df836a038c06f93530be224424c7c8f10d8606d407180df0436445c4c088e513ea4d4c2f849818aea3c9c45488b1108e21ac9f792d30c15087e0da823b043d25ce1518ca4862326bc36181b50622086c4b9898f26b657644c485bf12321bf44c0498f836a086c36180e301be269c2df85f1039655244c48b5d131d269e10d86c323ca27d44c4898f12fa1bec4d1c5c3123125ce4d181b5062208ec10d89af0d8625cc47e89030dfe576c48c497393460c4410d89af0d8606d44d386ff123216fc8f295d913da40dc4b949a7836a08ec10d8a2d0b5a15dc3a883c50e0e1cac4d3874713ce395c2df81bb24e9268e0da83110476086c4d786c319b626ac2d68577143a47944f389a311f128763818729036a1b0c07180df0b7e17c450e81cb075a3c6c1d249ab935e0c444d5870304361b0c2df8918935726bc3618311043606d411d8cdb0af63d14458886b11f222a4423807500e247942d689ab0a4e151409f895a99b71c0c47e89190b7e170c8f288f096bb1bec48c49f5836a01d4039807113e929461f8838a93eb244438591c307e24f8a4d5c0e10ae1269e0da823b11fa16b42bb875104361c1c39589e713560fd44d38746935701cc0378019004e0a0c6fb49a78b7e18144d1c867108e4ad44b6492f9eee1812188c1b5135e1b0c01280190622268c0a4839526ca23f447293f3125e566448149a3836a26bc4aa87510b024dd4393481f8b5a170c40f492f9e4e22a442981e7037627849b088f0862326bc0da831116ba2552188c1b5135e0c4423293751ece01e2188c019004a05241ad81b507c201c40378019004e1d541418311125e1c9c6718d2f1946412c67f4311836a1d54039806f066e52149d489a3134e0c443938693075a26ac0ab9420935f26bc28f85b90afa29424d3c07300de269c4fa8dd90546376a4fac2a5055239c24d7c1b504864a3a4d5c07300e201bc6f089ab1a020a9c64e49ab82ea05bc64d49a780e601bc7338dd7054e39a24d1c9df0369267e7f587730c2d23d6267843485ab0b5420b41b5836a0e6447a893326b625524c9c689207d23de38c95d08cd31d4c33488f693231c7c36a865492ab038403a80710b024daca1f40bb8176020247bc5830a3e2942273c68d09cd23d61c881b48c931a34319954c836b06d44b681b512aa192447046598b52207a324c6490d86160c32c4649836a255432481b512aa23842ba85ad00ea01c42c0943f1c6e16fc09d92ca8c93086c470821f80e201bc2c081b6836b255410f807100de06d409d89931d02038436188fd27e619242df88f50dfa23da47ac5ad1ef21c3445488a71162211c4298f2910d62644481872b11e21c6429493ef23521084254896b11dd19262d6807500e224442b888e50a4e14ac37f83411e4e23c44548719094e223c450864911e9264e09d857d132526460398071118e515c1d689909327) (ReplayFast.packedGroup 6 0x138a7d9c7071f653c562d98f1480171c1c0054029a5c600a22e5c5750b9538560808e1491e703bc47942878d9a0a1a0adc4d102b53fde07f8ff69fe303fc7f846a581ee1a92413c757104d2b2e2db91fa806700cc5654eef8e9e3bba710c0911c4125ae2d3896a84d3113c13450058b5a5392801c5ad23a13ffe07a90fa9fe7019c7f94ffd8e2a4a221d8c68d0761153607d854c8eef0bec3bb422d81ee08b2271c0dd09c525b665e896c8f1f14ac3c742b78e2e0ada143c71b050d10f617b843c9d0b03f4742400983ee00220adc1f702b51f6e17a87da9ff716acb0e42418afa09027fbc4cf22753fc60fb96729fdb0a9c9bb4af38b622bca5b9d5a316e53f965f7850d1655225e7e8889727d53f8e01193a504953f8602f84308a6f18d444885370dc13f7e2d68c769f9f16b45f14bdf8b522f7a4b2c5ad12c93f2e12185bb2b2204a40f4495992b20e8a7e3c1cb26c25844018812b2745163e210858e9f8b16dc9b091fb043602c430285bf00513f069d588f921f227825fec71704962ff27ddc5ad174a3cb454941c581a607127dcc5b117213ece2be800a94d715d45354fb18aea2dd27d5d1c908053e8e17b96049f2715d45d24f8d8dfe1bf45f64f87aa6e31ca7c2c1cd1f0a168437a95429f0b07342d14f81872a2efc2e780d3047e26221bac74d2cf229441ba4f798b5a305221fc43f09e906761ec819c9bc31d046f04a6b8af229aa7bbc5ad0b6230ea7b8c57915412a962bc8aa49edf15d463e4f6d8aea2f9276cc5791db13d7e2d685b117193d762d685b117993d6e2d68be697d715d45f54f15846e3c527a7cf4f16521a1c5954f4f8d161a3c5f74f4580ba00da5fec7150e2e2ff225ad5d509693d0e348924a92930cdc4a44f35963a52ea797c6fb0e611b5e36b85429c3b04fc70e41519e4e22cc40c90e509be541495d81f702a13cb637f8341027e15e496644018486050a0d3c5a917b506860d081a708013c762d685a916913c6e05784c49e2f016402e81ec87b70f6c35796569d0345e4a8d8e80825b04b49d34f158bb218aa788c5811f893c3eaf881229ddf1c241ee85e30e8d3b7e09d8e8c9dbb1a4cb2b4e8d9d1a4eb276cc5751525274634689d09d9f0b04ab24ebf8b661c9a75bc51f2d693aa693f927305d13a8e12492149d43241ca9941c5846216dc0e2841b2431069629581a495cb16b42d88ae4958b2ad456241b981a6035c2f841b183620dbc0dc4e9f8a1e148c07548d593e203ac49188d4832b06b40ca83869d3b0f441e980ea9c230ba470882ec9d3714440754e99ab06008a74bc6fb0b4e170c7bc4e938b625792747c21701d53a36ac493609d174a9c279944080e30e34038400b8bba002a740c5d32af539fe1df840080171d3c0054583871a160c4184e7d87aa4eb273dc4f30769386e1e58e1a9cf316b4af24e778e2a3eea738c7150e2e322a735c3c901d52896a7b8a25257537ae2e98dea9cd31d4c28c85b90c5d24fe343893e9cc7123c33e4e5d816e16f40f44e5b8b864dea72ac7570486100a725c5b129ad20c612192b910622022032c0652765163e2de858e9c6f0cec7c949038e0e1d344814e2b8e0e46e2714c3ad2641386e384838d0b29385e43988852bcd002e00587429c17070c5ae45ed8bda03aa703c75107ea34e26f9cdf31bfb37f4250849d1c9537f678a84ab1c9937ce7278f1d094a3c5a3d5c26d0f5537beaab92c304da04ec3d5d20f0f5646aa6f4cf35004537961098570841f083cad34de18ea2178c48495b314a137761e295a3134e08c49d48f8a92130cec3a889089bb71b048744949878a568c3a895330b9f2efc2e74909920e29444a4469990121a642f189088d3316ec34c4dd98d26588a00cc0191cb9375e00c8e0a9ba70064714475980321d62005c019001535de00c8e1a92cf00644b34d398032374a342c0190d09345e00c8de48f1f00643c74831803220c22cac0190b2902d600c80b48cbf006432f4251803209421d5c0190755340600c93128d6f006435b429380320a4a2e7c0190b9d336e00c900299af006473b4bb180324e02194c019065109f600c827c84d300641344b9d803258fa1dac01907692b0600c8ac0848300641204b93803259ba5b9c0192b692d7600c942a963b0064adb44e38032138a528c019239528b600c95ba943b0064abc49f5803255da4f8c019261927b600c8b7293cf006473149cb803254ea4d7c01921190d0e00c83428a4b0064292434980320d224d5c0191639269e00c8bb0931f0064b0f498980324f124c0c019245525f600c95a492db00645ce495b80324bea4acc0192159255600c925a92a70064919492b8032493a493c01924bd248e00c90a8923f00648cc491d8032471248ac0191725244600c90ba921b006489e4909803242f2483c0191f0903ae00c80ea806f006401b49038d4e0b0403c874291fb190ca8446ed829a46da34cc0190e9e1a620dac6a70e9a43ac3a186ed0dd6167c1cf8a1a81c71a9c2eb80e3036a43ac3768a1b073e58522e5c5b1084e139c36786d10b964fea47dc78723bd19d62bc867491e309d431983412b0a5312477c5752375193632694d891cb006494c86a70e9a1b8c372804f197e1d0c50d94310d96085c189908a8b1f02dc9f581eb08de163a470c6a7216d236e19e876d820e07a203cd15100f2286a395c4751c55)) (q (ReplayFast.packedGroup 6 0x2f3a00bc0170092069c01183eb06821bfc7d7813b0e1e22a43fa88ab047a4d84568850d134a2d0c5a6954711ed0fae00b814287771c3c45488ab10ea0eea12ac875108e193c0a0c6db0a91005e02486ff0c7a1c3c45488b30fea206400b8def0045005e0d3893300921bfc38788a90fea237c00b8141004630fc2d685751392311437f870f116221ac1a0864d094e198a0a0c049002e30fc2ba86ff0e1e22a43fa88df07d5005e02486ff0e1e22a443a88ab002e31cc34684270b620eea00bc0490c7e1bfc38788a90fea237c011868d141228342ba96bf0e3616bc37f870f116221ac45488530fea1864961813d02823f1462c8529094e1ed421184a90946095400b953f233a1ecc87c463f8aea16bc02486ff0e1e22a43fa88df116221ac2738a0f0c7e46a220ec5b7039610721f5cc3f0b5a272437f870f116221ac1f586639f8a316231fcfc52c4918f60d389330092069c37f8c190aea1c3431e8c07016e400c2948663182118f637f8049183215d447d8c208b1f4eac9f7813b0b1d14f6091852b2ce901260d380490c7a012429e81a70dfe1c3c459881911521fd46f786e10a6e198c5d2863f17351b86343870f1152221c43a86351122403c9cf46638a562d944d587348a7b14f402481a70c7b14dc0a1453d8092069c37f85370a7a1c3c454863d182a303c31fc5290a7518f643a944b260101be05b85bd0e0e4e445df894b033a013c53789f1131e4bcc78b806f04b621a229ed2a50dfe06949928923235609b438788a910ea1fd49cf9557170914de2bf88ec8093012449981a68093012437f870f11521fd438b85752a6e1d6c7af853d258501260248142837b3a7c46a404993263c9c45487f5146a14dc3439537171e0d0430c92c3009204ec09e8687137e27044e1871d1e4e22c443588a910a6229c38b86ff1f8a30c429486e10c7a18fc331875f233a1ec47d281bc8a6f28d438b86ff0eb653747af8537187528d638b8a3494e716c46014a6fa552248c84980ea93271c5c37f8add1ef2264c6024a6dab7a2bc2535c5ad0b52315251ac6890b621d6a476c23d1cd1239e2d88b3e8bbb03ec040453b816e4012112c68929b9069e0d3853b044a15e453742258a76069c2b986ff146a29ec38788a711663ca440c8575152e177455492ef28ae086c2df82248bbb17748b283ad2d32086c11248dfa362008a29dc53b146a29b451a853b034e29ac4738fb3175229ca29dc1a711da28d40a186ff0e1e22a443a871711be1a2c3ad853b0b524c046368a8a91bf237c5278fb317522952395c4270e5529d63438689150523b637f81a70ae623b438788a71e5228d453b85bb25b629d40058a6929ee1a545314a75834e23b451a86ff0e1e22a43fa92c3116620646f78a7f0e2e29d45414a7f8a7e224253bca7714f315d452f4a778dfe1c3c459881911521fd438b92c31bde066453ac6890a7a1d6a476ca3514b20d0447686ff0e2e069c2ba8a7718da3ecc53a8a7f0a5240cc45488a10c6a29e251ac579034f069c51a8ad9178a29bc5818b2b16de008a581c1a7146a29bc38988a90fea008caf28e93027e16947ad8bdf17a63f8c1aa81cb016e0cfc901823303d128d60d38a351482008c37f870d11521fd434b901495a32c0ca778b5e946b069c37f870d11521fd4a5c80228d2f09d4aab41a78d2e069c51a8a6d1bb2295a0d3c1a70d2e2b425b7c7131166206445787d1064a413413882ad02f65352568cad10e2622a445788b310ea1fd43e8881916de2c3c9cf8b2916ee0c94826835902f60ab25b7cad7155e143455f4ad195a22dbc6ec8bc2834f1a5c6fe8b7116ee408caf28c6d034d2dc638988a9110e21d434386351bb2292c980826d08421e1c5b84dfd8e2622a4443887515ae1a1c31a8a4b260209b421088970f0e2b4a6ecc6350d0e09d45254b119eae048a512d43b2c121b2a4f3c2a71f4521a69c789e728291a5e34b8b110dfe1c3445988190e2e21a45648a2516323a64925904d0b4a16a410d8fc7173528965308397144a40945d24d9b809e4f4a512c6ff0e1a22c4435822110c654fc2df84f723ca048ca0a8b9b171e129c47c84ab093a2ed46cd8ebd1c9a1d3488b48698d2e2c4437f870d116620644538f2911521fd443481430ea6376428c8a2520424af47d94dd98dfe1c5caa28dd9235121a638b8def10d23764925868929722a0a6eccc6d097121a638b8fbb203a492a34bc2dd162214dc37f870d1152221c1cb86972036409437f870d1152221c34b8dfd1ebe21a46ec4dfd91f6296a6ecc8fb171921a637f870d115221d44438697260222c443588af11060884434860b0b7e18d48f281231bfa2e2c47c8b970e0e1d343a18dd9172137f6210849d1bfa468c75e80ab055e5464126501b91f62b0a588d01b0dfe1c3445488750fea2c4444386870c6a4e7c980826d0842225c56e90258afa51ac9e94add8c6a1a1c37f8add21ba2e0c2738b8095bb23ec56e4b1196222b7c59b94ef17092c469cf85c98b92164c1398b10964f16b4593502396ee29b473c8be298b3316463085cb186940865da94b9154140763449537150639e45c745378d0e3c9c45387170dfe0d0429b91a8a0371bfc38688a90fea29e4a5c8b849f6716ec7d945ed8bde17b234bc6870d2d4056a5c8a9c8d2f1a5c31a91e3201f09b4210889696e3225c5b844e381d2) (q (ReplayFast.packedGroup 6 0x21d4a1e87151f72189a273d033115221d437d8b130d1a23ec27385790b06291a3efc1c50fbe270c5da8b0716c631241388bb50b6227541c68d4b1e6223bc63b49d595423dc479247df838a275458c8b410b6257943aa87df149d27564ea94d70a6a12e24eac71d0d221d545c795e515061f7e1df85648f3f2c042e58aec8f0f2d6c2e58b4689cf139c2138d790cad1b5e962938484ab34f43ab8715206622a42dd86d70e6e280c56187870b62109c12a81570e4d1cde55985b1111d1b5e57385b11aed1b5621386568cb359f4a6b85b116250b86b348434838b19645fc81c5169a494c3cf836b0cae4814ac08f6f206622a429f82e086d715d46bc41c58cb22fe438688a90fea07145698ae51aee2af45839559159d0ac620192ab07fd09be0e589db26ba16fc37491a52765071632c826f0dae050c15881c506d50ac65fc870d115221d4254903d0e321b5415890dd18c90dae3aa8737072a0daa39bc7550476101420185890b6e1c9c4ea8d6f1b1e0a8c6ac46d78cb212a413794d68a973e3c7d441c58b6e54e40e244a99eee5a747af436b87fe162468e846b1bed09be5fc870d116221ac45487f50cb21c74aa389c30fbe12a4137854b043608fc118823b052619bca0c95e509ee182c5d2426f97f21c3445487f509521f7c4e19547038a0dac13744a98d1e379c346873686d7551438688b110d622a442387f506d64eac02584a91af21b5c5ef44a98e3a28d474b91f909524cfa0e2c33b0eaa07149ae890705261b94727454b8eaa100c1d6889f0d26506423284690b12152a39bc697162519665fc8c6d12660e540c883ad106215cc2dd82430e1a22a429085bf0a3e4cd2290c853108e21d49d986590562319439b8b50848f148404482469a7b376469e4e998636100a749c48d024538be48389af07fd229604c809d0b411e7e7bb8e2e8cdf2294337879e9c5f567438788a90fea3e4c71794ef29ae2c1a717c57516a52d363878575115235e450487f52b3a1b5eaab8ba484df4ee45fc870d1152211c5a6920b0dae09ba5a6c70d1152211c9f7836b0d1e2d320afc7091c5d04e61d6831f27d904de1a381c7028a057c09b81389c3f03d470f497f8d2625fa71ac70907aa38d4a7c4dfd9bfa22a438686cd250937f64238dfc9cc70e3411d84048ebb0e343ae4e4f891a19f2726c12325c1385e0d183949bb70f141c445e38eae24245fa85e31bb5382610880ea9bfb1b5c44747ab8aea1eaa6fcd27f2bf537be93f854a9bd71d5c75f4de78d1a1a3c5914dd98d1a1a3c5594d778df61c54819903f115234f4313868d156534f655c869115cd33167048ed698b3263c2644c45a1ee439c1764c21951e11d4543443f9d3e10fa60ccc4718c611d46444bfd890203aa498c2d9126256f25f3ce17273d1ace35986b101d52f7e5f188fb17992b4e5698ad6978b54d49b64b778d4e50625b8c2732a212b565f78be70b962f4a569cad50b962b4a324c4270c912dbe1e683cf16bf3a7ca424b4d91f62cf2132c29d1e42099450d4b43884e3102595c3431ea50dd618b8374964f13b43a14423854248bc211493b884e24ea58ec57718e92c0e33f86810c86124256ed1f503ae0bf256cc48b15a31ac433e4aa98e7a565c33e4a9b931e130a54bc51f2c952a26149867e93871f5c4e14a7794ee5aa253fc037091e197a2a6c54d01360534731803694f71b3ca88465d8c66197253bc6f12b5528d6b0c85c51f59283e346871e94131a343478b3e93db48dc34a952f11952726a9a91ec938731243488b62937f1c5438c8c6e86d70dac61849ab8d1a1a3c59849939512172c54d4987aa02480c4a2c213074924e61d196c507bd24760e585b70a62123c2d148ed81d2543246fc7152bf11d6e3ad8bf28fbf4adc4a289388cdf1a3c3ef466b8cde52fc33548d58dde1bd410b8de491875aa46bb47b5890a1a0a3d5c57915351b86551857718f5198e6f38aaa8913069424489ec8ae315ac22985708c9f2fe4387464d8b86331231fcb1d1f55122624480ea8c7b3c240bc8e948c53402484480ef1c9d153633f8681013a05322a5c54b26e637e41538ed48a973bf42a58ec8865b0bdc196453b81e23f6a29ccec11c8e0b4477c432d81f20a9c03fc32d20f601fa253c03d0076001a115c0f70455092ea638386834f1c2c2bf81651bd501be48e841a809321d444393012c0e19ba00bc24b00de16ec0d3823d002e01240118fe5016e14643e68f4d03d2230ca0a424b8092005c5e985b10092005c5f78049002e2f4c037868d0092005c12594eb17fa40fa037c01700922f9c7ad84a717a6005c02481a7130e008c7f2947f00de14ec09d94eb0dbe404c01244a7802e01245f385cb17dd0fae268854c8093069c1f58537034e005c1f580490afe08f429c85a50ba61d4c314442386321d12024c1a7002e0fac29b80490e2e4a2ca6b903f10e21b3c43c8fb317ae0a345f943eb88461c7400b83eb094e3f3c7d88b27203d129e1f584230e3a005c7e78635164e292a1f5c4230e3a0fac00b84a71f9e3ec4b3e8d3c894f1c4c454888710ea1c747e786351496128e80793008847005c38b84232b3a3ec434386511a79108e1f580170e2e1c4c45488b30fea223c40c86871e9e2f0c5f18b770a764abc36f813b0f560d4a1f5c0171eba005c02487170ec622ac387903d0dfa3db2024c6870d12) (ReplayFast.packedGroup 6 0x64429b887b07ea4bcc8d5839f04b60fcc141487b8a6e08ec0c8839502c114de0b9853703211cde39b8e0c8f0f50349d3950e8a6f02dc2de81e9066e4ea41cf92f28323064429b81428ebf503c33f82c7006d18fe0a396428c43188428686378af229e22d9c67f0cfa46545fe42298b7a121c9ca967b03963e14114453782e61d547bf96a9097208c411d823f072a0a4cb238e2e89731d547bf96a909720f041e1898f0a6e035c056833b022e262470b93f08a6f0f0cb5489af0526591a25cc5bd23ba1ba43aa82b1074a0cec0e184b88a4317f46bc44b98eaa3dfcb5482932c8e1ada254d2b904861d5c99a89850a1218fa244c47d289e0cbc1a141c5848616f405b81e904224ae45ce859b25e639541898b2a83234ae412181730b7a146473487cd0ae612a40e28713032222a20e2c4890bc237840e244a9816e4ea4323948483230b741218e690ae61d5c7bf87cd0a3216f4ab185370b7e090c1ca84a903220cec1d685b30a410d961b2832f09710e3e01a94a086cb090c4a04019839616dc8e7841b00310a2e51a8a1c851354040b5834f074905ce0b9894914e905ce3aa8a75066e29ec03282b104da0eb44878173071e1a8a0b9c6fb206622f49d988a9114e137c43a87f50ffe4e7c3c3802315aa21ec1a095c129ea561c79b865706ca0d8c14582890096046c31b869f112640043af817311f6271a487ca75066e1d541588065254a16ec1218f17121e02ac5418511135d2a0ea42890d266929ee53a92a5066e1d541588a7b15061aa44d74a83a54a521428789ae94f70b045bd48b5916a313253ac28100c9292e3478b7093ab1d544ea46db8d1e09dc799465984da1b6a05ac2c10cb257a48d983a70d7e02d2524c2c1127128d61638b7291af16fc46b46d98d1e143436c4831866e145441849d58b6a121c7cb86e70dca16748cb939504221aac149898f1e35242682b85b923e21ba437289928ce31a9c33885ce846f14644ea8b77046e0fd448449d58f9a14642dc86a716ee12242f08671066603aa4d3c2b901d525fe9cb897f25e9182624380d10bce1bc43044993858246cc709921f135d24ae55a901e916b172c63e4885a40a337443947b58e9a4a0a3cfc34d04d51d6ea6b875a8a93109c2a446dba36655fca0346cf875a2a321ddc68d084e0eec36786cd25411b66a3c8df125011b0e61d869116a517b62f695d88d472eb4342c5cb172d18aea6686cd0db23eba2d9c7570b6637ac342862b0dd2175449544898e9e2fd2017c02f091109ae322826a8d33190c56c46858eae3c52338c7551c6d196632187b48b0716a47be456581fe22d2273c6ad134d12e695c8698836f22940db43b181ae1a1205ac099016909262d883b08343209c0d0959080cb01941248e8b288214bc6ee92a6849301943a88249066e415c88382b1079e29445b742498492050c6ed8064849345c403241c5920e5062032c1c50b06019412484b9071f1e7c13a838f188631442ba86350d0e292a1c7c275071e139c31a939f14963cdc43986ff110a2fac29a9211077e0d1c15795e30ce2264c2bd947089cf172c64044b980ca0714aa98583189239c463b838f0d85071627381c48953395403d826f877e0e5211ac4b9207d06662d884a880cb08d40e28c690492019419b87552066229c79488a910ea1bec38a826f280e0ae49dc85650db61a8c4ea86590af606624eacc3515622b8a36dd3b909522a0481b8c2e8acb1d5482b833704764ea41d683c3117a1a4c74f86ca887f32dc6c782a91ab108d60e28e910162441c124806518d20cdc3aa9033114e3ca41379407057a0ae425c9295046a10fc87b8ed913aa19646189033114e3ca432c8af11152221c4238a3514920abc13c86db211e1592524d2b518c128d654595c71539275637d8c55206e2a4a21fd05704764ea41d683c3135e4ecc45e85bf0d2610fc4fa423589723e1c11a89d52bca29d24ead5e5153908d619b87550476398c9d48235179e0eb4ad88c3091df0344709849090f71a1c346887b15d108d682b83370eaa1a245f78c61272e56c434983ad0d9608d49d4487b8d2e2f4a33ac38d077e0582254c68d111d09262548bb5172e09242e58bac849312a45da8b970b06008c124867514d109261248bb490635214349893e849309243ab87df28ea109c44847df871a39fa3c3cafd0b962ba239bc2c10bce0e9caf484ed1c1512a60e284a9206622a443a88af066e160c0119301127e1a544774659a72e556c74b4583850e07122b2c6cb08ca37ba032cc69066e019472a83ad06260f249d98a6f0b7e144499a4235846a3a7a254c4a9171d139e2dd92b90486147c9d4949f220e2434a4244a9838a12a472540658b76090c63493a9250e0eb41cf8395237a0192254c68900460a1e19b940684ab0a1c53d903e838b09540e287df09ce12a42868b468953139c254850d0f0d12a64e184e71f921d5c28684270cae21ec42683bf095215942bc8a5489cf2b3c5908b97084e172c9738bad10f6213425485730af220c41c68a68895316c4213947711f509560e2903311521c543ef84e7140609542548d3d0e6d12a650184a90cb21a343aa95e5077e159452442558fbe07142738a0304aa16ecb4e82750cb21a348ee95e51a960e3452444e789ce160c81988a91ebe1c54313458389ce160c12a48ef884e2e422c1d0331152)))) (q (q (ReplayFast.packedGroup 6 0x50c5b3829517ee287c5dc8c850d1e19c46488715296e2a8c11d84b8880316b463d42958e160a521efc143275207548ee4295a4220abc0038c8f077e1d54584927f07be0e345dc8545052a4ea42018b67063e1a2c16c87e51f125a141ac4295800e10041a383bf2bc6484493f953107f255243858295057a5a143ef923f24ae075416591dd050633a464d8ce50072279a3efc1d305e1151613a8c8483db242409d8bb9190a1e6400391fd17ee319c1a085290b520d5c3fd884d0a8a15cc2898826838b2ee472a831f04861d5c2dd81ed241e027c5b38c850d1e1e6416f87e51f12555c1ac81c50fbe5a12403c9a519091dfe38a8fb48e0b1c143808bfe8e5b00f48af46b78b36565a21bc40b094a10dcb3080a28c8f1394747460f9eaa191a265c90d012e191a21dc0070285076e89c843b1e32196c7804007a422001c33c867b2d6e0a042978755058a0b1c15783472abe55241df866107c20d6c29a81c303b6132ca1884e909d61204270831f00ca4cd44df8b2b2b7e183c3bf86b71dee3bd43968eb48eff3aac7738ee50e5b17f45d58b590db631d235bc3070d6e225440583b9118a07d475946b7860e1a8434f872d1dda2ddc32d8eca8c1f49bc0ea8d4b23b9076e35b81d9847e03aa003c755068e557caa483bf0386001c3548ea10525001e90882c7068e2ddc1df87552a92071c29a96b7050214bc157955f0cc20f841ad867d0dca1bac7bf814d0e4e4f4c1c580650072076c0ec896d03aa2cac69a84cb0806001c7668ef11dd2391475a806b060602545c24007863e132c4df93b907c2001c4038ec31c7e3aac771806b060a03c43078ee703ee49a43bf8f332209183e30785611dca5ac4770480787c20c1c40383b9118a07d47598e391d5e183c2b08eb12d623ab2403c3070996201c407880d0f022044350869f0e5a37747628e3d1d963a9c9e7860f09423b1a6eec307099601ac32d8eeb012a377475985611d5937760fa879301fe03c43638e42800f39b47378e67000e397c183809500d62e160fa80f123152caeb2d8b2b2cb251b458f4345868a2aaa595cb052cb22d824ffd3d7165606e24c9c21712a5165e4d781cb1cc10d8638183612716227213cc5ad027e15dc4ff87f5108e09e21aac6950d0e221213cc3550dbe09e212fc2c100b30cdc6348e0d1c2250e41c7805904be0d347b9865f1c26264c2cb4a8d875a2a3470847ab874a46cca098122894f129c04046638f56198a4e5c9cb02d504d637b8f59026a2ec24c6c06d012a135480642a385ee0a8c9de4809a08e13fa2e4c127082a259a094c1ed03d204a402845938b92164c5c28271166d1f3680f8de88d8705cc00b45d7812e0274262457f8cb63fb2254ca090d8512261f9905e846f0f1439b41c5838a26342448bf11bba08dc5ff4489838a26945f841c5838a090c3ab85bd131a02dc0f484a90422242424444a98b7a090c05b8fcb241e071440489090afe1e1a0e2c4a9038a1f32254cbf11bba2ffc2eb84a89bc316b45f44ddd9bba16a45f08d7713493776596868f0e2a21c443c8bf7287a2b6a6ecc9af07490fa634383e92a2621c4210826d1116225a6bbd1fd0cd133767e88a9d0505320637483a88f9b090c3e64a3d8af215d451e4c2f8ab6158c7ac497f9152229c4298f2912fd2ff60798d4297eb133424e8fbe97df3fe47f384db2d8e4f625f5c04101025a8c07b8eba979f31245e783b3180924c6192893085d73c84a1d82ea8f8f03bc91c87c697bf5a3c5294bd39e06136c7854b9d8cf21ad25c7c91f05e12dde93f94c707452dce47c8fa127552dc61d693ac96df18ec7fd4b53931e13124b5c42112d52d3638a871918c9236e12c88da849314a41244b4188de197a593c5ad15fd2c869c79415084211bca604aef84ee58d2562c5ad0b522bba55ac2752a250f265628ab504e62c521c0c3c902d20e0258cc427147128ce5198a3104ea291a580c481031d2bf663d85af189519262d8864895c716b45d54ad98b5a306a569c68f15a52b5611d863e95a709dca884acf884e314a473c5ad11cd2b0e1a383d523652af65448293058a2ff433e4a3384ee28ca55bc1151d352ac68a084c4955b0afc0db4aa18a5a00da51ac2bd2b85261e1ee898e91b7435c93c86ca81cf1ba49e940e581ca039c35a46d98e9a1a9c9418cbf0e86085c4c743df877e510a0e4c5bb047a430200ec01d03920514ae6407d82e6005c2de807d016e383402783310d7e4e4c52486f3236d09ae027915680fb14540b9801700fa1d4c95e839105024f4c49986e90dca53ecab188e1130e24e46838f211ac609ac6ca835d161e2afc13b8aae84d723b41ef95431a0101f61358173002e01f4541848502e6006c00b828b0452188436c4485890a10b40c746d9850205cc1c887a70b123fa491d8df7146a1b645188aad1cf22ada135c173002e01f4541828102e6006c00b898913ea0a2c4c0858904d501f62de874d25064e448ea83890dca45ac50d807d073e236a3afc5bd0ebd2a762de80b329212a0e2de80b3291d29ee0e383a894f3121401b46698e7608a633486f104511d7e31f89850ebd28d678e850d281506de2db91f3036d2626242842d0c86107a3acc5bd0ea247543ac4985838e05140f3490f84a22c9a43dc5bd0a6f4a943a891d51ece1ba40c8c751078a2c9428d954f1cf61d120b9c1730b7a) (q (ReplayFast.packedGroup 6 0x3ae40768d63088a3c0c26e84591e120dec3b987751fce3a1443687811dfe07dc0f881f31e163a9474a82d9025e043c08980cf05be45dc3858377185e335a16fc12f019e158c2ad8435080e259a16cd0e31d810ade75c8dfb0ee205ec8858e72855b20e4a3142ab88424faa0e4c53505560d6c0e482cb0d7a29ac03e95be85570aac29b853485572b14adf85112b7214d424d81c9281609c438e8325056e1c3caae86d32a5a1fe43e887e705560ab416c82df265200ec3e342b7864a09c438e88a911661f8c3fa82b705bd14d60e48ae50a6a09c47af45359ebe0724288868b15ca4ee438e85351eba0d1c0e593ad07520eb415789308a6b0724288868b15ca0c949dc871d29de44ac3fc83ad0fce072cb2783a68a23144429a853783920b2c35e4535958a56fca0581c904e20b2c30c843b12c907260e495bf0f3229aa0e4c6e10392169429b81cb0b4a54e429a86e10392397473087ab0f9a0cbc15c92f28f9b094448894148f5716948d0453583921446aaa93b90a6a05cc7bb41c98dc21444aaa93b90f5639f49d69553075a4ecc2df91cf039245fa3d5c5112772555437085a5002e15160e585448a2316b428847998e3a1eaa288c6e10fa6144403e8de115b256fc3e98669039647fc5718c7f1cba04ec54a821b258609b43fa91ab102a258a288c6e10fa614443cc8ad88a231b8428887d28f57502cb3e8ac48a230d1c8a287df05720af43d5939129fe2c9402781c7131e14448d547ab8fbe0b0405b85a50f9a09b48d58339009e2ac409187ab2a8613ac4a947cd8e3a407c3e68bad1752008a3efc71d1fa20ea413681cb203e502a3e9cf790fa61f7c53581cb1cfa4eb472e8fdf075a086c67947df8fa629ac33480168fa716b463a479995c65554adf81cb23fe4eb472e813b075a086c1f388150fea0d6413a8b268e630f6c07546e19e3a239c35ec66902851a2e2d68a728a232a74434436385e20ba40588aac856f0d6419288190fa656f482682ad02f607d42d6913484530f3cb3c40e3869241da03dc1bb268d01d65dc8229056e324438a807b184e01d45b380e3055e321436d83251611038e03a8b67056e32440718c7b0a22319c2e1822906c61c54642868f04ee1a2c45c871f0d2621443fe868106a611bc97b468b8e2a1a3c13b871f0d7a237a03ac2b71922038c63d851118ce170c1b1807b184e287c1608c85161209d47cd8bf72a2e1a2c3548293124601d2345c363056e32440718c7b0a22319c2e1807b184e321458482751f362fdc1a391f5038e287c16085ff2a2e3a7cb0083ad04521c543768e0f15063844625831f0d1a3d1a338d42d170e1a02288c36300f616dc0e5851116ce151639c91e48a23321403d8c2701c608a415b8c910e2a0d8c3348c4b0d221c7c3fe82772ab214445b88bf684530d8c15b80e318f62bf42d3822918cd146ea1c86bf22822a7437643898c6a0fa21b1c0e30286323c15b8c910e2a31ec2d68c850d0e18d4a2688792d060fa462542b7990a2ee43a682b707120f545fb83631e824d746258c6712061a3447b8f2316cd0d8e5dc80e3056e0e241ea8bf706820f5c3538c7b0e9a16b403d8c27143e1b8c372872504f21d0c50d91b70cfa2a8c2758281073e2d9c3cc89f1192a079c3478f98856f0adc59280e318f61d345dc8a1f191e050c38b86870df22a8c1b186e3009e146c13e84b181ae06f21b1c0e3191e1a1c63d874d0b5a1c5c3b1884910e220d47a0935d1896508c63384b127de14a42fc8f3e856f038c63d874d0b5a1ba47a08c4b28461a340e28c8f26ba1c5c633958d0a523cfc8fb8475106a57aa0e2c6f307120e6c50d40e39772038c0e2836318cd0a5615e82c7134907161d6807b184e266c9d686f517ee30ac1d98c9081c70d8c633829500f6309c0e282b716ce34d464282770a221c5438b8c9101c6323a288c4170e3e086c3fe944726c10d8e38c829506c513b620b8f470e3e086c18f87fd241e520c8d54363838a2d9c64289330d1e1e64b4293ba852b0a542d48c66852b0adc14a8c4a856f07148fe8806852b16ac6368c6683933424a2a41c580f6309c0e483ad038a1a4c14a8c9107662fdcb008347191e0e8c1c982af09da0d8c62585b1056e32121b1c51128290a5696781c9838a072418d8753143e039c9e9804f190a0a5464887150a8a276c633851f0b520d8a2a2c4f3121a01d41c943638b761d4c03d8c27143e527c680821b0d52105c3438c8e852b1d045928914839316ec0e2875300f61ae40e4904f073236520e2cd9b12e901ee0e28755052a2fdc2a283c519221c0c1e183c1075a0cdc5dc8341143e19c4349807b02da24cc63d873111962334429880306c643f44f081bd18ce54ac279917e80f719c40e287550a8a0f146488337052a287c1ca9685250e01ec10d823f18f61b845b9890d13b6319a338c1c50a8a0f0c1e08a1f16bd15160e2829502c20e540e2823b2751100615c82ec86af263c5418868841f263ca0a41cf839e29fa0f6c35710fa1fec32a8141909a05020e2cbb9080216ec3ab8b67143e151464286710ff21f9c40381ed2b223dfc04f80ad14ca0714157820f151119c664282952ab22fda2a2cb67052a2fdc6428f2308022d9c625869118da23dc63344b98d221d8a200cc8516ce2ee42008c4b0d222bf414a8bf70f32508caac87f90ffa21e44c844018802) (ReplayFast.packedGroup 6 0x2bc2298f02815f034c06a80d7021e3c1c78585fd1d72247c72385f91e1202bc127c4ab025f117c780411385960b4c1678ec11df2018482f40af815e3c1406980d501ae043c78385fd1d72247c723808f021637ec03381111df6134408982cb05a60b3c7608ef9108a46b4786866105f61ddca2d85c722362102089c0d301aa035c0878f070bfa3ae448f8e47021637ec26880ed2da2228a057c10f1e0e17f475c81111df6034c06a80d7123e391c0858dfb09a2103c05796af1c5902be0878f07094203b406a82cb05a60b3c7608ef9235a19848694015821e3c1c78584d1052e3c0c0578e4707263ae408581111bf63bec01d80111e0a128428b8e1f06424d02008c10b1bf600ec0888efb0022043c78384d101da005427e9341107637dc3c088a305960b3c089401582223bec0858dfb011e01b40878f0709a203b406b80d3019e358c24d84ab070a4c5c7808ef908264cf417a84930cc200543ec900720da40643c69331193e102c0fe8e9502da0184752812f1395005616782f500da0acc90d824f002a3b045d893fd17fa07f41008ea5025e3a521c9c08f00da043c78385650022043c78384d106fa37ec0868efb05ea3be426c883d1076402c3c083931ca63c121c9c10f1e0e03b406a8679070a4f1c76091ad0596029a1c2c49b0956257c2098f0086fb07dc0878f0709a203b406b837d107a217c27e849b094212ac7828f010a0a4cf21bec0770436043c783900b2032327c0b6877102f639cc0938e6502b74e9c78040119e1a004477d81111d7201b40878f0706fa3ea441e8839070a217434e815a870b402c68c437d9d72023c08785651e0d0046047806d021e3c1c26880ed01ae034c6b1831f05f638542b2883d107620e475c90190f0221b400885010216102c1008eff1d4a37ec28b8e950076327c782812f014605b424d84ab02d63c041be96771eb22ec2057c2971e0601b4785810f1e0e041c0828efb1d7202bc7828095070a3c3417d8564870b3c1420781051d72041c77d81031bf601b40878f071e161a4c1c283931e010e16268804117ea12749a0883d10760e14154881d105a0bd42158be719810e4e782840f020a3ae40fb81071df601b40878f0709a203b41c98ef927fa350a1c9c05b1e0a041c081810f1e0e0e4c830840b9bf637dc6e88ec08727103c0878f0709a24de2057c1051d7207dc0838efb00da043c78384d101da02bc3b9877d20323f9c4218d43072613f470a8ef9080e126c4af8f0c815f043c78384d101da02bc2814393821e3c1c2688434815f041475c806d021e3c1c268883d1072402c0579433001102be0838efb01ae358c17c82fb05ea3bfc7868ef90cf202bc249932d0e7e0e4a057c1071df60bd477c82fb1e1a040c6fd810f015e3c1a14bc10f1e0e3c2c268853708163c1420c868b1c8e040c0838dfb1df60bec17a84d91e1a3be441e895f203202be05784bf108a3c046fb82968d173c2c0878f0709a21a2c3c4884309b11a2e785853708163c1420c80cf0d1637ec086810b1df63ae417d82f51e1a3be44af867909363da49e393cf0b6a3b04739967104b63d12345c40b1e0a043c78384d10dc23bec088868a8dc3106417d82f509b23c3477c883d12be406424d8c570642228a345c40b1e0a031c0878f0709a203b434587730efa217442187608d173ae401d80770d15102e0878f0709a21b8441e883b20322074416878108163bec0838111021a391c75c8dfb00761a2e64f837b0d15102e0878f0705f60bd42058e47226214d2205c1031bf6043c78384491e02010424e82970816330421582a917cd1b860878f0701da13f42508e47020e348c77d4537821e3c1c78584d1019a391c081810509b237ec75c810f1e0e03b429b81810d171dc42aec5571e1114de033883d107240640048003010113660878f0701da140a066c10f1e0e3c2c26880ed011e136474a80690402033226cc10f1e0e3c2c26880ed01ae035406784d91d72042c6fa8dfb1df6019c01d85171e0a106434585011d4a14dc66480828a6f37ec01d810f1e0e03b40678df70aba327c3ba87810a6e028a2aec12f1ac605b4a80870b0aae1574784896702fe39ca345c10f1e0e03b441c84fd0a6f12ac29ac4491e01145e6fd803b00ce3bec047810f1e0e134407684a11c3e13f416788391df214040088ea5073e3bfa26ccf0b03ee023c0878f0709a203b428b80cd90da033441c858509fa126c25084d88a2f019c288c4571bf513662b78f0485b3112478141db8ac23c0a089c8451df1043e08786b91e19043e0878dfb0212391c01d811301da136478481db1e160b6404082df8aa61dc216cc2d91e0613740ed8f0b022a3bec17d810f1bf6019c0848e47011e044c75c80ed0ee60b7c43681f11d490b6626c8f0903b6153c78541db89b23c2416c81151df61a4c0878dfb00ce042472381131d72137c0fb9339201640646fd8c9f0ee2155c0ed8f0289b3045477d82fb021e37ec03381091c8e00ec04781131d7203b41bd877309b23c2c26f81f710d9136608a810f0212391c0898eb91bf600ec1bd901900ce3bec16f8ea503e24ce426e8445889e3c0a16fc7750f021dcc08a8efb021e37ec03381091c8e023c0898eb905be3a1477f88f3073e3be216fc4dd09b23c0c782851726550b6608a8efb05f6043c6fd80670212391c01d808f0226))) (q (ReplayFast.packedGroup 6 0x4ac74a81db1e02173443287c1044e1dc40bb824e83b712ac3a591308317000c78581f7021e3c1c2fe821b0262391c076818b044e3fc41f18efb021a37ec3b88e031e12155c1be8f028317000c785810f0a963c1a098c10f1e0e000c78584d1002a03b40698107020a3bec75c85fd03ee01540958eff07c63fc43dc885d0b9904ae09881f706ee05ac2e6816d10ca1f041134055821e3c1c0018f0b020a3ae42fe81031bf603b474a87710cee1ef43dc901917de2fac29a8f02808f005437986ef0dea358c167812a8007043c78380551e02000c0238dfb2d461dcc3bc8fe71ff21efc7328f030a9e15847848e95055a442477f8ea52d4e07fc739818b03a23ae20c5c6012165011e00180551e02043c78380ed0206042c0238e471d723c0c2a785611e123a5430085990f0a1efc33b40038006042c75c80471e06153c2b08f0902ee3a52023c0551e02040c7238047021e3c1c2558e6510421e04282400382da01547808015021e3c1c6fd818b1e06133c0ed81310aa64564784837727fe3bfc0018e4683b70154780810f1e0e37ec0c58f0301ae034c06a8771123e391c25584188317153c2b0863c80ab043c7838055026b133c16c412b87423be202ac015021e3c1c09a80551e12153c2a98f031d2a04ac2308dfb26a23d8414b412b88c205b400a8dfb02e239cc09593a680ab04d400a857300aa37ec0ed81810c7a05fc75c83771faa39ca02ac573002a1bbc37a80cf00aa062c2b684111301062e0818e4700aa005437786f5021e3c1c0678377026215845b58f03031639cc02196b11e0a104c4c041db826a00540878f071bf6076c75c82b31d2a158478193510f7e44a40f882468567043c78381db1d720ab43d2884328c50ab614b801483b7005406b80d301aa247c7238c9f0ee63fe40ed8e95052f4424123c39d1d49076e00a8377026208e48ac4135802a1bcc37786f5021e3c1c06b80d5019e358c77f80031c8e076c75c810b12aa37ec77d82f9048e3c2414b81fb03fe3a9474a85611e060ab464f87731fce23d472984071e0a1adc09a849b08150ab60bf81d11ce50a5e6fd803b011e005407690891bee097491342479dfe033c06b80d503b63ae44aa8efb05f2000c723810b1bf600ec033808f002a03b42a785531e063a540ff82050f2a42240b888291bee39cc729825d02562ec478241db9dfe086c0ed8dfb021a01541fe8247049f1184784424783b637ec0868efb07c60be40fa80031c8e023c00a810f1e0e034c0678601048e05b40be81771ce63a542b0910b1e060d24036840705c1091e047853b1332091c47441db83ea000c723810f1e0e00ec0898f090c0203261bd87790f7e42ca001c10f1e0e03b40818107020a37ec77d8eb907c607d40898f090192000c0ed41138a9e0e4c78140c98c020604850837a802b043c78380150226391c0648f01049e358c26984cf099a3c347818f050ab2157c25f931c849f044c723824f1e120a5c6fd81051d7206040878f070c02457c0648f010226391c0828eb9052e37ec00a810f1e0e033c6b1803d007e39cc76082ad1e061a9474a85630ab61722156c0c90a69076e0338e85055903261278f09052e37ec0898e47020a3ae40c0810f1e0e18040838efb002a0acc5f587790efa1efc4218e151e1a1364064822b07c20f8c77f8741284a1e9a089c2971bf6093c7848015021e3c1c0898f01085618f49ff81da8857044c78084ad019e035c00a80d508563ae44aa8efb052e37ec0878f07193e57843b9877d05960b4c167881b10863b0477c9113235a3c34330867919823c12089c4ad019e035c00a80d508563ae44aa8efb052e37ec25781132bc112be25680cf01ae005406a842b1d72255414b8dfb049e3c240878f071ac618f40bf8e73024e158c2ad841512ce102a256c0cf01ae005406a842b1d72255477d82971bf6023c03385bf021e3c1c076849b094212b425784ab1e0a3c0420996272c8a1adc3308ea50dc23c3426982fb09fe327c3b9882b10da1a8434f81fb2c5913fe14b8dfb049e3c240678d6302da18f40bf8e7300be13fc093814c8dc3126c00a810f1e0e128478284ab1e02104cb138661019e035c06a842b1d72255477d8297070a3be417a82cf056a1f547ff94651bed13fe06980cf00be049c4e5442b852e37ec01d824f1e1200540878f070c020dec0c087750ef21e043df89251d4a1b8478084ff0936128421546e1852e37ec1278f0900760dec3ba87810b33043c8988f06852f040c723810f1e0e166478084ab052e3c0c1278f0902163ae4300801501da44c43c287890f7e210c27e80c9225205dc345c5611d29166614b853788963c0a14bc1031c8e042c75c824f1e1200540878f07019e358c14b8f0100aa14dc24d84a11e0a104c2cc96272c8a1adc2c28ea503e21a2c0df81190242053c2b18e948d171edc42181c08a6f043c78384cf02163ae41278f091fee20f441d900b0f024484282c1031c8e13fe07680a2852f042c75c81031c8e043c78384ab10463fda127c2971e06093c0978419821e3c1c076882309fd102e77d8ec1081641449e3424f8832391c087824f1e0d1406752842baca23c1220cc10f1e0e005414b8f03020637ec0828eb90727154c3528e948567040c6fd8f0301da01040408773021e3c1c7f38e64852f153c00ac10f1e0e3c2c00a85f91e12) (q (ReplayFast.packedGroup 6 0x3c04b5187790f7e3ae407f91631c8e075c75281f1044e17f40898f0a808b3ae408780451d29043e2238f0308c21a946fd40e39e0e038c7808461088e3c1c6fd80fb1e06000c0ee81d11c8e3a9401d8c9f0ee61dd43d687810146490c24d8f05274e011408c8e9503f22fbc0df964d1e15038e06690991bf5033600181dd22c6391a063c1d10ee644bc75240af80064d443528f611d72029e88480a583a23a9202bd1091d29009e84a8dfa8023103c26a9379193d000e6b1800102da000c75c80111e0e015c6fd80270c7a081c784817f1ce6147c12681df23b902863608efa80ef0b2c16982811d81015e00884691e0d009e00884651e0d00460138f03099e01b400880031d7205b400081dd03a607847398ea5023a015c6fd817102fe00f474a8f09040e01dc12680a103fa154c78540a19bf603ec0488d6307ee0fec77f8efb1fa60be477c900920c637da03bc01100063ae40ee8e7300ae37ec0bf8f0903c2358c31140578f420042013c01102da43dc00880031d72009c0ee8e72804f37ec0b8817f0aba3a52008c0111e02009c02b8dfb08be18f202bc01108c63c02015c4631bf5009e0018eb9040e0044780816d004e442c739802b0aae3c240bf8047889637ea015ce4700063ae4103816d004e442c7398043008e3c0c01596b11e0900ae0018eb9040e05b40008289040e05ac015830d07ea249c8b988ed0e0e1d3c48740279c8e0044780804700ae39cc02180f5011e000c75c816d1ac6118c6fd806702fe3c242ab85531e063c2c5e996b11e0a02742098077004e3bfc071820305fe01844368539247901de3858077073e510a03bc0031d7205b40f585bb22e6510a02bc0031d72011c0088f011c8e05b46b1846300ee015c04e8f051bf603d49218783201611247298f0280ef37ec01d841308223c14b588f0280af017c01380e2808f0044780816d08c637ec0238f0902fe39cca0680031d7205b40088f0108c637ec0238f0902fe39cc31e8fd50e16017c0938e470076112478196b11e0a02741a4812d013a017c6b1856712ce053c205849b2c4d015625084cd0029011e008812e808b049c9d3401581ea5b4405140119c8e000c75c816d1ac6005400880272b4500460018eb9002212ac07a96d12261005600a8dfb1df6391c02284ab0f0620bc41e88a3278e516c16582cf1d823c3477c825b108a0c541648f050cc234b2022cdfb02da402c80c8c571bee0114739805d029239cc093863d08a63994781404582fe05c47848e951cca155c78140159c8e11ac22b8f0927fe3c0a008c4d309a23c345168f0a800705b400080031bf6004474a816f212a39ca008c0031bf600042358f0902fa022c7394009a1ee391a001c21b00ee06043b88f090aae000c03b821b0ee200444a2801100ee086c0c08f0905be05ec7398771024e05b4004960f1c8d00267528bd31e063c2c0fb80f70076049c048806700024e9c7809139086e208480580091e09004603b821b03023c2416f8bd31e1607dc0bd8e730ee203dc0b681d71c8e3c0c093803b00223c149d38f011ca612948c84011811e0834093806700024e9c78091391042402c004c781201a44c41798cdb1e0d000e1a380031c8e01dc10d81811e120b7c78581f702f639cc3b8812701ee05b488695010aae3c0c5e9815b1d4a3bfc01d808f1e16019c21b91391e0a402c741900d1df20c1c78f8f0c800701dc10d81811e120b7c78581f702f639cc3b8812701ee019c0018213041a3a942ab8bd31e06024477f8057012e358c0f1800904ce00dc20384352016403417c83071df61afc78640099e063be47e98e8300264ff2001c16d068e0ada000c0011c8e041c77d80031e16004475c810f1e0e17f426880091a1a1f02004c0011c8e01540838efb0206000c78580111d7207dc0878f070bfa005407680d31fe2089c1f1816d1dfe0ddc15b400180063c2c0088eb903ee043c78385fd09a203b4047804709fa20ec41c883f0f021efc7f88227014605b40008045007600247608dfb21ce3bec19180a6808f043c78384ab1e0202840878f0701ae126c250933d1e0900460018f0b01ae034c06a891f0222391c77d80c71ce600443d880a5008e3a940fe90c2814b00443c180d301aa035c48f8e47021637ec01d80a1021e3c1c07691751c5a02947808f0509364cf2008c0c71ce6034c06a80d7123e391c0858dfb00063c2c8059019193e05c40bf8e951e12155c78180af1ca60042063c0031e1600540e88ea503fa031c066825d0505033606980d501ae247c723808f021637ec01d81111df6043c78380031e1613440768df71d82315c31482d30eea0bec17a87811e1a3be471680a5070a3c12063c1111df6034c06a80d7123e391c0858dfb021e3c1c02e805f1bee3b047808c5705a641448ba40a18b0a043c78380031e16134407681311c8e04ac75c810b022237ec77d80c70bf202bc7848f03019a155c74a80a12ca605dc75240a18076019c04787b10f6640643c290c718ae0c84050417782223bec0858dfb008e074445f81711ce5033600180af1e063c2c0878f070bf23c2410085571d29031e0958eb90222042c0988e4700063c2c0bb80c7019a145c781801180223c120bbc0ed021e3c1c0018f0b09a21734430883f0a0504ae0988e47021e3c1c0018f0b09a2005407680d3043617f40fb818b1dfe) (ReplayFast.packedGroup 6 0x3dc04090191319010e022804280af1b1c35c8056808b011422c8f08808b004c0fb80271ce617ec052802b807a0322009c0091e0a009c7398f0b00563c2400984d51e0601146fd803d06f61dcc7fc85610231004e03c8f0d00be3bfc0fa802b1e123c2c0048f05012a009c7398001002637ec01e80f706f603343bc82f905fe1efc77d8dd70142031c723860105c63c1c29f84c11e01004e03c8f0d00be3bfc071806901de0be477d86c7004e39cc78580791e1a000402f8eff01c601a407782ff1bae085474a802b1e12000c78386010a7e004c29b8f0080d33c2c0368f0300d21a2a071c0ff01fa038a077c0791e1a017c77f802b1e1207d40048f05012a21b43dc80030f4644a4071cefb0d823c1a050c1f5000600543d180a0819b019c066407980be3bfc18381f500563c240048f05012a009c73980791bf6019c01e80f7019b3f0c1bd407980f23c0402f8eff060e00ac784844b1e0601b4066845d1e0d03360fa80091e0a0254001911e80f300ac02a405f80563c240138e7301c6017c05280271ce600f478582170002017c27289531df200ac784837b0eea1e0403c8e4711e61b1c77d40798ee61f5410b800109ca254c77c8009012e1304486864705964bb417982b480bf00ac78480271ce6000c7838601008a1cb46fd404580563c240138e7308c6038a015cf0b0a9e3c0c0048f05004e39cc2a98e53019a3a52004c0791e0e002475c805f1e0201140138e730056153c2a98f031d2a133c89c80cd9ec64f7a015c0091d7201e478380ff00063c2c0fb85fd044e00ac3dc407988ca0112004c04508ca3c1c02f8f01008a000c01587732d4637ec0d580088057017c78080451fce3fe4732802b1e050026004804508ca005203bc4cf27b21e94414913880bf117c02240478a7e3c22022cf09004e39cc0228e470a7e426c7804045804e000404f80451d72011c00a8f0b00be3a941088cdb0b3613849f88495058a461c03c941280bf011475c80271ce60054784811d03e214fc0898f010f763d243d7914a808b3c2404e80271ce6000c03b8dfb193e0114752853f00be00540878f00808b01dc78480451e16009c739859b002a3d24071407780aa3c0422e801480ab3c24013853f1ce5011e0228f09000603c40fb85fb002a089c22e87bd1e02402c73a84511e0501166fd80ef1e12009c7398dfb007a000c02285551e0d01160138e731bf600f400180810ee63f9c22d8f011cea1112021cf09004e038c739402b8a9e03347854015804e39cc0908f0901c63c1c0138e730086005402a8f04802b00540908f091e0e009c7398043000600ac78585f909a2457c023402b802a04847848f0700563ae43008077008d00ae00a8411008e02740138e730086000c64f8045093615bc35b858500be3a9200ac1211e123c1c07a80271ce6010c04f80031e06133c00a849b09423c1404e841302563ae401586b72c8a3a942c2812d1bf6017c253412d882637b2015cf071e06133c78480031e1617e48af802a8257133c0138e73008600542508f05093603d40018601038220fc3df8227124a07dc75286b71e15048678380271ce6010c09084551e0604ac2308f008257133c255801482433c1c0018dfb22c604ba066c0271ce6000c2ab80cc80bf009c739811d0ee61dd43d68781037e00040fe81fb1e163bfc275895b124e017a08cd3df1d29044e0138e731e12044c29f8dfb08ba3c02089c0271ce607c43068f070a7e3c047a485850ba1043e2c28f4881c714fc78040cd9d0e3a52063c003042a082c74a86771d7102beb51908317e9029e04a84cd093a3d2a052c45d1bf501de0778003193e038c3bc93db1e15017e77c88f31df5004e0f9867700261ee202bcf0d05f63bea022cc9f01de4582013c0270006011472384690d8e37ec77d8077117d01160138d632249009e78380271e120114780805f00ae180475c80a71d2a3c1c0228f01018e3c0c23180af1bf5015e0228f011e0e015c0668e95026a0292066c05f014f049c06640a580ae031c78180a703f20292063c0450a69029e78380031eca004c3b980a70bba37ea053d09900af011478080271e123c1c00180011d72015c225808b1e063a5426781f3002620e40e040139fce3fe421a8013202d015e6fd8f071d72029c78580451e02009c784800301c6391c0eb8ea503e244a43de9001018e015a071c0ff000600ec64f87750ef21e043df80a32486249424d8500818f37ec0538f0b004e3c24783800303ae3a940f891290f7e15849a88f02814f009c7848f070002029c74a808b1bf6038c0638eb881c7029c74a8127008a3c0402f80cd83120522063c54b1c05029e78380271e12000c10080c71bf603347fc80a7202e3ae40028438818f009c0a585bf008a031c78040a78006029a066c0fb09a217e485240c7889615a2022c0271e123c1c00080451e16031c75c80cd1d2a022c6698dfa819b03fc26885f9019a3a940908664819b075c0ed8e46818f029478380c71d2a000c884810f1ec23c0c3bc96a30a21031e000808b019a37ea022c0451d72426400080270842011475c80e31d2a3c1c0018dfb018e5a8a053cff9014d011621080270002011474a80e381162812022c1f31e0e009c784800322521eec3c091311c8e075c6738ea4804f1604783800101c60114013410f9afa3992022c003008a))))) (q (q (q (ReplayFast.packedGroup 6 0x1260248f0e84bb50dc17542558b621522129c34b0f21093e2758e9284975aa454442478b524be2113d5ad18b1084e3758aa883431d5c0d0420786d237e20fec579163907e62bb828d084e599a0e7c0fd039d07c6b3c84e6834b06948f285e5039601e41da41e3807e267c15141df802e4f4c16086e926ce29220e7c34129ee515c7028f7509be07dc9a441cd97ca31f41d98c1683834b045f441bf80862eac02f8173174905f614781be80bf07040b68bab008605f45d386fd174a017c00380230c6e1c3441888ae8383297c5d58043174a1d740b941bf82c21624000418b908e214c01340478392105a021cba71706011c5d68bab1776229c794804316ea53dca2b86930b7e05f400b82c12bd246dc5d288ed0de201f48e78b028087010c0c580230d0e2e920c5c04717562eec4598819175a2e0c0be818b117a0f94349831f058205f47078e108087011c5d58bbb116620644548887175a2e0c021802302fa0d1c5d286592b0d010e31d86950cda010c45e418bac0605f2023cbab0dfa072438788a9008e2e340c5815f00461c5c0d5c689111d062e5d5801704ca062a0c8c6892561011e5d586fd0e1e22a443a874d02fa25847a085bd016e2e9402782f10c6601f413683db0e12194c9cf842100461a9c65f86d9008e0f74240892282fb05f45d5418b96ea2b1c1c8805682fb2c5c0c58ba702fa2e920c5c68f1749017e5c68ba7084e017a0becd792b0d017e5d589610dfa18cc0be871b0d1e1a34387805f162e2e3445489d510ea211c5cc86532ada18dc1368529071a31a4450870b02ca49fc19f838682fb4c1c5d5417780ae01d20b8c331080105ae7a086e50b65056e74e8958826b0e64125413184ea2bd2097c6b30dd9012e13a8a42809302a4588404594ce2984022804b025e29a4523868f009204c40048254809704d4025821f14d104d60258a690092240a025c12d0095011653180230c6a1a1c53386c32aba22a445388871e5204d45348695008904d637e805f0092109c52d41318b62296a097c12f14cd012e5338a59009604c452d952314c504c64718609117a4ecc52e86930b8646dc52f86e525b904be81988a90e2a291c313812f14b602a42d48a5c825f291c2d88626825b001c0b9412b8e120d1c0c84121935e3a7400b411d98422a9a087c34701e903de30e86110fd903d6385953c815302a43a980f50d7902a607a80f70152043a08ccb0f157e2abc13b8ad6822737fc5838b6304e22ed2062cb2b1a9500265198008815316d42438a77018a0d441b386830d02073c0e686f10d560a4c4c7859d015227fa087c1cb190211da07bc5b501ee121c07a810f0e4e1ba49d182c30246550c5ab410f8b36048a07bc5b5021d03d607b85b501ea043e39386e716c903d639080f70b6a1d343a99539016e03d207bc0f708fe166c04e85b5016e3974105892323560fcc83540f78b6a2294304853c81eb16d47c293d7156210044c740f186220ea2077c2b906ad038e1368be6819b17948f240c985da031e1cf81e881771c4409440af844626eca9f40a5acf20ed2050c39500ad01e615c83c1074d01a6294897e80bf224401140558d262f9a024c05f11c601540348a630d26299c37e804880d30f6c3a686cb130e4cea024ca6700be1c3c454870911c601541ed86d9004638cc4c785bd0092298202ac05500bf299c03e8a6080af0a3c00040558d760c7c3a6805528824cec5338a59075a18dc9f6405587b61c2447185b90a323bbcae480eb0222574a025c3ad0766580452b404787b6595c1ee8a9a808b3cbc3368043875a485a013c5290b1d005605882ec80273c84a1d82e8802316dc2a24009949e29841388a3e80071bf4382400180063c042248000800701540088dfb000200247828003089a111c7838f0101f65a8c3be884325390046000844b004e39cc780804708aa000600084691bf6009c739800100123c1478180131d72000c6b180111ca6391c414877d1c0203e48b78efa8003004c75c80151c8e3c1c000804501f6010a022c0091e0a3c0c72988290efa004c75c80151c8e00040138e7300063804021d02d1bf500ae2798741297500060048f051e063a540158e53004e39cc08d80091e0a103c26a800300022084412882d1ec211e49ec91092d4e3c2c7528eff013224341cf92ec8057009c7398e9500123c1478184d5000600ac78380431e0201146fd804b227220944148f610efa02ec9ee4045804e39cc233804680873a540158f071e06010c72380a500123c14001801080873a540158f0700263ae46b191188057126c0138e73023600247828f03081e01b40098eb9012a000c00084a1093a391c780927703a63a940fc802b02023bec17182e71df23b047b28253224d00ae0fc80271ce6046c78180131d720024782802b0f3a40043d7898d037e0bcc2c38f0b0416247c2798f0d05f60c0477d82e31df100ae0fc80271ce6000c9ee40138026010c78385fd00123c140138e7300060114781802b1e0202bc6fd8455008d00ae0228f030086004c78385fd03ee009c739844708963c240158dfa808b010c0098f0703ee00247828003081e0114780845f1e1223d441287bf225101160048f05081e004c0218f070bfa03fc26b849d09fa20f480588f48087004c0fb80091e0a009c7398003008a3c0402580570086119c2268dfb1e06) (q (ReplayFast.packedGroup 6 0x28040fd89e90b4e1c64064894d13ee216445d8ac3144e09c63438a1083f70034064894d0022289c0fd8815110e08164a38a1083f7030c4c593ad075a39f451780c9129a07ec00689ad12de28047468fa7027623fc0a381c9005216fcb1840c992de280406489e9001a26b416580c31316024404a808f0126050c0af8a2f1252163419282712939032600689ad0596030c4c58a010d7a39f49d689cd145e0eb434885af0e2a3ce449440c392de2804064894d0392025404980c3144e51ec50840c3801a26b400889e9018628bc0aac9030e9a23947a040c9859628040a180c90b5e169c4e6866913d10326165814301220254064866913d20bec3f98851233903260488095139a1a4406489e90e3246d2064c2cb028600341ad808d0122025404985b7039603246958d211a4a123433c9195058e0e5c4f8801d08361532064c9cd09723e2417d40c38766024404a858d206256c203cc4bb1441003e8fa82c1069e0e9c1ec812e801b01e4007800d0b76090c3ab83c30782467c19b86e90192149405592fd0996506203cc079125103065328f230fc901e64a6800d1422003c2dd875704e6024404987270502351c1cf8d1a801f25bc00682432752003472a831f04861d5c0468091012a023c049894d125209c416b81550fc21b7c19f8851074a0e8c4cd81c3061227a455b864b0b2100360468091012a01e44f4820511fe467442a8f89001a386c4b7898b0476250449494ef129a0cd419785ec801b25bc04a809100f228044f4919d10b22344517835f040a23fc3ae898b0e061cbcad883ad10aa14a441b823b06c64ea40478091012a467442b87e7001e0034049894d0286299406086610c82224a060c0c301820244b1780be86c701e4048809513d24674517820511fe1d744c588550a5220dc3198a1086bf01e450089e90b7e170caec8a2e85f753bc4944205940201e44f4896f027e15dc8f54079840a16dc0398091012a050c0e580791cc2477458d86e91a52550c2758ac0840b24746bb8107839616dc0468091012a023c049875523ba276c3748d1f1a52330c2758dd912be041c084941883f702a44e6868d1421073e4ca89b1030e26720e6c22111f106d6589801117150496092952303f604940da807d116a151c0e4868d02e6172c5f281cd037e1c547a3871f1172105c3b78f29039d07ee09281b502e607ec2e58c1c83f70724092868d02e6109c9838b7f182d04960b981b500fa1b0c07081251816300c598857523c201a60088c010b8601a43798582824b0e1c0da807d01c207240928bd7189a557445487f5172e1a5c576412580fa0fd403e86c302e615d48f088a9114e22c44298f2910d604945e8897912f600445e5939713c23a5c47c8d270d3a07ec4da412597f21b0c2ba90e50d26383c8f088a71e52515c2e385bf116221acb0c83b32b6222cc40c87ff115e220c03e948b015e4aec10d8221063e0bec1b18c33136e26cc79d828f024a08141af43638b6e0d8c78b81b687eb2d1c59183b30aea231c2df85c323ca2cf21c3c1b500fa310c03e8bcd076626e44de8c3d2aba4ecc45e88b309be1a7440c83e519e603f40fb8fdd1e5a06fa0dac07d0d8606d410fc21f120506d603e80e1036a2c4c591861904ea2aca0dac5cb00fa038459f8b551412109c98340e183920384347850d037e535c0da8575207a1c64a348d77174506d6a6b868481c314340e480e0831f16f40c784c901660e1a070c3f70d1e40f438c86cd0e2e008c07088fb1716057c03e40e18d1e0fdc81e871700461b341fa873b01c223ec5c040e18d1e0fa41fb8713207a1c5c01185b711662064458886b036a16fc30184f70f6a0c7c07043f78aea0fa21fac17307d2143429780230e2e0fd438988a90392189a1fac57b00e201121f4c50d037d0f1e1e38e6a87bb0afc141402f9cc201e401743b5a0d20bc21c2c39100ea37cc575805717a90afe01a8645057e0e121c9c037130259fa1c3c09d14f10e1633f8d030d050d2e01f8432826b059c1a580310e1604d4b66437d946a050a1bdc06100a611b21bbc63314950da674f87b486cf0e542ca435782e63b621a8c44327922a842b643498462100a191cceb0e4d0c8687b909902510c4636b9558834b16dc0d291e50bca165a0f6c5b104ea1a3421381ec860343dc88882f085ff50e491f40f78c3e03da175c90d08050b9e7c395370d1a30fa170ca5101d61d1418686ca85bf1c7c88082d98ffa4c6a078c1cb01e10b269cf8022858718cc56942b7839221c215ad47d02760094136932e801716ec00542b3977e38cc39842ad8c661a5c13a92c6850b170c2c1414184ea0d6414281410ff50a8e2d385c32be5099e3439480804f290c013871d008a28fc1518a410c6a407c136800904ce291437d9033112222a42108887112e2c62133c027039216a413342a3804e16c42d481c9147247f451d4027947e23740138a390d1a0a8c2b98a43147a16ec00594d714890a8e5218027147e28e43468b191bf90a5e6ed8142804f0a5c51b8a43147e01f41518713116620644548853108e01142868a31004e4abc76f8a3a8547290c1518a3d02ae4b72151c573052e290c51f80450a1a28c42de83990c561a1c5208a3d25ba39a42ed8ceb03a21ce214bc297147e04b45214297947e269451f8a410c6a1c5c1f4428984da29ba133c1871475) (ReplayFast.packedGroup 6 0x3822025c3c50e920ca44a0404599ee326c0bc8cde801b00340498143009629f43aa804508de024c480808d034a0472046c3370b7a02dc8d584c7076a489a022c0c3055e02840498aa7008a009c54f91a304ea222443b808d24a1030e050804b14fa48441ca8c69066e4a1c70882ed03a63dca050c09302860036061813b153e012c53e82430b7602845438093154e109c006809f03d206ec0648a8f048e3e44ae540c9809629f405080c3281a024c2e991792a4e4cd2006c0c3014250347f08a9f150e109c09d804b14fa090c00685f30126011406480332c1e01440a48e3b1baa390401c82750459032654385b101262a9c3448a8f023a12d412340c3953e012c53e85bb0486079c0dd9591013e02845438093154e4d845478969023a03063448427138a572a050c04b14fa024c00695f7134a2a7a006c04b14fa0a04006813b014202dcac840a1814221cc4288a87001a04ec0258a7d01262a9c2dd824303ce4d840dd95cb151d00361368045001a55f4050400d809629f414085b904860032050ca9f01262a9c1369429150d024e02280a114a603045438a9f01262a642d7804b14fa376c0038aab14e21c5479184b88183024c0258a7d008a009c0508a531bb602a400389bf14e207240a9868f153d0286013804b14fa001c03a8a71072a05f2049c04b14fa001c0258a7d0eaa29c403a851f144a0284013404b808a03045538a9f01262a3c38c80c91532169c06183890095032606180c1012603245438519016e505423e8122819303045538a9f0c6a1a1c0498a8f11ee21dc14640c38126030c54380c1154e294c547963d153d030e54f89a501830304543807501861a3454f40c3812603045438a8f11ee21dc02280272a522a7a060c093151e0f842de8a9f01820b041408a5317be1a3c0618aab01920d1c07394fb25b9039e0498a8f0e3201141f08a990b4e0d149dd871f117604ec3fe88590fd256a2064c3e114e20e5c38183b31a96396c9e98a988187057c9c983971a950306480809514a601d40498a9f17be1a3c061867f1436030455583ad07660e8c1a38a7081872a3c37986e507524e449e981bb15320d1405f40c18d261a9c4428aaa812b16f49798fd1009e146a049c0932b8a2aaa049c3e10126294c05480450022012a049ca9f01521c5402283e1120209dc049835306b2555c19f813b14e202540e593611336212c56581051bbe3a7204ac04b0089024e0548a870d1a1ff48994091a61e0642047c18b1642219c8eb404b950e2a7c553804b15e50236210842729262a1a006c0b72b1d002e006800b1152030a014c1c70299002e046808f001600a4160826b25e500a604a809110a64674005802907c200444db408f81821f8c014808f0126032453292f11215032649b80950122214c8ce893d1aee002a060c8530122025406089c0811b20cc3f1800b012a023c04981070b6202344a1869105b612cc447831f09ee1c543da8a16811b02540488853233a002c01483e10022275a005c08d0192002c4e380e71152041e419810681cf039c00581210019039e04680c90016271c00685cb13f9002e0468187001a02344a3888900520f8400b88ab0e2615cc819888d10b20324048809500163a0407340c9811a003401483e1002e024404a80c9128e222444688ab10b240cc3878713030e002c8ce857904c6069c4824187812a024c0e4947a819300340c389fd039e1c4c06488a8839f15d40064187801a03244548121a066002c51540c990a6024404a80a901910236506808d001a061c44488ab0241061e04681870a8d030605480c0830f02540499495142d02362a3808d1152221c006802907c2005c04a8093141a18ec1ea8edd0ce50236061800c801700343898573011a002a090d033142d00a600680290185039e8ce89ee818755742a340298052039c0614107812a023c346920881cf1d54006808d012202540478093015216dc0e591dd1986276c08386e91a52347c275891d1336514c09082e5220d030e454888710a6003404880950186251c09680c9a33a278a061c091012a03068ce89d68053003401489a112ae030c00b8977018224d406488e11361030604780930181032600687290052077c061c957005226843a985bb001a023406180c91362280c49a872701ce1b9402794311c1a46cc0558e9c8193057c061c029134217cc0068091012a26a44a38889111a22ac42c9033233a073a014c0c3134200a44ab40c3818626a44d0939f2382251a061c99d001a268409280e1126a0d1c0af8011236626c44ca83ad295900a613a8912801b024404a800d0fc22144014919d13d100a60618187145e003438a87e7005202a44e68d352b190036014894d001a26b40478a1125e224a2014c0c30122023c06481cb0052330c9e94029801a03240088a27040a222c46780c3030e28bc4d6808d016202ac01485bf0baa1764a2b80eb13160ae42ff40c98192273404a808f13d227dc2d58857106a284434692068193030c0478093016e284406489e913ee215c4458947144e0b0466593d2819302dc04681cb1f0639747108bbd046611fc4d340c384e2289c50081fb13d2169c38c80c9129a27dc42c88bb0186262c0478093068e09cc51785c30582580450886710d1a392405b89cc84e328040fd89e90b4e1c644fb885904e222ea139c0c31316))) (q (ReplayFast.packedGroup 6 0x1b8c3748119001600345958ca31a8a352c033926f07de34bc1c58d4f03020c0c6ac85531ab609c4808400b809e05241408333063e29d424d800b194635148088d4b00ce1aec07d926f07de35746978d4f060a07c2005c04f029205f408c8113009e05f4004835b029215e4005816900020e041144169809e00242bc835b0666052437186e924de0fbc1c58169045234c46b786c70aa615f46b685211ae108a602780090af229d41f082a50452450c44f8203060650743e5880b077108a6152803f060a4ef43e78feb10521dcc39286c70bae241c9368d33088636f2005c04f14ea126c1998ca5195601ac93783ef0d8e1aec6508cad196a32ec07f87c30606002a0f8c1f50015046614083951956352c0008b2b0232002415281731e5a2b220bec04f03e20a040be96890676173c1998149063e1c942c08ea30d7608a403a8b2b1a8a40446ae8d590382196c30085f91aa634bc6ad844312a908a635d86c70e4a3a8c027828102da05cc114823f04760dac6a28d2f0c02024a11fcd6d0aea024a114c2811b92367c6ac8d6f196e373c07d84d307de04641528113007e0c1413983b71b5907c60be8149009e0c7c36381f084273294658865b197507c614083912daa00046ce8d4b0b022cac08c803f054a164ca3580a107d64d8c089417d8292013c37186e90dce05947db9079071a45ac186923b20b6552cb4985710e4a0f54ab081b88293013c0be814924fe15f402786e50d7619fc0a1417d86161b8c3739401021a007c0168f6b053e0cf40b288051e220f1a0a4c30b009e0a7c14d801f0062081c374842f029253848b588d8811f15dc047409181222782047c5c3011d05be3478aee825f170c097416b911e1c7c4658264825f14a47fe411f8e3e1ff444788cb10021c0431993f929ee4b0c1d98983082e1dfc08f869d0d3605bc1314029815602c4b0083471d3a47d40148e12823b0724447409585820252084c5290b8625ac9f740d7a7a60492063c5bd015a56bc0f44097869a3962007c097015602c400781c7038604ba052c0e91c1e0aec66e8b0281431c1c3a6811d014a1a9c3a18cbf042e4a644a580c70b6e072c49080eb01421ed4488810903d102862db80a10ed9031e025811d014a0554383894b0e9a1a9c3a18cbf042e4a6406b817d0b7a3d0436c816b015a1b9408880c7143505f602580d7024a0294383874d0d4e1d0c2df8cbf075a07247c6870f116222ac435817d0aea180c27b87b5063e4fb459b8c05181e1c6425c417d895230ec47b817c82ab00440aa41a1924607c208ec1a1023907c6876827c83430f54456411d80960e6471a40d7a5ae2384052c04b002d01ce478871b055901c68b88ddb0ea20f14ad187071c0e04740a1404b8ea208a40258073028601c43a880a50b7a1c9cb448759072a2b541e289890515029653a8073809601c40b980730ea20f1405289df043608ec11f835722921c1c3a385bf1bae072449789f301ae34e497940d7837e315461d8a931c3a31ca052c0730ea20294952840310f62d7435886990e8a084c3a440a580e208ec1ca823f0ea20ffc197830f00ca4aa42de80eb01ae1c9c35986e30dca1d0c2758ad080974ae412180a50342012c99a85e116ba2502025c0a503420d9412192b90ea2184c02540a580e229d40d080a5216d068612185bb25721d441e785e3069102963a8824304664ae41a193350bc21d0439e80eb06ce02b40d04071a54e01c41189441047e375ca7c407183e201c4a2083cb1d161d449568233014907c6038944107961d4453a85bd25b607c2187d29b0e0e381a119c30f1d3108061008232864b0a34327430996fa0a3c56642fb81520124091932d0e0e2e1a16dc3152a562e72132d4f728ae137c1d9834110321ff43b783e507ce555c7ba80fd03ee099216bc5ef1bca59e2168c01707090b3e5f08a0717410ace14688a9111e535c38c80e683db0ef440681ec851b0a3449982b30e261c3c37e903315490ace75b828d851a1c4c38786fd20663dba146c70f0dfa0f6c71981c929fa06fc63889f901c20acc74f8b5506721ed463c8ab515f5002e005914c84f7002c13d415180160542130c00b04c109ce0058ff284e3002c2b2426b80164222132c00b2691098e00593e684ab002c933423380163f5a116c00b0f15081600590c683f7002c80641ed80161e4a0efc00b1e75073e0058ff4834f109c13a868d03da1b7436f865529ce09520d2c3ad0561004ea1b801283232cccb068b48830f1a3c13b92c72aad048607381210322376c0af8265030d0646073812118c631acac58eb715ea1a1c0e486511741061e03a8af50722015c5f04121824206440c3891713b24a644ae8ced13c90646038817315e22f6c95f8b9b068222a43fa952d12922d2a0c3c7511f020f2c0f8944082fb31541f48b48824304840be812b002d05f60af826500fa0e440c34121824205f400b8281072209940c383c9024a352c9e9418797b6317c02b8af082fb057caa3817d2c4a317c37e823482fb24ac58a92d701c10486090812ba9f20d1c1ea8709113104864818016823b04ac158410791665572073cc6515ee2e8c13a8c6f2cfa5a74af2868f0d1a2a445a88c39016e24cc62e857529b21b7c80240c981920b441698d748193351c1678d4881870dccb0440a18bd62552049cc7115f20a3c5f1408d89ca) (q (ReplayFast.packedGroup 6 0x1c84365807f007a01b43b98ff901020a0446d82cb01f20114061805d20d5030e04e8441016e02ac25e951b0bd20a4a022c009008a33a467a8cfb19c90206002844100121c843658693007a16fc040810700563d5c71582db0185041e00487210d961a4c01e85bf0d4e19e4061c2e9165602f68a18112810300140ab844900fe00f43928ce319fe05e48848d1b2656075c264406d801202040b68179008a341417f817d02f5001600487210d961a4c2248453294e01fc01e84ef0e4a1b9426180c3000a436493f8319017a013434182e9107a1ad480c80a1165605ea002c1570012529c036883d20320014040808302da011417f81f0800b001402640c3807a16fc39281c918da2a5c59740bd8012112439086cb007a13bc37290d924fe0c6434180bd05d24c24a2280a11656355c8ad8d5080db0024a53806d05020b2c00280f9018600246c6929d1b1503e600480f8800b055c0048039000a01048358d871b6a359c6d98d0b19de077426682f702f2098c69d40c78012031c07ccd8713ce359a063c009294e04a4061c9e71ad64a746b6406d8012529c02681f101061dcc7fc806d0252031c94e80c31ada34440c08cd1065a0d6c87f8d9c818f07c4041877b0fe21dcc7f58ff91a1e35546b5817922121f6c3f58d291af60e7c6d4406d8012529c02681f101061dcc7f58d87192e36d46b38d511b66342c26682f713ce1fac0bc81cf05aa01b2061c009294e07c4041877d10861dcc7f58129253a35b46ab8d1105ee279c3f581e302f201b41659699165501fe2b0803d807a119437186e70ace113c01e406d81f201fa01ec0c31956030c0838c9d007a32dc2ab8cb100da32d465c84d1009e066c0638caf1cca402c1ca836f06e6052c65640c7807a030c22f8cb6818700f400487210d96529c063812b028200240ae84530892363c6e68d9f1b6e13441ca80c300820dbc6b781631b59057600486e30dce159c22f815d1b32365c6c18409008210cc15482a71a964364000415d80120e541b7837302ba36c46c38db91b4a359c26782f904060a9c130415d801201040ae8dc11b12369c6b484d102c7080c17c82a704d5057602080670012133c7328409201610cc0ae814b1b220a9c6b8415d801235941538d8482970024101825503f60be46b041418012529c6e48dcb1b3a155c6de84db08be0e546da836f06e644e46d58d6d20160952095c03d025616046e4412b8012031c0b2968902c6529c01e86e30dce16042b3946b025609a41228e2682573734268816d03260634a378cf70a06420c70041298012363465481331b15041e0a580c78dc61b9c2b84085801210fa01ec6e30dce15cc01e814b0ad5013e0048084807b0024027803d010b529c0808ca8809f3444027815719e9013e0938085274e013a042c18d1b39013e0048725247e583c6ce8d5709920bc41cc8065165500f601e8cb9193a13442fc815d107e1efc09581571936049c02793a72c1e32bc0ed8c98809f00240c681891c4d00f6027803d0bf2057441e883f20321f243df808502da5a8c9b48c9f1c02031c0838129033e063467e412999c2064c66f410783ee08aa063cd971a96333c140838f016e5192042c57300121b8c373856b0ace055c0428d83085e5a94093923f008205f46a5408580121c843658399072a030c1ad836f080602140948ce9087a3392042c1f1041a0faa01ec0090e421b2c6c88d15007a36841ca815701860d6c0b38cf91ae248fc0f18d5a807b02146d0816d00123644390818d071a33e4512803d065a35c2042c6e91b420e441b7837320f1013e00483e1009e364468a8da107320e440c9836f1a820f8c6d7404f87c21c8439285730c4a1b8c37385f90086057441e883f20321efc027812b010a05b40bf818103fa15e41cc96e31a6e1a34b48856703a231041268449018d02160e4808526d25a8c700835902821ff463a81072c7104ae64e8cab2d96064c0c68ca1193607dc306404f87c21c8439285730c4a17e402181c91c460f84004804f193a32acb658193194222dc1b796d4809f1c8439285730c4a17e402184d100121b2c37186e70a0620f480c822902da05fc2bc866307325b8c2b580c5024e04ac0278bbf0d5e48fc537412b82563f52114c1c92d4638044ee420d807a00ec01f8ce303ba331a0f8c1f1041a328c1538d44841b0aa44b941f1801232a46a482a51ac1052600482590291032600480c9199a331c1668cca82fb0aa44fd417b8012352407c8617010235140b681791a960e541b98cfe82eb055c6744115822a364a0b4ccaf1962328c3168ca4822b00246c38d891a9218b46b0404d822a32bc0268ca2829338441404129831a0bfa08cc42715d50456020803f1aa103fe6898d3f1b9235bc6d68dbf19ee0d7407f8303099e09ea086d0f70251013e6558d370e4a1c84027817b041a0c8c093961081f705b40bd817519be0bfc67f404f809e341a062c281018902ee2c0959a8117188476c404f995605d469b40098012043402787250dc61b9c363846308d6115c2b6808b085e065c3ee839909920fe405d400b9656338a004c14902fa002c0278725050253ecb658399165600242c980fb0222045469b8175030208846838d9f1af2154ca4f40fb8dca1b8c374833d247654741c1801680171ba419d800b2abe173a005c17d009e0a041998149063e) (ReplayFast.packedGroup 6 0x1b8c373857308ae3fbc005c00500121c9487b832105e2002a013c013000a009c0d4810b00121c9418090f708c60e6453a8469099100c600280890026065c0d780090e4206ccb4482ea804f00d401384f30026001400487250dc61ba4390860f080600c40cb81a3011206cc0f3959f0716084418c80ea806b11ac0024031800a1c94086402780260014392810d000a1b8c3738026805b068c67b4027832e4b52009c0050dc61b9c22b846b002615b4217812700a1004e00284631b2e11ac6cf84570e4a1b8c39086e70a7e4344191400580121c84002802d0026147c2be86cb08da0c6c5db8240802700b4013800500121c9437187210dce00c436584650ada004c1b796210729004e0048cab1b061b8c00286e700121c8436584650ada00b400980351b4601140004031807a00b410b80270e4a1b9c2798741005650b4877848f2c2e257c640402d8dd20e94013c02d007a009c2cd80310a3e145424c82572826008410f80788063009c016909b007a166c27582110132001400486e30e4211b42be94130f6a0b84427960a805b00f4013859b09d60024392802d05e20ed41c7943909222ec4505402d807a009c2cd84eb01321b94390802d2826147c1209563092d00b601e86e3042202640048eb712960da40a14027807a004c00285bf00121c84020803b006207c402680390d96529c34980830efa210c06382cb004e01b41bc804f1aa5009e0208039005a00ec009803103e2013400494a701061df442180c7007a084439086cb062a13cc349800508da247c165801303e200f42df85530b02009c02780fb1a5d00e601d8031009a004c0f88041007a026400280090dca148c28f808d0d720bcc33e81430596581408a4031805a00ec020803d0422004c0049063050241ac165803900ba00fc232803113ce5b7a01fc28120c600f400486e50e421b2c6eb811701a200f4002846d0aa6002439086cb09e61c9483184c70dc6004c374802b219e0e2c03882d0807700b422d872500d6004c0f88421005a0abc01e80090e42116c365869309e600ec03380a1219d00ee004872108b61b2c3498041002607c4002803d0b7e00ec6c48d691aa60bdc01f96050596013a01dc00908b600f4108802d0e421b2c6eb8041294e00ec056805a8077004c0f8806d06f200ec01f8cc680db004c0f880091b1635ac6aa8cd505ee00fc169960480b7002422d87b50cc200f4108802d0e421b2c6eb845f002607c4020872500b6074c218862f080e06e42c2806d1b860d2c6aa406d89aa11ea020c02d007a084404c80050dca32c465984d5081e0104330867d052603b42918cb521a6128424e8c99195e117c0eb96d68083004c157803d00121c9439080410842116c365869309e6433c050806703e201ae1c79063098a5192033cb0b14322c12020c005002632cc01e8725195e01040f88169197613cc35c90cf098632d4050849d15d501060028cb1001232a48318281193241ac16580f32312129402e8809193632d429f8465196d00c600481751b1d00b637486e5007a1a0c016802b074500b601e82110132001400980090e421b2c22d8523011a0c7401680a10bbe0f34b4d96d5072201040628d8300020b2c4f3402d80121c84365851f007a13942328013000a1b8c37385f10ada16140168035006235d46c08d5f008b13742bf403180121c84365845b002600c46d98d8b1b8e35ac153965c806b00146df8cf120ce3662018c0090e421b2c22d8013081e394c4108829105a1df47958d931b7635cc0208616805b004c0028cb11966329c65d82130cce49c2009c005007a011427285230a3e004c658802d006200d4108808d28262f742f883191966329c2c28cbb1192394a01ac0450a2a148c01e84e50dca01ac0368bdd0496549c01a8067053901b601e86e92a8501ae0168005002632c40048ca9008a147c01e84e50e4a32cc87784d5081e07bc10b820b086a32b4650900b05f203f44c640318e4a026404e80d921dd004e009802d80ce011429180050dc61c8437382d7084600b41ba8e9e8027019c02285150a3e148c01e84e5000a002439286e30e421b9c035856d042a2f745608317053a0524009801f006228845b580c902da0ac445f8391199d01ae232804480cf002493f814905d20114232851f000a1b8c373856d01760dcc6cf808b01890116002803d0b7e002439086cb21b21a4c86b8a2524fe0ba400f8035009e328c6ab8d491aa63b4c6a38d4b00ce133c17a837306da33fc6a781ff1a8608b4805849b086239946a84005807a16fc0048721000a113c3658693008a436493f8ca305d2013e59580a10179011600280090dd21c84022804f080603d4b6a404f800a114c65b844f196a011465086010e4a1c8431780091952329417b806b009e1b2c2248caf007a1ba4015807f285a32747bd844103e6029c659932b12be0ea2022c0090e42113c365803d09de1b94022831b00565aa44f880052d960fc46554045807a1b8c37490c9000a114c65b80090e425b541ff969507290016227803d00121c8436594a708a6112422080051b6e363c6e48041008a3564042817d02661dec6e287f1020e0cac0158f571afe38ac16d40458012363c390828111b60b2c4f38d6e800b002422484530e421b2c01e8005008a00e4026906b01860a02022c00502ae00242248453294e)))) (q (q (ReplayFast.packedGroup 6 0x3cc08a806b03920f9c20b881510262f144298f290152013c7ce800908de4ba2079cc7500ae1c545b0814301e6311c69a85af125903ce63a811700ae03cc1f388131e5254547ce40f38b7a01dc1a3870b00ae31d41f08a130436088454f81370c7e041c07981e7012e0eaa035c07718ea2ecc0e4821b022e015c1f08a13022a01ac0838e5c80d732246238bc50e6658c4368813b1e7e01aa08ac347021a47d401480090376383408a8f9e80ef31d45f8811700ee234c1108a9e80ef2fc40b6805718ea045c44e88d31196233410d87f510a6200c5d98983258643f409d95cf00d5015e1d98bf10e160eb41d98bf1068e0e940dd81c703864eb400483a300ae465463a81171426278405f885b00ee206469a840d01fe0fb4163898f153e086c0c7863f011a0a2a02bcc75022e02fc02b807787662fc41a38077178a046e002804e820f31d461185bd0376284c0e581c70386045c004811507ca0c7c0838b61016e05c48d58c59076a2ec45a94115902a204c4298f292a16226a083c183184503fe2f981fd01fe308c08a8c8d0286045c08341158e0e1d3413c8bb281ff00fc2f9811501fe323208ac1170e2a34d462385f303fa04542d685f303fa34d438a85b7246a019c61141178be616fc8f28e24822b0024089c5290b5a11ca083cc230442041c9bf410d839616dc1608011074e2dec1d889ae821717cc0e4808e820f32344378819184608841f3807716c2413458240ff801e050a06bc7470e8a01d42df869316dd01de1d683b32c022fc202bc18316c1003e007807716c1003e509800f158608dc03a825d17e20e4402b8b0480ef571400487190e0e2ecc16588e1038a01dc0af80ad0d4e523406b959717e234d445c867d00ea14a43189584800b001417d40fb800a0f7a07cc005209d02d600280b481e700140a740ed800a230a073c00526b9035e00288fc8193001468b40c7800a47c2062c005222d030e0028476817b001478940bb800a4c12059c005271102b60029390814f00141bf4099800a0fea046c0050829022600286f6810b3a74456408398da0022040c011001101fe37d86ff179101e601e812480ef1a9c9f4407196c656f4583406d91f2086c40f406ba6c20022033c00523b9016e002947280a3478410c404583960022020c0291c1900e616083a3127223b4016c31b1605009e38a802c80270014393400b80520bf2004c1210082317c0028013008a0b2c02093d318aa009c0098039001601046078bdb00120a44025c341076617d47968575255e3b44a8290e5118e04f411184df040101160028041002600e400593d3008a303c4e98bdb18aa0ecc0048c5f051e0a442ba8151118d01165cd8041800a004c06b800b800a0114020866100260d1c9e9804b0e3a1a1c00582fb009f02dc0b885bd068e45145a981c307a60e92025c00527a6012c62a87690025012e02080130e2a07241334045800a01043308476808300140208477000a010400993d3039201140708b9b2bca2a2c025804d875a22b2025c0050072004c9e980e1181e0a34459881914d901165a5800500264f4c5a485750b962cf402583ad0089012e00293d3068e4514009828d1152211c1d183a5232a0a540e381c3131e063c21085430a4e1c2c1d0814f0cf602cc96c4045800a16f401c8b3327a6451400986fb117a471c349821b032218fc3af8137029901060028013051a00e49e98041132e303c6088c0d012a172c0344041800a4f4c0e48013051a22a442387f510ea010402292a5012a0d1c01182fb05560ad2022c9d9012a3182020c013051a22a438a804500820afc00986fb05822a34b004045800a4f4c0098c6118aa0afc2ba82c12c0204e47084039808a004c0968038808b004c01c8173051a22a443a804b01ce1c5401f806504da4e7c020c199186900fe0029310807300140098039262229d201cc00513b2004c02580e723ba4c442d280390016318201cc00504be4772009cba118c604c400940358d1a1c5488082d9141d004e01c8121006a30dc631868d1742004c7028be08027048438a801318d6318c01a8af3186d004e0098039006a30dc631868d05820afc00396011c2255ac609401380722e8401a8c3718c61a345a78277007a004c5f0814302be26fc97586dd084e4402009cba118c62d3c13b8039006a30dc34695570ffa004a01ec00527a500e6002803527a652d201ac005006a1c544f593d32622318c01e8095169e1a3c5d08277007e07243b192eb10ee1b7432a84210072213c01d403f9742304c62d87290e2a00fa01ec03d18c500fe5f094a3059e0d047cd85f70fed00f64d28515271e5054216804880770d1c74e83a3074a0b140e180ea8073141c5804035800a4e440734031800a3d02016c11f02d5009e58a80e11735004eab981208017535c3448c3080130d041d986ff0eca0d84ae085fb0ede534a002c005001600243908cd880170014009800b0502014c141825b188a1b9c00483b50fba1b8c96a80050026002c14080530506096c62281a300120ed43ee81032536431470c86e30dd224341c5803080170014235800b02ae009c005968b0276004c00280091ab211a422b84631b9236fc6db8b2b05e20ba408190cb21ee1f7418a8d3f02da344c0f9811b00ee37344868ea901fd002e0138013006a002c00281af005900d60138013000a) (q (ReplayFast.packedGroup 6 0x7403c401f883a02ea00ec03d051a22a443a804b04da4e7c02180a1004a0074042801f00d2302a00fc025009609b414688a910ea0214050939f0fea007400f89cf172e31441a986d3005258043678e0c803f010c02581c904da007414688a910ea02149cf802505960d1c00f805f00460a140da401f868e007414688a910ea02149cf88b310321fd401295e506a64e6436f813b1d1a00245bc85bf0b862a0461f94e32c02160400f84570361012e01e80a10392009402594d700fa59f41dd8aec80fb0284351404b803a0094050828d00864aa4025807d0d0e1a342c282cb0116024c04381b50045024e00e8069980601a4603408b821a2ba2043c28d1166206476f94c280fb1a1c346810d18a1012e00e802525520a3445580090096037c343801d051a02841a3800b05ce0a146284043804a0194136801d004a0a344548043084e21d49cf812d05924e6409f86751509010e43a93870ca6195c319868d17210096021807d051a22a443a801d010e00941368515271e108483f4087803a010c03e828d1152021c09d8145028e4e641368fd10a2a0a544344087808601f414688a9108e00742de80b725b60d1c043813b273209b456e8fd123560ae404593471cba0f4c493820f044e11fc21082470011022e2de81c703961e1a043c3470b7a4b6c05b828d1152214c90781eb23fe06ec0e18009010e044404c815b049a46742848bd8810f070c0e380b725e60ed40774043807a00fc021801d010e01f414688a9002200242d385750315021e03e828d1152221c43a801d00460b2434386350945007600e806d807e29d200ec03d0392024c34680c3007a049414688a910a6211c070801d228a0294004806d167e16f405783d307a2263c541808b010e4eac09d9594815f451414688a9108e0d1c1d283a3038e070c8ca82c70116263cafe818e80db024c0528009007a04940618347051a038400e806d02be0a1452a406d81260294004803d024a030c14688b3103222c443587a91152214c423835b01c215ec05789ab02be16f40368b3a815f15ec8ec93212bba08840e6810105f224bc0c282030b8207b2052c03d024a007435e93ad141226ac714866e812700f4092828d1152038400e94d7111e1c640048e7d275a29545ad8e291675007600e85bb0b7a16dc0528008803b031c050801b0286024c05280090396007448e8097006e007c20d40a5824a0d1c14681c90142161415987d7050a2822049c125051a22a442980a1003635dc00485151506121414583d3010e025c01b8253026e1bc411c8abc810f06ec0e3839f16824672042c68d0da901ae5f68baf183e0994643405180121c6411a404b814200242d482b2806708244938b8e805b07245e1879b180a3d0c59b401f847600cc11e8125002e028411c822f0436007c2de89890a2a2fe42eb8a83052600b402883ad051500b600b8c1500d6246446b8008803f012c11d8033002e007c37986eb0c8a190c016407f8aea12a2016c23b006608f40928581002e02840e4822f0436006c39a80390f8a27d40048b4d2c26021c0358193005a110c271805106f6540c5e78df70eb61a4455c402d847a27c48ca802d0745007e00f823b006608f400b80a1047208bc00d89f1232a092a00fc23b0066005c0508239045e0374476801f0516122c149867c803f00cc0438021003e086c11e823b002e037411c80e90f1e0494004806b01d2005c05081c907220a8447782812a0637dc56b8b071a7a2e7a025c23b006608f40928017014208e4117821b0dea14ac296800900d601fc02883ad0036480c14583a3232a374c04383910502540c79080011bee024c1818ad71592012c583407f824a005c37a8ecf043614ac004805100d7028403f8c1513463092028c12501420f9c40b88ab00a25a64ace4033806615d40354033810a08f40b280a1039208ec10d80cd001214a405285bf006502961a3828d1166206445488530b162de40dd8c1d237e4d1a042c23b014208e400d808480d7086c11e823b051a22cc40c88b110d60d6c05081c90c1624bc26880a500d6285461283ed07ce0404079406b843608f414688b110d6072449785bf00d5029614688b110d6086c11e81c9125e16fc05288f928c20022052c23b047a0724050828d043624bc07088b110d6182c26888b310320d6c052895116760fb405783e701e70be410181ec814b08f40e4821b125e16fc8f28239047a0724050828d1152086c49785cb0b7e22c4435860b09ee059411780090566062c34389cf18a200cc14980a513e101ae8f288f90011015eab482ec8067110ca1f402f84da0194007946704ea0462007c0570066308c2a0802f001a31d407f800f18ea2ecc017800d001200cc6118c8d021607f409f864d00d63062017c0f30066308c007803d02861d54018802e81e700cc61185410066308c0338033184616f403540338066003e02b80090a521c643a68707015a311c0078c89178a306479f958d0b7e222c3a186930cd501de3a680311789015e02d8c2301ce1d34019cc8d007a015a017cbc51912323463a8117005e30643cb8074805f08ec50985b726c200cc0e58147005e0e4a035cb05188e31d42d78bb31426001c0078bf1191a1c540358287021a0b041ee82bf0162005414c873707de05da035cb611a6a054a02bc07700ae31d438a8a13022e) (ReplayFast.packedGroup 6 0x1d343658055001d007e70682ed07364b2401187a7002e1c5c007802f0d0e012c02c801f03710166091870b1be601840468430809703a437c80d080834b241048023047227c401588ed008200a49648209047200ac01189f111da005c0e4804b0886538a025c00f0b7e00fe03a89ed00e22ad404c402f812a0014a0a402d805a0056189817105d200540e98fcc805b08249648e9e80574b241eb870704f900a63a980f70025008e01180170582008c00b806720ae0162011c03f00460cdc4ba94850a1e148c01490570eaa26bc1584029a0ae51041e38161071a00349d48075001e18d419b875500b6031400482ed055e00ac34a807903f201f2011c3370eaa00a40168405004609ba015c00f17ce00bc50c402380520c6c82b802301a612c2011c661004600b4014802b22fa0cdc3aa8405071a0eb4007869300ea54bc43f893f119e415c79a86ad0006197408e805b0012349c395807c805b1d5419b8693001e03141768e91055e038a014c16127521d54009823b03aa395a011d057066e1d5428785231e6a4ea4009834903c22e4c17640178046005c00480a9022d008e011801725a20022011c2cb0052012c061806501fe02bc011802d017a0ecc38180830176072445c8f47082e1ccc73b816b0ffe03f410e85c50d3a3e540ef4083802e020a016c017001231b400b8009275a0eb41a3804b0186008c01480ff039213b400f4017807a005c0a1808f005201942c281010b52008c05f81bb005a0eb49a3402d8096030c0148065020202ec07f84ed082e58c4070821b027600b40f286010a7e12da047c02900ca02ec02580c3017a0ecc3818e5a802f00a40328585007a040405d85290b52012c061810b022e023c0068515282a4e3c2378f6904fe4bd4a718859295602f2007c017001d035e00b80d6823f005c184400d802e003208ec017038101d600b80748237005c5954119802e2b3a08bc0171789044e00b8b428223005c4df410f802e2722085c0170819041e00b8d348203005ca5440ff802e57d207dc0172b1503d600b897081e7005c60d40ef802e2f52076c017168903a600b8b9481c3005c62740df802e3022068c0171881033600b8b88818f005c5be40c3802e30a205ec01717f502ee00b8c7e815f005c51140a5802e2f1a050c01715fd026600b8b0c8127005c5ac408b802e2ce2044c01716d9021e00b894e810b005c5f4407f802e30b203ec01718a501e600b8c8280ef005c5ff4071802e2f02036c017165901ae00b8b1e80d3005c55d4065802e324a031c0171599017e00b8ae080a3005c56d404b802e012c011805b001200a4afa8b0b0a52003c47880748097005c5fd9549077e150407d402d802e00a463f8c932bea0024a548112805300f400b95c518fe050cac58023145201dc38386f9129600340ce8bbf037900968f98008803b0d1c04440178142005a00ccf21053a1624ae1401780520064012801d007a00b403682810722005c93f80011bee0c9423588a711663474794806b051e567200bc029005a01b400c801707220a0400e803d1f1a009402586f50dde1bcc1a7834d017a19fc6fb846b08c611a407c8d1d031e16dc03f805080970e8c49c83a90b1223b418d81c703961e7c6fb8b0308c611a40c7402d805201b400b801b003200a47ec863900960b14aa580432a063a24140943b063e007401e8f8d004a0e4466286c5064a2f3c07388b300a22d3440c89c30d2200b495d8b28809700640148fd90c72005c1d186f329e500a600c8017058200a41988337067224e400d8011012a1bcc068824b0ade070c46a83a680530b0496492f3280e005408683dc803300f414688a910a645141a38017000e0094014805f24fe0b1c16280650b6e072c4cd8489075a0f4c02585bf036e168400c8e510ece12348b5891f00c641546fb4065802e0a3445488530052017c1629145000e01940e4807124fe043a032c017051a22a4429802900ca017c163834701d9012e14688b3103200749d9804a80cb005c00386f100d2071c0324069802e0a3445488530052017c32182c5058e45141a38037039201a41d28071875a0f4c0048e9f05662a0c4e194ad095101a600b828d1152214c014805f24fe0d1c003839f01e9017e14688a910a6005c003834707520e8c0dd81cb075a002402f869300d100a68a28347000e0044160802923ea0024a8b8e0d0376248c35480698d0211bc8ce406584a604d202fc28d1166206400e88bd009701c46124043950612141454017807a028400e8e710286010c025805f002e019c3aa83370b6e00240328bf31916312437f822480cb005c0d294ac80bf02840a1804300960a341a388a71e52017c1428009275a16dc0e583ad24022c6a02fc01d03920a344548e71191606ac62440438286010c025c03f002e0d1c08d404381420b9c00e8c77206622a4738811c804b007402f8043004a00740258ae70b5e4784458886b00d200242db81cb2bde231c3028079075a086c56f83a703d2418c032407980d2002402191e1114e3ca400e88c728ae0eb49d68ad680d3010c8f088b110d6229c79488a910a6211c00e804b15ce246c01285c31d2e4e5c47c88c709f213ec0fa8307040a1ecc7e0404b803a012c02fc0a1160d012e02191e10086009445488b1108e214c43580a902120022021c575004b007401e8af8803b))) (q (ReplayFast.packedGroup 6 0x5400580050dea00e41d493a309260a54007400b805a00fc0054015805a004c00880050286007400a804b004201442798de2803b46541d483a70de6599200ac02d000a050c00b8097002a07a40f3841b143a260401b83a9004a00cc09389851326085c028800d020619ec05985510196056200ac02d002a008410590ee802b00140a1801f13e200b400b8097009e008c0698015143a00dc3d3914f006619ec00e4015839200141f9800f020e01d4319839902360052011c0eb04a208243b58008803f08c40ec40178072011c0284005802200f4002400b80560022002c005001e008c00b8635003e00b4022810f00160e9437a81c900a211bc4604023803e0114011401f80a6007c011c2c100160e9a00fc00500ae014c017800f002e043c011800b268e007c02d847501be009c077405b8c6a2302029c1bb005e003c002805301a2170c02d810f017d016e2e1800b0bce57a4b00807508de1a4c00194ed0b19014e007868d000a015c011800b005e1c5402980172bd2580400f869300b258dc45c4053801e1a3400280570e2a3cf4ae5402f80b600bc016804500f2003c2d7800b074e0e9415782c10dea005c028846f28f500be03c800f0e32169c02980170582001403e868d001646ccaf483a7067e1aa435581c3051200ba02dc00500f9014e007800b0d0e01e42d3871900ea18cc294801f0df222e40069585115a01da024c3a9074e085c9094021808a00b402940058062002c2de80b506fa00443aa801b016e05c402d8005024601241a79413004221a44888e5c80b702dc28a92d880b301e407980270109015e2d385ab01a10076385801c80ab16142f840098b3e0022029c5a1001101462d18008809f121c004404b891a0022023c48f001101062418008807f175400440398a620022019c533001100b62db8008805714ac0044029ad521d7a00fc011003e1a4c014800b2bd1007e00f803d037d007e00f80090b4e008c06680710e2a00ac15188b9075a0eccb1b807b018d007e07a802d002e00f40df801f0c1203a200fc5af005a005c0198023019a003c03887150056274400f403380e21c0403a402d8cc200a200fc01f1ced00ae016802b002d00b6343800e805703d4007868f0d1a01ac04a80e8803f232c00f4029804603340088071001600f40df802908e2002401583a7074606ec1a39223018d00ae005802908e200240088023019a00f40df8017001e18d403882af0056031c38183b3025e0ebc19f94c88057002c01484710012004401e81bf002e003c31a8071268e013c0dd809101d100a600b800f0d0e0044038846f024616fc3cb8074803f0eb4a7b9601018d004601483e1007a1d3405687070022039c0058155001e03ec3a28017022e1a4c35d893f056d00463a680ad00ea007c00780e70c6600ac00880e88057002438c8648805300a406680ad01be00ac045801f014a003c2138310805700a43a68707015a037c073800b02aa002400b852901ad00a601e8023052d007e01e8e30802b3534a88401181da061c077400b802a00ac10f802b00224aa4086801f00560044174833105de4aa400a80230052002c058865f127218e42b788d48057008c00f801105d20bbc04f833106720c7c9548015007a07241d68017022e1c5c007802b006600245b480b100720f4c8a781bb005a11d40604039927218e437988d51302104420f4033806624e431c839d042e3932019ce9d049e03c2015c01f0055004600f801100570f641eb92a50e0e2efc0d04011802a00f41d6802b0046004403a800f254a18cc019868d01be034403e8701021a002409785c3067e045401c401180220442019c075001e18cc13681c9006604648804033801e01d4319826d0392008c45c91011e52044c6938080805700f413680150392007c1d6801701fe045c0078075006606ec0e580090056034403e88b90d2a58da019c0ff002e07241d4833f1f7a00be9758070805b3d1c06f402b8a5224ea014c34f14f5005600f803d002a39749798031254a0e74364802e803f00541cf8e5d003e0b8c18f82c1002e1c5c1cf8015075a008c007811703d207942d285b702760024014824901d100a67a3805f034e037a00fc39f002a397415e8015003e0b94141805d00ad007e93f807500460b0400b800f0d0e0c4c04d82af007a0eb417880ab003e072401483d301ca0e44000811f005609d46fb845711d500ae028805f004e0262014c1c900ea003c00b8e9f14de00a407c803f0b7e048c22184f480531c8c2db86cb00121a4c49f8a19119e044c6938118803f0f6401540158046082400a801f0c720cc419c92a5177e03aa00fc03d003e082400a83310672451407583d50046029c10d83ad0052003c066801701fe1a1c023401f841200541988339228a03ac1ea8023014e0c7c1d6803d003e00a61a3914505820a4c70791f51c26002c3408b77038e1bac0a6805309c22ec4274819508d9007e0078023002e03fc34381c91e8e01fc02f827506aa01d200ac01500460e6400a802905e24314176839f003e0f449648209033e06b44f881eb20d61c8c0308e9f0d9613c42364029803e0f4401483d5002a0dbc1b8802325920824055891f03a602c4126914f035a0af41a8401f80460e4400ac015259200b4014820900460104006824d262a041401982ed1c1a09b41578017003e) (q (ReplayFast.packedGroup 5 0x72411d80050876001c0078075003232f40048719002a000c161811e8007003c01e8075000a002429480130e32004400180190392046c140800d1d4d00563aa919504660f04199831c801b001c34785811d92003419f92e4802702840428073037d003630085fb1d8e3b2caa18e9e800300f4002843b072a003401e80050876002438c803d001e001c03a8019000204740b7811e800f00f40078005002a14a40a18013000e01b4035806900e601d200ac013005a019a009c0050126004c008801700d2003c04480090b4e1c54328806a8027002400880050112024c00a8013075a349c03a4013802613dc00280870086050a00ac0050126004404480090b86022c0a1808711962344429886b13c2218c0dd800d012e29344c489f48027001404381430022004c0078093011200242e1872301160054083801b00da515c46688d1110221ac7a8821b0442003431f8985029a00a434980750fde01a200dc005010e050c0088015020e007400480930112170c00d401d8a3a142c01d401b800a0a0408d83470012050c7798edb2a860e64103870b02ca01542c0879f15060d4200ac0050022024c04480090b86169c38a808b002a22e43038f290442003403a804d1a4d0056002800f011200540454017800a041a009c031000a022c007801300d50056036802700d5004e002810700121c642d4800b01da109c08d82de801700242d4801300160eb400a400b8016005c00d80ee8017005c13b868f07c200144d280110012004c0058719075a189c45c88bb002a219c428884d00ee0b7c9dd853f0086042428980588037005c13b8427002200d403b401784ee1a3c50387190011004e13b868f07c2004400487190b52189c50388cb002e01dc01e801300b1005e34780090e3216a443887e71172214413b8005068e005420b82df2776086c09d813f0a7e003416e8017075206ec05f919d0b7e11bc34186f125fd005e157839f27aa299200ac347001216a438c8005074a0e8c0dd82af001e1a3c13b82df0db622e443880bf2776109c2148425064e21443f3853f233a299416e84d701461984b3140138b862cd2004c0450011002e65e801a801300440168009013a033c06c80db01ba006c0108541158100260168013002200542a0800b003a025c00b80090dea00cc1d283a9006e0c4c0374009805a007c00b8097000a002402886150c36013c0f481e708361c4405c8a1d006e1e9c093898501920564006401f8de21bcc24f8050803b00b400e802b00a1007600a800b0a8200b40098011000a00740048f8b0c3607a420d801f075201244c080d5008202e200fd4531f0601044a9897c803b) (ReplayFast.packedGroup 0 0x3a803d0392002438c8001001e001c1bb80630016017a000c03d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40839 : (runProg 6 (evenMask 217) (s40839,get4 s40839 0) p40839).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1.H4 := by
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  intro h28 h30 h42 h64 h78 h84 h90 h93 h100 h106 h107 h116 h118 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u29 := (R u93 Z1447 93)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u100 Z2698 100) 116) 120)
  have u114 := (R u120 (R u116 (R u100 Z2704 100) 116) 120)
  have u124 := (R u120 (R u116 (R u100 Z2709 100) 116) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u58 := (R u62 (R u57 (R u42 Z2971 42) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s40839 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3574,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z723 7),(R Z4667 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1655 u94 94),Z5600,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2472,(R Z6829 u28 28),Z2472,Z2472⟩⟩,⟨⟨(R Z163 u36 36),Z3787,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z4852,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1900,Z5849,Z1900,Z1900⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7133 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4044 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1145 7),(R Z5177 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2054 u56 56),Z6182,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3029 57),(R Z7589 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z564,(R Z4350 u115 115),Z564,Z564⟩,⟨Z1388,(R Z5341 u90 90),Z1388,Z1388⟩,⟨(R u107 (R u100 Z2277 100) 107),Z6490,(R u107 (R u100 Z2277 100) 107),(R u107 (R u100 Z2277 100) 107)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3644,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z777,(R Z4707 u115 115),Z777,Z777⟩,⟨Z1712,(R Z5639 u114 114),Z1712,Z1712⟩,⟨Z2498,Z6890,Z2498,Z2498⟩⟩,⟨⟨(R Z268 u14 14),Z3835,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z969 u115 115),(R Z4893 u114 114),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1928,Z5970,Z1928,Z1928⟩,⟨(R Z2849 u56 56),Z7283,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4172 u84 84) u115 115),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1183,(R Z5207 u90 90),Z1183,Z1183⟩,⟨(R u100 Z2074 100),Z6247,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u126 Z3200 126)⟩,⟨⟨Z585,(R Z4447 u114 114),Z585,Z585⟩,⟨(R u93 Z1490 93),(R (R Z5395 u90 90) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2345 u125 125),(R Z6558 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3694,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u78 Z799 78),(R Z4764 u84 84),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u107 (R u100 Z1793 100) 107),(R Z5736 u124 124),(R u107 (R u100 Z1793 100) 107),(R u107 (R u100 Z1793 100) 107)⟩,⟨Z2530,Z6951,Z2530,Z2530⟩⟩,⟨⟨(R u7 Z309 7),Z3877,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u93 Z1058 93),(R (R Z5075 u84 84) u90 90),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1963,Z6034,Z1963,Z1963⟩,⟨(R u120 Z2914 120),(R Z7491 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u42 Z460 42),(R Z4230 u114 114),(R u42 Z460 42),(R u42 Z460 42)⟩,⟨(R u57 Z1239 57),(R Z5262 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u42 Z2154 42),Z6338,(R u42 Z2154 42),(R u42 Z2154 42)⟩,Z3257⟩,⟨⟨(R u78 Z626 78),(R Z4531 u114 114),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u93 Z1581 93),(R (R Z5417 u90 90) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2403,Z6642,Z2403,Z2403⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3754,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z849 65),(R (R Z4793 u90 90) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1859 100),(R Z5824 u114 114),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2719,(R Z7072 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z328 71),(R Z3986 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1103,(R (R Z5125 u84 84) u124 124),Z1103,Z1103⟩,⟨(R u71 Z2007 71),Z6110,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u57 Z2948 57) u58 58),Z7532,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4288 u90 90),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1363 u28 28),(R (R Z5301 u114 114) u124 124),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2233 107),Z6406,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3322⟩,⟨⟨(R u78 Z693 78),Z4634,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1606,(R Z5486 u124 124),Z1606,Z1606⟩,⟨Z2435,Z6745,Z2435,Z2435⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3609,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z739 71),(R Z4677 u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1663 1),(R Z5606 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2479 u64 64),(R Z6839 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u100 Z185 100),Z3805,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z919,Z4858,Z919,Z919⟩,⟨Z1908,(R (R Z5858 u114 114) u124 124),Z1908,Z1908⟩,⟨(R u62 Z2780 62),Z7158,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4126 u84 84) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5185 u84 84) u115 115) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2058,Z6198,Z2058,Z2058⟩,⟨(R u121 Z3057 121),(R Z7593 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z573,(R Z4362 u124 124),Z573,Z573⟩,⟨Z1392,(R (R Z5350 u90 90) u124 124),Z1392,Z1392⟩,⟨Z2316,Z6506,Z2316,Z2316⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3651,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z782 u14 14),(R Z4716 u124 124),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u42 Z1732 42),(R Z5648 u124 124),(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨Z2503,Z6894,Z2503,Z2503⟩⟩,⟨⟨Z286,Z3859,Z286,Z286⟩,⟨Z982,Z4900,Z982,Z982⟩,⟨Z1936,Z5986,Z1936,Z1936⟩,⟨(R u120 Z2854 120),Z7400,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4183 u84 84) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1203,(R Z5216 u114 114),Z1203,Z1203⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6270,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,Z3211⟩,⟨⟨Z589,Z4455,Z589,Z589⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5399 u90 90),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u62 (R u42 Z2354 42) 62),Z6578,(R u62 (R u42 Z2354 42) 62),(R u62 (R u42 Z2354 42) 62)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3710,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z803,Z4773,Z803,Z803⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z5742 u114 114),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2566,Z6979,Z2566,Z2566⟩⟩,⟨⟨(R u7 Z315 7),Z3881,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1072,(R (R (R Z5082 u84 84) u90 90) u114 114),Z1072,Z1072⟩,⟨(R Z1976 u118 118),Z6050,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u120 Z2924 120),Z7497,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4237,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u121 Z1276 121),Z5285,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R u42 Z2161 42) u58 58),Z6358,(R (R u42 Z2161 42) u58 58),(R (R u42 Z2161 42) u58 58)⟩,(R Z3261 u125 125)⟩,⟨⟨(R u78 Z632 78),Z4540,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1585,Z5442,Z1585,Z1585⟩,⟨Z2415,Z6674,Z2415,Z2415⟩,Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3760,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z856 65),(R Z4798 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R Z5831 u115 115),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨Z2738,Z7084,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z332 71),Z3997,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5144 u84 84),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u71 Z2016 71),Z6126,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2953 121),Z7538,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4299 u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1369,(R Z5308 u124 124),Z1369,Z1369⟩,⟨(R u107 Z2237 107),Z6422,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3331⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4643 u124 124),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5492 u124 124),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u107 Z2440 107),Z6761,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z746 71),(R (R Z4687 u114 114) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1689 65),Z5628,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2484,Z6874,Z2484,Z2484⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3820,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z935,Z4882,Z935,Z935⟩,⟨Z1919,(R (R Z5868 u115 115) u124 124),Z1919,Z1919⟩,⟨(R u62 Z2792 62),Z7198,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4138 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1167 71),(R Z5195 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u120 Z2064 120),Z6214,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7693 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z577,Z4426,Z577,Z577⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R Z5368 u90 90) u115 115),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨Z2321,Z6522,Z2321,Z2321⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3670,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u78 Z787 78),(R Z4751 u84 84),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5726 u114 114),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2507,Z6898,Z2507,Z2507⟩⟩,⟨⟨(R u78 Z290 78),Z3863,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1044 u29 29),(R Z5060 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1945,Z6002,Z1945,Z1945⟩,⟨Z2865,Z7406,Z2865,Z2865⟩⟩,⟨⟨(R u65 Z427 65),(R Z4191 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u120 Z1212 120),Z5236,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2126 121),Z6298,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3233 u64 64)⟩,⟨⟨Z594,Z4467,Z594,Z594⟩,⟨Z1559,(R (R Z5404 u90 90) u114 114),Z1559,Z1559⟩,⟨(R u62 (R u42 Z2365 42) 62),Z6602,(R u62 (R u42 Z2365 42) 62),(R u62 (R u42 Z2365 42) 62)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z814 1),Z4780,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1851 100),Z5749,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R Z2582 u52 52) u58 58),Z7017,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩⟩,⟨⟨(R u71 Z319 71),Z3885,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1082,(R Z5089 u84 84),Z1082,Z1082⟩,⟨(R u7 Z1986 7),Z6070,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2940 57),(R Z7512 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z505,Z4249,Z505,Z505⟩,⟨Z1296,Z5291,Z1296,Z1296⟩,⟨(R u107 Z2221 107),Z6370,(R u107 Z2221 107),(R u107 Z2221 107)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u78 Z679 78),Z4622,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u93 Z1590 93),(R Z5459 u115 115),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2427 u43 43),Z6706,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3512⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3769,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z875,(R Z4811 u124 124),Z875,Z875⟩,⟨Z1873,(R (R Z5838 u114 114) u115 115),Z1873,Z1873⟩,⟨Z2744,Z7096,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z336 7),Z4018,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5166 u84 84) u114 114),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u71 Z2022 71),Z6142,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2961 121),Z7556,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z548,(R (R Z4308 u90 90) u124 124),Z548,Z548⟩,⟨Z1374,(R Z5316 u90 90),Z1374,Z1374⟩,⟨(R u107 Z2241 107),Z6438,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3341⟩,⟨⟨(R u7 Z707 7),(R Z4650 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1638,(R (R Z5497 u114 114) u124 124),Z1638,Z1638⟩,⟨Z2451,(R Z6783 u28 28),Z2451,Z2451⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z754,(R Z4695 u115 115),Z754,Z754⟩,⟨(R u65 Z1698 65),Z5634,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2489,Z6886,Z2489,Z2489⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3824,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z964 u84 84),(R Z4887 u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1923,Z5954,Z1923,Z1923⟩,⟨Z2840,Z7243,Z2840,Z2840⟩⟩,⟨⟨Z387,(R Z4162 u84 84),Z387,Z387⟩,⟨(R u71 Z1174 71),(R (R Z5202 u90 90) u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u120 Z2070 120),Z6234,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7747 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z581,Z4441,Z581,Z581⟩,⟨(R (R (R Z1446 u84 84) u90 90) u124 124),(R Z5390 u90 90),(R (R (R Z1446 u84 84) u90 90) u124 124),(R (R (R Z1446 u84 84) u90 90) u124 124)⟩,⟨Z2332,(R Z6542 u28 28),Z2332,Z2332⟩,Z3417⟩⟩,⟨⟨⟨Z35,Z3689,Z35,Z35⟩,⟨(R u78 Z795 78),(R Z4757 u84 84),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R (R Z1789 u36 36) u43 43),Z5731,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨(R u57 Z2516 57),Z6932,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z296,Z3873,Z296,Z296⟩,⟨(R u93 Z1051 93),(R (R Z5067 u84 84) u114 114),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1951,Z6018,Z1951,Z1951⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z7413 u28 28),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨Z436,Z4212,Z436,Z436⟩,⟨(R u120 Z1224 120),(R Z5245 u124 124),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u42 Z2145 42),Z6314,(R u42 Z2145 42),(R u42 Z2145 42)⟩,Z3246⟩,⟨⟨Z598,Z4525,Z598,Z598⟩,⟨(R Z1574 u29 29),(R (R (R Z5410 u90 90) u115 115) u124 124),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u126 Z2388 126),Z6618,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3739,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z840 65),(R Z4786 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1855 100),Z5819,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2629,Z7050,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z324 71),(R Z3955 u115 115),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1098 u30 30),(R Z5098 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1993 7),Z6086,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2944 57),(R Z7524 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4270 u90 90),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5296 u124 124),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2226 107),Z6386,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3317⟩,⟨⟨(R u78 Z685 78),(R Z4628 u114 114),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u93 Z1595 93),Z5481,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2431,Z6735,Z2431,Z2431⟩,Z3521⟩⟩,⟨⟨⟨Z153,Z3780,Z153,Z153⟩,⟨Z884,(R Z4832 u114 114),Z884,Z884⟩,⟨Z1894,(R Z5843 u115 115),Z1894,Z1894⟩,⟨Z2761,Z7124,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z340 7),(R Z4031 u115 115),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1137 7),(R (R Z5172 u84 84) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2032,Z6158,Z2032,Z2032⟩,⟨Z3018,(R Z7568 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z555,Z4325,Z555,Z555⟩,⟨Z1381,(R (R Z5322 u90 90) u115 115),Z1381,Z1381⟩,⟨(R u42 Z2258 42),Z6462,(R u42 Z2258 42),(R u42 Z2258 42)⟩,Z3355⟩,⟨⟨(R u7 Z716 7),(R Z4656 u115 115),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1649,(R Z5502 u115 115),Z1649,Z1649⟩,⟨Z2459,Z6802,Z2459,Z2459⟩,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3575,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z725 7),(R Z4668 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1656 u94 94),Z5601,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2475 u64 64),Z6832,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R Z164 u36 36),Z3789,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z4853 u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1902,(R Z5852 u124 124),Z1902,Z1902⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7134 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),Z4046,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1146 7),(R (R Z5179 u84 84) u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2055 u36 36) u56 56),Z6186,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u57 Z3031 57),(R Z7590 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4351 u115 115),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1389,(R Z5345 u90 90),Z1389,Z1389⟩,⟨(R u100 Z2286 100),(R Z6494 u28 28),(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3645,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z778,(R Z4713 u124 124),Z778,Z778⟩,⟨(R u42 Z1717 42),(R (R Z5641 u114 114) u124 124),(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨Z2499,(R Z6891 u28 28),Z2499,Z2499⟩⟩,⟨⟨(R Z269 u14 14),Z3837,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z971,(R (R Z4896 u115 115) u124 124),Z971,Z971⟩,⟨Z1930,Z5974,Z1930,Z1930⟩,⟨(R Z2850 u56 56),Z7287,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4174 u84 84),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1184,Z5211,Z1184,Z1184⟩,⟨(R u120 (R u100 Z2075 100) 120),(R Z6254 u28 28),(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,(R u126 Z3202 126)⟩,⟨⟨Z586,(R Z4450 u115 115),Z586,Z586⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5396 u90 90),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R Z2346 u125 125),(R Z6566 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3696,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u78 Z800 78),(R (R Z4766 u84 84) u124 124),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u107 (R u100 Z1796 100) 107),Z5737,(R u107 (R u100 Z1796 100) 107),(R u107 (R u100 Z1796 100) 107)⟩,⟨(R u121 Z2550 121),Z6954,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z310 7),Z3878,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u93 Z1060 93),(R (R Z5077 u84 84) u90 90),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R Z1971 u118 118),Z6038,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u120 (R u116 Z2921 116) 120),Z7492,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4231 u114 114),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u57 Z1250 57),Z5264,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R u42 Z2157 42) u58 58),Z6346,(R (R u42 Z2157 42) u58 58),(R (R u42 Z2157 42) u58 58)⟩,(R Z3258 u125 125)⟩,⟨⟨(R u93 (R u78 Z628 78) 93),(R Z4532 u114 114),(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨(R u93 Z1582 93),(R Z5437 u114 114),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2404,Z6654,Z2404,Z2404⟩,Z3489⟩⟩,⟨⟨⟨Z87,Z3756,Z87,Z87⟩,⟨(R u65 Z851 65),(R (R Z4794 u90 90) u115 115),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R (R Z5826 u114 114) u124 124),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨Z2725,Z7078,Z2725,Z2725⟩⟩,⟨⟨(R u71 Z329 71),(R Z3988 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1105,(R Z5140 u84 84),Z1105,Z1105⟩,⟨(R u71 Z2010 71),Z6114,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2949 121),Z7533,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z4290 u90 90) u114 114),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1364 u28 28),(R Z5302 u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2234 107),(R Z6410 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3323⟩,⟨⟨(R u78 Z696 78),Z4635,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1614,(R Z5488 u114 114),Z1614,Z1614⟩,⟨Z2437,Z6753,Z2437,Z2437⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3610,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z740 71),(R Z4678 u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1666 1),Z5607,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2480 u64 64),(R Z6841 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R Z188 u84 84),Z3806,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z922,(R Z4877 u114 114),Z922,Z922⟩,⟨Z1909,(R Z5859 u114 114),Z1909,Z1909⟩,⟨(R u62 Z2781 62),Z7163,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4127 u84 84) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1161 71),(R (R Z5188 u84 84) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u120 Z2059 120),Z6202,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7594 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z574,(R Z4363 u124 124),Z574,Z574⟩,⟨Z1393,(R Z5365 u90 90),Z1393,Z1393⟩,⟨Z2318,Z6510,Z2318,Z2318⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3661,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z783,Z4719,Z783,Z783⟩,⟨(R Z1735 u36 36),Z5649,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2504,Z6895,Z2504,Z2504⟩⟩,⟨⟨(R u78 Z287 78),Z3860,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4903 u124 124),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1937,(R Z5990 u28 28),Z1937,Z1937⟩,⟨(R u120 Z2855 120),Z7402,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4186 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1205 u56 56),Z5218,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6271,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3228⟩,⟨⟨Z590,(R Z4462 u124 124),Z590,Z590⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5401 u90 90) u124 124),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u62 Z2356 62),Z6582,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3712,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z804,Z4776,Z804,Z804⟩,⟨(R u100 Z1848 100),(R (R Z5745 u115 115) u124 124),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2567,(R Z6993 u28 28),Z2567,Z2567⟩⟩,⟨⟨(R u7 Z316 7),Z3882,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1076,(R (R Z5084 u84 84) u90 90),Z1076,Z1076⟩,⟨Z1977,Z6054,Z1977,Z1977⟩,⟨(R u120 (R Z2928 u118 118) 120),Z7498,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨Z493,Z4239,Z493,Z493⟩,⟨(R u121 Z1277 121),(R Z5286 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R u42 Z2162 42) u58 58),(R Z6362 u28 28),(R (R u42 Z2162 42) u58 58),(R (R u42 Z2162 42) u58 58)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u93 (R u78 Z635 78) 93),(R Z4546 u124 124),(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨Z1586,Z5456,Z1586,Z1586⟩,⟨Z2417,Z6678,Z2417,Z2417⟩,Z3503⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3762,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z859,Z4806,Z859,Z859⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z5833 u124 124),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨Z2740,(R Z7085 u28 28),Z2740,Z2740⟩⟩,⟨⟨(R u71 Z333 71),Z3998,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1125 u118 118),(R (R Z5146 u84 84) u124 124),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2018 71),(R Z6130 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2955 121),Z7546,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z540,(R Z4300 u90 90),Z540,Z540⟩,⟨Z1370,Z5309,Z1370,Z1370⟩,⟨(R u107 Z2238 107),Z6426,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3333⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4644 u124 124),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5493,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2441,Z6779,Z2441,Z2441⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3614,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z748 71),(R (R Z4688 u114 114) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),(R Z5630 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2485,Z6878,Z2485,Z2485⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3821,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z938,(R Z4883 u114 114),Z938,Z938⟩,⟨Z1920,(R Z5871 u124 124),Z1920,Z1920⟩,⟨Z2825,Z7199,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z369 71),(R Z4139 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1169 71),(R Z5197 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z2067 100),Z6218,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7737 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z578,Z4438,Z578,Z578⟩,⟨(R (R Z1443 u90 90) u124 124),(R Z5369 u90 90),(R (R Z1443 u90 90) u124 124),(R (R Z1443 u90 90) u124 124)⟩,⟨Z2323,Z6530,Z2323,Z2323⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3672,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u78 Z788 78),(R (R Z4752 u84 84) u90 90),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1765,(R Z5727 u115 115),Z1765,Z1765⟩,⟨(R u57 Z2509 57),Z6900,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u78 Z291 78),Z3864,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1046,(R Z5062 u84 84),Z1046,Z1046⟩,⟨Z1948,Z6006,Z1948,Z1948⟩,⟨Z2866,Z7408,Z2866,Z2866⟩⟩,⟨⟨(R u65 Z428 65),Z4194,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u120 Z1217 120),Z5239,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 Z2128 121),Z6302,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3234 u64 64)⟩,⟨⟨Z595,Z4521,Z595,Z595⟩,⟨Z1560,(R (R (R Z5406 u90 90) u114 114) u124 124),Z1560,Z1560⟩,⟨(R u126 Z2377 126),Z6606,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3735,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u1 Z817 1),(R Z4782 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z5752 u124 124),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7042,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u71 Z320 71),Z3886,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1088,(R Z5091 u84 84),Z1088,Z1088⟩,⟨(R u7 Z1987 7),Z6074,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2941 57),Z7517,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z514,(R Z4254 u90 90),Z514,Z514⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5292 u114 114),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2222 107),Z6374,(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R u78 Z680 78),(R Z4625 u114 114),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u93 Z1591 93),Z5460,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u107 Z2428 107),Z6713,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3515⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3775,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z877,Z4812,Z877,Z877⟩,⟨Z1876,(R Z5839 u114 114),Z1876,Z1876⟩,⟨Z2745,(R Z7097 u28 28),Z2745,Z2745⟩⟩,⟨⟨(R u7 Z337 7),Z4022,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1129,(R Z5168 u84 84),Z1129,Z1129⟩,⟨(R u71 Z2023 71),Z6146,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2962 121),Z7558,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z550,(R Z4310 u90 90),Z550,Z550⟩,⟨Z1375,(R Z5319 u90 90),Z1375,Z1375⟩,⟨Z2242,Z6446,Z2242,Z2242⟩,Z3351⟩,⟨⟨(R u7 Z710 7),(R Z4652 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1639,(R Z5498 u114 114),Z1639,Z1639⟩,⟨Z2454,Z6789,Z2454,Z2454⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z758,(R (R Z4702 u115 115) u124 124),Z758,Z758⟩,⟨(R u65 Z1703 65),(R Z5636 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2490,Z6887,Z2490,Z2490⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3825,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z966 u84 84) u115 115),Z4888,(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨Z1924,Z5958,Z1924,Z1924⟩,⟨Z2842,Z7244,Z2842,Z2842⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4165 u84 84) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1175 71),(R (R Z5203 u90 90) u115 115),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2071,Z6238,Z2071,Z2071⟩,⟨(R u62 Z3181 62),(R Z7749 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z582,Z4442,Z582,Z582⟩,⟨(R u93 Z1484 93),(R (R Z5391 u90 90) u114 114),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2336,(R Z6546 u28 28),Z2336,Z2336⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3690,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u78 Z796 78),(R Z4760 u84 84),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R (R Z1790 u36 36) u43 43),(R Z5732 u114 114),(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨(R u57 Z2518 57),Z6938,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z304 7),Z3874,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1053,(R (R Z5071 u84 84) u124 124),Z1053,Z1053⟩,⟨Z1954,Z6026,Z1954,Z1954⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7418,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨Z440,Z4222,Z440,Z440⟩,⟨(R u120 Z1228 120),Z5246,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u42 Z2147 42),Z6318,(R u42 Z2147 42),(R u42 Z2147 42)⟩,Z3247⟩,⟨⟨Z599,Z4526,Z599,Z599⟩,⟨Z1578,(R (R Z5411 u90 90) u115 115),Z1578,Z1578⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6626,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3741,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z843 65),(R Z4788 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z5821 u124 124),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨Z2632,(R Z7058 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z325 71),(R Z3978 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1100 u30 30),(R (R Z5100 u84 84) u124 124),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1995 7),Z6090,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2945 57),(R Z7526 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4282 u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1341,Z5297,Z1341,Z1341⟩,⟨(R u107 Z2228 107),Z6390,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3318⟩,⟨⟨(R u78 Z687 78),(R Z4630 u115 115),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1597,(R Z5482 u114 114),Z1597,Z1597⟩,⟨(R u107 Z2432 107),Z6737,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3522⟩⟩,⟨⟨⟨Z155,Z3782,Z155,Z155⟩,⟨Z885,Z4834,Z885,Z885⟩,⟨Z1897,(R (R Z5845 u115 115) u124 124),Z1897,Z1897⟩,⟨Z2764,(R Z7130 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z341 7),Z4034,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1139 7),(R (R Z5173 u84 84) u115 115),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2045,Z6166,Z2045,Z2045⟩,⟨(R u57 Z3019 57),(R Z7578 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z557,Z4327,Z557,Z557⟩,⟨Z1384,(R Z5323 u90 90),Z1384,Z1384⟩,⟨Z2261,Z6470,Z2261,Z2261⟩,Z3357⟩,⟨⟨(R u7 Z719 7),Z4658,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1652,(R Z5504 u124 124),Z1652,Z1652⟩,⟨Z2461,(R Z6808 u28 28),Z2461,Z2461⟩,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3579,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z733 71),Z4670,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1658 u94 94),(R Z5602 u114 114),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2477 u64 64),Z6835,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R Z166 u36 36),Z3801,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z4855,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1903,(R (R (R Z5855 u114 114) u115 115) u124 124),Z1903,Z1903⟩,⟨(R Z2771 u125 125),Z7141,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z362 71),Z4047,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5181 u84 84) u114 114) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2056 u36 36) u56 56),Z6190,(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨(R u57 Z3033 57),(R Z7591 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z571 u28 28),Z4354,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1390,(R (R Z5346 u90 90) u114 114),Z1390,Z1390⟩,⟨Z2295,Z6498,Z2295,Z2295⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3647,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z779 u14 14),(R Z4714 u124 124),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u42 Z1720 42),(R Z5642 u114 114),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2501,Z6892,Z2501,Z2501⟩⟩,⟨⟨Z270,Z3854,Z270,Z270⟩,⟨Z973,(R Z4897 u115 115),Z973,Z973⟩,⟨Z1931,Z5978,Z1931,Z1931⟩,⟨Z2851,(R Z7322 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R u1 Z404 1),(R Z4176 u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1193,Z5214,Z1193,Z1193⟩,⟨(R u120 Z2076 120),(R Z6255 u28 28),(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u126 Z3205 126)⟩,⟨⟨Z587,(R Z4451 u115 115),Z587,Z587⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R Z5397 u90 90) u114 114),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2348,Z6570,Z2348,Z2348⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3707,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z801,(R Z4767 u84 84),Z801,Z801⟩,⟨(R u100 Z1845 100),(R Z5739 u114 114),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u121 Z2551 121),Z6958,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z312 7),Z3879,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u93 Z1064 93),(R (R Z5080 u84 84) u90 90),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R Z1974 u118 118),Z6042,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u120 (R u116 Z2922 116) 120),Z7495,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4232 u114 114),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u57 Z1251 57),(R Z5266 u124 124),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R u42 Z2159 42) u58 58),Z6350,(R (R u42 Z2159 42) u58 58),(R (R u42 Z2159 42) u58 58)⟩,(R Z3259 u125 125)⟩,⟨⟨(R u78 Z629 78),(R Z4535 u115 115),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u93 Z1583 93),Z5439,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2409,Z6658,Z2409,Z2409⟩,Z3498⟩⟩,⟨⟨⟨Z88,Z3757,Z88,Z88⟩,⟨(R u65 Z853 65),(R Z4795 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z5827 u114 114),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨Z2731,Z7079,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z330 71),Z3990,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1108,(R Z5141 u84 84),Z1108,Z1108⟩,⟨(R u71 Z2012 71),Z6118,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2951 121),Z7534,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4297 u90 90),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R Z1365 u28 28),(R Z5303 u115 115),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2235 107),Z6414,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3326⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4636,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5489 u115 115),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2438 107),(R Z6754 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3611,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z742 71),(R Z4679 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1669 1),Z5625,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2481,(R Z6844 u28 28),Z2481,Z2481⟩⟩,⟨⟨Z194,Z3808,Z194,Z194⟩,⟨Z924,Z4879,Z924,Z924⟩,⟨Z1911,(R (R Z5862 u114 114) u124 124),Z1911,Z1911⟩,⟨(R u62 Z2789 62),Z7167,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4130 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1163 71),(R (R Z5192 u84 84) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u100 Z2061 100),Z6206,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7596 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z575,(R Z4364 u124 124),Z575,Z575⟩,⟨Z1426,(R Z5366 u90 90),Z1426,Z1426⟩,⟨Z2319,Z6514,Z2319,Z2319⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3663,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z784 u14 14),(R Z4730 u124 124),(R Z784 u14 14),(R Z784 u14 14)⟩,⟨(R u100 Z1739 100),(R Z5652 u124 124),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2505,Z6896,Z2505,Z2505⟩⟩,⟨⟨(R u78 Z288 78),Z3861,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5057 u84 84) u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1939,Z5994,Z1939,Z1939⟩,⟨(R u120 Z2859 120),Z7404,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4189 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1207 u56 56),(R Z5220 u124 124),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6278,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3231⟩,⟨⟨Z591,(R Z4463 u124 124),Z591,Z591⟩,⟨Z1553,(R Z5402 u90 90),Z1553,Z1553⟩,⟨(R u62 (R u42 Z2360 42) 62),Z6586,(R u62 (R u42 Z2360 42) 62),(R u62 (R u42 Z2360 42) 62)⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3713,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z809,Z4777,Z809,Z809⟩,⟨(R u100 Z1849 100),(R Z5746 u115 115),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2579,(R Z6995 u28 28),Z2579,Z2579⟩⟩,⟨⟨(R u7 Z317 7),Z3883,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1077,(R (R (R Z5086 u84 84) u90 90) u124 124),Z1077,Z1077⟩,⟨(R u7 Z1981 7),Z6058,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2938 57),Z7500,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z496,(R Z4247 u124 124),Z496,Z496⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5288,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u107 Z2217 107),(R Z6363 u28 28),(R u107 Z2217 107),(R u107 Z2217 107)⟩,(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨(R u93 Z641 93),(R Z4547 u124 124),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1588,Z5457,Z1588,Z1588⟩,⟨(R Z2423 u43 43),Z6690,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3763,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z864,(R Z4807 u114 114),Z864,Z864⟩,⟨(R u100 Z1866 100),Z5834,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2741,Z7086,Z2741,Z2741⟩⟩,⟨⟨Z334,Z4000,Z334,Z334⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5147 u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u71 Z2019 71),Z6134,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2956 121),Z7549,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z546,(R (R Z4306 u90 90) u124 124),Z546,Z546⟩,⟨Z1372,(R Z5312 u124 124),Z1372,Z1372⟩,⟨(R u107 Z2239 107),Z6430,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3337⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4646,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5494 u114 114) u115 115),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2444 107),Z6780,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3615,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z749 71),(R Z4689 u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1694 65),(R Z5632 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2486,Z6884,Z2486,Z2486⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3822,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z940,(R Z4884 u115 115),Z940,Z940⟩,⟨Z1921,Z5899,Z1921,Z1921⟩,⟨Z2836,(R Z7217 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z370 71),(R Z4158 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1171 71),(R Z5200 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u120 (R u100 Z2068 100) 120),Z6222,(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7742 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z579,Z4439,Z579,Z579⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R Z5371 u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,⟨Z2325,(R Z6534 u28 28),Z2325,Z2325⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3675,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z790,(R Z4753 u84 84),Z790,Z790⟩,⟨(R (R Z1787 u36 36) u43 43),Z5728,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨(R u57 Z2512 57),Z6920,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z292,Z3866,Z292,Z292⟩,⟨(R Z1047 u29 29),(R Z5065 u84 84),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1949,Z6010,Z1949,Z1949⟩,⟨(R Z2877 u115 115),Z7410,(R Z2877 u115 115),(R Z2877 u115 115)⟩⟩,⟨⟨(R u65 Z430 65),Z4203,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1222,Z5240,Z1222,Z1222⟩,⟨(R u42 Z2140 42),Z6306,(R u42 Z2140 42),(R u42 Z2140 42)⟩,(R Z3235 u64 64)⟩,⟨⟨Z596,Z4522,Z596,Z596⟩,⟨Z1562,(R (R Z5407 u90 90) u114 114),Z1562,Z1562⟩,⟨(R u126 Z2382 126),Z6610,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3737,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u1 Z821 1),Z4783,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u100 Z1853 100),(R Z5817 u114 114),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2585 u58 58),(R Z7043 u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R u71 Z321 71),(R Z3903 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1089,(R Z5095 u84 84),Z1089,Z1089⟩,⟨(R u7 Z1990 7),Z6078,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2942 57),Z7518,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4262 u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5293 u115 115),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2223 107),Z6378,(R u107 Z2223 107),(R u107 Z2223 107)⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R u78 Z682 78),(R Z4626 u114 114),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u93 Z1592 93),(R Z5462 u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2429,Z6723,Z2429,Z2429⟩,Z3517⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3776,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z879,Z4830,Z879,Z879⟩,⟨Z1879,(R (R Z5841 u114 114) u124 124),Z1879,Z1879⟩,⟨Z2757,Z7104,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z338 7),(R Z4026 u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1132 7),(R (R Z5170 u84 84) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2024,Z6150,Z2024,Z2024⟩,⟨(R u121 Z2963 121),Z7560,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z551,Z4318,Z551,Z551⟩,⟨Z1376,(R Z5320 u90 90),Z1376,Z1376⟩,⟨(R u42 Z2254 42),Z6450,(R u42 Z2254 42),(R u42 Z2254 42)⟩,Z3352⟩,⟨⟨(R u7 Z713 7),(R Z4654 u115 115),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1640,(R Z5499 u115 115),Z1640,Z1640⟩,⟨Z2455,Z6790,Z2455,Z2455⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z768,(R (R Z4703 u115 115) u124 124),Z768,Z768⟩,⟨(R u65 Z1704 65),Z5637,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2493,Z6888,Z2493,Z2493⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3830,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z967 u84 84) u115 115),(R Z4890 u114 114),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨Z1925,Z5962,Z1925,Z1925⟩,⟨Z2843,(R Z7253 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4166 u84 84) u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1177,(R Z5204 u90 90),Z1177,Z1177⟩,⟨(R u120 Z2072 120),Z6242,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u62 Z3191 62),(R Z7754 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z583,Z4443,Z583,Z583⟩,⟨(R u93 Z1485 93),(R (R Z5392 u90 90) u115 115),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2342 u125 125),(R Z6550 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3691,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u78 Z797 78),(R Z4761 u84 84),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1791 u43 43),(R Z5733 u115 115),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u57 Z2524 57),Z6946,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u7 Z305 7),Z3875,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u93 Z1054 93),(R Z5072 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1955,Z6030,Z1955,Z1955⟩,⟨(R u120 Z2912 120),(R Z7447 u28 28),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u42 Z450 42),Z4223,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R Z1229 u84 84),Z5260,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u42 Z2149 42),Z6330,(R u42 Z2149 42),(R u42 Z2149 42)⟩,Z3254⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z4527,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R Z1579 u29 29),(R (R Z5413 u90 90) u124 124),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6634,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3750,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z845 65),(R Z4791 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1857 100),Z5822,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z2635 u52 52),Z7064,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z326 71),(R Z3980 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1101 u30 30),(R Z5116 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1996 7),Z6098,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2946 57),(R Z7527 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z520,(R Z4284 u90 90),Z520,Z520⟩,⟨Z1358,(R (R Z5298 u114 114) u115 115),Z1358,Z1358⟩,⟨(R u107 Z2230 107),Z6398,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3319⟩,⟨⟨(R u78 Z689 78),(R Z4631 u115 115),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1598,(R Z5483 u115 115),Z1598,Z1598⟩,⟨(R u107 Z2433 107),(R Z6738 u28 28),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3524⟩⟩,⟨⟨⟨Z158,Z3783,Z158,Z158⟩,⟨Z887,(R Z4836 u124 124),Z887,Z887⟩,⟨Z1898,(R Z5846 u115 115),Z1898,Z1898⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7131 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4042 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1141 7),(R Z5174 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2052 u36 36),Z6174,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z3020 57),Z7584,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z559,Z4338,Z559,Z559⟩,⟨Z1386,(R (R Z5325 u90 90) u124 124),Z1386,Z1386⟩,⟨(R u107 (R u100 Z2273 100) 107),Z6474,(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,Z3359⟩,⟨⟨(R u7 Z720 7),Z4659,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1653 u94 94),Z5505,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2463,Z6814,Z2463,Z2463⟩,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3608,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z736 71),(R (R Z4675 u114 114) u115 115),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1659,Z5604,Z1659,Z1659⟩,⟨(R Z2478 u64 64),Z6838,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R u100 Z182 100),Z3803,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z917,(R Z4857 u124 124),Z917,Z917⟩,⟨Z1905,(R (R Z5856 u114 114) u115 115),Z1905,Z1905⟩,⟨(R u62 Z2777 62),Z7155,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4122 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1149 7),(R (R Z5182 u84 84) u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u100 Z2057 100),(R Z6194 u28 28),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7592 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R Z572 u28 28),Z4356,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1391,(R Z5348 u90 90),Z1391,Z1391⟩,⟨Z2310,Z6502,Z2310,Z2310⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3649,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z780 u14 14),(R Z4715 u124 124),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u42 Z1729 42),(R (R Z5645 u115 115) u124 124),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2502,Z6893,Z2502,Z2502⟩⟩,⟨⟨(R Z271 u14 14),Z3858,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z976,(R Z4899 u124 124),Z976,Z976⟩,⟨Z1935,Z5982,Z1935,Z1935⟩,⟨(R u120 Z2853 120),Z7398,(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4182 u84 84) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1196,Z5215,Z1196,Z1196⟩,⟨Z2083,Z6258,Z2083,Z2083⟩,(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126)⟩,⟨⟨Z588,Z4454,Z588,Z588⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5398 u90 90) u115 115),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u62 Z2351 62),Z6574,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3708,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z802,(R Z4768 u90 90),Z802,Z802⟩,⟨(R u100 Z1846 100),(R (R Z5741 u114 114) u124 124),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R Z2556 u114 114) u115 115),(R Z6961 u28 28),(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩⟩,⟨⟨(R u7 Z314 7),Z3880,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u93 Z1067 93),(R (R Z5081 u84 84) u90 90),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R Z1975 u118 118),Z6046,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7496,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u78 Z477 78),(R Z4235 u115 115),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5267,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R u42 Z2160 42) u58 58),Z6354,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,(R Z3260 u125 125)⟩,⟨⟨(R u93 (R u78 Z631 78) 93),Z4539,(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨Z1584,(R Z5441 u124 124),Z1584,Z1584⟩,⟨Z2411,Z6670,Z2411,Z2411⟩,Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3759,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z854 65),(R (R Z4797 u90 90) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1862 100),(R (R Z5830 u115 115) u124 124),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2735,Z7082,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z331 71),Z3992,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1114,(R (R Z5142 u84 84) u114 114),Z1114,Z1114⟩,⟨(R u71 Z2013 71),Z6122,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2952 121),Z7536,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4298 u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1366 u28 28),(R (R Z5305 u115 115) u124 124),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u107 Z2236 107),Z6418,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3328⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z4642 u124 124),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5490,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2439 107),Z6760,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3612,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z745 71),(R Z4680 u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1672 1),(R Z5626 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2482,Z6852,Z2482,Z2482⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3818,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z926,(R Z4881 u124 124),Z926,Z926⟩,⟨Z1914,(R (R Z5864 u115 115) u124 124),Z1914,Z1914⟩,⟨(R u62 Z2790 62),(R Z7192 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4131 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1165 71),(R Z5193 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u120 (R u100 Z2062 100) 120),Z6210,(R u120 (R u100 Z2062 100) 120),(R u120 (R u100 Z2062 100) 120)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7638,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z576,Z4366,Z576,Z576⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z5367 u90 90) u114 114),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2320,Z6518,Z2320,Z2320⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3665,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u78 Z785 78),(R Z4731 u124 124),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u100 Z1751 100),Z5725,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2506,Z6897,Z2506,Z2506⟩⟩,⟨⟨Z289,Z3862,Z289,Z289⟩,⟨Z1023,(R Z5058 u84 84),Z1023,Z1023⟩,⟨Z1940,Z5998,Z1940,Z1940⟩,⟨(R u120 Z2860 120),Z7405,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4190 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1210,Z5221,Z1210,Z1210⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6294,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R Z3232 u64 64)⟩,⟨⟨Z592,Z4466,Z592,Z592⟩,⟨Z1558,(R (R (R Z5403 u90 90) u114 114) u115 115),Z1558,Z1558⟩,⟨(R u62 Z2362 62),Z6590,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3715,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z811,(R Z4778 u114 114),Z811,Z811⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z5748 u124 124),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z6996 u28 28),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩⟩,⟨⟨(R u71 Z318 71),Z3884,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1079,(R (R Z5087 u84 84) u90 90),Z1079,Z1079⟩,⟨(R u7 Z1984 7),(R Z6062 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2939 57),Z7508,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z499,(R Z4248 u124 124),Z499,Z499⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5290 u124 124),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u107 Z2220 107),Z6366,(R u107 Z2220 107),(R u107 Z2220 107)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u93 Z644 93),Z4552,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1589,(R Z5458 u114 114),Z1589,Z1589⟩,⟨(R Z2426 u43 43),Z6698,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3506⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3764,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z869,Z4809,Z869,Z869⟩,⟨Z1871,(R Z5837 u124 124),Z1871,Z1871⟩,⟨Z2743,Z7089,Z2743,Z2743⟩⟩,⟨⟨(R u7 Z335 7),Z4006,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5165 u84 84),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u71 Z2021 71),Z6138,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2957 121),Z7554,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z547,(R (R Z4307 u90 90) u124 124),Z547,Z547⟩,⟨Z1373,(R Z5314 u90 90),Z1373,Z1373⟩,⟨(R u107 Z2240 107),Z6434,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3339⟩,⟨⟨Z705,Z4647,Z705,Z705⟩,⟨Z1637,(R Z5495 u114 114),Z1637,Z1637⟩,⟨(R u107 Z2446 107),Z6782,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3616,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z751 71),(R Z4691 u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1695 65),(R Z5633 u115 115),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2487,Z6885,Z2487,Z2487⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3823,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z943,Z4885,Z943,Z943⟩,⟨Z1922,Z5923,Z1922,Z1922⟩,⟨Z2839,Z7234,Z2839,Z2839⟩⟩,⟨⟨Z386,(R Z4160 u84 84),Z386,Z386⟩,⟨(R u71 Z1172 71),(R Z5201 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u100 Z2069 100),Z6230,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7743 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z580,Z4440,Z580,Z580⟩,⟨(R (R Z1445 u84 84) u124 124),(R Z5372 u90 90),(R (R Z1445 u84 84) u124 124),(R (R Z1445 u84 84) u124 124)⟩,⟨Z2330,(R Z6538 u28 28),Z2330,Z2330⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3677,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z794,(R Z4755 u84 84),Z794,Z794⟩,⟨(R Z1788 u36 36),(R Z5730 u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u57 Z2515 57),Z6926,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u78 Z293 78),Z3868,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1049 u29 29),(R Z5066 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1950,Z6014,Z1950,Z1950⟩,⟨(R u120 (R u116 Z2909 116) 120),Z7412,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u65 Z431 65),Z4211,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u120 Z1223 120),(R Z5241 u114 114),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u42 Z2141 42),(R Z6310 u28 28),(R u42 Z2141 42),(R u42 Z2141 42)⟩,Z3244⟩,⟨⟨Z597,Z4523,Z597,Z597⟩,⟨Z1572,(R (R Z5408 u90 90) u115 115),Z1572,Z1572⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6614,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3738,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u1 Z823 1),(R Z4784 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5818 u115 115),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R (R Z2586 u52 52) u58 58),Z7049,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩⟩,⟨⟨(R u71 Z322 71),Z3923,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1097 u30 30),(R (R Z5096 u84 84) u114 114),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1992 7),Z6082,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2943 57),(R Z7522 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4263 u90 90),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5294,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u107 Z2224 107),Z6382,(R u107 Z2224 107),(R u107 Z2224 107)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u78 Z683 78),(R Z4627 u114 114),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u93 Z1594 93),Z5463,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2430,Z6734,Z2430,Z2430⟩,Z3519⟩⟩,⟨⟨⟨Z141,Z3778,Z141,Z141⟩,⟨Z882,Z4831,Z882,Z882⟩,⟨Z1893,(R Z5842 u114 114),Z1893,Z1893⟩,⟨Z2758,Z7114,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z339 7),(R Z4030 u115 115),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1135 7),(R Z5171 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2030,Z6154,Z2030,Z2030⟩,⟨(R (R u121 Z2964 121) u125 125),Z7565,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z553,Z4319,Z553,Z553⟩,⟨Z1379,(R (R Z5321 u90 90) u114 114),Z1379,Z1379⟩,⟨(R u42 Z2255 42),(R Z6454 u28 28),(R u42 Z2255 42),(R u42 Z2255 42)⟩,Z3353⟩,⟨⟨(R u7 Z714 7),(R Z4655 u115 115),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1642,(R (R Z5501 u115 115) u124 124),Z1642,Z1642⟩,⟨Z2458,(R Z6796 u28 28),Z2458,Z2458⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z776,(R (R Z4704 u115 115) u124 124),Z776,Z776⟩,⟨Z1706,(R (R Z5638 u114 114) u115 115),Z1706,Z1706⟩,⟨Z2495,Z6889,Z2495,Z2495⟩⟩,⟨⟨Z247,Z3833,Z247,Z247⟩,⟨(R (R Z968 u84 84) u115 115),(R (R Z4892 u114 114) u124 124),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨Z1927,Z5966,Z1927,Z1927⟩,⟨(R Z2848 u56 56),Z7261,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4170 u84 84) u115 115),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1182,(R (R Z5206 u90 90) u124 124),Z1182,Z1182⟩,⟨(R u120 (R u100 Z2073 100) 120),Z6246,(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,⟨⟨Z584,(R Z4446 u114 114),Z584,Z584⟩,⟨(R u93 Z1487 93),(R Z5393 u90 90),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2344 u125 125),(R Z6554 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3425⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3692,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u78 Z798 78),(R (R Z4762 u84 84) u114 114),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u100 Z1792 100),Z5734,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u57 Z2525 57),Z6950,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u7 Z306 7),Z3876,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1056,(R (R Z5073 u84 84) u90 90),Z1056,Z1056⟩,⟨Z1957,Z6031,Z1957,Z1957⟩,⟨(R u120 Z2913 120),(R Z7449 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u42 Z456 42),Z4226,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1235,Z5261,Z1235,Z1235⟩,⟨(R u42 Z2151 42),Z6334,(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z3255⟩,⟨⟨(R Z625 u29 29),(R Z4529 u114 114),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1580 93),(R Z5414 u90 90),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2401,Z6638,Z2401,Z2401⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3753,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z847 65),(R Z4792 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R (R Z5823 u114 114) u115 115),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R Z2637 u52 52),Z7068,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z327 71),Z3984,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1102 u30 30),(R (R Z5121 u84 84) u114 114),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1997 7),Z6102,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2947 57),(R Z7530 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z522,(R Z4286 u90 90),Z522,Z522⟩,⟨(R Z1362 u28 28),(R Z5299 u114 114),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u107 Z2232 107),Z6402,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3321⟩,⟨⟨(R u78 Z691 78),(R Z4632 u115 115),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1604,Z5484,Z1604,Z1604⟩,⟨(R u107 Z2434 107),Z6744,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3525⟩⟩,⟨⟨⟨Z162,Z3786,Z162,Z162⟩,⟨(R (R Z911 u84 84) u90 90),Z4837,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1899,(R Z5848 u124 124),Z1899,Z1899⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7132 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4043 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1143 7),(R (R Z5176 u84 84) u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2053 u36 36) u56 56),Z6178,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R u57 Z3022 57),(R Z7588 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z561,Z4342,Z561,Z561⟩,⟨Z1387,(R Z5326 u90 90),Z1387,Z1387⟩,⟨(R u107 Z2275 107),Z6478,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3372⟩,⟨⟨(R u7 Z722 7),(R Z4666 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1654 u94 94),(R Z5508 u124 124),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2467,Z6825,Z2467,Z2467⟩,Z3572⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40839 ok40839)
