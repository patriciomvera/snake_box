import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s41839 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490135) (lf 8191327236412815376420) (lf 57349)) (node (lf 11476983971) (lf 1278078) (lf 11476983971) (lf 11476983971)) (node (lf 1712325) (lf 1026920782142144566) (lf 1712325) (lf 1712325)) (node (lf 15906676901) (lf 1103473177566429196) (lf 15906676901) (lf 15906676901))) (node (node (lf 1188972292932182022) (lf 1278087) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 130303739125901) (lf 125358016593996) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040845519) (lf 1080966177365033014) (lf 16040845519) (lf 16040845519)) (node (lf 131957436235950) (lf 1103486373450989606) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 11879456909) (lf 12885229579) (lf 11879456909) (lf 11879456909)) (node (lf 169328146415636) (lf 126455381196902) (lf 169328146415636) (lf 169328146415636)) (node (lf 48934106488855) (lf 123157785591904) (lf 48934106488855) (lf 48934106488855)) (node (lf 206716307161176) (lf 6051252706886319079432) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 6862900449933387776138) (lf 112157300195335) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115624272032) (lf 116559775957032) (lf 106115624272032) (lf 106115624272032)) (node (lf 14832803997) (lf 1035944469642133588) (lf 14832803997) (lf 14832803997)) (node (lf 3162407) (lf 8191246162823429537812) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335429) (lf 3375461) (lf 999900283755282474) (lf 1335429)) (node (lf 125355869642914) (lf 1523884) (lf 125355869642914) (lf 125355869642914)) (node (lf 13893198019) (lf 112163072344140) (lf 13893198019) (lf 13893198019)) (node (lf 16577781959) (lf 1103489670777962516) (lf 16577781959) (lf 16577781959))) (node (node (lf 95117487743109) (lf 13691314252) (lf 95117487743109) (lf 95117487743109)) (node (lf 4228243499) (lf 126458199326806) (lf 4228243499) (lf 4228243499)) (node (lf 15101206733) (lf 8855392018564662329398) (lf 15101206733) (lf 15101206733)) (node (lf 132507191877809) (lf 134702523875376) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14161191059) (lf 11543592971) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 123157785837664) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068487) (lf 1035944475413495892) (lf 135804653068487) (lf 135804653068487)) (node (lf 3187075) (lf 972878683709308936) (lf 3187075) (lf 3187075))) (node (node (lf 4228128799) (lf 1117010364661170262) (lf 4228128799) (lf 4228128799)) (node (lf 8338874188302428700867) (lf 112162668904488) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025162959) (lf 8855473100950141190230) (lf 123710025162959) (lf 123710025162959)) (node (lf 3244337) (lf 972878684648833046) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483101701) (lf 3244399) (lf 891820490707484740) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 117659958689846) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121509793849485) (lf 1026937274816561236) (lf 121509793849485) (lf 121509793849485)) (node (lf 2040037) (lf 1103503964563554326) (lf 2040037) (lf 2040037))) (node (node (lf 385055) (lf 16644104312) (lf 385055) (lf 385055)) (node (lf 1450033) (lf 15435907174) (lf 1450033) (lf 1450033)) (node (lf 14430150867) (lf 8855473083357955145782) (lf 14430150867) (lf 14430150867)) (node (lf 2007219) (lf 134706147819630) (lf 2007219) (lf 2007219))) (node (node (lf 116558232961156) (lf 100064618856502) (lf 116558232961156) (lf 116558232961156)) (node (lf 16644571321) (lf 12886179966) (lf 16644571321) (lf 16644571321)) (node (lf 1549304248486510676) (lf 126456723128422) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 3195149) (lf 7231790286609372577804) (lf 3195149) (lf 3195149))) (node (node (lf 14966579351) (lf 1117018060974129252) (lf 14966579351) (lf 14966579351)) (node (lf 13758931077) (lf 963882476215304232) (lf 13758931077) (lf 13758931077)) (node (lf 123710025179345) (lf 1035953265735155812) (lf 123710025179345) (lf 123710025179345)) (node (lf 3547567) (lf 6493992592248802672672) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 3424633) (lf 1071975470918910040) (lf 13221798021)) (node (lf 1342097980609806346) (lf 16107651184) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 7449747535) (lf 1035953270164340836) (lf 7449747535) (lf 7449747535)) (node (lf 1957999) (lf 1103512761327796256) (lf 1957999) (lf 1957999))) (node (node (lf 1695903) (lf 123155772399712) (lf 1695903) (lf 1695903)) (node (lf 1080961229026328720) (lf 117658213859368) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1531270608053633044) (lf 1026932877709574220) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523800679) (lf 1103500669518282826) (lf 8523800679) (lf 8523800679))) (node (node (lf 963870385950048390) (lf 12483354750) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115691405487) (lf 123155772325984) (lf 106115691405487) (lf 106115691405487)) (node (lf 14967005387) (lf 9150593979034708475980) (lf 14967005387) (lf 14967005387)) (node (lf 3277079) (lf 882806691430170636) (lf 3277079) (lf 3277079))) (node (node (lf 1008894837821505680) (lf 1117024657037197323) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13893165251) (lf 117656200593448) (lf 13893165251) (lf 13893165251)) (node (lf 6913024067) (lf 1103473177297993736) (lf 6913024067) (lf 6913024067)) (node (lf 3342667) (lf 7305658340891777351716) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548869) (lf 3162463) (lf 7969786164642314584102) (lf 548869)) (node (lf 15235113123) (lf 1572904) (lf 15235113123) (lf 15235113123)) (node (lf 1613961) (lf 1116992774689718326) (lf 1613961) (lf 1613961)) (node (lf 1892455) (lf 1103489670241091596) (lf 1892455) (lf 1892455))) (node (node (lf 221195) (lf 1105960) (lf 221195) (lf 221195)) (node (lf 130303739076749) (lf 136353133035596) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192781) (lf 105565330948150) (lf 62128917192781) (lf 62128917192781)) (node (lf 131407076245678) (lf 1103496269055787046) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14026940553) (lf 123154362794024) (lf 14026940553) (lf 14026940553)) (node (lf 11437512784544503578662) (lf 11544002686) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103367511432038939215151126) (lf 125356808847460) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16711884985) (lf 7305649318299359805448) (lf 16711884985) (lf 16711884985))) (node (node (lf 86322065875085) (lf 1008922871206674439) (lf 86322065875085) (lf 86322065875085)) (node (lf 4765294659) (lf 126455380754472) (lf 4765294659) (lf 4765294659)) (node (lf 53332690001951) (lf 116556689129556) (lf 53332690001951) (lf 53332690001951)) (node (lf 3309863) (lf 828750302432985110) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335431) (lf 3506533) (lf 909828291610361904) (lf 1335431)) (node (lf 1368103) (lf 14362706006) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 125357211877476) (lf 44535388921869) (lf 44535388921869)) (node (lf 127008828350631) (lf 1103503964429336596) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 112710479093893) (lf 14362001415) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449600047) (lf 14362329174) (lf 7449600047) (lf 7449600047)) (node (lf 123709085556881) (lf 8855401025763917086774) (lf 123709085556881) (lf 123709085556881)) (node (lf 16174948529) (lf 1103492971191943216) (lf 16174948529) (lf 16174948529))) (node (node (lf 12013756563) (lf 11543830654) (lf 12013756563) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 131953878859888) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571270) (lf 116561118478420) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3260675) (lf 7969930263337716285448) (lf 3260675) (lf 3260675))) (node (node (lf 6375596059) (lf 1035951068658057312) (lf 6375596059) (lf 6375596059)) (node (lf 55531042086981) (lf 125356808634408) (lf 55531042086981) (lf 55531042086981)) (node (lf 1008928926440472734) (lf 9150666042126304673878) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3424565) (lf 7969876227838769135638) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630618117) (lf 3375473) (lf 909835988728627270) (lf 4630618117)) (node (lf 819750800901554310) (lf 12214681654) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121510062301325) (lf 1117009267364134996) (lf 121510062301325) (lf 121510062301325)) (node (lf 58830516477995) (lf 134702523695130) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1187979) (lf 10469310475) (lf 1187979) (lf 1187979)) (node (lf 11216124826914795094032) (lf 16107044970) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1761491) (lf 1080963974583681078) (lf 1761491) (lf 1761491)) (node (lf 1859795) (lf 1103500668712976446) (lf 1859795) (lf 1859795))) (node (node (lf 47830836371475) (lf 123157785665632) (lf 47830836371475) (lf 47830836371475)) (node (lf 102816351084699) (lf 1008922875233304660) (lf 102816351084699) (lf 102816351084699)) (node (lf 136903762043093) (lf 8265096220299510841420) (lf 136903762043093) (lf 136903762043093)) (node (lf 3162383) (lf 7969660049559096819724) (lf 3162383) (lf 3162383))) (node (node (lf 1297089471455674384) (lf 126450951569415) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 125908377247941) (lf 112158642372648) (lf 125908377247941) (lf 125908377247941)) (node (lf 123709890896033) (lf 125352782151780) (lf 123709890896033) (lf 123709890896033)) (node (lf 3293509) (lf 7674593220167616217120) (lf 3293509) (lf 3293509)))) (node (node (node (lf 188423) (lf 3539321) (lf 7969930296323065118788) (lf 188423)) (node (lf 96218878664867) (lf 14228652116) (lf 96218878664867) (lf 96218878664867)) (node (lf 6375989319) (lf 125355869323364) (lf 6375989319) (lf 6375989319)) (node (lf 69826572574823) (lf 134702523777060) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1140957193) (lf 126454307283046) (lf 1140957193) (lf 1140957193)) (node (lf 450611) (lf 10469851176) (lf 450611) (lf 450611)) (node (lf 119311307415701) (lf 963886880972783700) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986798647) (lf 1103512764549021776) (lf 7986798647) (lf 7986798647))) (node (node (lf 1270031589404983306) (lf 116561118134283) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 105015911309487) (lf 125354795581540) (lf 105015911309487) (lf 105015911309487)) (node (lf 122060556353738) (lf 112158642618444) (lf 122060556353738) (lf 122060556353738)) (node (lf 3195163) (lf 972878683977744396) (lf 3195163) (lf 3195163))) (node (node (lf 1008911880453062800) (lf 1409180) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8486466157489704943750) (lf 123153758814248) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15369789635) (lf 1103486371437723656) (lf 15369789635) (lf 15369789635)) (node (lf 3178833) (lf 828759099465662500) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548875) (lf 3318163) (lf 909828290939273254) (lf 548875)) (node (lf 55528088969251) (lf 15033172008) (lf 55528088969251) (lf 55528088969251)) (node (lf 1777801) (lf 116560716202068) (lf 1777801) (lf 1777801)) (node (lf 13208400242012121219110) (lf 1103512759985618956) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1269899) (lf 12214919222) (lf 1269899) (lf 1269899)) (node (lf 1062944631225090188) (lf 125358553464916) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12396716465226540220432) (lf 8265060179407863906358) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 202317723713584) (lf 1103478677137915946) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 7674638256168252833928) (lf 136347495235595) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 101717107957927) (lf 1026920781068402742) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804653084887) (lf 136351925076074) (lf 135804653084887) (lf 135804653084887)) (node (lf 1941725) (lf 7969741112153366380552) (lf 1941725) (lf 1941725))) (node (node (lf 720662262378037388) (lf 1117009265149542484) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13356277955) (lf 11543756840) (lf 13356277955) (lf 13356277955)) (node (lf 69825364418591) (lf 8486511197877514797142) (lf 69825364418591) (lf 69825364418591)) (node (lf 3522857) (lf 6494001593950499291158) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1597579) (lf 3424615) (lf 1071957878195994672) (lf 1597579)) (node (lf 56628003282983) (lf 1409130) (lf 56628003282983) (lf 56628003282983)) (node (lf 1495237412451287052) (lf 136352328155256) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 9076870067985174806694) (lf 1103473178237517846) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7526974222789667537028) (lf 15436144742) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040468655) (lf 131956428636256) (lf 16040468655) (lf 16040468655)) (node (lf 16174948497) (lf 1008906379203444790) (lf 16174948497) (lf 16174948497)) (node (lf 974899) (lf 1103512762401538096) (lf 974899) (lf 974899))) (node (node (lf 5704425491) (lf 963870384875814966) (lf 5704425491) (lf 5704425491)) (node (lf 9076653869361651826838) (lf 116561118724180) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061472918) (lf 1080987068757049440) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3383707) (lf 5682263784414951669772) (lf 3383707) (lf 3383707))) (node (node (lf 10805829787) (lf 1080987064931844192) (lf 10805829787) (lf 10805829787)) (node (lf 11953940561512599404548) (lf 12483280936) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 53332689952801) (lf 9150612004428334268512) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359031) (lf 8191327228716233981974) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000343173) (lf 3482023) (lf 936859785516154954) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 1573050) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8707854109071898132676) (lf 117659287765078) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1630361895557480490) (lf 1103478676466827296) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1695889) (lf 12483526791) (lf 1695889) (lf 1695889)) (node (lf 132503030849709) (lf 16107159664) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728659) (lf 123158188736608) (lf 1728659) (lf 1728659)) (node (lf 2040053) (lf 1103500669115629636) (lf 2040053) (lf 2040053))) (node (node (lf 10256777044238822162438) (lf 126456320278535) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 102816283967642) (lf 116558702559316) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101272277) (lf 9150539935839179931724) (lf 15101272277) (lf 15101272277)) (node (lf 3293455) (lf 7453178237092054122508) (lf 3293455) (lf 3293455))) (node (node (lf 106113677910173) (lf 131948912394247) (lf 106113677910173) (lf 106113677910173)) (node (lf 8412670172895966150788) (lf 116555346772008) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1013431976714698912) (lf 1117019159881777254) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3227975) (lf 909828290536620064) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1237127) (lf 3359103) (lf 7969930297422576746566) (lf 1237127)) (node (lf 6862972516324592599178) (lf 15436611686) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027448519) (lf 126455380951142) (lf 14027448519) (lf 14027448519)) (node (lf 69826572574767) (lf 1103492970386636836) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 2214731785) (lf 136349911933048) (lf 2214731785) (lf 2214731785)) (node (lf 12282388643) (lf 100067102130230) (lf 12282388643) (lf 12282388643)) (node (lf 9003002017000365523092) (lf 1080980471284629588) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130743) (lf 5460866824533992112136) (lf 16712130743) (lf 16712130743))) (node (node (lf 10671595675) (lf 125357211287559) (lf 10671595675) (lf 10671595675)) (node (lf 864796144030826654) (lf 131951865233514) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1843421) (lf 8412724220483030745172) (lf 1843421) (lf 1843421)) (node (lf 3326235) (lf 8191029990041315360788) (lf 3326235) (lf 3326235))) (node (node (lf 2886000675) (lf 13691486284) (lf 2886000675) (lf 2886000675)) (node (lf 13356277897) (lf 1080990361923141672) (lf 13356277897) (lf 13356277897)) (node (lf 1035953273856082082) (lf 1103496267042521096) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3342673) (lf 7969786163542802956324) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 1071957877524906022) (lf 77978150488493595035746308)) (node (lf 10773348921001831055364) (lf 16107044904) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 99740291179273090748661770) (lf 12483657834) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15504007335) (lf 1103473178103300116) (lf 15504007335) (lf 15504007335))) (node (node (lf 1206973497100812292) (lf 1523723) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3288719399) (lf 136353669906516) (lf 3288719399) (lf 3288719399)) (node (lf 132505178595533) (lf 8265096208204882935862) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192107217) (lf 1103492970789290026) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1812127763) (lf 112161729380363) (lf 1812127763) (lf 1812127763)) (node (lf 101717107859607) (lf 100066028142646) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415255) (lf 1080976073640771660) (lf 135804250415255) (lf 135804250415255)) (node (lf 1720444884563640382) (lf 7969786148149640167432) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 990879889489035404) (lf 1008923973604081750) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13624729795) (lf 1035927976698888232) (lf 13624729795) (lf 13624729795)) (node (lf 105785658228184424395685918) (lf 8855464093750886432854) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3309867) (lf 828759098526138390) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7158066364012550996100) (lf 3441003) (lf 936853188446388286) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 12483739702) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 130306155323595) (lf 1117004869317623884) (lf 130306155323595) (lf 130306155323595)) (node (lf 1974503) (lf 1103489670912180246) (lf 1974503) (lf 1974503))) (node (node (lf 385041) (lf 1138794) (lf 385041) (lf 385041)) (node (lf 12819226791) (lf 15301689444) (lf 12819226791) (lf 12819226791)) (node (lf 5839167571) (lf 8486529194683838267446) (lf 5839167571) (lf 5839167571)) (node (lf 1666396739890462770) (lf 134703731900490) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 117108525670533) (lf 1035927978913873974) (lf 117108525670533) (lf 117108525670533)) (node (lf 136352328261814) (lf 126456723374182) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426882133) (lf 1080989267780304996) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260681) (lf 6272559594774731063308) (lf 3260681) (lf 3260681))) (node (node (lf 10671579287) (lf 123154363039840) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289283) (lf 123158187999272) (lf 117111747289283) (lf 117111747289283)) (node (lf 1585320401457250336) (lf 1035951068054077536) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3244351) (lf 972878684917268506) (lf 3244351) (lf 3244351)))) (node (node (node (lf 11074117765) (lf 3424627) (lf 972891881070067792) (lf 11074117765)) (node (lf 26940786647049) (lf 15033909344) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695823) (lf 123156845903968) (lf 1695823) (lf 1695823)) (node (lf 15906676941) (lf 1103490771094913056) (lf 15906676941) (lf 15906676941))) (node (node (lf 1302663) (lf 112160656121932) (lf 1302663) (lf 1302663)) (node (lf 132503030833297) (lf 12483526696) (lf 132503030833297) (lf 132503030833297)) (node (lf 46734814781461) (lf 131954281758832) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523817079) (lf 1103500669249847366) (lf 8523817079) (lf 8523817079))) (node (node (lf 118209782145171) (lf 131953878499335) (lf 118209782145171) (lf 118209782145171)) (node (lf 69823216672799) (lf 1026943870812586080) (lf 69823216672799) (lf 69823216672799)) (node (lf 1117015867454570708) (lf 8486466156383682871372) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3227925) (lf 828753600296828940) (lf 3227925) (lf 3227925))) (node (node (lf 123705863938193) (lf 136347495776267) (lf 123705863938193) (lf 123705863938193)) (node (lf 12027736546106338197510) (lf 1008923970718318632) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 6913040483) (lf 1103464381204840456) (lf 6913040483) (lf 6913040483)) (node (lf 3162443) (lf 7969876233336327274528) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9740061023700435124228) (lf 3473791) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 97318390292621) (lf 1572990) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 1117024660526923888) (lf 14966972619) (lf 14966972619)) (node (lf 69826438291503) (lf 1103512761596231716) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5436088337) (lf 11543052299) (lf 5436088337) (lf 5436088337)) (node (lf 837769598262853778) (lf 116559776546900) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48934106587159) (lf 1117010367815286870) (lf 48934106587159) (lf 48934106587159)) (node (lf 1117028512710705334) (lf 6124994647185017716744) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 102815008776339) (lf 136352327729163) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115691323553) (lf 100067101294632) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101305045) (lf 9150593983432754987092) (lf 15101305045) (lf 15101305045)) (node (lf 3277089) (lf 828753600833699860) (lf 3277089) (lf 3277089))) (node (node (lf 11208532131) (lf 15436316774) (lf 11208532131) (lf 11208532131)) (node (lf 1777863) (lf 131949851967528) (lf 1777863) (lf 1777863)) (node (lf 1603336999258325028) (lf 1103463281961631756) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473749) (lf 936849888569327652) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 90117) (lf 3178841) (lf 828755801064947750) (lf 90117)) (node (lf 12013854883) (lf 1409064) (lf 12013854883) (lf 12013854883)) (node (lf 14027366537) (lf 1035927981396901942) (lf 14027366537) (lf 14027366537)) (node (lf 15369543845) (lf 1103478675124649996) (lf 15369543845) (lf 15369543845))) (node (node (lf 79174032212100) (lf 1277963) (lf 79174032212100) (lf 79174032212100)) (node (lf 97318390243469) (lf 126457528238156) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781650092566125297862) (lf 918839889314283574) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1080995317645164718) (lf 1103489671985922086) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 14026940557) (lf 112155286634503) (lf 14026940557) (lf 14026940557)) (node (lf 1499191) (lf 11544002666) (lf 1499191) (lf 1499191)) (node (lf 47834326425623) (lf 125356808683620) (lf 47834326425623) (lf 47834326425623)) (node (lf 25233924184) (lf 6125039683181291503624) (lf 25233924184) (lf 25233924184))) (node (node (lf 88521223397525) (lf 112157300195339) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115624206496) (lf 117659287601192) (lf 106115624206496) (lf 106115624206496)) (node (lf 14832738461) (lf 8855473099850629562452) (lf 14832738461) (lf 14832738461)) (node (lf 3211559) (lf 7674755343157132083220) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597573) (lf 3391845) (lf 855785096081817648) (lf 1597573)) (node (lf 1026915284114751620) (lf 1573036) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 927853687049044106) (lf 116561118855252) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16577781927) (lf 1103490770289606676) (lf 16577781927) (lf 16577781927))) (node (node (lf 95118293082253) (lf 14227767303) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468971) (lf 14362165334) (lf 7449468971) (lf 7449468971)) (node (lf 16174948557) (lf 954863185017077814) (lf 16174948557) (lf 16174948557)) (node (lf 16175177937) (lf 1103486374122078256) (lf 16175177937) (lf 16175177937))) (node (node (lf 10403111059) (lf 136350985674872) (lf 10403111059) (lf 10403111059)) (node (lf 105015642742935) (lf 125356809093220) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976533143) (lf 116561118314580) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195139) (lf 999900281473581064) (lf 3195139) (lf 3195139))) (node (node (lf 6375612447) (lf 117656804900950) (lf 6375612447) (lf 6375612447)) (node (lf 1613893) (lf 116560715481128) (lf 1613893) (lf 1613893)) (node (lf 123710025162911) (lf 1035945570495938646) (lf 123710025162911) (lf 123710025162911)) (node (lf 3260721) (lf 999900282413105174) (lf 3260721) (lf 3260721)))) (node (node (node (lf 4630585349) (lf 3285391) (lf 909834889216999492) (lf 4630585349)) (node (lf 100617059360931) (lf 123157516910646) (lf 100617059360931) (lf 100617059360931)) (node (lf 130305886871693) (lf 1035944474071318612) (lf 130305886871693) (lf 130305886871693)) (node (lf 2040049) (lf 1103512760656707606) (lf 2040049) (lf 2040049))) (node (node (lf 647199) (lf 16644137080) (lf 647199) (lf 647199)) (node (lf 62125695688745) (lf 131956831289446) (lf 62125695688745) (lf 62125695688745)) (node (lf 1745107) (lf 1035927978309894198) (lf 1745107) (lf 1745107)) (node (lf 2023651) (lf 1103489673596534846) (lf 2023651) (lf 2023651))) (node (node (lf 954848892909928580) (lf 12886425611) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015911276715) (lf 1026932875696308300) (lf 105015911276715) (lf 105015911276715)) (node (lf 1549304248956297302) (lf 131954281152618) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3244301) (lf 7305577262904345001996) (lf 3244301) (lf 3244301))) (node (node (lf 14966841503) (lf 1117018059967332363) (lf 14966841503) (lf 14966841503)) (node (lf 15369674949) (lf 1035940071326973992) (lf 15369674949) (lf 15369674949)) (node (lf 123710025179297) (lf 8855473108646722584676) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178821) (lf 828752502127362080) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7231862348606289805445) (lf 3449251) (lf 1071978769453793374) (lf 7231862348606289805445)) (node (lf 10994736874783047434250) (lf 16644522104) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5302214727) (lf 125355869159524) (lf 5302214727) (lf 5302214727)) (node (lf 62129856929895) (lf 1103473179177041956) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695919) (lf 125354795368455) (lf 1695919) (lf 1695919)) (node (lf 1080969475564880016) (lf 123155772080168) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1531272257522401300) (lf 1035940076964331596) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8523800663) (lf 1103512764146368586) (lf 8523800663) (lf 8523800663))) (node (node (lf 963870386419851398) (lf 12483280907) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 106115691405471) (lf 1035953269090599012) (lf 106115691405471) (lf 106115691405471)) (node (lf 14967005339) (lf 1008918475173527628) (lf 14967005339) (lf 14967005339)) (node (lf 3293463) (lf 891813890684928012) (lf 3293463) (lf 3293463))) (node (node (lf 1008911880453079196) (lf 136348502573176) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 15503777987) (lf 1035951066443415592) (lf 15503777987) (lf 15503777987)) (node (lf 6913024035) (lf 1103475376321282056) (lf 6913024035) (lf 6913024035)) (node (lf 3375437) (lf 7969741127546529169444) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 155655) (lf 3211615) (lf 855785095410728998) (lf 155655)) (node (lf 8338730055520019054755) (lf 13690830888) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1777873) (lf 100067101884470) (lf 1777873) (lf 1777873)) (node (lf 61029808365639) (lf 1103490769752735756) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 352267) (lf 327691) (lf 352267) (lf 352267)) (node (lf 792728653582860428) (lf 13691240524) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62127843418129) (lf 1080969475899916342) (lf 62127843418129) (lf 62127843418129)) (node (lf 1974385) (lf 1103500667102363686) (lf 1974385) (lf 1974385))) (node (node (lf 11879587985) (lf 123151745089547) (lf 11879587985) (lf 11879587985)) (node (lf 11437512784544503578646) (lf 918834390011314230) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 119311441748167) (lf 126456320311398) (lf 119311441748167) (lf 119311441748167)) (node (lf 1121531563521802424) (lf 7969732104954111623176) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 88521223348365) (lf 1008922871206674443) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033730115) (lf 11543593000) (lf 5033730115) (lf 5033730115)) (node (lf 69825498701903) (lf 9150666041026793046100) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326247) (lf 6125057705276382412822) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597575) (lf 3539301) (lf 936849889374634032) (lf 1597575)) (node (lf 30239321546787) (lf 15033794656) (lf 30239321546787) (lf 30239321546787)) (node (lf 42336231399437) (lf 126456723505254) (lf 42336231399437) (lf 42336231399437)) (node (lf 135805726941383) (lf 1103512760522489876) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 112711552835717) (lf 14362402902) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702699) (lf 125359358771296) (lf 11879702699) (lf 11879702699)) (node (lf 132505178579089) (lf 963870384271835190) (lf 132505178579089) (lf 132505178579089)) (node (lf 1085498367919390896) (lf 1103496269726875696) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14161240211) (lf 11543756811) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 136351925371000) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191327264458147414166) (lf 1008923977160851542) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3318163) (lf 8191327221019652587528) (lf 3318163) (lf 3318163))) (node (node (lf 4228112407) (lf 123152416636935) (lf 4228112407) (lf 4228112407)) (node (lf 55530505150469) (lf 126456320278568) (lf 55530505150469) (lf 55530505150469)) (node (lf 1843297) (lf 8486529217773582450784) (lf 1843297) (lf 1843297)) (node (lf 3473717) (lf 8191237156723686408214) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630683653) (lf 3408241) (lf 972886383511928902) (lf 4630683653)) (node (lf 1035923583015338118) (lf 131953610063926) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306155323533) (lf 116559776301140) (lf 130306155323533) (lf 130306155323533)) (node (lf 1630363545429098570) (lf 1103492969715548186) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1187975) (lf 11544002571) (lf 1187975) (lf 1187975)) (node (lf 1369155862660497424) (lf 16643981418) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 14430134467) (lf 112163072458828) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 1103490773510832196) (lf 1859763) (lf 1859763))) (node (node (lf 47832447049751) (lf 125356808634375) (lf 47832447049751) (lf 47832447049751)) (node (lf 104466155454634) (lf 1035944472997576788) (lf 104466155454634) (lf 104466155454634)) (node (lf 15101272279) (lf 8486457149184428113996) (lf 15101272279) (lf 15101272279)) (node (lf 3211535) (lf 8191020978444014092300) (lf 3211535) (lf 3211535))) (node (node (lf 1297089471455674384) (lf 126452897759334) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 117111747289221) (lf 963886874261880872) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709622460577) (lf 9150666049822886068324) (lf 123709622460577) (lf 123709622460577)) (node (lf 3342661) (lf 828759099197227040) (lf 3342661) (lf 3342661)))) (node (node (node (lf 319495) (lf 3187075) (lf 8191291225207982391364) (lf 319495)) (node (lf 102816082665643) (lf 14362869846) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449731143) (lf 126455380787302) (lf 7449731143) (lf 7449731143)) (node (lf 62129856897103) (lf 1103486373316771876) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 2214731789) (lf 10470088810) (lf 2214731789) (lf 2214731789)) (node (lf 417827) (lf 131951865233448) (lf 417827) (lf 417827)) (node (lf 9003002018649834406084) (lf 1008922877246570580) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986667575) (lf 1103503968992739416) (lf 7986667575) (lf 7986667575))) (node (node (lf 1270031589404983306) (lf 117660629778443) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 105015911309471) (lf 126454307045478) (lf 105015911309471) (lf 105015911309471)) (node (lf 122060556353690) (lf 8412679184486756958292) (lf 122060556353690) (lf 122060556353690)) (node (lf 3244315) (lf 999900281742016524) (lf 3244315) (lf 3244315))) (node (node (lf 1335331) (lf 12215091254) (lf 1335331) (lf 1335331)) (node (lf 14027382981) (lf 1035953265466703912) (lf 14027382981) (lf 14027382981)) (node (lf 15369789603) (lf 1103489669972656136) (lf 15369789603) (lf 15369789603)) (node (lf 3211601) (lf 7010555471708161441828) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 286739) (lf 3342687) (lf 936849888703545382) (lf 286739)) (node (lf 6778298403) (lf 15301640232) (lf 6778298403) (lf 6778298403)) (node (lf 972891882010476680) (lf 123157785968736) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 13208400238163494748198) (lf 1103464382010146836) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1400971) (lf 12214255627) (lf 1400971) (lf 1400971)) (node (lf 1062946280693858444) (lf 126458065109076) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12396716473473078771728) (lf 8412634131997808754742) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1657386792661942320) (lf 134702523826218) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1204243) (lf 9060728872) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 1035927980323160118) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610110881943) (lf 131953878614128) (lf 122610110881943) (lf 122610110881943)) (node (lf 16376496348) (lf 8781397851398063046664) (lf 16376496348) (lf 16376496348))) (node (node (lf 990879889489084564) (lf 116557293273172) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 13624713411) (lf 963870381587218472) (lf 13624713411) (lf 13624713411)) (node (lf 12913288357932668993614) (lf 1008923972731666518) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3162411) (lf 828753600967917590) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335443) (lf 3457383) (lf 8781541988576371720240) (lf 1335443)) (node (lf 56628540153895) (lf 16107536496) (lf 56628540153895) (lf 56628540153895)) (node (lf 1495239061920055308) (lf 12886311038) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16175128805) (lf 1103478675795738646) (lf 16175128805) (lf 16175128805))) (node (node (lf 7527046280383705464964) (lf 15435874315) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11745452199) (lf 136354475212896) (lf 11745452199) (lf 11745452199)) (node (lf 132506252353681) (lf 8855446061760190873654) (lf 132506252353681) (lf 132506252353681)) (node (lf 811091) (lf 134702926594110) (lf 811091) (lf 811091))) (node (node (lf 5704425477) (lf 1008906381149601846) (lf 5704425477) (lf 5704425477)) (node (lf 9076653868811560468630) (lf 117660630351958) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 1117015865776078944) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178761) (lf 5903624713299868942348) (lf 3178761) (lf 3178761))) (node (node (lf 10805829783) (lf 1117015861950873696) (lf 10805829783) (lf 10805829783)) (node (lf 13758931139) (lf 112163071557672) (lf 13758931139) (lf 13758931139)) (node (lf 53332287299617) (lf 1026943868799320160) (lf 53332287299617) (lf 53332287299617)) (node (lf 3424567) (lf 828750302701420570) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074084997) (lf 3506545) (lf 972888582535184458) (lf 11074084997)) (node (lf 26940786663461) (lf 13691732044) (lf 26940786663461) (lf 26940786663461)) (node (lf 8707854109071898132620) (lf 1080981569856733270) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175177957) (lf 134702523744288) (lf 16175177957) (lf 16175177957))) (node (node (lf 1302667) (lf 12483526795) (lf 1302667) (lf 1302667)) (node (lf 132504104607919) (lf 16644030584) (lf 132504104607919) (lf 132504104607919)) (node (lf 1744981) (lf 125357211992164) (lf 1744981) (lf 1744981)) (node (lf 2007269) (lf 1103503967650562116) (lf 2007269) (lf 2007269))) (node (node (lf 10256777044239291965446) (lf 126456320548966) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 855786745484361882) (lf 1026938373254447190) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 136904298930389) (lf 954875279644983372) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326223) (lf 8781343810401557757964) (lf 3326223) (lf 3326223))) (node (node (lf 123705863954589) (lf 131950455947370) (lf 123705863954589) (lf 123705863954589)) (node (lf 1630279) (lf 1080980466318344232) (lf 1630279) (lf 1630279)) (node (lf 1013431976446263456) (lf 131949851967594) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3260743) (lf 999900283084193824) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1368199) (lf 3383707) (lf 8191291226307494019142) (lf 1368199)) (node (lf 783720904639398026) (lf 1572970) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966989007) (lf 131952938975338) (lf 14966989007) (lf 14966989007)) (node (lf 69826438324327) (lf 1103496268921569316) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 3288473609) (lf 136349911810059) (lf 3288473609) (lf 3288473609)) (node (lf 12282388627) (lf 12483657884) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834291348) (lf 1117009268303659092) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577781975) (lf 7231754255613330292744) (lf 16577781975) (lf 16577781975))) (node (node (lf 102814874558611) (lf 125357211287563) (lf 102814874558611) (lf 102814874558611)) (node (lf 860289795624386718) (lf 136349911810154) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1810645) (lf 8486511196778003169364) (lf 1810645) (lf 1810645)) (node (lf 3178785) (lf 828750302298767380) (lf 3178785) (lf 3178785))) (node (node (lf 3422871587) (lf 14228357204) (lf 3422871587) (lf 3422871587)) (node (lf 14564335815) (lf 126452293746728) (lf 14564335815) (lf 14564335815)) (node (lf 1876069) (lf 1103500665089097736) (lf 1876069) (lf 1876069)) (node (lf 3375445) (lf 855785095276511268) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1106053) (lf 3473761) (lf 7969885243834116915238) (lf 1106053)) (node (lf 125905692565667) (lf 16643981352) (lf 125905692565667) (lf 125905692565667)) (node (lf 12175328513094792527882) (lf 131953878990960) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577847527) (lf 1103478675661520916) (lf 16577847527) (lf 16577847527))) (node (node (lf 9887797105876965343236) (lf 1572871) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 4228259887) (lf 14228111444) (lf 4228259887) (lf 4228259887)) (node (lf 15101206735) (lf 8412670160794827784246) (lf 15101206735) (lf 15101206735)) (node (lf 132507192107185) (lf 1103500667370799146) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10134659219) (lf 123156845821963) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 12886425756) (lf 135802102669479) (lf 135802102669479)) (node (lf 122609976631495) (lf 112163071967308) (lf 122609976631495) (lf 122609976631495)) (node (lf 1720444884563509310) (lf 882806691161735176) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1302559) (lf 117656804737110) (lf 1302559) (lf 1302559)) (node (lf 14161600707) (lf 1080963973643681832) (lf 14161600707) (lf 14161600707)) (node (lf 15101321431) (lf 9150611998930776129622) (lf 15101321431) (lf 15101321431)) (node (lf 3326251) (lf 855785094336987158) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1089541) (lf 3457387) (lf 972881985465417790) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 12886392886) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724082829) (lf 112161729790028) (lf 114912724082829) (lf 114912724082829)) (node (lf 2040039) (lf 1103490770423824406) (lf 2040039) (lf 2040039))) (node (node (lf 647185) (lf 16107233392) (lf 647185) (lf 647185)) (node (lf 16040452263) (lf 131956697071716) (lf 16040452263) (lf 16040452263)) (node (lf 5704933443) (lf 1026920777712959542) (lf 5704933443) (lf 5704933443)) (node (lf 2023669) (lf 134704134553680) (lf 2023669) (lf 2023669))) (node (node (lf 85771907383428) (lf 100064618692662) (lf 85771907383428) (lf 85771907383428)) (node (lf 136352328261814) (lf 12886179946) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526963769431) (lf 125357211500644) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293449) (lf 6493920523659648335884) (lf 3293449) (lf 3293449))) (node (node (lf 12819095707) (lf 123153758814219) (lf 12819095707) (lf 12819095707)) (node (lf 125908377182403) (lf 125357211287592) (lf 125908377182403) (lf 125908377182403)) (node (lf 1585320401054597152) (lf 1080987063388291168) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3277119) (lf 999900282681540634) (lf 3277119) (lf 3277119)))) (node (node (node (lf 13221601413) (lf 3252619) (lf 999913478834339920) (lf 13221601413)) (node (lf 1333091880732508196) (lf 15302344804) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 5436465227) (lf 1080987067414872160) (lf 5436465227) (lf 5436465227)) (node (lf 15906676909) (lf 1103496268653133856) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433735) (lf 116558702633044) (lf 1433735) (lf 1433735)) (node (lf 132504104607889) (lf 12886179880) (lf 132504104607889) (lf 132504104607889)) (node (lf 48933972254741) (lf 136352328269944) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147495) (lf 1103503967784779846) (lf 8121147495) (lf 8121147495))) (node (node (lf 118209782210711) (lf 131953878687856) (lf 118209782210711) (lf 118209782210711)) (node (lf 1432179319744348190) (lf 1035951070067343456) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 14967087307) (lf 963882477557563468) (lf 14967087307) (lf 14967087307)) (node (lf 3162391) (lf 828759097855049740) (lf 3162391) (lf 3162391))) (node (node (lf 123708011454621) (lf 8456585223) (lf 123708011454621) (lf 123708011454621)) (node (lf 12027736550504384708614) (lf 1026938369496236072) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7181475939) (lf 1103466580228128776) (lf 7181475939) (lf 7181475939)) (node (lf 3195211) (lf 8191237162221244547104) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1188959098322862084) (lf 3506559) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 130304007577771) (lf 116561923440716) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040714443) (lf 131952939090032) (lf 16040714443) (lf 16040714443)) (node (lf 110620845065368920025317422) (lf 1103475378334548006) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5436219409) (lf 100059182333959) (lf 5436219409) (lf 5436219409)) (node (lf 417829) (lf 117659288174678) (lf 417829) (lf 417829)) (node (lf 52232775721031) (lf 1026943872825852000) (lf 52232775721031) (lf 52232775721031)) (node (lf 2039929) (lf 6493929528659879837704) (lf 2039929) (lf 2039929))) (node (node (lf 10671579283) (lf 12886007934) (lf 10671579283) (lf 10671579283)) (node (lf 106115288670369) (lf 12483657768) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101305037) (lf 1008922873220038740) (lf 15101305037) (lf 15101305037)) (node (lf 3326241) (lf 828759098391920660) (lf 3326241) (lf 3326241))) (node (node (lf 11476967587) (lf 1278058) (lf 11476967587) (lf 11476967587)) (node (lf 14564253833) (lf 136347898544168) (lf 14564253833) (lf 14564253833)) (node (lf 195719848296484) (lf 1103464381473275916) (lf 195719848296484) (lf 195719848296484)) (node (lf 3490133) (lf 972878685588357156) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 155653) (lf 3227993) (lf 828759099599880230) (lf 155653)) (node (lf 15235080355) (lf 12214255656) (lf 15235080355) (lf 15235080355)) (node (lf 1777861) (lf 100067101720630) (lf 1777861) (lf 1777861)) (node (lf 130307497435301) (lf 134702523580428) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1138699) (lf 1278091) (lf 1138699) (lf 1138699)) (node (lf 130304007577765) (lf 13691076684) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712209) (lf 954868686333313078) (lf 1712209) (lf 1712209)) (node (lf 131957436039342) (lf 1103490771497566246) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 10805715081) (lf 112155286634507) (lf 10805715081) (lf 10805715081)) (node (lf 30239992635415) (lf 131952939335792) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232641372183) (lf 1080989267377651812) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130777) (lf 6493974564656153624584) (lf 16712130777) (lf 16712130777))) (node (node (lf 88521223397517) (lf 1117004865827602443) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115221553312) (lf 123156845821992) (lf 106115221553312) (lf 106115221553312)) (node (lf 1826911) (lf 1035944470984310868) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 8191291198819703324692) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1138823) (lf 3424613) (lf 882806693846089776) (lf 1138823)) (node (lf 125355399856260) (lf 13691617356) (lf 125355399856260) (lf 125355399856260)) (node (lf 1679437) (lf 117660630483030) (lf 1679437) (lf 1679437)) (node (lf 15503777959) (lf 1103496267847827476) (lf 15503777959) (lf 15503777959))) (node (node (lf 112710479126669) (lf 14228185172) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243495) (lf 131955757547606) (lf 4228243495) (lf 4228243495)) (node (lf 14027432081) (lf 8412679167994082541622) (lf 14027432081) (lf 14027432081)) (node (lf 16175177905) (lf 1103489672657010736) (lf 16175177905) (lf 16175177905))) (node (node (lf 12013723795) (lf 136350985551883) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322647) (lf 126456320720998) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804653068439) (lf 1080980471687282772) (lf 135804653068439) (lf 135804653068439)) (node (lf 3227907) (lf 1071957875511640072) (lf 3227907) (lf 3227907))) (node (node (lf 2080595991) (lf 1026943869403299936) (lf 2080595991) (lf 2080595991)) (node (lf 55530505150531) (lf 117660227125288) (lf 55530505150531) (lf 55530505150531)) (node (lf 14967038159) (lf 1117010363385987158) (lf 14967038159) (lf 14967038159)) (node (lf 3309873) (lf 1071957876451164182) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1409392645) (lf 3309935) (lf 936856486981271620) (lf 1409392645)) (node (lf 127005875298467) (lf 125356540198966) (lf 127005875298467) (lf 127005875298467)) (node (lf 130306155323589) (lf 116559776137300) (lf 130306155323589) (lf 130306155323589)) (node (lf 136355549855972) (lf 1103472078994309146) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 647215) (lf 1106046) (lf 647215) (lf 647215)) (node (lf 62125695639569) (lf 136354877866086) (lf 62125695639569) (lf 62125695639569)) (node (lf 14295916739) (lf 1080963973644107830) (lf 14295916739) (lf 14295916739)) (node (lf 2023635) (lf 1103490773108179006) (lf 2023635) (lf 2023635))) (node (node (lf 116558702747780) (lf 116560715898964) (lf 116558702747780) (lf 116558702747780)) (node (lf 105015911276699) (lf 1035940074951065676) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709622509781) (lf 131954281267312) (lf 123709622509781) (lf 123709622509781)) (node (lf 3260685) (lf 7453151215494289850380) (lf 3260685) (lf 3260685))) (node (node (lf 1318945) (lf 125353386295396) (lf 1318945) (lf 1318945)) (node (lf 14295801989) (lf 112157300195368) (lf 14295801989) (lf 14295801989)) (node (lf 123710025113761) (lf 1035953267077333092) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195205) (lf 6494001599448057430048) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1105927) (lf 3473785) (lf 7969885260326791331908) (lf 1105927)) (node (lf 1342130966160039946) (lf 1523838) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 6375989323) (lf 1080989266438127716) (lf 6375989323) (lf 6375989323)) (node (lf 69826572574827) (lf 1103475378200330276) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7600842271574581133446) (lf 125354795655268) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1080969475564863632) (lf 125354795368488) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 119311307530389) (lf 112162669150284) (lf 119311307530389) (lf 119311307530389)) (node (lf 8523800631) (lf 1103500669920936016) (lf 8523800631) (lf 8523800631))) (node (node (lf 7896026205551422750854) (lf 112163071557643) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115691372719) (lf 125354795417700) (lf 106115691372719) (lf 106115691372719)) (node (lf 14966939803) (lf 1035940071595622476) (lf 14966939803) (lf 14966939803)) (node (lf 3326231) (lf 909828289194442764) (lf 3326231) (lf 3326231))) (node (node (lf 8265006124671624773776) (lf 136347898544139) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14430101703) (lf 123152416636968) (lf 14430101703) (lf 14430101703)) (node (lf 7181459491) (lf 1103478674856214536) (lf 7181459491) (lf 7181459491)) (node (lf 3391821) (lf 6494019616045590200356) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 155659) (lf 3244383) (lf 882806693175001126) (lf 155659)) (node (lf 1351717) (lf 14227767336) (lf 1351717) (lf 1351717)) (node (lf 14564335753) (lf 12886425772) (lf 14564335753) (lf 14564335753)) (node (lf 61029808136231) (lf 1103496267310956556) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 614411) (lf 1409035) (lf 614411) (lf 614411)) (node (lf 1062946280693907620) (lf 117661971955796) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62128917192721) (lf 105565331111990) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856716849) (lf 1103503965637296166) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14027071633) (lf 126453166161960) (lf 14027071633) (lf 14027071633)) (node (lf 11437512780695877238806) (lf 954863187030343734) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 119311441748119) (lf 1080990366889279590) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007277) (lf 828753600028393480) (lf 2007277) (lf 2007277))) (node (node (lf 121506840682637) (lf 1008922874092453972) (lf 121506840682637) (lf 121506840682637)) (node (lf 5033746499) (lf 131952938975272) (lf 5033746499) (lf 5033746499)) (node (lf 69825498701855) (lf 1080980467258097748) (lf 69825498701855) (lf 69825498701855)) (node (lf 3408169) (lf 6493992586751244533782) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1204363) (lf 3359079) (lf 972878686393663536) (lf 1204363)) (node (lf 56627600613411) (lf 15302230116) (lf 56627600613411) (lf 56627600613411)) (node (lf 44535388872717) (lf 12886311018) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407143297191) (lf 1103469879702585366) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552966797) (lf 15301927012) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702695) (lf 126458870415456) (lf 11879702695) (lf 11879702695)) (node (lf 16175079633) (lf 8412724203990356328502) (lf 16175079633) (lf 16175079633)) (node (lf 974947) (lf 1103500667773452336) (lf 974947) (lf 974947))) (node (node (lf 7748434236364146507923) (lf 105565331185718) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 12483526782) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571222) (lf 1026938375670366294) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3350935) (lf 8781650052977196253192) (lf 3350935) (lf 3350935))) (node (node (lf 6375596055) (lf 123154362876000) (lf 6375596055) (lf 6375596055)) (node (lf 55531042021381) (lf 12483117096) (lf 55531042021381) (lf 55531042021381)) (node (lf 53332690018385) (lf 1026943867457142880) (lf 53332690018385) (lf 53332690018385)) (node (lf 3506485) (lf 8191246163922941165590) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630814725) (lf 3441009) (lf 999907981276201030) (lf 4630814725)) (node (lf 1035927981061849222) (lf 136351656640566) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121509793800333) (lf 1026938374328189014) (lf 121509793800333) (lf 121509793800333)) (node (lf 1630363545429098538) (lf 1103472079396962336) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1302673) (lf 100066028216374) (lf 1302673) (lf 1302673)) (node (lf 11216124826914795094032) (lf 1032298) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14430134419) (lf 116561118969940) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 1103492972534120516) (lf 1728691) (lf 1728691))) (node (node (lf 10256632915856606773254) (lf 125356808921188) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 104466155454618) (lf 116558702395476) (lf 104466155454618) (lf 104466155454618)) (node (lf 136904298930391) (lf 954875278302806092) (lf 136904298930391) (lf 136904298930391)) (node (lf 3244303) (lf 8781316788803793485836) (lf 3244303) (lf 3244303))) (node (node (lf 1297089471455674384) (lf 126452293746695) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 125907840311429) (lf 1008922871206674472) (lf 125907840311429) (lf 125907840311429)) (node (lf 1013431976714764496) (lf 1080989263351119972) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3162439) (lf 855785095008075808) (lf 3162439) (lf 3162439)))) (node (node (node (lf 581639) (lf 3219847) (lf 8191327254005001420868) (lf 581639)) (node (lf 102815948431523) (lf 15033958496) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449862223) (lf 1080990365949755494) (lf 7449862223) (lf 7449862223)) (node (lf 62129856897071) (lf 1103489671851704356) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 3288473613) (lf 10469851147) (lf 3288473613) (lf 3288473613)) (node (lf 417811) (lf 136349911810088) (lf 417811) (lf 417811)) (node (lf 9003002018649834406036) (lf 1026937275756085332) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712130791) (lf 1103512765085892696) (lf 16712130791) (lf 16712130791))) (node (node (lf 87421711769747) (lf 123158188318816) (lf 87421711769747) (lf 87421711769747)) (node (lf 7084410014100092207262) (lf 1080990364876013670) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 122060556288154) (lf 9150548947436481200212) (lf 122060556288154) (lf 122060556288154)) (node (lf 3277083) (lf 7674737324360576057356) (lf 3277083) (lf 3277083))) (node (node (lf 2617548835) (lf 1523868) (lf 2617548835) (lf 2617548835)) (node (lf 14564253893) (lf 125352782102568) (lf 14564253893) (lf 14564253893)) (node (lf 15504007363) (lf 1103490769484300296) (lf 15504007363) (lf 15504007363)) (node (lf 3244369) (lf 7305703376888051138596) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548883) (lf 3375457) (lf 972878685722574886) (lf 548883)) (node (lf 6778331173) (lf 15435874344) (lf 6778331173) (lf 6778331173)) (node (lf 1663051) (lf 125356809224292) (lf 1663051) (lf 1663051)) (node (lf 16040911075) (lf 1103469879568367636) (lf 16040911075) (lf 16040911075))) (node (node (lf 1663115) (lf 1523719) (lf 1663115) (lf 1663115)) (node (lf 1433647) (lf 14227947604) (lf 1433647) (lf 1433647)) (node (lf 14027448525) (lf 918834386655871030) (lf 14027448525) (lf 14027448525)) (node (lf 202317723467824) (lf 1103489672254357546) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1543675923) (lf 12483657867) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091751) (lf 100066027978806) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415303) (lf 1008918479602712652) (lf 135804250415303) (lf 135804250415303)) (node (lf 69826438225983) (lf 828759097586614280) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 990879889489084556) (lf 116556688949259) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14161584323) (lf 1008906378532012072) (lf 14161584323) (lf 14161584323)) (node (lf 12913153249393488019486) (lf 8486529212276024311894) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3195179) (lf 7969741119849947774998) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597587) (lf 3359083) (lf 882809992917844030) (lf 1597587)) (node (lf 56628540137507) (lf 16644407416) (lf 56628540137507) (lf 56628540137507)) (node (lf 114912724082885) (lf 954875282731991116) (lf 114912724082885) (lf 114912724082885)) (node (lf 1892581) (lf 134702523662358) (lf 1892581) (lf 1892581))) (node (node (lf 7527046286980976582794) (lf 1106026) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819226795) (lf 15033417824) (lf 12819226795) (lf 12819226795)) (node (lf 8855446076609906966672) (lf 9150593966940080570422) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 811059) (lf 134703329247300) (lf 811059) (lf 811059))) (node (node (lf 1243039678052057092) (lf 1026920779659116598) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 136902151184567) (lf 123158188490848) (lf 136902151184567) (lf 136902151184567)) (node (lf 1777753) (lf 1035953271506518116) (lf 1777753) (lf 1777753)) (node (lf 3211529) (lf 6051198665889813790732) (lf 3211529) (lf 3211529))) (node (node (lf 12819112095) (lf 1117015860944044043) (lf 12819112095) (lf 12819112095)) (node (lf 14295802051) (lf 116561118134312) (lf 14295802051) (lf 14295802051)) (node (lf 1585320401457315920) (lf 1035951066711900256) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3473719) (lf 828753601236353050) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13221568645) (lf 3359091) (lf 999910180299456586) (lf 13221568645)) (node (lf 22542605918217) (lf 14228602964) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854107422429315212) (lf 1117010366875762774) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177933) (lf 1103486373048336416) (lf 16175177933) (lf 16175177933))) (node (node (lf 1433739) (lf 12886179975) (lf 1433739) (lf 1433739)) (node (lf 106114751766673) (lf 11544002600) (lf 106114751766673) (lf 106114751766673)) (node (lf 48933972369477) (lf 126456723619942) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007253) (lf 1103512763743715396) (lf 2007253) (lf 2007253))) (node (node (lf 84023517546408279781031942) (lf 12483354730) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1564735) (lf 1035945572509204566) (lf 1564735) (lf 1564735)) (node (lf 16711885013) (lf 8265105227498765598796) (lf 16711885013) (lf 16711885013)) (node (lf 3178773) (lf 7231844329804901122060) (lf 3178773) (lf 3178773))) (node (node (lf 123708011454623) (lf 131948912394251) (lf 123708011454623) (lf 123708011454623)) (node (lf 56630687883331) (lf 1117009263874179112) (lf 56630687883331) (lf 56630687883331)) (node (lf 1013430876934635680) (lf 1103458883646619656) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3293511) (lf 1071957877122252832) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1630343) (lf 3408255) (lf 8191327255104513048646) (lf 1630343)) (node (lf 837765199679471754) (lf 16107700336) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16040730831) (lf 136350985551978) (lf 16040730831) (lf 16040730831)) (node (lf 61030076833839) (lf 1103500666968145956) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5435957257) (lf 10470088830) (lf 5435957257) (lf 5435957257)) (node (lf 12550824099) (lf 12886311068) (lf 12550824099) (lf 12550824099)) (node (lf 1761367) (lf 116560715825236) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 7674476113383164837896) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537361555) (lf 12885770251) (lf 10537361555) (lf 10537361555)) (node (lf 106115691389105) (lf 10470015082) (lf 106115691389105) (lf 106115691389105)) (node (lf 1810637) (lf 1008922871877861460) (lf 1810637) (lf 1810637)) (node (lf 3211553) (lf 7674566191972782178324) (lf 3211553) (lf 3211553))) (node (node (lf 6644097059) (lf 15033663584) (lf 6644097059) (lf 6644097059)) (node (lf 1712327) (lf 131948912394280) (lf 1712327) (lf 1712327)) (node (lf 195719848542276) (lf 1103503963624030216) (lf 195719848542276) (lf 195719848542276)) (node (lf 3391829) (lf 882806693040783396) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 8191246172719034187814) (lf 1138821)) (node (lf 125905692565637) (lf 1032232) (lf 125905692565637) (lf 125905692565637)) (node (lf 13893214411) (lf 136351925502072) (lf 13893214411) (lf 13893214411)) (node (lf 16040911047) (lf 134702523645972) (lf 16040911047) (lf 16040911047))) (node (node (lf 9887797105876965343236) (lf 1572999) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7449485359) (lf 123159664394326) (lf 7449485359) (lf 7449485359)) (node (lf 16174948559) (lf 8486457137089800208438) (lf 16174948559) (lf 16174948559)) (node (lf 16175194321) (lf 1103503965905731626) (lf 16175194321) (lf 16175194321))) (node (node (lf 10403094675) (lf 125355869397092) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669463) (lf 112162669559884) (lf 135802102669463) (lf 135802102669463)) (node (lf 122609976631447) (lf 1008922877649223764) (lf 122609976631447) (lf 122609976631447)) (node (lf 1720444884026638398) (lf 891813890416492552) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 2214846491) (lf 1117010364392734806) (lf 2214846491) (lf 2214846491)) (node (lf 15235342531) (lf 100064014286888) (lf 15235342531) (lf 15235342531)) (node (lf 15101321423) (lf 1026938371241181270) (lf 15101321423) (lf 15101321423)) (node (lf 3178801) (lf 891813891356016662) (lf 3178801) (lf 3178801)))) (node (node (node (lf 872488965) (lf 3506539) (lf 999903583229689918) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 112162400469046) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130305886871749) (lf 963886880033259604) (lf 130305886871749) (lf 130305886871749)) (node (lf 16712081637) (lf 1103496267982045206) (lf 16712081637) (lf 16712081637))) (node (node (lf 385035) (lf 16107044875) (lf 385035) (lf 385035)) (node (lf 16040583343) (lf 136354743648356) (lf 16040583343) (lf 16040583343)) (node (lf 5704933395) (lf 1026920779055136822) (lf 5704933395) (lf 5704933395)) (node (lf 2007267) (lf 134704671424600) (lf 2007267) (lf 2007267))) (node (node (lf 954848892909928580) (lf 1116992772206690358) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16644513974) (lf 131954281513072) (lf 16644513974) (lf 16644513974)) (node (lf 66526963769429) (lf 126456722964582) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326217) (lf 828743704692031500) (lf 3326217) (lf 3326217))) (node (node (lf 14966579355) (lf 125351439925259) (lf 14966579355) (lf 14966579355)) (node (lf 14295867589) (lf 12885770280) (lf 14295867589) (lf 14295867589)) (node (lf 123710025212113) (lf 123153758896224) (lf 123710025212113) (lf 123710025212113)) (node (lf 3309887) (lf 8191210137324945391642) (lf 3309887) (lf 3309887)))) (node (node (node (lf 11074183301) (lf 3375481) (lf 1071971072872398928) (lf 11074183301)) (node (lf 1333088032240467976) (lf 15436562534) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 5436465223) (lf 1117015864433901664) (lf 5436465223) (lf 5436465223)) (node (lf 15906480301) (lf 1103500666699710496) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695879) (lf 117658214260822) (lf 1695879) (lf 1695879)) (node (lf 864788446912544912) (lf 112160655638568) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1531272257522516036) (lf 12886425726) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8121147479) (lf 1103512763877933126) (lf 8121147479) (lf 8121147479))) (node (node (lf 819742003734659206) (lf 136351925198968) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11732696719070564040734) (lf 123155772162144) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 14967087259) (lf 9150548943038434689100) (lf 14967087259) (lf 14967087259)) (node (lf 3211543) (lf 7674638245168773726220) (lf 3211543) (lf 3211543))) (node (node (lf 123708011454609) (lf 9060728938) (lf 123708011454609) (lf 123708011454609)) (node (lf 12027736550504854511622) (lf 1035945568885194792) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 6778806339) (lf 1103469878763061256) (lf 6778806339) (lf 6778806339)) (node (lf 3244363) (lf 7969885240535582031904) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9740061023700435124228) (lf 1105931) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 95119232770189) (lf 117661435084876) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972615) (lf 136350985601144) (lf 14966972615) (lf 14966972615)) (node (lf 110621361578709332299202606) (lf 1103478676869480486) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 9731940489) (lf 100059182333963) (lf 9731940489) (lf 9731940489)) (node (lf 417813) (lf 123156846313568) (lf 417813) (lf 417813)) (node (lf 52232775720983) (lf 123157785428064) (lf 52232775720983) (lf 52232775720983)) (node (lf 206716307161176) (lf 828744803935240200) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12550660251) (lf 12885934091) (lf 12550660251) (lf 12550660251)) (node (lf 869299194036617376) (lf 12886310952) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15101304989) (lf 8486529211176512684116) (lf 15101304989) (lf 15101304989)) (node (lf 3195173) (lf 936849887495585812) (lf 3195173) (lf 3195173))) (node (node (lf 12013838499) (lf 16107405424) (lf 12013838499) (lf 12013838499)) (node (lf 1630345) (lf 102266796605494) (lf 1630345) (lf 1630345)) (node (lf 15369789605) (lf 1103466580496564236) (lf 15369789605) (lf 15369789605)) (node (lf 3359063) (lf 999900283352629284) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 286725) (lf 3277145) (lf 7305703377987562766374) (lf 286725)) (node (lf 12013887651) (lf 1523752) (lf 12013887651) (lf 12013887651)) (node (lf 14564237449) (lf 1080963977670688822) (lf 14564237449) (lf 14564237449)) (node (lf 9003074083391570215076) (lf 1103486371706159116) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 106507) (lf 327687) (lf 106507) (lf 106507)) (node (lf 130304007577741) (lf 131955086458956) (lf 130304007577741) (lf 130304007577741)) (node (lf 62127843434573) (lf 1035933479626129462) (lf 62127843434573) (lf 62127843434573)) (node (lf 1080995317645164718) (lf 1103492970520854566) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 11879456905) (lf 116553870016523) (lf 11879456905) (lf 11879456905)) (node (lf 34638307581975) (lf 136350985846904) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151174) (lf 1117018064396681316) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130745) (lf 828752500516749320) (lf 16712130745) (lf 16712130745))) (node (node (lf 121506840682651) (lf 963886877818667092) (lf 121506840682651) (lf 121506840682651)) (node (lf 1597507) (lf 125355869110312) (lf 1597507) (lf 1597507)) (node (lf 69825498701911) (lf 1080980466318524500) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260711) (lf 8191327227616722354196) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1204359) (lf 3457381) (lf 891813893100847152) (lf 1204359)) (node (lf 125355869642884) (lf 14228488276) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535388921925) (lf 123158188621920) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407143526599) (lf 1103500665894404116) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112711552868493) (lf 14227767307) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468967) (lf 136353804124246) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353741) (lf 8486466144289054965814) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057660081) (lf 1103490772168654896) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14161207443) (lf 136350985707640) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 12483526762) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 1117009268706312276) (lf 135804116066455) (lf 135804116066455)) (node (lf 3252619) (lf 8191246156226359771144) (lf 3252619) (lf 3252619))) (node (node (lf 4228112411) (lf 1026943867054456843) (lf 4228112411) (lf 4228112411)) (node (lf 55531042021443) (lf 123157785346088) (lf 55531042021443) (lf 55531042021443)) (node (lf 14967038111) (lf 117656200757334) (lf 14967038111) (lf 14967038111)) (node (lf 3391797) (lf 7305766419586253045782) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483134469) (lf 3342703) (lf 972885284000301124) (lf 2483134469)) (node (lf 127005875364007) (lf 126456051843126) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724033677) (lf 1080980470345105492) (lf 114912724033677) (lf 114912724033677)) (node (lf 61030076604459) (lf 1103475377529241626) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81605370723245044590002182) (lf 1032203) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1369121227842846736) (lf 15436071014) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14295916691) (lf 100064014712886) (lf 14295916691) (lf 14295916691)) (node (lf 2023603) (lf 1103496270666399806) (lf 2023603) (lf 2023603))) (node (node (lf 1237015) (lf 117660227526742) (lf 1237015) (lf 1237015)) (node (lf 105015911211163) (lf 112160655884364) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564384981) (lf 7896161338824648720460) (lf 14564384981) (lf 14564384981)) (node (lf 3326221) (lf 7674512144379207122956) (lf 3326221) (lf 3326221))) (node (node (lf 158331889238032) (lf 125352782102539) (lf 158331889238032) (lf 158331889238032)) (node (lf 15369543813) (lf 1080976068271767592) (lf 15369543813) (lf 15369543813)) (node (lf 123709890961569) (lf 1080989262411546724) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227973) (lf 828753601639006240) (lf 3227973) (lf 3227973)))) (node (node (node (lf 73735) (lf 3506553) (lf 8191246189211708604484) (lf 73735)) (node (lf 10994736874783047434250) (lf 13691781196) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7449731147) (lf 1117018063457157220) (lf 7449731147) (lf 7449731147)) (node (lf 62129856929871) (lf 1103478676735262756) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1187857) (lf 125354795368459) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 126454307012648) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 112162669314124) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986798679) (lf 1103503968455868496) (lf 7986798679) (lf 7986798679))) (node (node (lf 1269787) (lf 116561118134279) (lf 1269787) (lf 1269787)) (node (lf 106115691372703) (lf 1080989265364385892) (lf 106115691372703) (lf 106115691372703)) (node (lf 14161633435) (lf 1035940072937799756) (lf 14161633435) (lf 14161633435)) (node (lf 3162395) (lf 936849886958714892) (lf 3162395) (lf 3162395))) (node (node (lf 1008911880453079184) (lf 1277992) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15503909063) (lf 1117015860944044072) (lf 15503909063) (lf 15503909063)) (node (lf 15504023779) (lf 134702523547656) (lf 15504023779) (lf 15504023779)) (node (lf 3490125) (lf 7010528450110397169700) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 286731) (lf 3277151) (lf 891813892429758502) (lf 286731)) (node (lf 2751766563) (lf 14362001448) (lf 2751766563) (lf 2751766563)) (node (lf 1712265) (lf 112162669690956) (lf 1712265) (lf 1712265)) (node (lf 13208400242012121219142) (lf 1103500665357533196) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1155211) (lf 12214255623) (lf 1155211) (lf 1155211)) (node (lf 1062946280693907596) (lf 123159530176596) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12396644407632502292496) (lf 7896125297933001785398) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 202317723713616) (lf 1103512761730449446) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 14027202705) (lf 9329000488) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091763) (lf 1008906382558887990) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610110881991) (lf 131953878499434) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007261) (lf 7305658325498614562824) (lf 2007261) (lf 2007261))) (node (node (lf 121506572181645) (lf 116555346771979) (lf 121506572181645) (lf 121506572181645)) (node (lf 6644359235) (lf 136350985551912) (lf 6644359235) (lf 6644359235)) (node (lf 69825364418639) (lf 8412724221582542372950) (lf 69825364418639) (lf 69825364418639)) (node (lf 3457321) (lf 828752501456273430) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1335435) (lf 3408231) (lf 999900284157935664) (lf 1335435)) (node (lf 30239724216359) (lf 15436447846) (lf 30239724216359) (lf 30239724216359)) (node (lf 1495239061920104460) (lf 131954281644144) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 135805189808295) (lf 1103472078725873686) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 6346382602072256233604) (lf 15301959780) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819243183) (lf 15033253984) (lf 12819243183) (lf 12819243183)) (node (lf 15101206673) (lf 8486511180285328752694) (lf 15101206673) (lf 15101206673)) (node (lf 974931) (lf 1103503966308384816) (lf 974931) (lf 974931))) (node (node (lf 1220629) (lf 954863185621057590) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 112163072213068) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076770979996205891734) (lf 1035951072483262560) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3482023) (lf 5534689831825006821388) (lf 3482023) (lf 3482023))) (node (node (lf 6375858207) (lf 123152416636939) (lf 6375858207) (lf 6375858207)) (node (lf 11953868503918561476612) (lf 131953878499368) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 53332690018337) (lf 8855464099248444571744) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522869) (lf 7969930271034297679894) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9463472261) (lf 3457393) (lf 1071965575314260038) (lf 9463472261)) (node (lf 1035927981531652230) (lf 12214845494) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130305886822541) (lf 1035945573582946390) (lf 130305886822541) (lf 130305886822541)) (node (lf 1630363545428901930) (lf 1103473178908606496) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1433745) (lf 100066027552779) (lf 1433745) (lf 1433745)) (node (lf 106114751783085) (lf 136355548954736) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728707) (lf 117660630597718) (lf 1728707) (lf 1728707)) (node (lf 1108019663920054450) (lf 1103496271069052996) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10256777031044682629126) (lf 125356808634379) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 104466155389082) (lf 1117009266290393172) (lf 104466155389082) (lf 104466155389082)) (node (lf 16711885015) (lf 8855392030659290234956) (lf 16711885015) (lf 16711885015)) (node (lf 3260687) (lf 828744804203675660) (lf 3260687) (lf 3260687))) (node (node (lf 158336117121040) (lf 126452897923174) (lf 158336117121040) (lf 158336117121040)) (node (lf 125908377182341) (lf 1026937269984591912) (lf 125908377182341) (lf 125908377182341)) (node (lf 1013431976714764448) (lf 1080990361923174502) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3211591) (lf 891813892027105312) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1122439) (lf 3416479) (lf 8781560015069509140550) (lf 1122439)) (node (lf 102816082649251) (lf 15302393956) (lf 102816082649251) (lf 102816082649251)) (node (lf 14027448523) (lf 1117019162968784998) (lf 14027448523) (lf 14027448523)) (node (lf 69826572574799) (lf 1103490771363348516) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5435957261) (lf 131951865421936) (lf 5435957261) (lf 5435957261)) (node (lf 12550856883) (lf 10470015016) (lf 12550856883) (lf 12550856883)) (node (lf 9002984002601856041108) (lf 116560715661396) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712130775) (lf 1103512765488545886) (lf 16712130775) (lf 16712130775))) (node (node (lf 102815008792731) (lf 123158187999243) (lf 102815008792731) (lf 102815008792731)) (node (lf 864796144299262110) (lf 126454307209318) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 120960373571738) (lf 963886876946251860) (lf 120960373571738) (lf 120960373571738)) (node (lf 3293467) (lf 7969930265536739541004) (lf 3293467) (lf 3293467))) (node (node (lf 2885984291) (lf 1573020) (lf 2885984291) (lf 2885984291)) (node (lf 1630405) (lf 126450951569448) (lf 1630405) (lf 1630405)) (node (lf 15504007331) (lf 1103492968507588616) (lf 15504007331) (lf 15504007331)) (node (lf 3293521) (lf 7674638258362913259556) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 548899) (lf 3408225) (lf 999900283486847014) (lf 548899)) (node (lf 6778298373) (lf 868392) (lf 6778298373) (lf 6778298373)) (node (lf 12175202411205714526218) (lf 126456320852070) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15504007367) (lf 1103472078591655956) (lf 15504007367) (lf 15504007367))) (node (node (lf 1155085) (lf 1523847) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 131955623329876) (lf 3288719403) (lf 3288719403)) (node (lf 123709085573325) (lf 918834387998048310) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175194349) (lf 1103490771766001706) (lf 16175194349) (lf 16175194349))) (node (node (lf 1812111379) (lf 12886310923) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091735) (lf 1080963976596946998) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441649815) (lf 112163071803468) (lf 119311441649815) (lf 119311441649815)) (node (lf 1720444884563640414) (lf 7305703361494888349704) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 990878240020267148) (lf 1008923973335646294) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15235326147) (lf 1026920777309929512) (lf 15235326147) (lf 15235326147)) (node (lf 12913288357932668928030) (lf 1026938369899003990) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3260715) (lf 8191102048734865047574) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597603) (lf 3391851) (lf 891817192172601406) (lf 1597603)) (node (lf 56628540203047) (lf 1409150) (lf 56628540203047) (lf 56628540203047)) (node (lf 121510062301387) (lf 112161729626188) (lf 121510062301387) (lf 121510062301387)) (node (lf 16712081639) (lf 1103486372377247766) (lf 16712081639) (lf 16712081639))) (node (node (lf 253969) (lf 868363) (lf 253969) (lf 253969)) (node (lf 16040452267) (lf 126459138850916) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 1008906380545622070) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 134703463465030) (lf 679987) (lf 679987))) (node (node (lf 117108525670547) (lf 1026920779927552054) (lf 117108525670547) (lf 117108525670547)) (node (lf 12886417590) (lf 125357211746404) (lf 12886417590) (lf 12886417590)) (node (lf 53332287348821) (lf 125357211336804) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227913) (lf 6124985642184786214924) (lf 3227913) (lf 3227913))) (node (node (lf 14966595743) (lf 1117015862219309152) (lf 14966595743) (lf 14966595743)) (node (lf 15369543875) (lf 117660629778472) (lf 15369543875) (lf 15369543875)) (node (lf 1585320401457315872) (lf 8855473106447699329120) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162431) (lf 891813891624452122) (lf 3162431) (lf 3162431)))) (node (node (node (lf 10000375941) (lf 3391859) (lf 1071967774337515594) (lf 10000375941)) (node (lf 26940786663433) (lf 14362820694) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707854109071898083468) (lf 1026943871886327904) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175177901) (lf 1103489671583268896) (lf 16175177901) (lf 16175177901))) (node (node (lf 1695883) (lf 12886179851) (lf 1695883) (lf 1695883)) (node (lf 132504104607917) (lf 100066027552808) (lf 132504104607917) (lf 132504104607917)) (node (lf 48933972369429) (lf 12886425706) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023543) (lf 1103496271203270726) (lf 2023543) (lf 2023543))) (node (node (lf 100615985488019) (lf 12483117067) (lf 100615985488019) (lf 100615985488019)) (node (lf 69823216672815) (lf 117658214023254) (lf 69823216672815) (lf 69823216672815)) (node (lf 16711950553) (lf 8412679180088710447180) (lf 16711950553) (lf 16711950553)) (node (lf 3195157) (lf 7231862344203410636812) (lf 3195157) (lf 3195157))) (node (node (lf 106113677893777) (lf 136348502524010) (lf 106113677893777) (lf 106113677893777)) (node (lf 12027664488512300269574) (lf 116556688949288) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1859683) (lf 1103463281693196296) (lf 1859683) (lf 1859683)) (node (lf 3342663) (lf 7674728328156437577760) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122313) (lf 3441023) (lf 8781623070961850581072) (lf 1122313)) (node (lf 97318390292645) (lf 16644571256) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 11543756906) (lf 13893198023) (lf 13893198023)) (node (lf 69826438291535) (lf 1103503965503078436) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3288604689) (lf 10470014987) (lf 3288604689) (lf 3288604689)) (node (lf 12550824083) (lf 112161730035788) (lf 12550824083) (lf 12550824083)) (node (lf 48934106587207) (lf 1008923976758198358) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577650871) (lf 6051207670890045292552) (lf 16577650871) (lf 16577650871))) (node (node (lf 12550643867) (lf 131954281152523) (lf 12550643867) (lf 12550643867)) (node (lf 106115691389089) (lf 131951865348208) (lf 106115691389089) (lf 106115691389089)) (node (lf 1810589) (lf 8855446078252865290324) (lf 1810589) (lf 1810589)) (node (lf 3244321) (lf 8191075026037589147668) (lf 3244321) (lf 3244321))) (node (node (lf 3422904355) (lf 15302099044) (lf 3422904355) (lf 3422904355)) (node (lf 14027382921) (lf 8456585256) (lf 14027382921) (lf 14027382921)) (node (lf 195719848542244) (lf 1103512759717183496) (lf 195719848542244) (lf 195719848542244)) (node (lf 3424597) (lf 891813892295540772) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 8191327237512327004198) (lf 1204357)) (node (lf 94569074278532) (lf 12215222326) (lf 94569074278532) (lf 94569074278532)) (node (lf 13758980291) (lf 12483657854) (lf 13758980291) (lf 13758980291)) (node (lf 16040911015) (lf 1103486372243030036) (lf 16040911015) (lf 16040911015))) (node (node (lf 1207006482650996746) (lf 1572875) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 3154468903) (lf 125358687682646) (lf 3154468903) (lf 3154468903)) (node (lf 132506252353743) (lf 954863183674900534) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194289) (lf 1103512761998884906) (lf 16175194289) (lf 16175194289))) (node (node (lf 12013707411) (lf 125355869110283) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841239) (lf 116560716070996) (lf 105015642841239) (lf 105015642841239)) (node (lf 118211661586583) (lf 1026937276158738516) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162371) (lf 936849886690279432) (lf 3162371) (lf 3162371))) (node (node (lf 2214846487) (lf 1117010363385823243) (lf 2214846487) (lf 2214846487)) (node (lf 15235375299) (lf 12886425640) (lf 15235375299) (lf 15235375299)) (node (lf 15101321375) (lf 1035945569153761366) (lf 15101321375) (lf 15101321375)) (node (lf 3211569) (lf 936849887629803542) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1409359877) (lf 3162479) (lf 1071961177267748926) (lf 1409359877)) (node (lf 88859811120685952419553286) (lf 116560447045686) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 112713566560397) (lf 1008922876307046484) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974501) (lf 1103500666028621846) (lf 1974501) (lf 1974501))) (node (node (lf 385031) (lf 16107266160) (lf 385031) (lf 385031)) (node (lf 8781505959783715651750) (lf 15301853284) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839151123) (lf 1035927976967716918) (lf 5839151123) (lf 5839151123)) (node (lf 2007251) (lf 134705074077790) (lf 2007251) (lf 2007251))) (node (node (lf 116558702747794) (lf 1116992771199516683) (lf 116558702747794) (lf 116558702747794)) (node (lf 136352328261814) (lf 136352328024184) (lf 136352328261814) (lf 136352328261814)) (node (lf 1549291054346977364) (lf 1080990367291932774) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 3178765) (lf 7010429357724455305228) (lf 3178765) (lf 3178765))) (node (node (lf 12819095703) (lf 1080989262411497483) (lf 12819095703) (lf 12819095703)) (node (lf 15369609413) (lf 12885934120) (lf 15369609413) (lf 15369609413)) (node (lf 123710025212065) (lf 1080987064327864416) (lf 123710025212065) (lf 123710025212065)) (node (lf 3350935) (lf 6125057710773940551712) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3408249) (lf 999917876880851032) (lf 13221666949)) (node (lf 1400875) (lf 1523818) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 123156846067808) (lf 6376005711) (lf 6376005711)) (node (lf 1080994217999302828) (lf 1103503965234642976) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1433759) (lf 123155772080135) (lf 1433759) (lf 1433759)) (node (lf 1080969475564880044) (lf 116558702215208) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1531272257522515988) (lf 954875283671515212) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8121147447) (lf 1103496271471706186) (lf 8121147447) (lf 8121147447))) (node (node (lf 963857191810515078) (lf 136351925075979) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 106115691405495) (lf 1080987066341130336) (lf 106115691405495) (lf 106115691405495)) (node (lf 14832722075) (lf 1008918473831350348) (lf 14832722075) (lf 14832722075)) (node (lf 3227927) (lf 855785093665898508) (lf 3227927) (lf 3227927))) (node (node (lf 864779649745649808) (lf 1117024658043895920) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 98531217821735768159698950) (lf 1117010363385823272) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7181492323) (lf 1103472077786349576) (lf 7181492323) (lf 7181492323)) (node (lf 3260747) (lf 828753601907441700) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1188972292462395396) (lf 9060024331) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 130303739125925) (lf 123158993305676) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040714439) (lf 1026922981836488758) (lf 16040714439) (lf 16040714439)) (node (lf 131957436235982) (lf 134702523793446) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 10805715085) (lf 12483387432) (lf 10805715085) (lf 10805715085)) (node (lf 303125) (lf 125355869569124) (lf 303125) (lf 303125)) (node (lf 65426915254343) (lf 1117015865373425760) (lf 65426915254343) (lf 65426915254343)) (node (lf 25233924214) (lf 7305586267904576503816) (lf 25233924214) (lf 25233924214))) (node (node (lf 12550627475) (lf 1026932871938015243) (lf 12550627475) (lf 12550627475)) (node (lf 106115624272048) (lf 112161729380392) (lf 106115624272048) (lf 106115624272048)) (node (lf 14832804045) (lf 9150611997831264501844) (lf 14832804045) (lf 14832804045)) (node (lf 3309861) (lf 1071957876316946452) (lf 3309861) (lf 3309861))) (node (node (lf 15235063971) (lf 16644276344) (lf 15235063971) (lf 15235063971)) (node (lf 14564335813) (lf 918834391085056054) (lf 14564335813) (lf 14564335813)) (node (lf 15906676933) (lf 1103472078054785036) (lf 15906676933) (lf 15906676933)) (node (lf 3424599) (lf 1071957877390688292) (lf 3424599) (lf 3424599)))))))
set_option maxRecDepth 524288 in
private def p41839 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb64072474d818e454c0a7407b818e1d243a6886b10b61ccc3e8807b00120f5a5fcc10123dd2fc65f88bf50ce62fe28f7c073055a03928dbc2bb236d47b68bc81cca3d71a2c24951e5834e02248f251e98b56124a8f3c3070f11479608c91e3860e45da8f0c4a501c9477e06882e2813b00f404e51dd88b6019c1c683d8a3b7019c1ec51d9818e1d2443587e90921475e31c8688a3ab019c004807a8ea71d4c06351d380ce053a8e8c6470835425e2d89096a39f1cdc3f6472780ce1c9a8e6c749018d472e3198220a393089c11d485790de215c35c51c78d520b8a8e2c7e9091d470e078808180ce02028e0c06704aa010403c51bf8e6e1e828ded143010146ee078825705321e228dcc06700f546de3168688a36b019c021807aa2b716c42495123833646d23c4c06722b620443c482390026001c891515b80ce1cec3b1915aa2a3454411f51b58e2a0d723ddc8430f7546ce35482e0a25b031c89681cca3631d7c3b551338032031c89987228f3320443cc51af85621a228d6c0710382144c0af47c790b61f1a8d5c1fb051d46a634f909aa34f046c88947d78f7e1f5a8d2c69f05c544d602c827d03f6087a3a5c74b018d05a6063913502d1425e0638493212e1d228d1d179038d468618a8382a33f07e48a0519d8df60cf28cdc06701d2026403d91998e6e1d0a8cbc1190299441e0399106a32b0abc1b74261811609828c9c25b0f1e21928c8c75f0eed463e3198224a31b01bc0289100a3171fc43df8746a2c3023c080828322c1462615682488f1f21443c7510d818e443403d5187819a03648ac5107855a441a85ec5b7217a1c02430c86310c11d463a880c69003200440f887a8feb21bc3fa518583b60e0a8c1c6e30b0e1c6a8c0c1bb06e5442e07f910a90e321cc43890f48eaf1d5c4368734a2ff11d4072478181fa1e02889c071037e444a8bec06b0e9e1e1c063867704811e4e4358792a2f707c430682408f0b216c3c251798eee1cde42d8736a2ef01a4063915302a945d608685cb03cd1d0643687408f3b1e741645173a0fa20828b8c5f722331ae488c8820a2c301640574263811601ac0f8916104c61e0c8b7c86d0f2945468a88784a2db076c1c2516b80d645828a4c0c701361d24435873e8f03023c02780ae8e5b19945b7472b8fae031c39687528e431e043c487210e561ccc3ea9148a2d31d340634727818e1d243a687210e4e1ccc3e89149a29201f28b3c0c707b21d348b2c85b0fa1458e3c488110fa945860f8823aa2bf0e3428283de95a32b0c568915d8ce62b228adc079000a05328a6d14d018d1e7e436879ea2b301440415157812a11bc0725155a2a6031a8a7d14f018d1d7e42d875ea2a71d7c8a8c85b0e99453e3a78621029944e60fc9138a29b1d448a5c2cb0f4b1cac3d2514980120f62885c08f0316442a3adc86b0eb5451e034804101e2451603c9143818e44368868732a2830ae4039831504911db6421876ca27f08546c7513d8f9a1dca88fd11f0f0144ee0d2814ca27318d4112513790d61e023b4c86d0ed11f3643587cca26b1da4899c86d0e9544c607b912f838e031c896d10d0ee544ae1b982af070944a606682dca24f03f40415125823605723b0c76110861e1a891c14d00f244863ad911f90d61cca88ec775223721b43ab511990e6215288bc72b0f11445643a883790de20da889c31702b9089e3c480c70e561d42110c2210042089a888c1f10471443e163879d818e1e74886c86b0e91442e02b80aea21301cc15c910783f20922427c073057207e4125472f8e5e213a882c6d921e21c62881c023006e087a880c105010543fe2428450a0ff1b6483f50fd8db21bfa398c8710e62217437f50fb8daa0ef42bf84eaa1f31b542a4870aa1ef080c10286cea19f160c8674f9584663e52878d0f110e143d636c871aa1e7217c3d3c86f0f4d43c6398885d0e0143be07185a8a0ef199483b50ed8de21b4419a870aa1d71b6438050e9a15200e2873c6e50e351ec643987b0a1cb15d438950e385d208cc184485990b21ae2870c4ab0d551fde43187f6a1bf042c16e50dd83b617523fec8730ff9436e1a6834f05ea09ca86cd0d30d9d1ea643187a8a1af0b6c16980e4a1ab1a5c38950d3806600d42f850d18b0602940ec8194a19f075c0528194a19b1af484750cb856a09c2864c2b304e5431e1d780190f8621ac38f50c58e2e1a3c861c87110e62122860c6fd217f16d485ec86110c6206285dc4b909b942e60fe81fb06a142de1a68351012607ec15a8272a16b148c28d812ca16701bc0838082a163047c09d47b790d61eda857c0d101c20782000c009000a000422e850107ae053c856c7d30c43210c3b046178c2e188436750ab81ae037401c50a983fa07fc36750a78caa19746324f87890203927c0c57b08a53dc67c38f710a023e02852c10503660782851c105214301bc041480990d6202284fc11b027907a62bd845683c707a406681e2a13b1974389509b82160dec1715099891e1f3484bc86b0fd114c615886868a5714c4362852a8b93172438945bd8b7a1c4a84ac1b703c216fc38950938cba424635f908f8b061c4a846c6ff0bee422e42f882390de208a844c65d210f15ec38950858c5a41e2841c49b095e0392840c6d90c62198483fc6ff0e32217483ec87310e141ee26284c7007141e610082b304a1) (q (ReplayFast.packedGroup 6 0x892976c7410f9d3d7607a80e901e63d72975c3d925d347e403c52e7836e043490452e580d2141442d90ad02a94b8e14d835aa5c31b4c11252df85364b763a892db8f7a0d6a96cc0ed0856012404d52d78afa066296ac04307b24b4e8fc91b8a5a30abc1ba91c6a59f013c05852cd85621a84965c4750d054b260919234a58f16942648568a58b06e40918180a587197422a52c181a2033c342526b813249ac0e452bf8372057295ec1ab060e053295dc4c90ae2166c2b452b981de012493052b78e6601e295ac1b306f2079a959c04100f118ae15892b28c4f189c31586cea5671a8417152b18be21b3a885c10b2216062c02b828701620514957c57f255b1b5438952ab811e065a954c5810e254a9e0da81de873b0e741cd86cea54b1f5c1eb52a381160a840b452a1a23e08ea94fc307232e1d8411c529d87ce2a4a91dc287247547060f691c1223e08e28b1d1630479471e08791c6a537117c40f529980e206fc0725297807a10b494ad1b92527466404d52918e7a4a3e3f88492a51b07040ae528ba2264a2600f90a0a50f0ac434f82e0a50b11848ec521d80e24872353c6a70e254a0e1519168a5031954389527f834e05aa93ec36f06e249ee1778350a4f3195c148527786c6039293ac2af0386482a7c3c1c31f0d49ce2a384c121f549c62d9848ea4df0e241eb526d89ea057a935c7410ee949a600b83d8a4cf12049285265864a0c7c3674f87857a3e1a8b1d16307b9498e8e7848ea4c310b404d525f8b66072292ec61d07d1496e3b08240a4b3053c00cc62100311a8e3518712831f040c0c784490161495e40f87530e661f5c03c800907ad49563688712a32316bc27e81c92322053a929c50502a9494615e8686a49f136c09a524da172087a925c14f236346c40b552498052087a923c4f50c120fa2922c2890e25490e39b8078a483014c850523f86060cda91ec38907b148ee22580b2a44f0af41b8520d807e06748d1d1a3237147fe0818447016547ce0c68712872f0e5c1ca86cea3cb0164144844f0165476e0d4881ea3a701e4890913aa3a3014485051cd903a16d28e4c1410b020652198c03502bd0ca619486c7066146ee8b183d8a3371e5c3dd835aa293021c8a4517d80d647228a8c06b22a145ee153917ca2bf03ec8ff472b88c61caa390c06d0e41451e0cf9146a2b703d4247515988be456a439c29b059921be04691d090db02348f9486b854a4792431c06d22f5216e232915e90b3021c8cd4855833e489a428c0752419211e0cf91d2908b067c8dd484388ba476a04ec0870139098e14f826280f3019c03c407f80ce01fa11cc06b047105ae044816a87b701b41ed43d980da0f6204cc08701311066046841887af01b41eb43df80da0f7a1eec06d07b908f6035823c848301ac120423b80d608ea11fc06b047d05560348154829f01a40a7415180d205420a9c06902a50536034814c882f023420b409b810e026a04fc087013d099e04582668837023420d42658116099241fc07122b120ee43188589063218c41847ff90c61ffa3d9c8630f65209643188248fcb21bc3f2472590b61c92402c85b10091d6642d8758903f21ac8e6471f90d61c7a3ecc86b107d1f0643587d88f5f1f043d747918f821e4240ec81f10391fee40f87fa8fcf207c3f3483590a220ea419c8511065209e42888268d7321cc35c482d90e620d2409c87310591efe3df884690231efc40947f18f7e1fc23e5c7bf0f95203e40888448eff20443bf48079086203a3e2c843100d1de642187788e4721b4391477d90da1f12394c86d0ef91ae642a86b880331ca400c47258e4a0062391c72300311c7e38f8018a47303c40339238a22301ac888513b823201a489d518980e6462287cc6ef21f1432604990c8a197024c86550a78cb2429a858c05d216102ce04780b2a10b01cc842424980e60922211c095084509460398250849b01cc126424b80e6092a127c073049d09d6049827484e3024c1384273812609ca276c6d509d90576038815c82c701c40b1416580e20592058c08f016102be04780ae816b023c05a416180e205820afc07102bd181e369860689e71b5427944ef8daa13ba275c6d509d513c636a84f08e171b4438541818122060283cc07320f14406038804f220148e68d18078a24b06cc0389124a46f1964389523580e206cc0ae5201853603dc163512780e206cc900479f809e01c489347958f3e1e52919c65d08a1465e0d3806b060e465a918c1b70b8607821f4c07507d11ee63af87b8a45f16a4916c4c90add1ef640887bc8fc31efc3f0522b89461142914c73f0ecf21ac3b35227822a0532912c63905c5488e04881bd2415488610a908ca43f07e415d91fb80e647ea90ec1b301c9486e0fc8224a4330f9c29751b788fe46da90bc2b70d111d3e23e8630818f1d3c0635215809e01bc893521380a6428a908c54b0ba9483e02990b2a41b043c23880e4a417043c904c47301c9020e01480210105481e25685d4a40b103c2ea5201a4020572901c07102be480600f9100a34b0ac48d251ff8d1a12428fec5c30a5d47ee30f824aa3f31f34399472b80ce023439591dca3ef1da43e751f5a32207328f9c38d23a145468a880c6a2230a7c88851f1821e1d228a9c7cf0fb721b43ed474981260aac072407d80ce031c3a4886b0e6601f400391c88fa3) (ReplayFast.packedGroup 6 0x42840108248a3ab1ce43e991d507ad4b8e0d092e2a94b0a648be47218e4208eaa51c6c90d9a082aa50c2ef0699527e0dc851702bd52762bb8198a93707b4a4cc2a70475525e2c084eaa92b0f64062823aa927123c921d2430fd9524622d84270fbb105c1d787c70fb9523e31293f4a91b038406881e6a91703440678688a9130a740769168a90f43dc124548580d206b43a8548386ee0d2aa40c021027551fe14f8240a8fb049c28f8164a8f706240a25479a8e21b3aa3bc54b0b9a4edc841547583ba51ce25485d0a8e311eca37c39f084551b60af8332a8d701cc125802f01c951a642f88230be9519e36d86fca8cb1304a31c6f70d9d51862aa90faa8bf1ad4180545d8bb617d2a2dc57d0ba143cea2d88270bee1ab435a86ff21e60c02a2dc7ab10ca0c0435886fea8b306d49d454578c96445438b45f98d6613642fc5455832a064c02b80b2a8a71f9c41454518dee14a2a27c665269b176c9a6864aa89b176c410882d0c95512e33185df0c95512632e80ad051d0f1e1db83c70071511e1bf82c10d21511680190110c8e4062a21c66320315106412884ca5434a8403c543f812a02442bb856ca87b1534a01401980322152a10c57b284150ee25085d4a87341f438c54378ff61372a1ac08f005a007404894338282065aa18c58308a5234e469833ca8431954a10542f811e0074049802f044a0a42a16c08f01260a3c145865b281150ae2a884eaa853209c3d5540f811e024c16b940ea84f1c441475415811e0244a0a52198de64862a12c5790a8a4cc2a11c67d101e1d42a10c095011e129c229541f8bb617daa0ac57d03b60652469d41511a550762bb8712a82b50641bd86d1283a16043898915003a00bca0a865b04495076047802d003a024c0488141032e1c441478914a83702540488573282d506604791c9805a007404891c90321505e261856ea82b023c049809105160a441bd94138e22065230ac6150d9d50469708290a81f195c147540d904e17d2a05c291281300740178224a80f0254048922ca80b00f494a54038dde1c2aa00c2b30402092a9ffd12102994ff615693f4a7f7016c0594207840e082436753f98d9e08241a853f781160a5c3a853f583f2092a9f9c5a9019a12d29f8c463071a0f7c8a9841a872b0e54260863507a14fbe2e185a8a7db043c25a53eb80d607b438f53e982160dec16e53e788ce0e3430683dea7cb18341ee53e382321d329f0c4230aea4d7a9efc08d08ca207a9eec2a5035e45a27f7c0f301ea3fba7edc05727b53f667ec85ad0b663f6a7ecd06d0b623f629edc10104f202ca9ecc1bb068e06029ebc6e10e314f5608581b501c94f4e2bd93d1887a1c4a9e7c6a906f60b7a9e6c10b279706dc07253c9855609ca138c2ab04ee07ec138487190e221729e3c5db21194f1684586fea76f01c49db532589924c929e1c5db0bf14f069d480e501220d429ddc429084e3d0219fd3bb067d4c0e981864ca77f1a449dec72f10c94eee37781b527754b4e96983d6a777079c2a693b9866e1c2a9dbc0750a554ed608680ff1e8d4ba622e92e907b948fe1bb923ea76700f4214809a8f371efc3cd539f822e4e7a9d8c05d02814ebe06781e6a75b069408c816aa757466404c524f8096493a9d4c093056a03929d3c2b904914e9626d853e8eaf136c3ab91b8a747045408c8f308eaf1d5c09a53a1889602cc32b84b48e9b01a43a6539f834a492a9cec1f104c14e6e030860304494e660308038a72f17b49cac6f50d9d4e4e16a865d2723029c1474795852e0b1c3ca8260a71f06e40918164a2ab067c8aa815286db06ec1a382b506d9432e1a390caa71b19349c5c3552713097c1a5538786de0d1493e5385850e0b9608080b285bf0b9406782dea7070d7c177834aa703160c0568198a6ff0abc1b95379a6f20e129bec4810a611fce9b985870fe641f438b537b891243129bcd2750ba94dde9b185370b0e4dcc1aa87f50702205c0e285b6a6eb17642fb5373897214dc26f537189f6137a9b7c66920314db6308936b902620829b1c4b926c545c62ec9170a6d314dc2c3918326cf16dc9b2c81d10f54d8e29b918309be1fdc43b53618af213aa9afc4c90ad5051608e8180827f051400f813ea6bb199438c535b86aa460a9acc4c321f54d5e15a8370a6ab16742115353898613aa9a8c4810d0d4d3e08184b4a69b17d49a5c82510714d2608180b2a68f15cc26184eca68b1fd441185f50d6613729a1c4b90fea13729a0c4c309e14cfe3698712a63b02b498e533d8aea02b499dc177032d4ce637b8532a66f1bdc19647e38fc64cb299ac3c309df13042775333878613ca998c4c109d94cbe1e48606a65b1994327532b8d821c4a994c1db07014c9e2bb93248fc720b43f1532582ee15aa991c85f0e014c862ba86d3246d17a62f585e900714c7e29e84df09ba04bc1d1931d8332115c0e284850b754c6e2618568a6330234045864e8fa30b443e853178d761c4a0ecc1d903a6039298ac10b03bd4c4e2a885cca6230b5c1c1530f85ae1aaa986c2b7261707ec1395309811a021c9805307811a022c97e53058dfa4c0e4308838a603122421752ff88e612cc07252fd8bb619428c0c2b5068e460297dc06b0faa459488b9169001e08ea97cc08d08ce207a97bc08f01fe039297ac01f043d4bce2ba856ea5e3016c05852ef80ba))) (q (ReplayFast.packedGroup 6 0xa9494f558388c2457a395c0f50e554ad608592b4ab03011c04d557f855a529aabec1a902d5519636a9464a743040c9d053e588d64f92930c0ef24c14f5615793d4a7df06dc9f751b3821e46caabcc04501314a5e0779296aaeb0a84130515981f24562439c0f710e521be233886e90db118c43648638546218a42dc06d10b5559601e8858a85715e4a15491b8aee246aa9fc5732ae954de101956484470184111551588b654faa72c0452a29534e2c194e4a3530ac48d4549f8366057a992c123293d489e0e19226a62715dc99252bf82464afa91dc10324754a2e083928a90ab01a442a409d81d202724ddc6192a6d269e2a494d2831f015c0c748b7916e25ac059499f8846130c4cac39309e125ae010802312d309cc0718422923f1834390491b82ee15b248cc711121705dc47cc56b0d9a0d4245bc0cf01a209cc01b8422911b22dc44648bd89020adc072488d911a195c45e48cb891216d245bc8cb116d233e490865b1379232e47c8711011a021c465865b121620e441e88610fce4c24218842f0746121446795790752247c48d89bb13164d4c29a891921d626d248dc711123617442e681db0a6a155c87588f2923f1c444b7931312d1233e47c88cb0cb6242c41e87e7261220d443c8585119e25f4332871712de1b8c2cd896a921702340459307265a271a467c8f91196196c0468087107220f441a88250fce21e49848431085e12144678665123626ea467c8cf134e176cab8890a919f1614388891b0e2e539c37286e3123e246487685d503b6233a48fc59b133d246e388891f11ee0ea40ed89950aa21752465c711011a021c045892b1196245c332932d107a20d43f38879261210bc48d848503b617542e885570b0a539c492557b90c21bfaabcc8e712e6269cabbc1db28b555d60bb954292ff07e4124491f9256196c4e349198aae269c1d48555131523e647c865b0cb2246247cc8f912fe197448f48f991f219744c193070bb620e44129571120923e649093070bb620e4412957111f155ce177832aaae308542fb556fa8a24492ab6c54709d555ae2a884c326c155a6156824e8f1b09749ba88230f19559e019801f044901ee03d800300224b4aab2c3110499558e0fc824caac303cc390555f8d9a0cbaaaec7332371556e89091b8867f0ddc19f555986f634caaabc38907b54bae23d82b70d051c869758720a8ff07c4a3f555580ba050aaa9c3a9278555462bc84ec9ba31b9c36e86e31ba12a1e55d8a8707522a5aaa7d3750bee176c6b2554d820e0b8aaa5c35104ee42daaa4c5b30925551e0f682a504714b3e07e92ceaa8b2bdc57f83a915f1088e13b860303f6088aaa1c4c30ad555062f78038aa531b64a94553f8716109c20b551786a20dca864c2012191401e80382572a2d54f60919112aa772b5410a8afeaa730b7432b82e29a67042c0ef81e705ba0b8c3d9c57d29fd0c9e04a8071064e0c8487b86cf073e00e2340c6811a3a14e469946818a6e14ec693467f8cfe038c34046b58cd21c6443b87b310620c2435a8610a6db17649ba866926d954de36186bd0d9243dca9ac2ad049502be02d80aeaa67022408c81a5226551a636d85d928d21bfaa79d4f30dfd52663069498aa6315fc278552f8d7e1aec299552d81ba036c34b8684aa5706140585529a1e21c5aa7ec1ed29f9549e88b823aaa4b067c07b874caa4709843cc93f6aa43510c460551f835a5476282814eaa371c4c35282e0aa3315d4229551784aa3fb2924c01b24915456075809aa50315ec94055138afe13042785511a77a1a3aa87c307108954364328702aa1707b411c55098cd2183aa83c6cd0d8e14caa82c6dd0e01540e0f8917ca2d70a7c8b551c184aa4702a80c87121f953fe32b8712a9fb094ca5254fb833e0732a7cc0db01960b8aa7bc02700361b540a054a182ee52820fac1f503e61ae2a7ac6fd29e71ae442e54f18fa645943109169001a053aa77c6c90d8614baa76c7db0f0553ae15291e6a04b095c81254e98eb60532a73c6d90e2d539632e80ad08ad538e38994b581ba00aca5a54e1871a105a9f1c1a527c5537e2b98712a96b195421152eb802e001c9755443a96a1c24a2154dd884a0f42a6dc5d90be952ee16b8384a88752eca5a80dd01b601cc2a786430c8218ec45d88b129b622d43419442a9b7222406e80d9003600a412a85a9044a3ff2a5dd4b50a9e037406c806f2975536639987cd07ad532e11294c78cb61c4aa5ac89d21da52d4320863b29625332a5ac89d21da52d437786ed2962531aa5ad0ed296a532aa6bc641115953562808f8aa5ab0e2496a50079fc2096480354d38dde5312a68c2e9042a45c278cc25304aa3c62a67d1bf059153364448073003600a411288ad042a3f8aa65c07500e2531c29784b70c7619044448891115a22c4a64c2e9042a17649ba86e92231531e03a807300e2006c0148641044a22ac44488ad042a3e2c2808fe0a98b01d403884c10a5d530e06e80d90dde16a2a60c4c30ae6100427554bf8efa0eba499c933135208cc48454b1911252c444854b59112224411994b4a97b190411254bb8b523c8aa5cc2410ec20552a5bd04d0c1a418aa5ac63b116147368e6887aa96715dc0bb8192a96308cc45854af84ee0b7248ec21512393fa612b82551fd152b612b9026a957006ca54c0290449439632e90e4a94f) (q (ReplayFast.packedGroup 6 0x51a45b58b572bf31c0442f87f509c60bfcaf84b578a6a14e4af98b56abe31c0442f88230fea17e426e483da5fa20e441e88250fce57c44f855f791f227daafac46f084557ce26495c8abe30ea4aa98431041a025c14955ef91f22cc412f817b11f2105459d8b37165e4bf441c88252aa657b610a8adaabd736c429b8d9aa9530ea485d539385de4e5a9c8c39908ee108a7ebc6cd069923e62bb88d582ee3f5a0bdc57502f6242c2ba933f012a05ec20f841d0aea23e49c9817d02fe23543e8939129520a3414781fd08760d2c15e86aaa9531f4401c80ab051d4e4e2ba841d012a1c4c16b93930d7e1b04146828f0ad60d2c055817d06c252a407253918fa24e4407248b38c6a22caaf4c57f086a4d4aab7d56f0a55579e3768630abcb1bcc31855e3812a41ec27584ed072604dc01c4995812a00e409d8994abc303841b855df823a04eaaeec57f077a04ec27855db855609d2aecc2b52baf06ec1b755d585d20c02ae9c3bf29a54c7e29e931f0e0557461a08e68ab9f20b442455cd806a008c0a0531f8b06217c43387f5103a4c7aae5c4050b9957263798528a9e7177c36d94f2ab8f1fec4144b6f8c6a2dba982c6db260a512aae2d5af2b87233443b55c18d921b0c29455bf90c243aaadec669220956ee35b84deab7311ec34255b790be1bfaadad32d0db25672ad9c8372b63212c34755af8dc219a438b55ad8dd25692ad4c5db2ae1566e10a9374ab334dd434882530c215636ac68d86ab23043c1714f7d9efe1a347be558d8cd23602a39c6650ce636da9e3c6650ce6360a98ec67320fd424e1a68f8586aa5402688d34510bd341e030822499db03ec8ec48198bb648823fbc023044909a623d86aa82f7025420f841d0aea05ec056959b2b2209a4676817502e21fdcad780ad012a335c683825f012a1054106881903f60874ac647f7812a107c2ba80ad2b2233b40ba82692b36097c20a87f7052608340fd958d043a335c40cccdd19b2206466947f7812a107c20e8575015a5644676817104d256bcacd92550e92042c087938108ae04bc68883a304be105466687f719ba199466c47f799b6193c66888390fee424a688c7130da63e1468850938a7a138a7c2cd03175a08548794d0785260aac3a481d928e533b60cb856b09a233b414981fb00ba5632676c2ab04ea00840a04819a65a176cacc4269ab2256bc0568575083a107c12f8095082a4954ad881db03ae07443a495ad052609a4106909302ea56a4ac6821d00c2297c40c8cf519da33cc36c93c69033495452c8d070a7a4c7440c88610e021b645324d079a0e176cad98f850ca156ce98e853d14c556c6ad780ad0aea4e04ad48194ab5f00a406d8274ab5305d40b895ad04d20aacad4958cab5b09d407281fb2b570b5414955a980ba0a4aacdd59b212715d484955a781be079aacdc095083e1074ac880ad02ea05c4acd82752b1a0aac14980612b43128ca69559b805207ec3e88292ab2315d40bb9093a12615aa878c6631b0921c6438870082f705ec878558d84ea036c01c50f18aea3f5e2b58e1f8d7e1c4a4e5c6652209266e878918291df4cb43328349906a21e438c417b869205ea466c86121f90d261a495911fb215d420e95a1012a56344e5906b0e261b4c3688b23164e2cb459585db119a1b6417f908c919b38a470f87151c550d2620e841f012a0d2446a826d02fe15d4acd4349868e15d438986bb0692159c20e825f012a1054a3a899b00e201cc03a83330a663f5c36986d111b623ac47288f511de23c446e88cd0bb64cb436c84b905d2569641d8838ab4719a49eb55a1ab1a129c2e881b1030200cc01382750e920adc355559f83620392aced57b10713f5e25382d71fad566e4cd80390952029c2e8845702160184149515580d24552accd34b0bed238636c908c894b0aac171417b894a05ec04a841d2b1a272c2ba88e11635565e10082b304e92386ac8958d258a1c4c36886c10d761b4c47082ab04ea00a41008749066606c4acac33d0701564e1fa86310c895646010801f04ea037c0c0558d819e033413a803303013f6608e81429eeb14ec54648e1852607ec11244a582f615d420e841f012a05fc1a4834704da1c4c470899b007212944eec3c108ad238635d807100e60ccc470807300e2381c6fd8e01060e2332470c07300e201bcab288cd1bd237841838dd882f715d420e841f012a10fc21d80ab014e05ec4708b21133709ac0be80e482f705ec4cd8b1e93a756342d685b31cbd272e15a93d90376009c072499b812a05fc13688db007105ee99f82791336009c0bf817b2752563c58d499b82861c4c7eb8fd9163641ac35e86bb0da2159c12f8095082a09ac0be80e503ca01c403980751eea14cc318899b13961c0c42f88370ca2176c59b49cb8da223c24cdc9cb13a627744cd89d70cd2161ca94506b856e1a127ecd3d92b120e0a7ebc6ab1eef0adc8eb4f758a6a3dd42d685b31fb2136c7bb4f759eea41ac2d78fd6ab1f07841c1558d9cba16c4775558b86723af27c2c81d10793dd626d8f850b5e3dd2ac4c1b103c1524e07a9492a4d703ac935519183464642951c1a72545561e07a9548a7c311ec9f054118e1a5042a84c6e12a11475607a91d4a9230e2ca485489810e52229eec06b27b9561607881c88fe71b8c3f953f388e64fca974c0f525d14b960d692e4a53f) (ReplayFast.packedGroup 6 0x1c0442e907d268a58c261bd61d18e630dc24490c0986b16146228c4b186a311c36c937a98b759441e68585184e317c62c8c5b0e631b64398963898433084618564186e2436a613c5770ca5308e23c84229843587cb2883cd0b0a18fc613964106aa308c29e8c3321ea21ec6108c2f103a232ab20c57702ee589c1a7834d01261b34b20856e879b05dc2bb83cd0ad959b62c29312acd758a49de9466acd321944198610accf1c7c3e183b0accb064c0cb80ff0165598e2449636a72b1b4c2f39394a6074c0c37f566185ea0d2a35ac6e50d69597e17486df0611593e0a0964eac4f034cb13565d88f216a2012c091004a5922b2dd64306955966014820b04de0392b2bc091005e585ab2ac6d90dbe1b6c661565187865942b29c5df0cc61932b28c5810986506ca9f817709d615bcb1384790a8e16a2b27d63d069a59360da8192ac970aac08082e0ac930d341a780932c85591e0488093069d591606480d303ce50620b9c1732c2d590e17a82f700714aae04892aaac83436c1a780cf116e079c0ca563f81c60344170563d8326065c07f81e6a39b199424491ccac770e4c21156398cca539aab6c4c10b0255b2a88d51121d54e362ef8673271a4f5a9bdc66526f558de332868ea39b4734a735635898255b2b19c1d7070558c631a8c6ca8db0d7c177946cac5f12dc275557baaf62132b16d3bf21f958ae260854909d558a6334868ea67f41f49a246538ca64cfab13c0df0386436ab08c25f2c21589637882ef06960d34864816f02e651b2b11c577032e064c45b841d25ed58860e28192879b15dc48589690cb20f32b0fc6d30cb2423ab0ec6d90dbe331ab0dc32306a52c2632a925482f705ec58486d50ae61c4c32b953f16052c263218b08970b08545c245ef8dea17bc3674b8f842a2e3ab0cd0c90695585e1a8834d056a09cab0ad01304ae3c7ab09c655255d58461aa834e96132c240bd85730daa1c4c32b953f160d2c260bd86d50ae61c4c32986572a7e2c2436c8aff0bb6488456a4b098ae61b5438986572a7e2c22b07d08b0df958369108b78ac171bcc36756098ae6130c030805d09e1580e36882ef0de21b3a987c657261d567636c959d2bdd42fe85f90eaac030e8cabf55f185de0d4aabfd3c528b953d6af79115268950dea1b8828a96b08545be539390be43f29a2c6730dc21c5a98ec2e929e9463e9108b8492330ea49a244e387524c743fc84dc82f705ec32b86551232138c32b8af895f73d0c2828f4a92d7041cabf48cd84be4bf2271c17b0caa195c48c8b0302f6195c32a891927265804b018b0902f6195c2718637160d138e0bd86570e1a52d432a8711119a2bd44b58af10dca0ba41d485db272257c48c7882110521ae43fd84b70972138c57d85352b91463e0bd86570ca6463aaf8c3a90bb60bfcaf8955309ae4462b01c17b0cae195448c8af6ac0305ec32b86551232194c57f53938ca6195c20a96012c062c049c98b08ac0f0bbc9c1835f0de20cd4864832aac0b08545c856038caa195c57b56018ca6195c57f5393abde20e4412918e92d71bd404a8b572706159c4b58207272600e2affc5870e2d24663888969123157ee3788335065550ce409885c8abf176436d908c82f750cc2af857502f6235457c43cd8aea233420e8177121615ac36486cd216e0d3430382b5087e0f341398195014a00a4a2c54338abe15d499f9432a8eb1324a285433a866157c0bd857511aa15d492a8b06a867157c0bd94330aea235458154338abe15d420e817b012a57ec25385cd11aa14d4a1984a70ba22cdc4729474abf7157c2ba817b11aa15d4afd8afd0a7a50caafdc8d515fd50ce2ed870310be208ca9d85f6814b0294a1954758e2651d436081d521ae039435583612bf557f625385d0abf70adc1a555f38de60f9c294531d904e517298bc6db0dfd157e98b890b02f62be498b890b02f62c0c0bd9317121657cc319863d160e1b4c389855f069e0d54584931d160157ce0bd931712164e44af98af715fe2c1c584925515ea157c9c195fb069e2bc443a83550dca1c643398637160157ce4858af715fe2c24aa286d928d22c04afd885f0e0214d429c95f315f557ee411918e921715dc48555f78a7214f46c755ef8bbe19cc325496992d225ac45b95eea62f05ec98b88f915f157be0bb9432a62f05ec31f825f082a23e458188f915fe4bf441c882515ee463ea9d955296af0bbc1af834c96a34c5c3184969806600d44b4483d80b202c20bdc17b11f220f45a892550abe0d3c1a882f505de2d5caf7918f06e12d5e06680e10846008c05882910c7a08925a8cb5102f623e441e918f16612d465a8817b11f220f45ab55bf88de17325abd18f16752d465ab817b11f220f48c795bf27222d0459f8b2f166a2d3c35d86d3166e176c1d48b510a6a14e42948b3296af20f40bd88f9231e16ac5ab55ef819e038c1688423051e008c058518f85ae09a4146828f0846016401b80b1019e040c987918f0d1156fe366856706a12d5e31f8b5696e756fc43b4b5791f22cd447c8b3b11f22cfc0bd88f90a7a2cdc5a08b2f0bb60ea45a8c5f5211643aa5a7c5710e2520f631f883c84d311bc13448cd89a205fc2b5483d8c8623e441e95f7169a097c47c841525fa20e45a888cd169d20f632195f72bde0b5c12f817b272223e420a883d168e0ea45b98b750db2)))) (q (q (ReplayFast.packedGroup 6 0x169462c81390b02248c998c5472bc548aeb22858105de0bdc17a86cd2a7e05dc2b785a72c7a590409c80db019e00e40f3841f016606528c7c0a5214f1b34b414c598b0213c40cb843f133d02960528c59231e176c853518f814a0ee462e50e78de61b3c867c5ed2a8142de32a83bd2455429e05290a70db2463a853c0a518bd1a063408d2a9873082461c4c7982ee0d32637c3a32c5d2006400850898ab14ec5144c518db2312637e892790ba219c83e881d21ea16dc1aa81c52b2921c636c8870814b02941048926987b429c2fb4969853603ec887492798720294624892702ee0d3461e968306aa12dc4b48c5116e72dcc8c1496982ee2d5c36c85db1b7e5832052c96918aa1bdc05286d5098231e2052cc5512d205cc0bb84c9262615dc1a696170ade169c2d28369004200a401b8423014a4f0262acc3918de31240bb834d06aa315461ec53b0a7a30f262ac6d9133630924b4c96902ee31549894969987205dc2bb9683069a0d4461086bf2c4e06d42b68969032a110c3894c6f9872249a624cc6f18920826b2b8177216e585c1a890c9041131be21886d518de312426086f718f305dc9fc4c6f82ee10c461096272a7d31562d38c20989310c461cc4c32d0530262a39330924f10c46258c770a7a58146294431a8e60ee462e83b91892579c62a86cd0d821b1c36582ef18120ee463a85db124e31f40bb85772d064c9c2b785852c4e169420a94f518de10c486d834f056e097c86491150c6231e45ff93908863249c491835506c2439c0728875219e075c3f28c39032a0ea404b843098ab0ee449381770aee0d341a890b72c2e0d548648c55041305dc1a88209006e0d341b18577262613242d2856f2cb2433c2114c5598fa4d8c62a812f2c424da2af3c3b9186120ee2bb81770d9a0bbc17b9683264e501c2d39641019e20eaa91c65508ad543626585ed2c1544563328c07222a1932a39c3b9079a319aa1cd18b091d4c7607d8794a14f209ca864c5398a61c0a845c2972a4536fe36f931c98930ee46244d938dfa314e845941e984f14e454e4bff8caa423a518d63301c90ee61e68a310772315a3d4d43910910ee651883b918b11c7617796192ae505ce0198172877328c436881770aee1c743779407262613249fc85850b4a169c91782e705de0bdca21841507721c4c0ae8c27219e110c072819706c204bc1a7825f25fa20e43d48b8506010ee698986d1099205dc37793f905ee0bbc2d285770b4e48bca039641019e58f40ae883b0772309a41dc1e72ced1c762bb81770bb628c436883cd17fe581c3898c532d06197c25b86c90d9a433cb2b834d06a2585c1aa836306c2097c864802901ca107448d8585090211f4af3842f0e3a4ebc65b8d93107620e2217d473085e36fa631c6430cbd314e0bb96830d9a585c261857718a659e241dc2e90dd620ea602c549266128c61e68bff180a1bbcb0386d102ee15dca03931309921c4c2c285a50b4e15bc9fc9443082a0b9c17b815d184e433c22180e5032e0d84097834f04be28dc5188c631802429c9969115180d28c6b1192fd1461588e41c87a9060231ee10a8a02984f1bbc9c884230a5e008c2a48c26980b0f346028c69079a2ffcb03964f2d061b1436684c309a205dcb0b802900420d341b0836306aa0d442bb967718f605040e2870b2c4614d448d858526cf4d9c38d56818cca1c5cad2d173283d31ee1a6961706ee00ccb3b4c6d8a6e52a2629c583161130165ff81770aee5a0c25b86c90d9a130cb2b8351069a585c014967906c60d54864825f02ee15dcb0390cf16124ea420e891b0b0a3e1c23e95e718f631b46288c0518a631ac37182e910ea176442b4c6d8e3a19943398c6c8e3b4ebc88a871c98f731ec63b85db18e2302c374866305d256949d756658b0258aa4d3c5db2ae228721dcc6ef0b061b44260962b134e04e41dc93f8ac9f1b8c3728ca4ac7b064cb1e80df036a436a1a4c349275f176c3264c53a306314cad18c4e97ff1b440bb8577275e2ffc3779313099216942b793f908460bdc01183932cca58ac0a053af8aee05dc368964f0dde501c98984c90b4e16149799443083e4fe41779643015259049d78194a7f34fe4b0b564f82ee5a0436696170042134426185772c9d2ffe5ff968292d315dc0bb89690ad95a0e2bb8177264e15bcb13965c97ff130c5ff568182ee4bcc993841d2c4e16a21dcc3b92c8559fe2ef86e90cc647861198610892b12548f0567d879a30a2a0bc58102ee505ab3dc215142d0e761ce83e8acf300840198c26acef064c0ca967580ae0502b39c0d10b514d8e63e936318a959c68e685b4acdf04340f3965181c212d287fc41521fd4ef69de90eaac631994b16561f882a0e8c228511ba2361f3a9bdc021006605029abc5872b5d473640e885298b7198c6b34bff82ee15dc5ff4c37862a0d2a61ac4230046309e0a0966498430d449ab834c97ff1b3426896170042593a1e6c641079910be3318db8879b587cb288c2702ee15dc6108b57079a16145ff8c5d189231d461c8c7d18f230242448c0710ea21ec3f2881d0b6a16e429b81c518aa065426480970ade10542174c078cca1b9438b4bffaca205dc61083cd0b0a2d5cb0f8c2718b630d429e8c37180e2ffc36f870110ba219c83e881d2c7216d42448c3a97ff2ffc8e68c0a980f30dc6038c7b0dbe) (q (ReplayFast.packedGroup 6 0x70c1a65695ac0e518ab49d22d0ada48ae23985a882eb05d491554638992518ab48d22f0ad90b7607182dcad1f0d5483f568d8372057a894c0df22510b7606882dca5eb00cc97a568b86be0cf2b44c39300715a1e5e682331ae55a1608a814ead070b5c149567d8a7a2952b3cc33d2975596615a8274acaf191c133564f865e0cac0df815eac8b3c84816825720295906b2e856eac7b0af434456338da650720b6c16d032606cc09653e38a0a4f8ab06c1012c1958962bb9624ac5f40ec82f871520c1589626881752c4a589e611856eac4b15dc9aa856b084605d4855562382e215aab10c6f52c0e1b3a7f4c03f23713c5678a8f071fd23f7ab0ec32f2c33049c3675611819e03341b7560da9161aaa81cd03920b5581e1789606a3ff016c8ff560b86261b3aad8c50d0d9d3c56ad88f14ac0f0bcc01c55e78576092aaf1c6af09b9417680a8ffb04aa3c82644c1bf06dd321e6448673190d40e682e87152071570e7d19017205e3c8c81e950f1fa556c612c82531e1955064c98537134535ae6b58a76a9eb160483d8039026e13b2a18c0ad28615146a2886f70d9a0caa78ad0051fd23c5203dc06d00f550ee02f8140a7a71bc49e954078afa49529fcc11f02421b3a9e9c2f306554f060db85a8a77306d41b753698b064b0a9b1c34106554d562bb8568929325242c38946a66304740ca529d8e12411293bc07101b20dbc194526181460652915c4d10ad5484637f90fd0dba463e36d8da2a1a3570ca734fb986c249da7b4c57d0e2535ae534853914d531de052857d02e614d451181db2875314633290c4895348449ae4445a4422f4a21cca950a722a8a1e6ca270a7228a219dc4390e250bd625b885682e702942be81730daa0bd4389833b0cbe154405281db0afa481a19dc0a50aa202942be86d50e26076c2ea844526a50bd60b983cd095202942be86cd18a213ac27686fb05de0cec17a8139077a0bdc1da90ab0846414c63b868b095a481c82c81830316449422d8fb91ed23e849d680ef08521dc43f8849098ef1b542be8c76907714bc9468528895305cc36a84a917fe20ea254c1730daa02942be8c77095205ca628c1730aa20292618c25f18a1266e0bb856e879b30c432183cd186120ee05284c302ee585c01b8d6a895302940bb953f069a585c1a890d11336167401493a8879b20ec1e686c705de4ee21e6c0a50afa495432f8173079a12a4052857d26c649521e6c0a502e615f492a865f0daa05dc1e64d6b8afa54fc9aa856e98a310543284c21819e03341b843cd814a15f4610962703a60f3261cc341065d30d624f84b32781272e2ed864a907702940b98553186105ce052817310760bdc8c7483b907605ca46ac4a12aed20ee0bb883b18a105ce46a81730d822ffc61a417391aa1b040b986fb014a15f463a8d6b18ed23564e588d5187148a61578370a4234e2c9d749cb82e605dc1a68355185e30b44e58c32889719949df90ea879b112c0ca4173814a05cc17b83cd1862463e0ed857d214f05dcb3b444b8afa1c4c225945a9ad70bbc17b86c10d9a02942be8177264e15bc2cf8095083e0594b2080db2c860cecb3b803b0152170c2e28f6927a641647d08fb9208e4984493d22927590f3649383cc986b0bdc36680a50afa05dc993856f0b3a30d2491c1db1245249e052857d124e35aa491c57d124535ae05282ef0d8e155c9dc4173814a31d40b94c778cbe1c4a63ac59b2625318e0ed857d2421316641195b082e705cc61cc0a50afa05dc61c43cd879a0292628c0a50afa30e6b3c961682e705cc41d8c30933705bcb1348018dc6200438b48d58caa02940bb88d50052585a46ac57d02ee23541a6835121a216742cf93a882e702942be8173124f076c491c557287520ee0bb834d06c20d8c24b417382e612a6b12836906d6125eb2b80a502ee585c868802901ca10742ce891a82e705cc052857d02ee30840e99676886344649ba43cd8afa318c92a43b98952125c07242098b0213b2052c0a504120f3462b4209924e248c2c083cd1076082417782f50d8e1b3421880a5077205dc989856f0b0a169462c8139253a31446344923879a10c40528929079a0294218820918d2249c98985850db21c042bb817705ee248a493d0a70413082461c883a841320ec10483cd014a10c44938177069a0d5463486d913363132494c53d1881249eafb88b98a7635aa41dc0a52cf910c61e680a50772319a052ca2b014a1b3441d84310b02249c29a84ed09d604e41da88b51172590a493c0a5107610c449482ef0d9a4c9c2c283b92c3a5a0c380922b124e31da494c83b077231d2218c83b086224a429e8c449253029441d84310d9a4c9c2c281770aee0bbcb0e82f70e02248e433881d0b6e0714b3b483ba31e248c05282f50d8e1b340bb8577262615bc2d2883b18b204e4494929d8a6a5314af1492982ee15dc2b78415262616149b4857712524cc241dc1770aee0294366856f082a463c98985a50b4e1614a03883b12460bbc17b86c727f214d429e929ca8e7435c1c2529d82ba2a6c29794f525394fe60bb85770d9a15bc20a82f72cee07140eb85b7102e205441b907d25fa097c1a7835506c243d449480e4a6d31b64380885f10ba20dc83e92fd2c2243d241dd18f014a48ac41d5363a4e6197a491d18f0862160405282f50d9a0ee4a9f81770ade) (ReplayFast.packedGroup 6 0x3c9e0339144973743dc12649cf82d65a848dc49a9aa6e0fa41ce8037063609324bdc1ad09fa5a124b0c46924dd255622e850124dd254e084806f038648224a6c093056603924a2c463071a0f5a49dc42b252924e62d781a32b0924d6058802308451d5e01f8756925b06b492948dd8712236e26d83ae90fb15ccaa147fda02a0c1c81d451181e601e2173c255135107d6173806503ea3c9c46d85110a6a0844a82885d20fa1bec06c807500e601c40138341067a51b44b08587230654a41aa866106661b2c318895285cf237403281f51e4e236c28882110df6037406c85a900e6009c1a0833d28da258429a950510ba1ff483e86dd00ea01cc0388587230654a41aa8661055219dc19982e7125a18344e78fad0a0e102c0d584bf20e603d443e914e92631ce48dc48dd80ca07d479388db11ba1442496c07500e601c480e8f970c16140c35c48dd9e4e0c0c8ce45118a6a0844a82885d20fa1bec06e80d90b52144446e855909862552288c5350a22084406e80d90b5201cc013892d128251b44b0492daa0a217483e86dd00ea01cc0388587230654a4826901706aa19844a68329127218c42f385d7127624d431c866524422e6a288c0dd01b216a4288892d0422541442e907d12f6237603985871262460a288c0db00e601c4288927691b707d479386fb01ba03642d488dd0ab11446177832e83eb251406e80d90b52084403a807300e2231479386d90a2243ac42e907d1156161c8c19075203e3ec47b888db054a140c4a68115035605340fa925a8a231444793c8c5115608442c3952098934c9c4a4c1771fad2516013801b128a0502498c931202d251e152835a928b037406c85a90986009c00d813b264e225a46ec4c311b9142608a84bf0a110196032889c91eb40fc30690368df311ac0f696c08a23252410840658422144403289490df1236e0398071203e0c1c7d846f98df2225c06e806501b216a436285730ad200ac013801b264e577421146f981ba019406c85a911ea084428888c50df21bd437d807500e6156480f9075129a22c237cc6c50df2251499388da8df31b1437c88dd91ba251a37cc6fb0df2182436b87010972217c42e88670fea41f43fe881d217643d4a7385070b6a16dc1c481a108d603e40e3913d07b1273e03a806f1e4e1834796495ba9fe02924a4c53b115523d603288f51346252403288f50b0a1b1446e48f58422161c4b082110b0e161436288f492ab258447ad32711e9237699388dc929b1834a94493180e20c1c7d1470581e2468a288c94d1182019410894430e0a1442489c8c50b0e22aa288c6f10a221bb4455807300e2161c4989541139e3e54489494d8d8a2304a6194610d8a03740158573084615a2498c07500e6161c28284fd139e244c119901a91e30c0c19e48e98d3e1a1a288c9310b0e2502032c06511d21bbc36280dd005649cc4ae851111e123a603286f30d8a0374015894d24e6254c28888e8929b01942a3927326a60e8c1e194690d8a0374015894d11ca1446211899a80cb01941088511276e161437b86ef0dae2294462853d189123ae29e90bc8a231bbc46040658dde1444032895d262623c2032c5110de623ac03288810a221aec36293130aee4d54a71895a91d7254c98988e880cb14440328961262623d2032c6d70a6a1c0442e907d10ca1cbc419885f106e144403295bd2b5e06bc4cb88eb2626255295bc54729893c4e03a8073201e141480b49b980e601c436586c3065d26ce786860d1e3926a602093eb256d242620284f084230844484496d8a9e4eda108c21112da190c4d949a593524eba4b6c2110c7e25b44d249a9841a097c146496d92da26a44d8c5d90db648824b6c6390423084406e80db0d0924ce160837e842325b44d88211136624cc32089a4926726e431d89a90dc219a44d695a306aa3c4c499821526d93c4e0398071066a0ca24d6c5d910ea21dc43c882310621cbcacc4211936208444d489b90db61bfc42e907d10ca1cbc419885f106e56bcad181af00ca26b44cbc6690db6512c2ef864d2c5258b4232861103e25b2a108c9b100ea01cc0328635134a26e478995e5132e26b487e885d20fa2194397885f106e208c36c85db0cca4d74b1c941f2c5a193434781af0b1e0844b65c0fb21153c4e36c80730c6a269403785d7211a26b4332962d04b2094c78956c98dea18c2b63c3c326a54436021910cad8b18b4af3536d8dc24db28eac45d23a94da60569368933715dc4cd50b78afe42da997c659265d56060769580aaf303acabc569d8ae25a720bac57702e94d4e2b99352ad87046ca4f51238552448a8a7c069229d4b7e0d092dea9e301a4a7856c18c1a46eca4c56bf833e5a12b5ec7870e7201e4003823aa5a747543108847002a001496956bb80a643a2b5ccf6901495ade16a82cf01c95ad641185faad6745941ec56b1821a45fab57c2b127995ab61498291059e09d2b55d38306be09dc1c155ab814656aab54c0df01c21a12b53c08f012a1152b52c6c50d8e04b2012c0910126034c06a927d00495a8e07e80b2a58f15dc96356a18ed21cd296bc1db25ad4b1e9aa856f258e06f4072569f819e569a8c7c199032a04749d844cb89960e826e8cdd1231d0c7618e86cead3b166c9af43c98792115a7f9c7151fe55a6e0da961103cd5a66048809306a15a2604a9688ad2f))) (q (ReplayFast.packedGroup 6 0x195c92a560fac1e5172a27c45708a60e8c20a944eaee700e40bf9648aee310742ce8568aedf197416796b7077210747c0576d8522040405851798da6531a0e7d179039d4aae36992aaaed73a941f78ea6aed30ea4a2e57659566122454457638a96166c2e65725822a06b40a75699ae4a38ec71c80f525a92456360802f01260074047969928222452ba3c377244d5d1607a80f31d555d0e08a8150ae4b38f43548e32ab6f39cc3548e66847b07b412a823ca90735fc10a8bd4a8a72da410a8aee970b2e1462b513fa27e2f62219c43328a617ea955c2830441310636986d518822e0280dc7cd1005310610a8c409e5b1b4c36a8d71042a2f322dcc17716ad074e36895b7154e1b4436a8a9913fe135c26d86d3157a286c10a92ab0a6a04bc38781d315663cb456785fb10521f9c51a85b9270206645448097091210ca2dcc6d10da62af45598a1b042a17ec5318829103a230435d86bf038a5d0cb9285290b0a16e4244933d15113cb6368812f0a6a4aac36a8a9909b6135c4ff81d30da62af450d821511821aec35f8a6329665d0cb9285291e5a0d04a46901a9e5b3cb42398481261e0292796c1d70d82406c0728f2d29055c9636086d107ca5d2c1a0948303ae3cb407241d38da21b4c55e8a1b042a23043879745159e5c940e99746ae8b1b443698abd0daa2a647ca884b2eca5d8ab92c70f0da21c34ba2901b2e4a0cf486b81db0baa173c1c1836525fd406e36986d51d6a39a4110956700c2089401b901b07a156de29a86bb0daa1afcbb595b7141a2a3410a9769152e157c54983e70a521614bb68a9a94635adc518576d8daa1cc454a57698daa283410a86390abe2a4aadbd76b2ed2135c26d95b715515da629e976b2ed22ad426b84db2b6d5da629a9768aed714d436986d5153e2a4429e8aab2ed3166c38786bb0d7e14a41fa85ccab6f1b647ca95b6aecf47e44a257658da22b4c3328acaaec71b44387868f090a17540ed8a76aec3076c2e7575faa1256bc1e985850a51446688c85f4a8ef1c3ca3b80e4aa4f1f540f682992a4d5d7615382991d615d6e0f69759853208eaba9c53513a65d4c72d57578b5612d23e1c7cd0f855d5622e909912895d4e2d785b31dcd5d4621f83d0ae9f111c978574d83565a12ba5c3ef1d695d2607a91b4ae8f168c2e757458e1e168424f85ccae871aec35f81b7036614b2a3bc5a128ed5d0629e8aaca55704bc38792aaae7f14f4558573d82ba00cc12852aba556221246ec04b11b95cee28084fd1db55ce637a8332ae6f0f9caf255a5ab4a4d728f0c6e923c14c0e2ef866326055cd60518292ae670b0441a52a98daa4aa2b98d6d10c614a7636a832b065e06fcb0e946502bd41a694e9068ae5f0c7c0ae572d84da0d42b95c10503c15abe24096aead2f06f4b4b57298aea15a2b93c6d323e6113c32d93faae4b49541a04eff80ce01a40368efea06711742309032839716c40e5572380ce03cc14b80c6ae435bac12c91bea9bf1b54a6f50bd8b0242f2b51c04f2d455c7e02c9348ae3b08545bd5425a84a15e42a2971b80be13aa326c6650c995c6636f86feadeb1204b7a57178d3e4baab8ac7850f420b1ab89c11d024215aab88c58109e15c3e33486e121895ac604982b72d613ef60ce81a303423ef2b86c70f03255c2e152823e8743107c1d0491f88d6247a315c37b0c555c260748078ae0f068407c8752ae0b0adc13a57038afe13cab80c5cd021a173ab7fcf411e6e3d0cb7ec46b03da0e24b6056fb8382108c2cd803502c95be61c481f108d65b02abdd57b0d29300610a8c00add70104b7556f7808246e2b7ac2bd0d094bd697a813aad7b095cb5e56f3849e092c18d90f6ade304640a753f9a7f204ea977d0a925dd4ab62bc92acaddf08048fd51bfa37e0b1a8bcd17900f15bb630c86ceadd7096403c56e98ef20732b73c2a5103d5b96280853eadc70e3423183d8adc300f48dc56df88de58eab6ec4150ad15b6e0e081629edb11842358f6c8f2b07bc3ca51f5833e47d40a656d983da08eab6bd00f060e40da3e5c7cb0e8d5b5608281b303cd5b4e07c925eada308041598248ad9f093c06f8162ad9b0ab417156a18366064ab46c1232d1957760288140ab7f11dc1cc83e8ab7b4bec1ec95b38022005c8be55998562477c298556193764ff430355438726308aaa0c46d08c216d2a90c06900d60c32a73c657051919be337858b0e2d538e08d8160a98b0aec12754c3837e058aa30c59d2b7e15a2a20c2c10d294fae07994cf00f14d3e22d849096e714ec5b952958d9215ac2b7839f184549de2bb9254a4b728ac29e8a26879b0f3451a480b8b2a05ac3b4880aa4a71994a738c07196948263328c59283d468e3349375207e208c1aa884b288d467634794410be924ce83f89332c59466e332957f1396109c347493386aa24ca86dc57f08ad42f683d84ea92d3117c0d78968a0eb20cc43c50738cc24c3a266c4cd0a5d40fead1917326e9265e33286d90bbe43f483f90d110be21940d7883710661cbc307806d132d07de0fb919b04c1269607d845f221d20d62ed8827106a26942fb501d8cca5a3c1c182c12c59406e25186550fa25124a6980ad07820a4c0fd80389faf56cc3254fb180c25a227d6c43b269d3e5e14c95609f2b208c3fa85fb05fe13827b8c34d0d820d3c049908f0cba436a796c26b0149) (q (ReplayFast.packedGroup 6 0x45328ddcc231e950cfe0cd91bb1e6648d409181631e62069c79f837718420cfa8ddc19d257e3cc27b6c4091e820ff42078f431eda18341c491bb08123d0404582a700d61834431846b07120c0c8938f331e7a4a2c79f840f07b25cc47a3558b83de0982aa4c28323fd47f68fe85328c2b186c30a49f38146066228ac9f313ea14f44ff450b8a2a142c36752438a36148487b4feb8c5a53127f3c0f1038d3f9692d8a349f0715dcb114eb39d663e0c2158f469d6710b42138f449d273a4c7f2829b1fcd3a4e14b82a11fd50e9614d8f2685a303d49218e1482db0b5c168979105ae05b41d284112b150e9616b86d102da0ce47498e53224e38d47598e1d00de074c28084fd1d6e3afc0db83a482db1b4416b834102da104475e416d9d6638747498e5300de05b40e984f5293e3a4c72986bb0d8238d4196850109fa06d475b8ebf074b11f41d254059cea38bc737913f1c2d3ace0b68eb29d270b4416b979108223a4a93ecdeb22ea37ba749c1c502da0b5c74986d52bba49f29cfc47f273d486e369921aa73f5b14316803707d149f638786d10682483cbcb8ebd240e520c734510b833e14040a94eb38daa5772749c2d105ae5e42724c45d2a910b4636882d706820b42483c08b2ef90b66230979a85a3501413c808f221605b436886d505b20b4416b96bf29ba5e5c74989071c6a3acc0f19483030a3af4724855909ea4e7a759c68b24fa12b42d580410e1e3aec07a8eb30b9a5e6c9e6845d00ea3ada93ec5ab00821a2c22c849f2f363aea483ce93011e019c90e81b308b252340ef849f030a3aec724927d01ea045c4834eb380ce170c75f845f2f3a3afc0d6811501161d6c40f96852a3e0a8414f82a31e263adc7598ec108fe4f52a6ec18b29b95afeb5f870f240e05b4729910b2d7e16ac38786a90ba246b471a819f01e247b4b7b56bfa80a442c0b686d505ae1a2c72980f12cea5e5ca418ebd0d523aecb7b979f0e7a1d6c3f896bf22b23afab5fc6d10daa15648d684f52d7e38d2bcfc0f12f3b1cccb7b570d81e246e2ae8c2ff1c395016a0280f50cae442c02086d105ae0d04b4c80990e861cdc03c82551cfe504631c9792a80b1b4416b83410d523aea89fc50103a5442e88582d7227e5a6294fc06107a144feae8910b227e09dca0882d7253e501421686d12e19501607a9404a53f03d436986d500c24a7aae8d10b227e09dca0886d30daa574403083d1084a128c706975181d25012ae8d10b2ba21aa470655d181d2501488582d72ba25a6636883411c095746212910b227e09dca0886d105ae5744b4c842b2e1b0d0475a56998da20d0475c55d18da257d41a08ebaa9bb015c0a1517580b61b4c36a9174a817109c70a8647269f1fac3ed8418a53f5374a02528f8606218a8bac3932ea144fe16b8eeea2170b5c1418eef8da2574270ac427269d0e9636982d90cae1f443a4808f281505b636882d7068205b489f801f004e00b416c8e150fa20e9407a80f101d23aec7298e050932062c05843a5804e00b470a87d102da046c08e8e49227e1b4cab38e69008200cc38786d505b20b4416b8eef074a04fc0ca827924f93bbe22c868b2216079c70285ab093e026475d928f0e8d38560b6811b023a392436995671cd244fc019870f0d7e0b441d281c30ad50e9671a86bb0d820cb475982491cfe09540f6929e82db009c01680330e1e1aec36086d10d7e0b6416882d706823bbc0968e35074a03940b681bb065a3acc12489eb060e39fa1d2ceef227e0b5c36883410da6559c7348e151d7a1aa475d80f507493bbe36882d706821b4cab38e69024645d40d98eeea2eb1b4cb8689f7042a279a777c027005a1f4422c82d70da20d04724913f0d523aec07a806702261c3c16c82d103be065c13c8e9324fa241e9518eb28e5306cc8ba43a5a27e010422c8113006a007c01986d30daa0b44160868b07f246e439987350e7a1d6c89b87f1092210941e8869f0c72092c1d28e431c7638c43069698874b0e947428e832a3e109c74684791d0d0e96394804100ce1b5412a81ed04323bbc76583a9074a241c3914eefaa3e526476a8eef084e11e4771558b8da2562a70ac2d71c2a13d40e997978da20d0470e4e15a27e0b6416882d70cae1aa429a8113006a007c013802d0e1e38542ea85cd279a06dc23c9796af3703d424991cf23710b9e1c682e6af2f1b4c36886d50682077c75d8e1d286203d43ab83d11d69385638786c10d7e38540f3816d03c5520e6d881d29c2b1b4cab386d11c2a36c4ae8513f803e0b6416b97969b631b4c368913f1e5a14e46d8821517cd44fe36986d10daa14dc29d94829c2b1b4c0e98e171c4a38542d9913eae7738ec76c8e232e76074abccc6d10672379abcbd0a12f215e568c58490af2750049fe8290af231b441a08de6af1f10ec9c85411806e008ca08578d81ea5bdc8da8e6caf171d34a789789802a0f5abc3c35103760d2ab48d69101c95e160948180a85f017c4ccc11b0281263632b942e930f261c29c853d1331261e4c3853b13195e0e24485baaf0312e429c84deaeff15449035635878658d2999c5790aa24cca93cc08f012649e23cac0fb0f295a4606b80d3012a0244b48577d8542453abbdc65d211d5de62d497778ae215ba93dc093012249eab98c7d72e0d47de42d91f72af90be601b803505f1179e2f39730aeeb) (ReplayFast.packedGroup 6 0x3d247a096ff0b6646ec724868d1e76562c7978955227a53eaac5d3d112d546ee026838901f2117403687ed0fe245944aa926f07b23cbc27a84fb0c123d2ca0081c11e72022c0f782a30e4a1d4c08997f302c9457e1fe8f4322be3d34bff91bb08ba5e8a8ddc4091e8246ec79b915f1e9a5bbcbda926f2b161f547979117224e0c0cbfd81ed0472094cbffcf3d23523ceabfec3fb1e915fee9098f34aff318241598f3900d25f448b2862507ba3d0a3dfc2b31e72022c1568f3b05763d34034829501f6118434687530e961efc3b4867b0cfa191c38a8f451e96159479893a302d55fde0d58069060e52e48b491770f0a004c12054b9801a003ca5c4ced8d1a33b2b6cc2552db15fd63a887bd06064b8abf9c19f03425fae79783231e7d58660929618a8fb041c7788041021e3d1c07380cd1bf2031422d845d08be11847a28f431e963d3429195bf28fa18b418197cd1e6e08e488fd11f00f1142e0838ef102163ccc0878f4701ce033cbf58f370a165fb412557f1a242054a285c0e7020e3bc40878f4702163cccbf58f37019e5fc47a1850b04955fc60858f33020e3bc40cf808b00ce043c7a380e701a2033496985052dee13d47a587330e7a1cdc40f87f12fa20a8c79f8f4d24ce1a2c8f4d1e90b51142e07381071de2043c7a3810b1e665fac79b8203040a00dc0688df907d2142c7a496f70b661ce4bf7c77929f55fb66fc845b08ba117c7a28f431e96490cadf57eb8116067c14f82552382451ca75830308be118479e8f3f1e963d34bf4c375244d5f9e0ae8f2eae430a5cb9057e589ea1414bdd52c9835a06a40d18f2f1e624b2479957e38f9a5ebc84290791e8618241ee57e18a463d2a84bc45f212d5f7e1fa8f46afbb081c13a57db868e565abeccf3d233e3cd2bebc0951e8a103c7a383fd2f663d0a474c60911d15f56037810701c95f4e0d0829b103d5f4604582a122d15f3e88f823ea3e30a6414f8f3b23e23ce22e0c4750b8216a2be6c2551e7a0c6479b5399872e4e62b75c0731bf25bac03c8f35007607e40218039072e3d02be5c1ab2f6f3cf418c8f2eaf6703e4036845b011a01bcbd98f3b2dde5edc3f691690342068c0cf819d1e7e3d2c7978f3102465f2c72491ad1e915f2e048868b0d1a3d349608f86af675ecc7a5840927763d0408380f908b610448508f49003e49c43f69165128a255427a8f2f2f8f07040af57b388124eec07c845b0b62123c3f691652f662512bdbd165128a13d4bdb819f033a3cbcb468f30af6f5bbc036808d08b603e440f87e9082203e422d8f492f6e49c2b77c295052e0a6414e8f391e6e5bbc7a6573d84a607b414c845d00da03ec240847b1e963d14046973d1e66068c2d8881f0fd2117424797b788124eeab9ec08d08ba01b4bdb87d522ca445c8b48239035a06a41818f2f25923cc21d2c06d1e7603ec12c804100f21ccc3e69137074a3cdc14c81ed2dbe08e47a68303090211ec7a58f4527be25140d681a909ea3cbc9c78f30874b3cec07d8259008201e439e87f10e761e9439987cd08b25f1c30497c91e9a120423d8f4b1e8a02344a284f50a0a3cbcb9e968d06463cc479f81a707495f2679d825901f60a7434682c8af8f116407d91dd1e8a11ec7a6868d229b453424957c5820a4ed477882592f8701049fb57c186ea3cf2bddc1651e5d254e23489531e95562e8dd8f37053201b420884091e923d041c48f3d2426428c79a803b081e07b41298f4708ba03ec4aa95330f9e1f54798916f222e08e418183071e7e562c1bb836d1e7146ee8af8f4d0576187c12580212145457e330915f1e5e5eec8dd8f3aaf7710247a0846b2f6a49bc3ea9117020a483c8508f3500425eec156824b0c725efe84d8f3caf7737e479b82a70c1a07b41208f3d060e0dec79f82af036a34ca8ddc105214210247a097b508d6008c2088f49081e49bc7a391650d1a03ec3f684910926109475985ad2375457ebd18f4d020a06cc6fc915f1e76428c00e97bb01c634ccbdec37b1e795eee03791ef0e923cdc7b68f38a2bf3d3423597b5020a10247a0838907ae45943f684850366104434680fb22be3d242498eb30b5616b40f08f4b0aca156c0cb57b987123d02bdbc9452f6b13d4bda8f2f240706cc90157b58a025ec2bd9c4fb2f6310447a453f781ea01e23ecd7311e6e07e407d87d90fd221048b2880f08d601b4249914d0c1250049fa8f3905724fdc79f81ab1e5e09349e8c3191e794536235884323ba0f748a68f450b124f447a5479b8546099c3cd867aaf5f0c5479e55038116540abd6c3032f573ce41b68f30af53022c0468f391e8a11bc9d457a784a6095c79a8ef12f4b5cc4bd1c40f1e8d5cc6306846b01f61a34b6f8ef10822484c7a48f331c921fb48b283d907ba0e348a684fb1e8a5cc47a557a18c1a11ac8b2878507b2005ca4c56df81f60a9c12b891e886b10d4b6f579f836e3d2a4a9c46308ba3d147a3809512a55e7614c806b0f3954f6a9e8f3caefb3ccc08881a11f0e3cfa950c003001e4a8291fd23f1e7951f60b2947d024a189a8f3d1e71e5d5cc60ce85651e615b166fc8712a7a3066c22e93d107b245943f6915f084a308c2b280351e62069c0d28f3f1e5e0c8c0ae53d19bf20e1c1c48c231e8215d49e856bf867e3cf28a6c29d0d1a4532b11d4011e714a2e12c8f34a29b004407d845d00da))))) (q (q (q (ReplayFast.packedGroup 6 0x11740418f370336448c79980f90c5614147a581c3037a46ce79f8f3127460a94183981ca32f1044778462b86ba3d1c8918f3308ba03e49698ef10c565ec2891c35d1e8e11740418f3722be06c40db81b51de23cc47a58f3f01ea1414435462b86ba3d1c22e80831e6e14043158f3322be06c40da8ef11e623cfc07a886a8c570d747a3819b0c56442e3af87772da518ae0418f37221618ac891435d86ba14c62078ef086bb0d7479f81b5037e06ec0e18f331e5e4e8c7a580f108020fd47a08f430086556ca8f435d81063cdc0cd82a506ba3cbc0dc81c103663cc47a58f33011203c48cb87730a61465e0418f3700d6066c40f846922f70fd47a14531839a16bc2058f4886bb020c79b830703360d748cb81531e6206f47a584fd0a0a609c7a4435d81063cdc18382a50336038406f87630c421ef488b951d04aa095c79a8f3b1e7a46cc354909b04ee3ccc79c835d01e2022c0f8947f22f618242988f4caa3b020c79b83070336037ca759547222203cc79a8f391e76529e13b91b2a28f020c79b806b033645140448f31037206ec8f38f3ea2470c1c79f50ad81ee03cc4d4cf3322be3bc2315c19b037e06ec0e18f2f274654747a540d9837e06ecc0b8f2e810718ac06c8ef127a2020a06cc0d90c5606cc79980f1037e3cfc4d480df00f21ccc3c9983d27a218aa06cc62b01be03640698df90082010c79a8f4103f2092c12486f50642055c9cc462b93523cbc3158f4d215a529c8a39122b0335ebc79f50ad81060c0c8568f2eaf6f189412554a79e5e26a40cd8ef1224603c4bdb94a702a65e7e3108739010118aec1b80cd0042428477898191e6618acbcf58199e5e5edcc178f488c5707e479a804104023ce404582031352066c0668f33036206d41a98f3f1e7a0a84c0c862b1e8e03d4c0dc45f1e4d60661458b7ab01b11a4c1251239e6606d479f81b71e9606c479880df301a0924c1b83031e9a44ec3b187bd2245603679981b5036226a4101820130615ede77889a901e25edc7a6983703f23cd402080790e661cec3ad87a5301a608479f580d833606ecc0693a3029d5ede77898292f6e0104c0c8f34af6f26a48a380f103365edc03c800d27fd5ede03389a9033603c48a391d3228a3cc415481bb1e7d529e77884f51352037c7a484fd0a023d2c7a181bd036e4e7c7988f331e9a03c4a47914723a6010479a408381be092406680829353033406f89a9294e5edcc15981b135160b63b287d707b960ae06f82490042033485089a8b03760ac304861f0c4a3d347a184091e820c0c8af8f332f4611ac1c480f930360f6479f87d30376070c31093a3125a3d2ac15c0cd01be020c12557ed88d63d32856d15f1e66104420483fd081e3d247a08f431e8e442c85689549353066c06f8ef130564fd41259401049e3cd4c168f3906060964be68f4d01160a8c79d8f2f1e7a60ec18a91c713523d1c79997ed01ea06c49d1914eb0573bc4033819b01be182430f86250c463d347a1846b30563cbc0df81b903663cfc7988f330552022407892d50e963d048b79839307b0924b6881eb2aea3ce2c1cc0d901a637e412297cd0642055c9cc8f34b057187c7a686251e8611acc1e982b1e96070c0db9838b07b3bc406680df049207e479a82591e763cf4c1d82e30c6e0ce2c1dcef11e7a096479d837b06ea60e64d48f32b0573d0c282860903360c0cc15583781be47eac1ad0ad02a560ceaab8f40b05f3bc40cd81f91e6a0104c16982f1e7e06d40df81bb03863ccc79793a31e9603c427e80792242053ac17cef103f260b4100820306aa60bc79981b130630d4c503582f9de207e4c168f35008203c403c873b0f4a60869009820b05b3cd412c9821b0423ceac15c1530eca1f5cc12459989f625842cc88070fa55ee620297b907b160a623584611e860fcc7a3582787e63d0ac12c50507b9451e18196d11e720a8c04580df049207e479a8021049e03348508ef1228e11ac3128f4293533bc40788f3f0336037c03389a9060625fcb68824f1e6a3ce4312861f1e863d342359823afa21cdcb7b49a99de203c479f80e101be37e4c0c8f3504b23cec79e98211e9a0aa4c0d8f430c4a092ca0089a91e7213d4921808b1e9611b48aa582181c2037c34f981f8c3e1a0ac0dc19b055211acc0d85051e9606f479893a3303b02248a7581ba9e2455404580111e720f7c3049400b0333bc407880df03f2523c9fa8f430c12187c7a6846b25aa4e6c7a05817a2763cc2c0ad6d101163ce2c09c27705c160461818248b01703d4793414984023ce404581f91e6a3cbcc0582b90a0a3d2c0e181eb0c1201dcc068f4d08d66044c098f4502923d1c9da810f1e663cec12c9146b027091410082030572070c2b29516b0233cd479785051e9607ac01780290042039423984791e8e3d140a4980fa1423bc20a4c38d00da01048ee872b0f9e0524391580d8c3e080479c81f91e6a13d401b802f005260247a185050a023d2c7a484811f0e070c28593ef0b820442c05c2011e7207e479a84f5006e00bc01482a31e9a601c7c38f4b0a0a3d0c316980988fe0fa2c03c2a31e9a0a5c79d861f0a1560160df8164b0070a6c1548f3b1e9a043c23a91eeb0035b4479c57ff88f23d2abfdc5631e615ed615693fd049e5f3479a56ff82164872ac5c45b0716106289ed15f1e6603e41e984110812) (q (ReplayFast.packedGroup 6 0x44329a7c461090a3d14759951d0c8e0e2c9a757fd806e0fa4adf980908b211f47a28f4d1e965ff479b82011e72191c1fc83fd07de3d247788f41277616b41c5934f22b55ff623e8f4b08b25ff2c0bc1a3212d5ff61fc83fd07de3d247788f41277616b41c5804322b6524c3f582550fb63cd420c81fb2f7f191c79c57b988c211ac2338f471e863d1404a8850af6b067c0029238af3f06ac39b806913525f4479c8733001a207c1528f370c3e5002b11c1ab00d226a4b59977d0e661cdc3e6875b02a6053427a800d002a595c7a6939f1e86117442197d10c12588abbec9a923715ace0d580691352000c00480050082053479a87650ebe4ff43eb860910863d0c3168f4d2caf11841549168a94f3cfc0d781a11e963ccc08594a6aab301ac79c808b1e7e1ccc39b881f27ba3d2c79e94a79e7e06ac79781a71e62048c0d08f3301060dec0af859b03cd46ee9688f3f054a201c79c81f1100e3ce4130c7330f260982403c2ab294d18ae12b85108a17182431543278b62068c7a1845d064e18243068f3708224ff47a48f350b3246ec3349158864f16c40d18f43071211741ec87d3100e10447a484fb0b290c767a08f430712117403680951352020c23c831d1e9a5564799832700de041cbea91ef0e920abc79b8f391e7e18340d096b32fa10c9e04a8479063a3d347a18f41010637e477896570c12183479b93fd055a47bc79a8063280255a41258f390066142c2b083271e5d595e22e89a925a95566242808322be042c20985c32f7a079a18ecf431e820ac434f831d1c935efc799431d8d3e020c23c82b12faa3bc422e89a9063a182496a431d88ba01b44d492eb24ce3ce479f808b03420a8488642d990221f5c7a089a9010637e416c8f4308ba39244aa926f24e21a3479784f509f610947a68f4b28e2057cb6d8f3d05e6049c18e42d98b660b647a5845f034645643468f4d0c3a56fc27a859485b33d042d983fd2ab23bc47a680430d1a0b62aacc5b3038a26a4242807505820ff41f78ef11e8246d439c873d0ef21fc4a8e80952efa0732a8ec9a9090a3d14759845b091d53c604193cf86ea0dc28bfc2b122fd4af61c4846b0c120f643eb873d00865c3479992bd1e6e098cbd38f3aa57b010c1c4846b0c120f643eb873d257a3cec9bec0f323714af6021970d1e66020c6fc82ad2ab1098e8af8ef1021e020c6fc8f3704c6095479e8f35279e0dec947c2850b92079a131c6a91e6e182479e909b05563ce413196f90c8e3d0421a8f449a674a3c0d781a31e7e3cccbe082af010637e4699528f935211ac03682a30116031c40f87530c421ccc3eb92bd251e183479b93fd2ad23cd4181804100f25ed479785052f1224b2947c08b054611ac95e806d13521d4488b87530fae020c393982507ba3cbc27a97b51e6e4a3c0b152bd80da26a43a987d701061824393982507ba3cbc27a815f02c60bcc09397cd272a559c79a51f5855a0b84171847922463d148ee87cf0fb647d4931c86d1e7147d623c8f4523ba1f5c39e89a904ee5b44100827b1e6a5ab4020835f00f23cfcbe682a91e5e06ac395513b8546595a891c60922463cdc156956905c60b84bc9865b0c8a0cd479e51238c1218349be8f4c8c5718341aed4011e6d0366a7883d681070d747a389a90c563d0c0418f3701b2117c7a581c1038606f47978f3f1e620c1c8918ef12276464631087392365448e3158f432ffa020c79b835d1e8e036422f8f4b03863cfc0e08f2f060e06dc79981bd274626a42d991f481b30d747a389a922463ccc06c8f3f037e06ec0e18f2f27463d2c93191911e91498e9318ef10c560fec7a140d986ba3d1c4d480d924c63bc495e91231e66020c79b806b03360a9406387792a3a3cbc0e081cb1e9554760418f3700d60d747a389a9257a066c15291690f0a0c1c1208013229d4af61ae8f47135218ac7a180831e6e022405e8f31037206ec0de8f2f1e7e3d2cbfb84fd2ff9498e1ae8f471352020c79b92630112000c0068f31037206ec7978f3f2ab64af2931d1231e660d747a389a90c563d0c0418f372a3a3d3430e83ef1e825e7c152829f05323cfc79c8f3b03865c5c7a591b51d6616c4931579f8c563d0c1f78f4106ba3d1c4d480831e6e01ac0cd910caa3b0d747a389a90c563d0c0418f3700d6066c15391690e6e46ce8da9146a2470d747a389a901063cdc0cd81b3036206d48d98f2e935303d407c89a881b318ac7a180d9046f0ff4778423183f609dc13940d9a246020c79b82a5046e08c479f979f01b1448e3158f432246451e1f78f40a247020c79b806b0336010c8da91470e6608cc3ad881f01120034798814d03723cba315c35d1e8e020c79b806b0336038406f845d0c563cbc0df81b9038206cc79f8f311e963ccc152808901f245a48b290970d16448c27d8f492a3a3d34bdc86090d0d54761ae8f472a3a3bc40418f3700d618ac79781b31e6603e422e81b91e6202240cd81bf1e7e0a948b4873722ca1834aa3d1b900120f62891c0831e6e18ac79781bf1e7e0a940cd81b91e6202241ae8f4703663ccc07c81c11e9601ac84b868b08ba45a48b280e101be448aa8ec35d1e8e11743158f2f03723cc4044819b01063cdc03581b31e6603e40df8f3f054a45a48b281c11e96038406f90970d1610447a484fb22470f749f286090d0e3d32315c35d1e8e) (ReplayFast.packedGroup 6 0x54605f8f2f022613d40a851478ede3cec05e8035010637e41f486090c4e08fc7a6878b0d1a1fc48f44629857218a27b6c0bf1e5e044c0a64931817e3cbc08981ab02991dbe05f8f2f00d202f4089803512620ab415782ab1e6e3cfc79c81ab01161dbc8a391688ec31d84a3f4931817e3cbc05e8113004e00b404180e52faa039c0858ef11e66067c0a6914f10e7188400189308c5302fc79780331bf206b40d28f4b1e62158c094862904951e0ebdc8f4d0c5a092a3b8c2ad006660423b7c75f0f0a0554923947e8edb1dbc3cc81f12ae9098e0f38f32817f02fc1318f4d05763cdc15b8f3903e2048c79882bd1e7e1db4089816b0ede185e3cc957486a7095cc0742cd8ee21e0a131c76d017e048c7988089024e049405e8df9059a3cec15582ad1e723cdc43983531eda3bc413186171e85098e79b806b08d61d2c4d480f11e8e098c7994353817e0b3479d82ad1e6e048c15782ab024a0d4c8a88f430c1a29728a8c0bf059a3cec1568f3700d61db40918f31011202f4439954b0e96451e4d497de90e7048c798876d02261dc63b4816a859b0b3479b8033024a049c6fc8f3d0632093431196ec859b0b3412b97a70fbe3bc2166d0ad0eda048c7988089059a3d2c23687711de21e8c3efc3fd1e851e8e856860d29fa5e9479a47718eda01ac0918f31011202f48b491650ea2445c04187711e861834a4c9151002e0c0c1ef84f502c51dc63b681231e62022405e8f270086451a166c2cd08c211ac3ef42cd80d642b43b680bf02463cc40448127024a02f401a87510f4a445c1668f3f0ee23bc48af8f3310e61a34bd147718eda01ac0918f31011202f48b480bf01c600d43b897a11e851dc629183e90c1201f2166c0e3056a3ce40f89499059a3d0a3b6c0bf01c6033c0918f31024e049405e8035004e00b405b81a9033a069c7a58f331e7e3e1c8af93d505723d347788f3b1e6e095c166891f1e850b366fc82cc817f048c7988127024a00d46fc87a32afa3d0c05f81a91e960b36291861707d102fe016802701061e8c072876d1e664ed4c178f4d2dfe3cec3468461059a039c05f8f3702463cc4044979c8edb1db47a2982f1e9a47ec0918f31033a00b401380830f46039407380bf1e6e01ac3b8557db05e3d34166802d004e020c3d180e501ce02fc79b81231e6202f4306846b2afa3ccc0ce95bcaafb039c85ad15f123e3bc23b6d82f1e9a119c016802701061e8c07280e7017e3cdc03581231e62022409280bd022660c47a1876d216a55f23b6d82f1e9a119c20a802d004e020c3d180e501ce02fc79b81231e62049c05e81130eda5de47a55831b05e3d3405f8f370c1a0b34016802701061e8c07280e7017e3cdc0918f31017a118cade819d1e66457c3908ef08edb01ac044876c859b00b401380830f4603941668f3f017e3cdcc188f4307fa3bc412b8f3d1e760c5c1ba8c20b06300b401380830f46039407382cd1e7e02fc79b806b02463cc404480bd022660bc7a697a708d63cec9ea8f33033a05a2c17c7a3024e04946fc86150d114ad618b8f3c8f474ad43d1557d9e961db60d480c70eda55f2c0cc4791e894ad61668f3f13523d1cc0c8ef101e603c479d8f3309364ad2c0cc9a92f454a8e9688f3c8f470b3479f87a31e7a0cfe18b833e8f47116405f8f3700d6048c7988771811218be05e80c70eda044c0b542cd82463cc40898771059a1db431784812afa3d2a317c771024e04946fc8615006a1dc43cb81231e6202fc79b806b024a00b4013808301ca1e8c1aa8113006618bc9518f388f471e8c7a5846908ca3d0c7a293e130111e8e3c38f4308ba3d1c3d184631e891e8e34184ab18451e1e2919808859b1dc43cb81231e62069c05f8f3700d602240938125017a37e4063982b1e960b3422e845b1e863d1429186272b7d0b36092877102463cc40d38089017a02fc79b806b0f2e031c016802701061164072982b1e961e8c3c3835500663d1c90581091e763bc412b82cd0d161a0c304916b303160ae22f84690fbf5f7c7a14797804e00b404180e71352039423a8f468ee3048c79881a706aa04940898027005a00cc0418f4d0f2e039c4d480e51e8e11c42378f431e8a1dc43ef886d303318bc79c554b824a048c236846b08ce3d2c7a18f45216a56fa3cbcf4d02463cc40d38355017e3cdc0358089024a02f408980330c5e3ce40f8879704ce191c7a2816923f700d4013802d010611642308423092a3d1a3cbc1130f2e1dc63b6816a8c5f0d3413a40bfa7a202fa314c6290c5e1b3a139c033049502fe0198248817b02f414a8033049202f405f8f4d0552606205fc0bd052a00cc8fd40bd852a009c016803301063cdc1538299053e3d3479d8f39017a09cc3e88684817b3cdc14f8f39052a00cc13a82a71e9a11ec7a2847f1e860e342408f4b004e47c47a3829f1e720a6479d82a51e7e02fc05e8113006a007c0169643068e3cc4abe876b0ee21f84a8a8f412a963cd40f687250082102477851f1854e3d34041847523e160a60d7833f062e3cfac13c5ad08be2044a9e8594b04b3bc42d6845f13520fbc7a091b52a7a1ccc4048594aa7b06b40d481af1e5e3cc4a9e8f3eb043020c0af510d80ce117c4d4910cb03b057c7974527affa37e49218f4b1e9a080479c82a3011611844d483ef07fa3d047788067099243dc2938f2f035a))) (q (ReplayFast.packedGroup 6 0x3d0c05e860d2f4e08fa113c12b1e6e01f47a180bf1e5e01a405e82b105563d3479c860d0116089ca3f412b82ce3d2c09582b31e720aec7a6808b017a0ab479d90ad017e3cbc03482b91e7e06ac3a987e106db001c798807d1e8615944368f448257001c798812b006a007c013802d006637e4124824b0c325882139c48127dd05a6013802d0106039c4d480e508e63d1a0b3c03302ce3cdc13982b93022059c79b8273057202fc79781ad00fa3d0c28280071e6202f4089816922ee022c166d7db1e7105a6019816884e7059c79b80331e7e09cc16690ad1e760ab40b4c1690c12092a166cf3f00fa3d0c08980bf1e5e09cc496875f02ce3cdc0d6850500d202f48bb97d11e720acc128427382ce3cdc3b88f3b215a0c0c05f8f2f035a01f47a1850500660934bfc824882cf02fc7978167060e0db479f416784e63cec03e8f4302ce3d3430682cd017e3cbc0d68505017a044c0b494b922ed0db61398f3b00fa3d0c0b38f4d0c1a0b340418303279e3cf2166c07d1e8602fc797811305560abc79c8f3f060e1d84496416784e63cec158816704a3001c79880330116094479c416784e63cec158879702cd09ce05f8f2f035a01f47a18505017a044c85682731de2457c799836d1e9a1d34019808b1e720b34b82436da15a02fc79781ad00fa3d0c28280bd0c1a5e9c09642cd800e3cc403e8f43017e3cbc08983471e7e0c1c49687b925c509ce85680bf1e5e06b403e8f430a0a001c79880bd0066095c096860d1e9a059c0458f39056e09460bf827482cf02fc79780bd035a01f47a1850502261d32096d2fb2b660f7a003c2731e7e00b43b68f3b04a2009c04190ad06da03940038f4d025a3cdc05f816700fa3d0c7978035003e18bc22e89531e8e4ed47788f33108a1a74181906b059918be3b68f3b215a02fc79781a5011201a431742738eda3cec0968f37017e3cbc18382728edb001c7a6812d1e6e02fc79781a5011201f47a180bd0226009c016808305621e5c1b680e5021e3d1c22e8f3d27c6453c7a58303060e5fa479f436d800e3d3405f8f2f034a022403e8f4300d202f422c847b09021d4c7a28f4b0fae0e3428283d6859b0dccb21951684e70944856812d1e6e0db403e8f43017e3cbc013802d0106116422e80e51e8e04249da8ef12a1e3cca128c0071e9a04b479b80bf1e5e069408982bd056e3cfc79c876d02d5001e0968f37017e3cbc0d2808900fa3d0c05e860d08d6001c1288f3b215a1e8c1398ef1060e451c79f4251800e01f47a1812d1e6e02fc79781a502260aac1578f391e7e0c1c1668862800f01f47a1812d1e6e183405f8f2f0226009c0168083000e039c4d480e51e8e11cc2378f4b23ee3d12003c07d1e8611ac0968f37017e3cbc0d2808900d202f43a8911704a23cecbd387a329323bc4003914484a302fc797812d1e6e09cc79e83071e7e0944a784eb3a3ba3d12139c07d1e8611ac05f8f2f034a02f404480690ea61f5c3a89117025a3cdc306823684a301f47a1846b025a3cdc30680bf1e5e06940448069017a0c0c0b482418ea21d4c88b87d7046f49a4120416980fa3d0c05f8f2f0226009c016808301ce26a40728f4708e611bc7a592e51e8904b60198169025a42b4a9a8f3a825b059c0b4812d04a20ae411b8f3e84a305a4139412d80fa3d0c05f803308d63d3415d825105e613440964169806605a415c876faf5e09220b4c0bf02ce5a940198169135242b47a38f3b23120ab420791c705e60cb4778837b01e23cca0b4cf3f0c3e3d340b4807d1e8611ac1b6c0bf1e5e02240d280bd00d24b7211bc0bf1e5e02240d28113017a01a43a5876924fd05a603e8f431e9a11ac05f8f2f034a022403480bd02261dc479d90ad02d104a62388f4680fb0ff477882370c1204a418180bf1e5e02f4013802d1d663cdc1838f3f1e7a01f405b81ad033e06947a58f331e6211f41bb836d27aa3ce479d81f104ae08ec89b8733010101f605f8f2f02523acc79b8f3d060e3cfc1fe8ef10ede08dc3048303017a020c8a3807d22a34f3c79d407d87fa3bc43b782370c1202f48568257254201f28a3c2af056a3cec79c90ad04ae540a759c625046d1dbe11b83f51e8e118430e8f4c8ec702fc7978027005a020c3b14237846e5f7a3b1d275021e3cfc8f783071e6d08de3b180bf1e5e009c0168485135208dc7a583fd1de21dbc061819f035606947998f3f1e624f5479d83ef1e8246d439e87f11eda12442b28eb29edb1a2c34692671e9924c602182d110e715947a2476f806a1d8c1f480bf07fa3bc44d484f51e5e044c8c8814e846f26a405f8f2f035a117c11b80350ec60fa427a80bf1e5e02f4089814f10e61d323b1c0bf1e5e02f4089845908fa11dc2388f4b1e8a3d1c0d6808d13521d342388f47135202fc797806908b211f47a581ad017a11dc7a2808d103e1ccc27e8f4907da0fec7a091b51de104a605f8f2f017a044c094845908fa11dc2388f4b1e8a3d1c0d6808d135245dc27e83f91e9104a609486210e720ff477887631e6e1dbc79d8783a15a46ca3b7c03301061dbc15687828ec70ff477881290c421ce43b19117017a18a48d98f3b01761dba0a8c15100f118a612b862b02a3001c11c4129817e3cbc4988f3f1eda02dc06181ad033e06943b78f4b1e663cc479d915f025204ac77886291e6e095c0a891472fbd) (q (ReplayFast.packedGroup 6 0x92c18182b902a606ac79f4771935200dc1c3839107323d047a2845b2802579c79c8f4d0d1a502a095cf3d0ee23cec15682a101165fcc078830300e6020c18c87611e5e3d1c0959155120e4e8c048922310a22bea095c10f0106116409591ee8ee30a8412f808b2fe603c403382c10ee2096479a97f503f21e5c8dc8073000e00ec0218f412d120fbc7a284631e851e5e39c87791fcd1dc6bf983031e7642b400397af0ee23cf418c831b06223cbcb7597b527fd1dc604895f111fd1db63b695688edf4a347a5476d821e3d1c3b1cf3d0ec30c0c18c83151e5e588c79f474d8082039cb8680791e6609640858f3a8d43001c04184f50a023cbc19181648c5f095c85687370101189e181815c8b833d0402182571eda0b447a282d98e7a1fc4399875b04ae0a6485695bf07de13d47a082d9304e3ccc7a585231e5e142c79f8f6d0b8248fc0a945c1834a24c4798450b9e5e06ac8f3435d88d60a74856835d1e72022c2858f372f4e247a285cf49233e558c79f83191e5e14040d5978a86bb0a74856835d28025e9c79b43df9e720684be8435d923e0d72120c15f02ba143428c960a847f09040848ef1047e3cec23a869d07be3cdc12b8299215a46fc04043df819e607a120c47501060f7c11f8f3b0a16103c778829900d6090479990ad08ea020c040873b0f4a10047a080430b82480479f888901ca189c048819d1e61189e23a808301ca5ea409591448b830af49008f3e8a6306840e6450b88ea020c1288f3704ae14c2120c4750106457c0868ef10482095c1efcf3704a30aec30f946a848342b434e847504820f7c79c873304a23cdc15d981e87bf457c778807900860db62008f4084a3001c89b916b2222182418192351e5e0c1c9288f3e8483457c778810d0d3a11d40418093056e5ac490e80751e5e3d0c2058f490a0202048fc89451e8a4bac3048435306508fe966861f1e6e103c778860908023d040218f3d23524b447998f3f2e1a0a9439991bb226e5b6479a4237800e020c9364227af7a3cca0b4c2ad0edd059e3e09263071a119c3e6850b07b105560d193de817f043c8bf407d9e663bc403e80bf1e761a840aa92a31e7d055603a8f4308c63d1405d80c500e63cdc06d80cb08b237e418391c11e6a0b8414287130b7a10dc25a407d8256020c03e82b1241504ae04a8f4508c645ea05fc0bb0186020c03980751e6e3d0c12b84631e8a020439c85650ef24e8c79881cd0b5602fa03ec07d1e7502f63bb87372e1901f67998ef1017a3cdc22c808300fa37e409585a902aa15947a284631e8618b4921824a82ab020c9d180bf1e6104ae0419082817b01f405d80c3018a020c422950f06063cfc1b980bd27463cc405f85ab25fe073493387790c125af205fc0c308b216a427a91b1108d02f622c808301ca37e41a285651e8a118c7a180bd0b52146c313948a817b4bfc93385630c4d01f615d82bd1e6e543c79f400780fa3d0c0038f31017a11a423188731e9502f605f80bd1e6502fe05f815502ce3d2c0b4915f1de204ac3eb873d010104ae03e8f4302ce3d2c11380071e62251443940bf846e3d340958f3702ce3d2c013802d017a3ccc8af96af1de2095c79d40bd82aa09440b38f4b02d2089c05f8f2f017a044c0cf874c846f059c7a5815502d2089c0038f3100fa3d0c05f8f2f003e009c11b8f3b24463d1c11f8f3325a642cc778423f847e05540b38f4b004e08dc79d8227017e3cbc0958f3702d202f403e8f430c1a5fdc79f802d22be4f341bc810b1de211e416e82e327ca09547a2868b0faa3cd440782772f7e19ea11fc15502ce3d2c03e8f4302563cdc3068169044e02fc79780bd025a067c85a8f32846f01f47a1812b1e6e18340b38f4b02aa05a411380bf1e5e02f4013802d2f4e04b40cf8f3322be4b9c77896df1e8d0556113812b1e6e059c7a580071e6202fc79780bd022615947a2808d02aa08dc7a682bd1e7e06ac8f1423782aa001c79881671e9615947a2822702563cdc03e8f43017e3cbc05e860d2fee4fc479f8647056a3ce20aac0e3044e059c7a580bf1e5e044c05b89a9215a3d1c79d876305620aac0aa8f4d1e721d743ed836c844f04ac79b81671e9601f47a18227135242b40b48f471e76038c3b182b105563d3479c860d28fe53b41b6422780fa3d0c05f8f2f0a023d2427a812b1e6e059c7a58027005a089c0cf81ab1e663cfc8af85c304e63bc47a6823725ce3d1cb6f8f3b279a0de4a46423781c64fba113c12b1e6e01f47a183df1e7e089c15782b5057a3cec79c8f4d011607c430697a72949089e11f80bf1e5e04ac79b82271e7a0c0c1ef8f3f00fa3d0c2808f4900d202f404191690e6e08dc120915104ae465a120c12b1e6e001c79880bf1e5e01a405e950322fa3ce40f683471e6a09c48878f3a846f08cc0409196844f0f7c79f807d1e8602fc79785011e9213d40b38f4b004e00b4041822704823d3412884810b8209cc7c3823711d2104408843df817e3cbc0958f37017a044c183822704a2453a1a9c151232d08de05f8f2f017a01a48b4878522ca04ac79b807d046e3d0a120c12b1e6e01f47a180bf1e5e01a405e860d048208fe0b38f4b000e08fc798422782ce3d2c0038f31044e08fe0468872844f089c79d80cf02563cdc05f8f2f00d202f400f91690f0a08fc7a682b71e720d4c888423f80fa) (ReplayFast.packedGroup 6 0x4a3c79a426388d65b0437c81f11e6a201c79c425185463d0c094831d1de2020c7a389a908ba0db47a291dd22ca1fb41288f3901261d248f78f3704c61d84345869f09223d349dd82a70fde088c12a8f3484c701c4797831d1de2098c39582a510b5098e0cf81ab04c509467a18129063a3bc47a3836d1e8a47743ea91170ab6094479b829f28fe185c395886386065afc79742519e8604a418e8ef11e8e0db47a291dd0f9e1f6c151808304a221b47a6455b86da3d147a18f470546020c2ad8f37055a4894a35455b82520c7477891dd0f9e45bc0f891a522763d321b6cf431e8e117418e8ef113520a8c0948067000e020c04a91ef1e6e0db42ad87611e720b8c8d28f3d055e3d3479f94a72fa245943c283dd10c613d4407c303060e5eea3b0c08329f21d222adc2a3010602548f78f371e8604a42ad8f4d056203940388f2f0c2e41ac79c461788ba0c7477889a900ce3cf41ba8f3f294e0c1cbe8878528fd156e22e831d1de226a40948067054e1fbc12a8f351e7a0dec1ba8f331e7e06841d28f392ab25f448b29546874b0aacc09436d8546020c04a91ef1e6e3d1c7a1831d1de21a7c7a682a70fde095479a836d05ae492486b436d8d3e3d347a386a51bf21c4c18e8ef1054e1fbc12a8f3505ba3ce4699855b1e950b7615594ae85473d0c09480e30c2e1c4416e836d234a471c1718f4d1e8e1a2c15194111e6d0a8e22c831d1de20a9c3f782551e6a09dc79c8d3303e20a8a1b6c2dd08b204a418e8ef106da3cdcbde8f3301e2203c7a383a51e9a120423d87611e963d148b2808d27ba216ebe08f3e874b0c7477882a70fde095479a8f3d04ee0dd479c94a71a661cac1d2480f863a3bc4bde8f3301e2116407180dd01ae019c0038083047e482c23791f11e9a3d2c7a281a3011a45a48b293e710b613d4c0e47ef863a3bc44d4891e8ec30c74778823f08f63acc7a3436d85ba0b5c388812908b2038cbc9861f1e9a1d847a3836d1c911dfeb68910705210db618e8ef101e24b541b64761863a3bc48fa8f4b1a663ce43b196d085bb04a4071928705c23d3418e8ef10d523d1c4d4868b05ba116403387ef1e6e1dfc79a8f3d06f60dd47998f3f0ec20684b6898231e711fbe18e8ef108b20a9c79e837b06ea3ccc79f81a10e563d1423c8f4b22b21c543f7880f0cf91dfe8e593fc8c2f038c6fc951b08b2038c18e8ef100ce5b14352953904f60a1479c8f35011607bc79e909b06ea3ccc79f80f103420a8430b875085471e6c7a586473031098e4748f3e825304a479b82a3234a3d3430682631e850f862d6929127ed098e0948f37054646947a682a707ea0fe41f78f471e821dfc04180750e923ce418e8ef100863d1c4d48f4902523cdc2308263012a039415795592371098e7a38083269e16ac2d98262854704a479b831d1de2020c151869f0d520b4c7a68f47054e18347a1807507f20fbc7a48f4100861dfc3a480e51e720f8404a934f06f216cc799477f88fa11dc7a58f45011a24b2151c1291e6e0c7477882a3250e0b847a68295055e0aac3068f4307de3d0402183e1863a3bc41fa8f4713521184aac8227ae1a089a151c1291e6e182418e8ef100ce020c16782a31e8e26a43bf8f4300ea0fbc7a0804307c23ce4045829f03e224b47a5847d01ca024401880951e620fa47a2852308b60e2ca998f2e925b0fbc7a0831d1de254f488643e187de01d418e8007010609dc3a4806307c20f94bfe90aa8eff04a479b86090c1a19fc7a6421984aa07b402093f704321dfc39d42a3847e3d34306917a8253182415693fd280255a40948f470d52471c17082910cb6191420590ec82531824a008f39010624b47a682a3055a51ac0948f43063a3bc422c89a91a663d2c89184790d4a3d141c6864712625e4c16e4931863a3bc49fe8f3500820ab412581eb2ad2019c6fc82d717165f347978f3d2a665fecb79492d8d3e19fa094c2ad063a3bc43c18128847b08f4483c041223d23fe87b824a91d30de4799405580aa42823f0d7e11e5d0d4e01c839107320d4c7a047df853a45a21d2d7ff1e890d4e70a8f44863b1f7c18e8f3b2dde103c7a389a922be3ccc1d28f2f2f620c9e22e819f0a020d4c008978a863b457c79997d7064e0c747a64327881e3d1c8af8f3301060ff43f08f432f663d1218ec4091e82103c7a3915f1e660ff47a183272f663d2c18e8f44874b5e8c313915f1e660e940d1819d1e963cc42918f432f6621ca3f0c47b05625f52313c00730410e963ef83a508123d021d2c45d22be3ccc4d480070712189c8d68f4b0b620e92313c38922be3ccc22e89a91e9216cc1d2d15f1e66001c041815f09ea0f5cb7487d286a7067c28080d8846f117491e41519e863cdc0a88f35074a3d34b6f913d1de1054614c806d1352116400380832e623d3423d84811e8a3d2c046838d02a21d4440f9169222e1ccc8b283d72fca13ec18183531e9105460038083034606b47998f2f22be08dc77889450faa1f5c88b873d0c4e05421d2c2c101c6020cb9e83a51de11ee67a684811e9607ac03689a908b2080479c908b0f2f4b240d681af2fd51e0e3c1847f0a4f149cbdb47838eda020ca354771810611f43b882ad0eda51aa3b8c47d1bf23cec3b883e909ea148c9218f2f0f061ccc3ad87968f4726a415c82b305763cfc79c8f4d0356022cb2b4797849a)))) (q (q (ReplayFast.packedGroup 6 0xf9c16e8f3f047e0a8c7a381511e860c74778812902563cdc12b90ad06ba3cbc0d68f4b0a1e3d2404083ef0b810d7627a82a31e8e05447a1831d0a2e148c7a498251e950b7611f81511e8606ac0d787e0847f0a8c7a3823f02a23d0c03a812902563cdc14c831d1de2095c856800701060b7479c835d1e82010c1688f270e66023400791371e8a08e423b830327520f7a1aec15106a70fbc7a142dd847e04a40958f3705320c7477890ad00ce022c8b4831d1de204a4095862f1e6d0b4602193f68593067c79942ab800e020c0ae83131e790a8e0a8917a847f05447a197df05463d2c094812b1e6e0a64856831d1de2095c11f850b1e7e05447a1807508c2116c7a68f45012a3e1a151c12902563cdc14c90ad063a3bc412b823f0a163cfc0a88f4300ea020c22f846d08ca3d1c7a68f45057a455a11fc1511e86001c041815f0a4660ac7a541678c1a07c20a8c1511e8e059c0f8c23f1e99059e18e8ef1025204ac79b829904ae42b448f415187a604a40958f3705320c747788257215a020cb6f815108ba3d34390860902ce3ce404982b701ca01c479781f110fe089e03391bc83e306ac0f88f3e82cf04ac79b831d1de204a412b829908ba42b439086092dbe3d341e9815102ce58f479f41f19bf206940d68f311e96499c34b855d0e25059e0958f3703e2022c22e831d1de204a414c8257215a019c003808302ce45a492b878509ea203c11c416788ba0c74778812902563cdc14c8257000e020c0d58f2f02ce08e43c591370e6618ac004815f09ea4a920b3c1ab10c504ae11382bb1e9a04a40b38f470d1a11841598f3901160ae479f829501aa01cc856831d1de2001c04182dd1e6a07e409582a31e860aac7a587710c120f9c12381651e5e06ac3df42ab863a3bc40338007035e606c40f803b0fd20d4a151c461215a0c7477882ab0c12558c15181f900e60c7477880070076010c01c8f41076e0892155c68d05a20b22095c129044e0a541598f3902ce3d1c045835d1e860aac095435d863a3bc4312892d0ee23d2a095cf41063a3bc40948f3d215a089c14a82bb1e9a0acc79c82b91e7e0b7479a81671e8e1184071806707a60e24209835d2ac604ac18c8f331e5e1e8c8b283d709ea14149f78f4a86bb0c747788067000e020c6fc86090c32210c12091650f463cba0b3c22705663ce415d8f4d052a04a4856831d1de20b7479a81671e7a0fd420584011e863d0495e835c82cf0acc79c808b05723cfc15d8f4d052a42b418e8ef107ea10047a18f4108d6010c03c8f270e6606bc0d381671e9621cc79842dd808209640f7826100f10aae18e8ef104b23cd40fc939a85475f2c793422780e604a4856831d1de2019c04182271e8e455c7a2808d05563d0c1518463071a096411f8f351e7a3d349fa919f12fe0c6414e86091e7e3cbc0d591668557089cbef42a3844e3d1c039808305463d2c239894d01ca3ce411f82aa8547118c04682271e8e04a4856831d1de208fc7a6829d0f2e1c9c793860900824fd479a422782520c747788df9044e3d0c22e82a30c12187c31186191e9a0a7434682d10592096479a8f3d0fb2467c4bf83190cfa3cfc1888f2f0e2a1b3c0d58f4b0e5615847a242c9a15a0c7477893f70012210c3ea87a505910b46346845d063a3bc485687330e7a1f343f8914c8547089c7a1812905820c74778808327ea3cd4020825927ee1cec3d297c904961ee4a354251852e0b22113c6250a4e1894041847f28d504a618e8ef11e76089c1288f4702523cdc15686250f0504a61288f471e76089c03a808305ba04a4230845b1e9a3d14158809501c904a61b682dd05463ce414f808b063a3bc479e82511e8e26a479d822700ea04a4033808322d21e14a3f830305a23d3415891a501ca234c1ba964685a33cec09482a31e720a7c1288f4713520c74778806706da022c8b4878528fe0c0c16e822700ea001c04182d11e8a025407282af07bf3cfc18397e685a30a8c79c829f04a23d1c4d4831d1de2019c1b681f105a10db616e82a31e7207c479e8f3b044e01d409480830186529c157837501ca469417180951e9a1a2c7a286470f350b761518f3903e20a7c18e8ef11e7a09447a389a91e76089c033845908fa11dc23f8f4b1e8a3d341689829035a3cba168c08b0ea21e6489d42a3863a3bc41518f3d04aa3cd41288f4713523cec113807500ce020c3a483a505ba11f423b847f0d160dec1ba8f4b1e8a3d347998f3f011a0a9c0d09096854709447a389a91e76089c03a812901063cf416887490546116423e847708fe3cd47a58f451e9a07b4046949b054e445c1ef917c85a33cf41288f4713523cec113807502520c74778806701063ce4045829f22d61e1488b836d05a2039422c847d0ea23d2c1efd829290a3cba168cf39012a24341688f4486db3ce404589a9063a3bc403382b1055e3d3479f94a72cad0b4630e82ab9e9a191c48742a384a23d1c79d822700ea0c7477880830e920e9411184770d163d047a2826380860b42128cf3b07ea089e0948f4304a208fc7a6826308023d041c4831d1de210047a0804308d60f643eb873d044d098e12886a904c65b3479b42639e86094435484011e820e2411f8f4d08d604a418e8ef100ce0f64131916525460a8c1718f3f1e660aac07883de85470944354831d1de2020c6fc825505be) (q (ReplayFast.packedGroup 6 0x3cec007831d1de202049454151801e01f47a1812901a2033c04197b91e9a18748d7414d801e01f47a180c3002e3cbc09480e701a20c747788303029a3cdc0a8846108b63d347a283990c3a0fbc1f48f4109ea5fc48da4151802e3cbc094831d1de23d1c9da810f1e66211479d414d80fa3d0cbef812d80fa3d0c18e8ef108be11847a58f4d0c5a1dc203ec0171e5e04a418e845d08d611a47a393b51e9a01f47a5408183f204a4067824b291e187cbf68f42801f003c0968f3701020526bd780171e5e04a407380cf063a3bc4124824f22123cd412c8f3b021e042c3128f471e663d0c0a492d28103005c79781cd05920734040873b0f4a005c79781a51e62003c0968f3702a2053479d8129276a0b3409480e704a21a2c34692c11e990736007812d1e6e054400b8f2f0252039c18e8ef100ce45140028041229e3cd418181cc82a3022c0448f392fb63cc2096c12d0252039c0a88f3b237e04b40404151825a003c00b8f2f0252039c18e8ef102163ccc0cf87891e7a0c0c1ba814d01160224bd5414d802e3cbc094810b1e66067c073831d044e3bc2096c00f002e3cbc09480e7063a3bc4033825704aa3cec79a8f3d021e042c1ba8f471e66067c096881f22d21ccc8b291b5029a3d040048005229e08cc4218352825b005c797812902163ccc0cf808b01125eb4096414d8252039c18e91b91de1003e00b8f2f0252039c18e8ef100ce3cfc0d5800f1e76054479b83072382053479a4151801e3cec0a88f3f02cf0c7477891071e6a010409480171e5e043c7a381ab01ce019cb688f392fa21cdcbbe400f8252039c18e8ef100ce005c7978f3f0356003c8b48785103e1ccc0b38f37060e18a20b3c151063a3bc40b380411e6a07360fc8129019e09220b3c151002e3cbc79f81ab063a3bc4033812901ce003c40f8733019e25fc0e68f34801f054479f80171e5e04a4067808b0006003c79c81671e6a07ec11f82230e6644dc11c897f1e6d08e61838238847f04a4067831d1de2095c1248f36844704a4073831d00f23bc20b3c151002e3cbc79f831d1de209640b38f37060e23f20b3d81502a33cfc0a881671e6d073618e8ef104b204a4073807882cf059c0448f31011a3d140458f391bf2500479e86190dea0c442b386ce82cf0c0c00b8f2f035604a407380cf063a3bc4033881f22d21ccc8b2822302ce073479d8f4105a2096479a948f27ea3d0c3048236844704a4073831d1de2019c7a393b5021e3ccc96f8f3a839b005c79781ab063a3bc409480e7019603240038df902ce3cec79e83110636073479a804104b23c9a0e6c1f92731059e18e87631de1054618180171e5e3cfc0d5812901ce0c74778806729d6470412b8f351e760536096881f229e1ccc00291b8825b04a400b8f2f01ce0c74778808b001a3ce40a682230c423d04095c7392369005e0a88f3702ce09040968129002e042c79980e7063a3bc4033823f04aa3cd479e83171e7e0684152881f01163ce413881cd025509060948017021e3d1c313845d08be5f847a1412b82a23cdc18e8ef1047e3cf412a8f350252005c0858f33021e3d1c07380cf0106088c13b8f4105be46d4345869f0e7a3d343f897b90256561c7a4423f82a23cdc0b38303025a44dc094801702163ccc0878f4701ce0c7477880670102222c39b92b51e7e0684b8596570c12522c7a641cd82a23cdc0b38303025a1edc094801702163ccc1af8f3f0342251a0b3c0170c4e04a418e8ef1039a3cdc3b686f302cd07360948017021e3d1c31381cd1e86145c7a485231e9613d418e9824839b04b43e68129002e042c799810f1e8e189c27a80e7063a3bc4003845d27ca25141ee8f4d1e8a1824b8b8f39053e01ec0d1876e82cf04b43e68129002e189c27a80cf063a3bc46fc876d220e182479a94872312147c0f58f4328fa0f72096c62702520c747788017025a3cdc3b686f30e66039c06580c9000e37e43a691b51e6a3d0488381f906424e62096c7330252005c0878f470c4e13d4073831d1de2020412a8f351e7a46d47a082231e720fbc14f8f4308ba01ec19f94a6825704a400b810b1e66043c7a3862701ce034400380831bf2145c28685190a2609047a190a91e9611749cd85b1091e3d04212946f2a39020609480e7063a020477840178c4e005c7a185231e96145c7a4831d1de23cec0a88f3704ae04a4073862f0eee1fb40958f4708be16b4247849307de4eec3468f411e8a3d34168861d05b104ae31380171e86148c7a585171e9204a4073810d1e66068c2d781cc802f3cec0a88f3705320c7477882570c4e13d409587330f9a44dc09681670476005c1ed412d8c4e13d409587330f9a3cec0a88f3705320c74778812904ae44dc0038f47022211741eb801704720c0c91a412b800e020c0ae831d1de23cec0a88f3704ae189c27a812901ce032c06480071bf20c0c37b812b1e9614743a680791e6a010c15590a927323d02095c299063a3bc412b812908d204ac0d18f33276a4fdc3148009254a1e2a095c12901ce0c747788067025a059c0958f4682a3001c04193d102b904ae92b800327ed04a60a88f43063a3bc4094812b1e6e095c11f82dd1e5e06ac79f81a51e62024403a81ad1e963e1c7a682a31e8e1a3414c90ad299e0d7216ec2dd0c4d0d7618e8ef1025204ac79b8257215a020216ec1511e86) (ReplayFast.packedGroup 6 0x103c22b507589121a527f3c547027d3f167fd902d04a640527e0c5df23c13efe12383329f5b0a6407d974904ae533a7c1c0350046050a4a6c239057225327bac4c126c13db6171828a9e9b19a418e4f4ba0fa4f5a34cc6cb0d313d2615282a120053d1e20786aa9e8b1b1c36086cd2fb93d0e09298049e8306042b74f3f8dbe1b6465549a9833a26a279ec299273902f602180bc864f03e41934f3b8dc657fa79cc08b2e453cde2b8946095f700cc57d4c778be631da0b9c5f302e53cd623194e09e67109cac547e18af21f8219fc57b067d3cc622e926e9e5f09e4b254f058ae25dc25fcc08f17f13c0e07496e09e030b5ca734ef1807a5c22759c46f1f59392623d906a92c313ec4b04e1f8a8e4cd2012c03100492a3e37d8a8e9bf3195cb414dd18ae64c6a1dbc18b076d364e26094249a67040cba74d1180de5aea62cc0f12419309e26492c6980f0bccb0e4afb803e5892012c01d00492a3e36c8dd08bdf0bc42f7439b87220e6c2784a2f844208940fd9426944f03fc97849f381fe54aa4ddc05d21d126a607581c892ff04ec09f805f26a5256e0d296f080fb0a0c03e49538af617524a6c6c52abd251e0d78715284524e62bd8659094224c61df8450925b0ae4127490f875214f4afc490d9a221c0a47ec5852a7d23a62ec8c6d2b8e0b72445c57712b521fe32b92a890e75dec052486dafba0a2a431c5d90bc6599a42dc5f30c89213632b82d70c325a0a422c6690ead04460518110901f1a347ea48078aaa4d62402c66121a1200e37087ef8cd226b4ad747e18aa613b23efc57d26f24ca23ecd3bf0dfd1f2e2be90dc8f7f1544b6347b98cb61b4c7b446938e32430c34947b78cb62d3a3d4c57d2ec11e8ea2083848f3717648f04799875252a4ae385f48f2f387c2b447898ae217323c1c57b2bf91dc6379852e8edf068c0d088708b4f169c7c1476d895a15623b1c5d92b5e41d4a8447618cca3164a2e47578f521a3a3a6c10b03cd1c9e297811b10751c8633495a320ea184237cd6d10d43093c15c834a8d330cb419782b911fd135e51384d70d311a6e426883123c1135e29a86410c7628b45018a2f0bb2288c8768a1f0dd20854ab882e922e220ac26b87af06011a662d58fe48d2f1174248467d80920ebc3e5809a8c4f14ec6c946198442089432b91aa86df144cb46430f890215dc0e1819506de066433e8619061e5bd404890d70daa0474aee84b102210dce2408684861f0af40e18577032a0dcc33e8619038615dc0ca836f0332047404884810ac618b438986f50c4e1b3c18794732de919f62bb819929ee15dca9687128c5f15440a0437382ee0dca316c4812c79189e86792c100a21a6434d81108c471174969436f857a070c2bb819502ee0dba30cd1c91f0d185e15585f121a652022fbc61f298906060c081bd0ad11706603917328b9159e33293ae8ab714fc40188050f9a1ddc1eb80c301760722293c4690b5e13ec1eb901b0a7d147e3e7873507ae02ec8dc40bd817a24e228cd6d3223a493a286c1170ead142e9fb845d29b1137e0ca805703250f7e02e8059032d0f2e90b963d06950ede07f836d80ae02c21aec17729663f6c0ca43538b3e3e0a19fc6bb21390c86190833f1e0a09547e2433f84b2094c78143219f823c0412b8fbe863b1224347431b90461e9ca2f85f685bb0ea42fa42d9879654c2166c6af09bd0b2632e8292855700d4011813a85475d045494277812a11e49e5427383c2042c1bf427183625caa120c24115662a6429b8aa6848309046138a8e848314f47ba423f94f629fc29e8a8884731b14366832c84630b5c1bf42278da21bc487695fb065a0dfc4dd95b12d19088e2ec919c83e30bbc0a441cd8cb6181a0b4c1192495059e1d1841526d1054629c94a8829b0e8c10693c282934c9c4cd96972cb904b60e185a88253197405240c58cba50c2041c6cb0d860caa040c45f035e207a03ec10100b202cc8479160802f03dc3ef400f81f24a6a003c0070606020c79b80171e5e003c094807d220e3cd4c03980080fb0c7403e800f010204a2003c31d00fa003c094800701033cec088829d03e1001e0418f37001e005c7978129018a3cfc0038f39300e3cd40fc8168800f031479f80831e6e020400b8f2f063a3bc403e812901ce001c100812d1e62474c01d80411e6a09dc10f40c58252043c7a380831e6e020400b8f2f063a3bc400780c50182039c15496b31e9a01e4399979f29d104b69ec90cb0aee27ca041cf3d002e3cbc18e8ef100fa04a407380831e6a010400782a51e7e0a6479d8375053e3ce40408007066e0c0c8e98f31293a4f62041c00f05323cec14f8f390252033c1184081801e0c7477880811e6e0a6415382a5053e095479d8f4d1e7e3ce479a8f3d06ea1a7c13b82de8103003c062812901920c74778808301023cfc14d98031e763d1c3b181668103003c062814880fb003c094810b1e760a6c79f82971e720a747a682991e6e031400b8f2f00fa3d0c04087332fc613d435085051e9209cc7a540818252042c79d800f05363cfc14c8f372f8a5f6203ec00f05363cfc14b8f39053a3d3414c8f372f5e4212007c0170252039c18e8ef1001e0534040807d276a117c230812d1e963d3479b850b1e7a5d1c79f408182a23cec18e8ef104ae020479b407d801e0c740a88129022201f48bd408182a2))) (q (ReplayFast.packedGroup 6 0x22ee00d90828073006c01c48b5803641ea458d68d065922b684e8c7688631764373843091570c5ca6148a58d660b72450c65d24a91abe1d4890f0d5a1abca1b85f4913b246499148978cba02b414848918e5e5ccc34848899292266a3f7c6cd133515360bb834e89a315cc94a44a58ae2173a0fad1cd0639037600d890b264e09b426840db8362060c0ef4075862a5b42039c3b7031604ec09f812121f501c608584a48053046c0af4027ac32057a00dc01b004e00a42a693b70b0a2274a1e833511222224462863b0c86190437288b111761fbc456401b8036009c44e807300e2036c19a88ab111218eca58807503ea140406e8f8a83eb227401380db066a18eca5881f50c82533203ac01b004e01d40398fe101bb0854a6b40db83ea009c3218027113a1c2c37680db01ba1a1c8768073118a22c4a58936f117507d68e480268053009ca21858512da07d200dc027003600a4a5e48818cc21f62426c389075d009e0138888900b16147c247a38e5e26943474065a09640543069060805740047958255203d009e013802b00ca4adc0fa46b59f863ff42d88ff8860f094c6f042118c424752013c8810056009c18387a3100a22740e28211262616140bb8b57125e24f435a8940900b00ac0fa47a3805607d43d18307004e0714015821113c61b7c4c9966d11d51e8e1838027038a00ac10886e51182229447585852626244a183c027038a00ac108895d114a231435a8585060e244a35ac6d911d5087e11986b4804f009c00d8141043d0c1e9898896843f52cc44b40cb8cb224c2015c89d00e601c401584ad043e0b5c32b80cb0f461c4c8e286c10d760cf444083332aee0d542c288a08197227431f80cb003615f42bd80b11099087e2b8802b003600a4183833d043e471431f86a5123a39a43894307910212b444e80dd01b601cc03880270036076c8d7814111ca1c3436086bb100a0ccc1ba91d70d5500ae44e80db01960c1c2b8802b05c222040ed838306be225a037d4c10ba900ae183807500e601c401587130d821aec35e86d306660d5432288c121022312015c89d060e01bc013801b00560dec13d82872706234496b8141098615449b0868588021752015c02b0cba0374211865b113a0c1c06d807500e6191437a888103b60e0c1aa86850c621b242eb92bb26aa161445a89df1382278c4ce89d7042a1b8cad248b5aa02268c4e286dd24412286460950111891e8e00d802925c2532a037c307100a01bc45087130cb61e8a450c57d110101be06d80cb00e601bc00d802905c2087c78a480580e601c436086bb065d1e8e4dc80dd01b601d403986852d921912183c30711211c6e36987b6860f23c4183854b060601cc03888bb118222acb8c885f10ca1cbc38d87a329623c4a3d1c7f50aa2152c44e87a303b622023d1c8ab114a22743d185d12aee18d42bd88d88f471e8c44e471b860e230444e85850b862314a80835507010c1e46088bb060e4edc46285852b8a2014458430791765c6442e907d10ca1cbc36f807500e601c445588a1116a47d47d0901520960c1c282871b118922d644e85790baa1e8e24287a2914322ac44e807300de076c8fd91f50daa15e48fb88ad114252ac78a48a191761b7c44e80db019601c416082e106f21c4cabd865d050e3e9c45a88a11e9e10b4abf51fb913a01cc038806f2c8a3e841bc8fa6a3ef009c00d813b266547c62ab90ec91cb2274065801b25ae1ecc8f848d9a3ea2394a5488d8a3eb22ac29c88a4a3e34a0405951ef8ae64d027c8c2551f2147a689b87330c55479e22e83d6a3c7196c954480580ea01c49db94ef0b0a20128edc6db0cc61f62164c0ad05911fe68ed87f8816f02dc8dc5121a242256a8edc5d928193c4e7898f928ffb1ff47d051d389d250ea7d3cfa700ea01ccb6b83070a0240527d3c0711f4e3e6c280903aa37b46f47fb4fa780ea01cc0388fa6a3971bb438551c98a9e155c0fa4fa7adae3e9a8e3c6df0fb14716039806f1e2946f63068ffea3771764b3451b58cc61a3a431c5e110c53c4612c8f10900b01d403988052bc946ce1d19352a35f15e4bbf51a983ae49828ced2c502464e3c0dc946ca32f0ad47a251918b0213ca856d0ad0d1d462e214809ca3134b3c3c0857b246545fe048959ea0571c3c2e64f5ba0563d9c07d8f5aa05703b4077902aa2fb04141c2511fa23e054a06cc1ad0a0a60d4c064011af16004406c4f51810e02347a850b58b6242d28bdc46b07b91d763ae877d07613cfe36e8f3ea2ef116c214848f22cf462c04d51618aa215e4279515fa0f613c28aac389229d454e28090dca2a3198c5fb514f80da11ac8b3514d89b6149a7cec4fb1f39189e36e8626a28f1b3c268c4d1099e00e2407c80f1f954516830868d205944e602990a1019e44e49fa4bd98a7214f45ec513da04e14047cc506f88ba118422d906ea24711843468492a23f11acc16511d8236461c0af51178baa06dc2e642cd8fea0b32888c6db2605443e02c82249b3336bc6cc85871b99443603c8ef1007e001a217c42f1b75442629c8a96a1d311ec21150dd9e624bb495c48bd812622f2865c08923b5430e27e895aa16b116c07c8155238942ce0dd83452f0942b6213864aa1570e0c57a509b899214b2676c46119d9425e045829722d1423e79a9153128902be22980af08a1267e155899ea10b) (q (ReplayFast.packedGroup 6 0x1ae2533c4c32c4e21f22ddca730b7628ea313c3a3025e46422ddca2313de29442dd86fb0c4e29a46b5853d18ea29b2313c2e90dbe16ec53391e30c4e29ba533c58114da14ec53596352ada580453746278dfe217c2ed957f10ae0e8c9a145bb94e628ec31385bb26761b7c37e886510662b6cb3f86351671227e556866789122a0a2ddca2326761b4c32d8f69113e226c504862726761b7c37e8867103a21943978a6d14ce1a5434782c3058a199c2dd90c1034644ba533c4850912574c53346278c4e29d29a4c65b2c65429e57d90a6a68712dca1553418522576c149533b8dbe1bf442f8823141256a453752d3aad2531435552ad827204dc2f446278c7e189a618c25725a525b6a69896d01892ede09791ee8c4f189c59b86df0c4e1bf442f88232bda507a313c6df0dfa217c4118bb70c4e29bc36f86fd10be208c5db88370bb6507ca2e820d074630c4a2e83a30bb61b7cab69221176a22745d94bb7985252d4a0f46278dbe189c53786570dfa217c3fa8823283e4ab410a82ff176a5e045db462794d629bc5368a09042a189a4b4c9690d1d4cd6331831ca6634e3469f5323841a0e8c618531b82c64e3ca7196a0a58f22d413694a2927703a449d4179a58e2bd2016c02d02f1167e2b8859e85b7195416d40dda87e0372357c53d0d5d22b62c188aca24703ec89142a181f20a820e5c0f90395188e07886228243139c09051978aee4cea57dc03515f53d460448f5086870d0c8cb4f43863e3d0a92bc06d24ad089e19a8226a607116ca05435d8aee0d721f0c0f507c133b614e8cec839f03c40e7493b809224ea405c1a9101518a614c8628a4c703dcbe9400f8346003a2ccc4690b3108f612a823c938b591c4e24ac5a4c62b1297fc0ff2e4d49c623c96fa923f0a9c48f42a188ba49c20e5c1a3039507de15081f6a493095c7cb499dac8e2672618c89718624da291ec1b111b1051691e842301c2051492452fb80be0f4297bc1db0afa4cc496b50838aa2420a2f6c0a51829133e5b28b6907c7199479d43a18bda0f8c1d984cf07414bb62a592eca487033492149bf93aa4c1c4df42e585060b92978c163298606cc1c052ed8992166caf95109a2122a92973ca430a7a28fa972c6651b894b8e8fc96e2a5bf151c27752d385324faa968c3c500ba13ca966c17d259a15b43669696a59b05f42b74179806a007c4ce891904d605e407252c982f615b245cd5f711714a9636d92a49b0b361429e8db88de7160437952c7814a3032379c6f307ce151c260872718114af665b853d19454ade0e181bf0a55167e0ea859e928f11b44a352b580ba00e2957c3a91a354a9636e86df194d48fe91e9346933f267c91f9346a54719749574f138daa3c4a4cfc17f0af2130c43e856f0b3a267a950c11b2f8d49b6a00926ca5370bbc9c65147a5764e448a35299982e02945805291ae7e2a5a947cb05014a306a945d18d0baa12bc8e847018e02217c3fa87a72b760c02090c12128752f0e2448bc2a50f037c940c0cd05c149fe07183e8a4db49b4125527586962dea8fbc0cf01c612d25eccbd923ed167e2cf85d0896712cc24f92989aab14f429c8d54a4db0ab41464ce999d214ec67552698956126407250fba1f62a7a931ca930a722a82930caab0a7a2a42925c3b5128123fe11c88fea49321f423c923ca48f185c9fc524383a215dc0b894548b4f13242d3523fa38a04ea91ec4c30ae63d0408e856ea44b0334b39522396ae05f4a36520d8daa130c367520ba68621d28fdc5690e1e1b3a45cc8b91ae147de5e5853b179947d61b4836b01c9475e2d481bd0add22c617788b0a39b0a34887828ea25305b489451c982b204ea8e2d71b09d946be554917f8a722a6a8afc1c301c9455e1da8038a28f166ca3a51458ae217542e7859f117543ee29c8a90916322c41a64f0585de43ec1a644218b3a15a47829577084257d287dd68d0665439e09b8038980f301cb2750e186ce039286bd14520b1433e0979710a17b1984b474f758a8a3dd24a9c4a712a506ee2be81db22da4ca4a5d937f038606ecabb8783032a137c9a45083867a1f7a83dc57726bd414605685830329224633288908fbf076ca0a87df0f51267e4cf8c2285b70b6c870504b90fe0292416c821105a4eba789c4c11e2541163888292a0875c4c4bf50018366058a7f0c0d101c2077a7b2c58109e6066402d93849ec33f847b28429084e3d827b2d043085a3d927f0cf6720a210ac8224fb99f323e3c12c8efc9f630cf48b64fa7851a0a447d0c10105c53e2e8548d069f0f06ecb2640b5820202d200dc01b22bd22f600d88bc9f0b006c8bf4f4f8036451a4ddc01b13751f7e00d87de84ef006c13b4f2b8036433a789c01b21cd30d600d9156984f006c7d840bf803602fa518c01b28ed278e00d976e93bf006c51849d7803658824e2c01b2ee517a600d85e89383006cb4849b9803642f24d1c01b2d61267600d965a932b006cb5b49938036309a4b6c01b2d11257600d96949293006c7dc4941803653d21dcc01b077124f600d8c349263006cb03449580361252497c01b28e5247600d96429233006cb244913803626521e3c01b078d242e00d94588e93006c3a448f180364f32475c01b2751239600d93d48fa3006c3e848d980364bda0ecc01b03b1234600d92e6918b006c7c348c18036435a072c01b01c9) (ReplayFast.packedGroup 6 0x1b0c91183e528e902861bf871b0f6e18fc573865b051a5004a1682930df609c42ac86f7247e1b2c199815902b617a4050958e96bb2dc45ba8b5d16d63d345a34ae78e06217c41b8af327062c14581825f2ca64a62138c63f0e06217c41b82710cb60a4c14692cf04be50047858aeb15d2594c57342718f6e1c6c57982ef16ae30dc56a8f0b04e20e0a590cb21165241d4348844b18b54cd65938b29250358c48ed8ac6a47f10140e647b78da61edc4f4519d839a17acb2c43cf86be2bca1ddc3cf07764d7a0a2d23f268e4d4c1c981449f8b15e45ab84c32aa24714aef4b0d983e4ef45864dbf85de0d7c38e8dbf0d8651926dfc2ef06be4e0c8648f10992b16a42118dd0982755840414be7aeee550c2b54bc3a33a5ce25bbd54326a52dbe2d4922b09021aaa5b6c8650e5e2c360528b6d251d2bf61af96588d0b1014342471b8e362c348f18afc962f097c8884afd962e1c6c57e80a517f92db6609929918324cd46074b5f8802572a58bcb0d28462c3438d8afd0c7e478c36f86fd10ca1cbc052928f1832303c6099663183d2bf638d85bb15fa2c3658693490e352c365868b170b76307c4998c18962f2c3431f8c1a961b1c6c2dd8af101491cb636f86fd10ca20cc3968c1e95fb1bec8414af183b615f485347bf867a4a02396d19125311c6e31f871b162e1b7c38d8b7115d61bfc43288330c6a2db48c88b768e371cb43df871b15e11efe39687bf161a1cb458a8b0b161e14f4244870310ca1cbc8da863516251cb62dd872d15d224cc577472d8e5a1b4c57e87b716052bf636f86ff10ca20cc2dd967f16de24ce37d866511930cf4499472d8dbe1cb43df86ff10ca20cc5a6863527c91cb636f86ff10ca20cc3968add168e59fc31a8b448e5b1b7c37f82e910ba1ec4a908867103a2194397872d11922b8c29e91308e5b1b7c37f88650e5e20cc31a872d16ba2dac29e84892cd62dd2396d67f16b61cb418e47bf87861efc57bc53526a51efe1e186350c7e1efc36986fb15ee073436486cb0d862e6c57e8fc505821c0c432872f16be2c3c5e18b1723b62c4a5e1ccc520ea32525afc70310ba41f4432872f10be20dc5af8bc317ce2ca45b6938d16ed2f9e863907516892f0e5a3907516e12d7e5af8b5b218e2d7257ec63f0c6a1efc5718af70cb62bf4160870310ca1cbc5758ae90d2a476c5e14afd851a097c5758ae922222b9a57bc7bf078618fc5788ad515fa1c4431a85bb0df636fc57b8be69b7f13ac25b8dbf2532177c5814be797ce509a57ec6350da60f0c30386c90d862e6c31f87bf0df62b547e28af785821b7c37e88650e5e2bf4582869509122bda7e2d427067a3f12a13c411067a3c52a12cffb1e42096481654238a6a5b1aa08c1bd01c93e9e29e8ab4848750041218fa684eb26841b680cf04e950362059576a817431c6054c37a80230da9ffd4011e154f269e4837506954fde5918b1f160251a41d48c0ea7cf0334b284f6d892a115a06ac093011e032406a8f6ca7ab00bc01885f0a563128c2094f17a42a483c147427b84f64612787d3d5143535268038f0f04a63c5a67fca190912282a416c82d283d33e685492b099e733fc679853719f12eeeab4838285cb01641724bb98cae35225d9cd75091235325d1cbbb17662ee43578bb497432e8c5d3890f17414f9656f8b4b2cfe2c329f1cae515c62b7c3578adc98ab315452c4cbb9976327c65886af19294f7e2ed85df17d5431eb8c94332cfd138e25c853709c512fe25f90c6a7b30b3c1bd8d61917617526aecd5d1ac135feaf58d7e98ab14ec52b4a2b98aa28aa9eaca110a76283a5f3d569049e0ae47c04bd997b22f9c5ef853717a9357629b8d5c9f034ea41c141f583ea5e0a1dcc3b91f014f46aeb93b903294f3e8f78405268d3c46788834ca79b025406484a3015d43fe8da90ff260933de2ec861098df31bc2284ce999d214e429e8cf6a1b7195425183bd21b51e563ca869086a70d4c07253cb86965e1c1b85109a2122b3a9e3cacb159e199456953bf948228fc5238a3d148a23a452153bb81c65782878d48d27dd26de4db93c72b193d3e06780d10d0d36360118037012a3d3a4dbcd8d21e236224d0d76d051926462c295c4930f261c4c889b70a6e2682422c6e110894b9633192e4a76f59042b553b58d8e1b34299c52d07f214ca83bd6550dfd402654d920915293fc611989f89fc72b2c567907715a53c6612a891e9e235a3419442e1855e0b82785cf111e323c2c12b8ff09e2340247888fe2a75f03ac89653a9819e037c0f053a3a89a507a003c03f007a001a9cec4730b9d1d5e3328756a73319943318da28e5b198c3965385ace21a529bcc10d09694dbe2c388029f3f3e947cf868d1f314a061c2838126fe0abc940469b8d360c728a3c54b228d4c562569207222e4c529afc5e912625192795c823106e5174b0f89ca94cf130c53383930add275e9cb8f2b13ad4d5636d86d91b094d3e97e93af0716119c3ee5343877a47ba99dc2c92892534c06281fb02ea309a1f0c45f07c122964528f94a263122418e978311961a54aa0829d034644c2991c5391139006e10e801aa4f3024c0478290a3c3176cabf9323283d135626a8856a323177c33991e0a25f196ca6f50c18ae658d26a4d2790fa25cd40724d479a9214ec6a34c7581ea46e2637d5bf082529a62ed85f518de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4aa41af827b27050aae2be854b05564f641b091848f6f5a5c2d4472d97ca2f143578bd086d31aac31c840b27fd0d9e78082d706d246141aa82b506ce54045dc8585093e55da38dc66521591bce67d96631a05137e5ac8b672cc62d921b4c1db0df659e2050c0a1146d07361d495e3113902860e680a106d21bcc38e84de8b4308542d046f38e3a2b522d0c31b0b4217ea0bec823042a0c6c2fd812f02f9137e2dc8b7a879b15447e24369839a018c87e885f1046137c10a941f0bf631141d48a24839b02840318aff0b723052050c369079a02840e68ad50de62dea0e6c063079a0da40e6872d042a302c36f86ff0e36217a396c063079a0da438e81cc8de71bcc2c084c3248605dc9db471da1fa217c10a871b863604bc9e745a187462eda2b6cbd717d21abc5e4436980c615b41e6806306d231a462f8c3b0d5e312a1b4c063079a02840e6806321fa217c433881d10461b6437d8369038a3f9451285a1187e5e0c31c8c4686d30da487e885f10461b6438e85a1042a1c6c607471da1fa217c10a8c110e370c6c2f4c12f2965168648783a9170a17ea1b4d0fd10be208c1b4456d9722137e87e885f170e208c5bf8b8109070ea445243e58d663e521e6ca37079a1bec84189e8879b018c1e681db0df60cf41c087df06aa14d4438858528190f3e1d485fa879b43f442f882315fe0da6a9d95450bf5028605083cd06d22b521e6c06302ae028403181cd21fa217c4118215078f157ca0f8c6a839b17b457f415798d208542af8c70814302840ab86fb21062b520abc6fb0142420c0ab965510322c0a0bec3a322c1055e03186fb21062bfa050c1cd2caa018c05093c502fa055c5c282150a7a2e020abc5fb26ea361487e885f0636136c62140a180c60734050815706d302945bd4243867a0dfa0eec17711f250742c286c12125055e0e68063014202945fe872d183102860ab817d15aa2be44d880a082af595437e885f1046055c57f8af9075254ec9ba8b4483b3093c15c837e839b1bec2b8833d039a50540ed9243265245b4157937f06ba52cc0bb95cd2a2e137c48e41cd8df6018c32286fb00c607341e686fb095a167c2b8824303b2170c2ce833d070a24bc35289150e2507662b886fb00c60cf4256859f048617440ee93f707f207641b4817b0ad2120c35f90d486d323044a4837e84871bec19e80632a763fea0ecc091012a15b20e6c0b30c89055e37e885f02ae2bfa0bec92918ad055e411953b0bf502ce25685712ec5018e31a8063269205f2041cd4326623512031c08300c605e2041c17d0afa018c38d86fb01060f0c2a893332c6a50ac09c813706821b1436486cd253a0734864815703b208e44a6961101664f420ecd6c32f8e173a0abc57d004a1c74bc3835106d2060c6b0408382fa1ee40318c0d010614d40be80630e361bec0128d6b0dee15f41a0871d06d60da445d85d50b9a16840ec40838c7e018c38d86d30df61edc2f4865b161a073436586c30bd6090c1a083c707ca020cb278157079d2c362f480630df618fc38d865b0be61014204840106823fec790905904324054121c24324d917a62f487b782fa15f4031871b0da6531c3db4ae781de45da3dbc2ef18661c0c42e907d10be20dc616938d18551a669ce85d48bd3018c606417f898615cc9a3814526a647140bf813a84eb015c13a417d82fa018c5a0417d8e36018c0be417f8ae605fc53343c786820f1a0bec17d21f90f9693686f7078e020c0df83cfacb24654146417d90be217441b907d16762d0458d929b1671028629e8b5a80c718d4031817d23c605f41e180632ada55ac0528c5502fa18fc03183c32ad60282138c6c9255a5c420bec17d2692018a0bec71b04e20d9c1af836500c618fc0be83cf19d202821e7c71b06be0d9c1b2835500c6505445d95770b0a540460f417d82fa0aaea0a88bb18c509c615580630e3609c431f82c10df616e41e79109250210e21e7ca8f0dfa21943978c1f14661a44225866918d509c615582c100c61c6c31f914701424d54151929104e21f62155c063230a18fc0bed25b0143029458640638c6a02841e1871b00c60d7c1b286d302fa0dd4155865b05aa0734ab086c90d961b0c2f597dd2d5a26841b6801f1c3e593a0bec0a107861c6c031835f079e2bca050c06301420b0438d835f0c7e4cd2050c17d0f6e18fc05089e8879f196c8ce828c878f1b2434c42ab8e360f3c031417d8e36018c31f835f0e06217c41b8af30cb60a4c14692cf04be5964acb85eb247e3c2c5948b272ca62eaa031c063078618d438d817d05560f1c6df8af28557018c8978063078618fc3db817d0e364a1cb1f8af305de4f249a980370a8e32520bec0630c6a1edc38d83e5055605f21f2c06307861edc3698af30cb60a340e686c90d863e04bee42ab878618d41778b57186e4d4c2a3968d06661b1436186070e220e0c27890af03620aac64a43c78cb6304c0e642718cd2198c56640638f6e018c37d851481434d5437f88650e5e217c41b865b25220a8c146825f2ca62d72031c6350f6e1c6c31f870310ca1cbc5ae80a10582018c590817d85de4e0ca0095730dee3c42031c2c10f6e1c0c432872f16ba1c6c573813f164249ec9c18b5704da05f4797923f02fe17a41e3841100c505f632d86d305de49ec9c18b57186e09b4389817f02fa15741e389950c0e) (q (ReplayFast.packedGroup 6 0x21043af872512f6263c44e8982919b1bec46082d71f620eaa460c5f3114b088405046a3996e4af429d92731955167e29e8cb087570eac2dd4449882a23321d5c44907562c642ed86df0be6514c846454b8cc23caa224cb75075727ec87e885f1046507c106859f10ca0eac32e8891114a152c32e940f05ae3c046fc883504d6029c330930f0932112435189490d824c447c2834c914b167c87e8865075619744fd889116520eac326c65d05ae20d433084a3261d167e2cf90fd10ca1cbc42f883710462c0c2ed941f0c9a2c12438d0fd10be208ca0f85db10ca1cbc41b8c1b0c9b1994b1895a90c9a084c98e868e8b3f167c1d5865521fa217483e885f106e15d457987130d822c0c9c686392531167e1d588710cc2167a438c3ab094e15ec32a90fd10be3cac581459f894e167ca10857b0caa0b6c35580af083a230238dd08d0dbe293a379c58711951abe8468c3d0dbe4af22f4d3751e9620821d5c3ab16161b7c13d820d211a176c5a343ab875609ec1068b190dbe42342ed8b7487571b6413d820d21fa423442f85db10461e9c58a85fb2baa120c1d1812f23de2d3213dc0a100c62cdc050827b165d09d613a934084f717a40508b1b05de1abc59986dd0de62cec13d8b350a76583c37e83ab1682217483e885f106e14ec2c39183217e52441aa938925f909ee3798b311636154413d46f38dba4c8a357c0a10bd21bcc5a08b1b05de2cd43578b3128ca175c36c95ed21191bce0508b3b16821b64abf83a307523dd459846b1875213822f4c0a10b75168e29c8bd68b4356bc27d950880df15442bc837700dd15b62b98a6686cf095c1b344df8ae21752210c2a9128d0f3607c981686d30e2c981407380ae01ca1b3c45d1f2d0d76079972080fb4aac03e42ab8ae6410c9a3427b898615cc4cf417d8ab23af2050c06302fa028455f8a1d042a2b342ed941f187a423441585350d621ebc1808151825e4d1a050c367014205f40a881dd83ba15b410a827b1ac6354c6b4853d18a509ee10a81cd0bb630f484686df0b724af20e6cdbd0d5e36220a8c17d00c62afa050c36702a2028413d817d14c905460be8151176205441b3835d02fa339c10a836919e905461b3941506ba05f405083cd17922f5c5fb976910521fec0a881cd17c214d43ef87a90b460aaa1e6c36706ba08540ed85e921e50da61d48483121a17ec42f853510561bfc3e587af0d6212141808433025e025c96b436782fa28021aec17d00c634240be80a1079a076c1b4835d06ce0a1c0bb941286bb0da40ed835c86d31bec1b443cd80c62da20eecce71a021abc67a417d80c643f442f882303ba05f41e686f30e36108449790fd10ca1cbc42f882309be598c2d08bac884343f442f8823175e108426f88708e3743f442f8823174e56a467e46f39a0a338487e88650e5e1bca210d0fd10be208c2d08bae879b05f40ee83cd21fa217c4118063084223f445290fd10ca1cbc42f88370db2240c2ed957f24421c6c50c4903a1fa219c40e89031252505ca9f85852a862bdc4654929a1fa217c41185a117c9240e87e885f104616845fa48fda1fa217483e8ab9157623f4b1c449f91fa232a210c1dd079a05f487e885f104610844528445a1fa2194397885f10461b64241849f088a43f442f8483152911162ed9663088910860318a8124c243f4433881d10ca1cbc49484212cc62aaa210d2611b5e108448185b69253371c6d697831207071438ec577214d10862c293131b3105f60ee83cd21fa217c050806303b61c7413d842102fa2eb480e8bae84f71bec13d90828e3b0f340ed81dd21fa217c411871d120624a4241892e925324a45e8901d17a524a610a941f19dd240e38e83cd03b6077403184219a0a40746814353a82a15f42108352914b240c10a8819a83e2a1238ecaf107990da68c2968b22d90d9e2be871305221b041a8834b03120dd4ae88e6883bb0f34050887f03ba0da41e680a106ce43f442f88230db2137c4388ba089bf43f442f86d909062e8440c8cee893f35d4ad48bcc86d302841e6887f014237e490a81dd079a195cad58367281e3c0416b80630df649845d495971e1615641b48639056e485c134899287cb37cc75682591ce907761e680a10cae07721e6c3e5079a43f442f882309be127c2a5892921fa2194397871d1149137e1f283cd21fa2194397806309be2d0a452cae32cc62ba224fd0fd10be208c03193e3042a507c2fd8b4d07522d1a1f2c3cd0142018c37d8f011bf2229419e849f07ca2c8a24fc26b093d2296a5d8231215e03fc485449f86be2d5c98890af24790f9656c82150abe18e459243cda1fa217c4118063093e0f341f28b23114a24be4818871842a507c67243cd893e43f442f882300c621c41e688a51253240c10a941f168d240e87e885d20fa219439786d9178e2f14482890326ba58c4398866512d1229687e88650e5e217c41b86d90a9605f48cd8ae88a971b64575881916e10f361e6854a90e343f442f882310e2229456e8215121f507c4fd48a590e243f442f882309062b7cad48b4c8907208c241487180c627da1f2cb23163a43f442f8823163e2b64ab883a907c9152e5b2893316cd127e0508f011bf227b416b86570df609ac24f833d06be2d5c98881b111b215c413494ff0b3a1afc2b4449fa97608c40ea88d906aa127c839907e84f7) (ReplayFast.packedGroup 6 0x15940bd421b843a086c01c4007800e46e24aec15f12ba0572597cd5d1aa120f607f883c964301b4046846322d12c7e14c82532a152a56216885a8bfb17f4ab3485b8e8e1fc43a187c722ca0e2411b869707621824345885a9457046c1cb89ba90d306640ca811d2bb92156a5a8c288f7f018402d93408ebb08545de472d837e00a22d0d27b0b411b0e047809508a5184e30692488baf1cb4ad7454b8d820d42283c4b90dc2161c29b8f3b0f7e200443a887710f61fd43ff881d26e6141c2db804b10aa0f543ae44a7894e15ec32a854b0d5513563698a2a8617176430942a38a6a129437d8fe50a6a129426a92e7033616f4361926106161b4c29a84a509aa4b9c0cd90fd10ba41f443288330dee1324177835f28c64e5498885d705465d7c94846c3a1fa217c4118215283e0c2c2dc89fa89ab14d425284c909aa14d425286df041a1b0c3d788690dfd1b0e17486fb060204bc18594b30a291356181812924c21b4c36f86fb014218fc32c83bf0c6a0cf4948860705460ba42eb86c30dfe2e6c42f86df0b7a08cc863900d09aa2a522deca0d0a7a2842252c59b09490a26b8f82890b792c762169099046d2c5622d842722b52c363ad87cd0a0a11a4bc4951e9617010c8dc974901e23f2221bc16102c6007c06690a0867710dc19d4a25944a2c2c58682531a92140477c4b0d9e12140477b4b0ba00e096412b94d495fb52347a795a70d0d2bc606f8af0944b28942808f8d1f223bea1cec4130b9a11f41ce4af1819a0b8a575c0e323bd2ba67f889ea95b35b44ab4828a94cf042c1714a2b8cb2421a512cd491fd9278e378870a93bb019c0368f1c937311b4235904c93633df47bd499f85de5a34b0d499385e643624c7c577276d1f0e36287c292132424276485190a218c23a7c4810e9d25a68078469202d254e4fe8a010cd227e24a6c5350fbe09024a3d765159d09ce13983808bd7196c2f5821b0c0d22862ba88a09267161486247218dc21c82497d543082524a637e88650e5e43fa486c587120716d49b295ae91ff19a46e442b583f20ad2352c6a50c8911262bb817706a211249164761842a40220b3c76102ce3f5a47ec6651059235610a8b8c909f593c42793f5065a037c0af48cd8d9a0bc417991c509da073409d48c18de21b4447f83288bd319cc2f4938b105908e60ad81b704724ce2438c02721a6057a113c2ef06be089c5ab4841851e0a4c0fd8afc8fef151c0e687c982720f14b8847c38d921b3460347bfa4163cea396d17329b51c6e2b986a28d5b081c4d046a389864eda2eecd551a8d168617789d6888b1f0c42643c784da598215ad5e727fa1aaa11fc82f10ea16820e6d24b137106ee09485ba8153160c05489dc83373e9c54d417387f218c20abd12b070104a60e68173077a0eac0b981cd0252534c9b486af2bd104a60b983ab039a055c094865521220ef4a98818b21b504a61d5815702e607340cd86d50b06076c094871283371ab460c415782e61b541d581cd0df6055c45681bb0df6055c0b983ab0daa0734456823e82af055c0b992730399055e15a83ab039a31dc0ab8639088a30620abc3ab039a31dc79f83ab039a160c37d8a2b0dfa217c41183c7041a055c32a819a82af07341aa8c1702e6134c21285f328d23cfc51586fd10be208c1e3885d20fa306460d85dd26ba055a2eec04d0bb24a94432872f1066306460d866323b644448da860f052e03ec42682c70f4a1f220b9c3ab039a160c2ee871b02e60de4a2482c92ef646040fd83df25c105ce1d581cd0b061c6ca1a81d10bba197405681730df617cc19e82310d46217c3df82cf0efe2654866872d092a031423b8b510c891efe2f982c9041a559c9d8933d0f7d1a8e87e87030dfe1b7c35147bf90461e0ea0f8a5e8e370eac0e685dd015a160c0ca8177075607342c185dd015a19749c08195023a1c6a396d6a9017e56e4062471ba31e050401093408d5f101420594d28c4f37ccab28e0e8bbb05cc1d580a50bba189c356c871183d189e0b9925b0c720eac0b980a52caa1bf442f88232e3a0f1a2eec3ab014a3062222cc1f203a4a3a0cdc33d07020e14496937f03363e1c8c387131ca639a473f8de704aa010491c43b9823659da15ac6fb2b2905ce1d581cd02e6077646a81db0b0602b40ca81bd0cba50544f185652892461415a83b882e707341d581730a6a12843e5417383ba0eac0ed86fb02e61efa11fc1db0f7d07761d581db039a129c3c181dd015a4c44187930e83bb0eac0ed81cd12a614d437d817303770cf40dd41cd814208341d584450a6a07340ee86ad0dfe217c18d86272d69077684686d90e35073622281dd0bba08fc050820d0d5e176c0e646af91c21aba222c0a1041a1c0c42f8823063604bc2fd83a323de111233dc0370fed1116050820d03ba19ec381885f1046507c54280a1041a1c0c42f8823283e073622281cc8cf717cc05083ab041a2294381885f063604bc96b82892552177637d83ab014217cc45281db0afa0cf48c7828322d908fe37d823e861759f452c422f90ce2074432872f10be1f949849130845749148c741dd875617cc0ee887f1149077634583ab0df6230416b80a1048608341aa88cd03ba17cc36c90fd20fe540442f885d08da208c3d387b1283e1cb465d82e92cbe57542af908d0bf65484185822f0456012c08a85dd0cf6))) (q (ReplayFast.packedGroup 6 0x45943a094e51ef2105c00483d709ea14045de441781fa16247ac43cb820a3f1c07e8f591762404c073842d0092459c150409d88220f2c7ac8bb120260fe4807809f01a2033c0648f0d0c363f1c4788bb717d2105c10680c901a2033c7e388f1200a2ec4809803d071202743a1874722ca1f1c3f88f31046e0ec4ac186e719ee4dac9ba4bf589ea3cc25f4d0051fbe301c8cc9580976f109404f83cb1eb22ec48098ae78852404421695432019186e7ac8f0d007a20b43a187770c3520362148683975a3ed230dcbb12026039c2c48429202215947da819d038d1626073809a892313d428986231f250f2e04f83f9082e0d0e080900501fa3c345d89013201e117407380d1019e010c96a91b90c121ccc39e87370fe20d0c345868d0d0640621a1cbb1202603fc7e38101200a117403680e71cfe385480885651f6a02240ce9263002e425c80590190686400a04fcbb12026405c04f85ad202a0f2c1e6c3f9201d0f2e06680cf01a22ec480990170b623f1c46c8f59079640441e680cd019e03445d890130b623f1c46c8f59020a3c3401e8067021640142d6901508be039c04e87430e8e459439b87f11de2124416191490b123cc420bc40520190f2e5d890130b623f1c06680cf01a223647ac81051e1a117c1c6842923161cfc060c7c1082d027e80b80c1201e0f2c7ac809f1f8e041430d8ae72021186e0828f0d1762404c22f80e70c36123c3f587410139186e5d8901301a20f36212842d2c76403204fc08700da2ec4809845f01ce068c04f800f22d21fa4416848f1e1a10b4192c4092019027e1928bb12026117c4068f0d020e401414b90030c361fac3ed8741013e40441c68429082d027e5d8901301ce027c212842d0799186e5d8901301ce39fc2478493084a10a4345861b202120361928bb12026117c073882d0fda123c2128429085a40441e6d00d072643a2192d019064a40140838f0d02163f1c0368bb120260f344069159105a1fb2406c325200a042c7e381a3020e3c345d8901308be19c4416880d0b2d20b639b8f02879b3f1c0438bb12026003c3998bb6864b021c0368bb12026117c07380cd1cfe0b0414e868d22460f343f687eb0fd23f1c39b8741103e02048658105180e06b48058fb51e1a2b9c7c9803d2022048c04d842d02ba5a348068325099242a461343cb8182403c03690171762404c08080ff200a3f1c1e59011011a20b480c829d0d1a0f32416d011071a03fc7e38101200a03f4786806d1762404c80b8661105a2fa4806482d88be010c58a842729261fb43f590b504b21f1c3ed8297076220b47994be9a0220e3407f8fc703460404802806d1762404c22f80e717d2400c84b916507ae13ec5fa4be9a022040407e8f0d1762404c0678be9180e09f49854c079e1a3c54be18fde97d32ec4809845f01ce034406787330e7a1f343f891dd092618243458682879704048028bb12026117c07383cb0e661cf43e687f117d2123c8918387084a43a480c43cb81fe3f1c0d18101200a01b45d8901308be039c73f83cb091e124c89184250d16406430d9003212e301c8b28be88c3751c487492eb0c363632603c0ff1f8e03f478680092e192fd6202901497d32ec48098101200a448c80c845f01ce124c34580fd1e1a210c3048f4e879703fc7e380fd1e1a2ec480980e70fda45941e58be8978f13d4b4643cb8202401407e8f0d1762404c068829d052e40648018bc7084600dc1c39705108618241e54bc78202401414b9003053a406407e8f0d1762301c80940c19762404c80b845f178e2fd4808839901823d6407e81011e1a401414e829717ca406480187ed21d21cdc603c0a7087e4c348068f1505a1030680b8bb12026117c06087430e8e1cdc3f88be5200a041c5db40c1a02e2f1c5fa9011073203240608f0d020e04148028fc7053a0a5c80c900321d21094ac094e50aea3f7c7bc971303f64ad2060cbf5202203040738c07200a042c7e38c0ba3da3c0a603c399053a4064874842501392fd65d8901308be2fd43f587db1762404ca8a8bd097ef0fc47864bf59762404c073848f084e2f425e3cbb12026405c22f8bc71eb203f408080ff200a2f947868fc71762404c0738be980ce1fb43f48737001e000c8dc4be59762404c073849322461a2c80c861d1e9d2f4e1f69014978f2f1c7e381051e1a00f45d8901301ce3c0c39a8741013610b45e8c3ef20192b9e786803d17622b9c8094bc7810e2ec4809901708be2f445e3800e97a32ec480980e70e661fa4247842d201a0fc4b708f0c978f019c1fe8f0c86870d0c2b0861529152f167c9895b0aca3ed25dec0291f252ee62059014976f3c0c7864bb181ce04240818f59021a3f1c786803d27565c325d7c09b08562eb62b290109753144c7c94ba78ee603cc92f41678bb602b4a27848502cd2e86368887292db49a4a8c484190820dfa3cac9fd13fe27e488889fa892b160c8bc40a98cba1254054896c8eaf05dc1a84349a6ba21e439783492b4a1e543ab4187814a4c440c394fe845708ac1104b9b93ee06ec4ff4b9199b606ec6694a25944a3c2a5c7c4fb171d28f65218a3d0912292a5c7c9610fa61f142a14b8d88e6457a5c0c7c921cd2dfe36d91bb262d2dd60459282861f2314047830e96e304e445a4b5d971e319a5adc1c311d52d464a4817723512d0e10680a09663) (q (ReplayFast.packedGroup 6 0x203608f813e888b4a5c7ac411f823e4d4c222811f202a23c480984d3077a10241f78f0d201e13447ac83b71f8e16cc2748a9c89a33c0c39c873d0ef21fc426884fb0a02405c7c996c31f8e16cc4d4880d0541134678187390f8a1ccc3ad867d0a7e40442d985ad1f8e405cb618bc4888b047c80a88f12026134c73f84f524e621348078445027204dcab68409076a3c348ea86210f8a14fc2d985ad1f8e405c1db81b703063d647da867d12b640447c9809509a22572222c8f1023e2134807927309ea405480984d300060db47ac8445201a102478691d50f8a14fc2d985ad1f8e405c0db81e0888b3cc4024842d088921361f7935289d313ec280901725423e4a08fc8f12026134c00184e9201a047c212884d15ef4744786484d80865d2439a877d109a0f3208fc4e9201a23c480984d307f2403c1c4811f174e3c340218af72e912e9e00191d0823f13a48068003085a3d641db805706da3f1c0c48fb5023e4284786411f833a047a585d749084e0e2c57bd4bf0e6928ae1fb8f0c91e32ee42008af6908f0edc7ac4541a03615023f5c95b1f691e06280867daece3c0a2e3d69d2d85165ea1d900c8b1346347e34531881e404a292c551027d1486967909d0f01147608d91d28a3703bcbca809a89bf171c3c44491a93e3e4a230c00321410e56216867c8397000c9448407201a46b480b840d07f6404c4b480f90b620e44064d2151eb1011e8cc92b88007011c7ac80031f8e0414004d5651e19000e0238f591762404c001901708be002407380cd0b62068c0e5900b01923e4c1c8900d072a1654408877b03910e5600190170a0a13f45e9900e872310b4a1c92b88397000c80b8bb12026072c001901703462ec480985b108be1dcc3bd88090fe2165c8ac87150d164b0480c40479762404c001901708be002407380cd01fa040407f8f0d200a3f1c03385b10346011c064900b0536072c3b98809219616545e38fb481930494b9740479762404c001901701fe3f1c2d880fd1e1a039c7c994fb0eee1dcc39b8b0d16162f4480740038012000c1ca8fc70192011c80683911762404c07e8f59008e403495c87450ef2002400183951f8e032407381c6882f0fec80743919e1a047e0218704823305ac08c8f92808f105c7868491082e3c3407e8f590012000c1ca8fc701922ec480996d30ef61fc408f804707220e4c807901108520a8208fcbb120260e547e38009000603242d984171e1a03f49358f58819306840cf900b1e863e4a023c0fd1eb2002436386cd019239fc02380451fbe3de408f8d10882f0e547e38bb12026105c7c98405202a0d142808622882f000c00481252f8d0e561ca900d01a2033c06688d91eb204147868bb120261624ba8439581a2033c06688d91eb204147868bb1252e404a001cbb1202613d4001900d072a3c34ba487330f9a1d6c3e08f31201e148c7c9895b1f6a1594a8a9010872b000c8068bb12026039c07e8105072a3d647e3900f0a1e148c80a8f930b66105cbf78744882f2ec495c9012872b000c80680fd1eb201245d89013085a13d479887cf0e82105a001cbb12026000c1bec45d068b0fbc807400389ea00245d8901300060df480a850f0a26403c7c984071e1a0d0c8ea8fc70c42170c4ad8fb521660d140eb969a86fb000c1be853500121b1c366839507e214ba1cac0090d8e1b3418f81250a4620ea1bec00300123c341ca837d1f250e565d89013072a3f1c0cf910b072a3f1c0cf84f51762404c0738847000a027a1cac4f50012034406680cf11b23d6478187330eb60e547c9895b1f6a42cc1a281d72bad0e56004837d863e0494946400389ea034406780c92016000c7ac837d1f8e04144788f0d200a0a6c1ca81a703563ed47c98523201e3c0c39987cd128a2eb21cacf0d007a021c00480e71e4e3c540fe939a86fb402c0e283951e1a041c1be84610923101c80a4461872a3c340839005053606840018f591762404c2d9808711364eba1cac1a100063d645d8901301ce00f41a1809f2029000e5d8901301ce03f408080ff1e1a40147e381a10686405404f8003174d0d0e2878491201d027e2d9809da3da5c32004cbb12026039c04f809d202a002478687eb1eb203fc7e385b30686403426f84610a3a0e54b86900b0e720684b7444619cfe118422e845b2032403c808851b0a4210fca3c439589be1fac7ac8343201a016c04e901500123c3407f8fc71762404c2d98101200a027c0738e7f0a3a5c34bcd873d0d161a343f89019091e499c21283950c29147626f84f5068640343f58f5901fe3f1c0048f0d013e2ec480980c91cfe00fc0208f791fbe2edc80786231f26149428e8a2a89bf2ec48098bb7201e11743f58f59013a40540048f0d01fe3f1c0809005013e14c4b868003174e137c8054ba780ce06849318ba68a632ec480987eb1eb2027480a80ff1f8e16cc04f80e70e721de426f85312015137e06884df02592ede5e88343813a40540048f0d0fd63d6407f8fc71762404c2d98101200a027c1a18b0b0e721cf43bc87f117ca030cac247eb8fd60024ba88f0c95cf116c80847eb813e2ec4809842515cd186e73f8712801300241fe900e87970fc4807400981fa3d6404e9015013e2ec480983cb201a00242c4c4250852550c80840099762404c22e81051f8e03f47ac809d202a033415087ed0fd6) (ReplayFast.packedGroup 6 0x13ec405428992c2446c927418f838206dc7c994fb1f8d027eba491cf162902761fa90128137027c04e809b26a604fa0c5c0432e19047e39987c11e69027e04e901501360fbc807818b202634cc7ac809f2022063c786811f0cf9063e0c580bc813f02740c5901308063c3404d8d331eb20fbc807805f202a3c0c39987390eb61de43e2809f09a6050c08d811d1f263ed4280895a813f027480a809f0b565b9429f8f9309ea13ecb6190170aca11120c5c3ef201e026c001818b0fda1cdc1449011031e3d647818af6831f10fc1b6418b87de403c0c783ed013a405422e805f0136027c2d58ba71e1a03d40c5837d091e3d6480884251e060f4439c87790f8a180c13d854309ea13ec28090171f261594b6184459f6a26a47e343ed81363e0a1bec09f0b5603d40c58445091d0a2604e901522ca047c4a2418f89a6403c04d8003031e102478682890fda1cdc7818f59077a0db2144c09d202a062c2688f58831f139c04e8485013e166cab785d28317026c699901300060db404f85ab01ea03aa04ec09f0a4a026e04f85ab01363d6402b818b03123f1c7da819d031e403404e901301f207243bb87372e921184786409d831e403404d8f5903163f1c0c48fb5033a027c2d5840f1e1a010c078809c831f026c7ac818b1f8e06247da819d013e063c1f582890687100c78642898b5603c40e487770ef21cdc14496f71fbd0a268ff84471cfe552413e8289200a400c4b48f38831f026c7ac818b1f8e06247da819d0112027c2d5901301f207243bb877b0e6e1fc41a1900f00da1174896818f1e1a470cb7b80eb09260b0c7ef82e52009063e8098343201e117404d8f5903163f1c04f85ab01f2000c203818f20290d0e5fb809b1eb2062c7e381891f6a067404f85ab202603e40e487770e6e000c73f96f71fbe47947b440eb884a10fc573848e8137026c00440c187fe405204dc58901d6404c04f809b201a03040018407202a16ac1f8900f08ba063e08c883f1f2504660cf94fb0a02053c3b940eb8136100c80640c181de02f620190128137026c07480eb0b123c3204dc09f0b56026c80a80c11f2602f420683fb2026403c22e8390817b16ac78692972026172c7e380bd29f5030604d9015013e16ac001811b235a405c41f8f0d252e404c2e58fc70346302a05ec82d0eed026e001809b1f2602f408c8fb5013e16ac78187390ef226a42e38fc6817b026c7c9800303063f1c060842b202220fc78680bd027b159480b40c18092000c0608119907e3c3204dc049013e16ac08c850109fa403c80b809b03063f1ca7d87750e822eba04dcfb5009204f4493809a82d31d9c9d6413d885a404c1fb80088233027c024813d0fa61d1408c92b90136403c809842b2022063c7da81a502d1063e2b28183202e3f1c05e8a2a827b027c2d586210ef2256ca7d8fb503063f1a08cc389009216ac4aa896107ae404c80b80c30b8a49ac7e340c19e0603a4949409f813e03047ac840f0011030604f80c108de046208fc4f509d1030604f80c11771046602b93a1031e186a060c003027a20fc7868119201a40441c5809f07ea403c231811f1eb23c0c21580c10e65047e808809f07ea403c2318119201a000c09e883f1e1a010c033808d011e047c0c581891f8e3ed4078970d017a06743999017103e11cc0e08211852a039208fc057023e427c09ed011013e000c7c9840b07ea103c80a900f1e1a140409e867d1eb20db4212908e827b0464806804312763d640c581891f8e3ed4890970c8233027c1ff840307d64054786900f02323e4c2808435202219f44a28f590fa634cc31081890fd5046608f942e813f047c04f900d00be26647c990130232405410885b31f8e04f480b809f201a0fb4807850108123c348ea862112b63ed42b29011211e19f421288468423027c8069013023e50bc7c9837d027a405c1088119202a0d0c27a8501201e11f49e043438422027c806805f023e0fb48078343034a3ed40c18fd8888b10a47ac43ed813e2f421a1c119202a404c000814f0e660d0c63a8f0c86874634108c09f201a1024108414f8f9a1d6c1eb8015029d08464fa8f0d20263f1c09e9017068608447ac434381f23c0c39a87390e821de49d989a90d0508467868119202a404c0c48fb5033a5b4c3bb87750e6e1da4b86800502d504f608f813d1f26046c04f8596827b404c08c9015013e4034108813d1e19084608c901509fa051c80985ad0b0a027c80683f10a562a7209ec34501ea06b40008b0d2ab9027e08c90152026000c04f9017027a3f1c1088f93107e02f478642118346117c2d684fd0b2a03e4408877b29f504f6001884d013e405c08c9015202604f47c984fd08be16b40d490c30eca20442ca413d800606cc41f813c813f027c7e3918d0006027c7e381b7202604f6786844503c1027e1d181190006027c7c981c1107e104c23e85230b51027e04f8ba71e19027e0cf90130232405407c8043013d04668098003027a2bdc4068405201a5d2439c87790e661d9c7e380f9252e3d640c48fb5033a07242d8901706864a8408c413da026047c00188f1201a017c20383ed1e1a403c28e9231027a427c80b81131f261414108951e8a3b3c340c581831eb23ed478187330ece474c28e81131f2606940b548f191e2463478648f1823e04fc222c18b088921367da81832b11)))) (q (q (ReplayFast.packedGroup 6 0x405480985b30a3204641e5900c8193002c80a80092022026c7bc806d201e062c80983f1201a136c21380c8831701b41be416b801a402c005901503420024808808d103e1dccb6985308257026cabc8f78817b019c05e4013801a402c15481a100124044046809b1ef2004c7868067007e03c405ed1432e19004e009900d001a402c154800b202a0fc4807806d017a06840049011011a03e42d9912c8027003480582a90342002c80a80092022023404d8f7909b60264786801300da403c064842701d70fdc80940c9801240441c5809b1ef2012c3ee401380124044046800b202a003480581a1055202647868013016303e429840138012404404681a105520264786838b01363de426d804b22d21d2c97c87590f8e45bc3b983af084a10ac7ac804f01ee493c802801327b644ec801409980ce03c48a1818a801b002c80a90170012404404d8f790006070c006847311d6400c04c900d0096136c1c580b11e1a062c39987350f821df41d7842b1eb2023c462886f203102c6207800c813300341a180f101363de401f9017001a5c3439a8741016202647ac40b18e661e4c0e1800308e623ac8018009011e23145c69445052a0992006c00b202a405c004901101363de40019013002a03e42d98f59011e231480c800d1e1a00fc04f970d2f364034399873d0d1a016c3c987f1200a03ac9ed82e520063f7c007c1ef2275003600a8f590016405480980f9202e0024808809b1ef2003c8078409201a109c006842711b9003e001808f118a40640e18009202211f407288eb055e400c802868d06d2003a005c4050816403400490112026104478697490e661f04a8a400980123d640958014801302c40058f0d259e0024064809b0aca15dc0c9400b8256404c005900d001203247e3809b1ef25d2439987670aca3ed408b819d02d500260648fc70256404c07c9017034616c40e4800b201a00243bb87372e923c3420b8773001640343bb87372e923c3480b80c91f8e002458681cb83963e4a095c40b00110326004840b0012404c1e6800b201a032478697490e7a1fc439987cd0e6e03d403382a102563d64004823706763e4ca4f813d0366007c7da808906da06a480b847927dd0db622e8095000645a414a80e508f640645ba866d053a400c34b9005084a4f6a19dc45d05420c94005900d01923c34ba487330eb61cdc07a80670006547c80b856504ee3ed414a8089034a45a2192c09b1ef2044c08a84908543002c80682a10e665d240648f0c854313d4005900d00121f343ad8f31201e143c268901681930324095c00902560a26206801482570a2404b800b201a002478680e90542143c80b84d10c4204aa150cf0d09ea002c806800901363de480780070e661f343ad926f018625a4b428ba8851300240058289002a103423042898016403404d8f79027a3e4c08a8565202e0a24150900f12d20842150c3f300110a26004813d1f26159480b809b1ef20454005900d20260f3422e8211aa3e14143b287d724dd04f6091949e80171014004c009027a002c007c3f12019002e0058fb5001e405c0d4809b1ef2045c80a924f0eaa1d9c0b5413d801e405c80a900f0012026c7bc800b1f6a045c14483248013003c80b800b1f6a00247ac9015082a000c73f8f0d06760ec407980f1202640147e3846f08765e3c172900f027a06341b686a72ead04f627d809b1ef234cc13d900d09b615044b0400f801e00247ac80b18886110430d400f801e008c611400faa8640342b0809b1ef2002c7da811700123d6480a80031cfe02c492787550ece003c7e3818d15f64a540b581a5034e3e4c80592652469003e04d8f79202a002c7da8117249e1d641f6400b801604f2006c7c70fda0a82005c395202600247ac9015082a026c7bc85ad08ee06147e381a3072603e40e487770ee61dec3af87f112f63e4c0dc800b201a10fc8ac84350845002e07c85ad034607243bd87f10eee1d643b98095082a026c7bc8003249e4564005800d086a0844007447780123d6420a839520260ec480a85ad0b0a026c7bc92cf087e1104806970309b617345a443b19e1a03d419d4395800600247ac843b08de24d40048f590aca405c21d846f202a06147e38423072716bc04d8f79070e0e4c1cc900d201e136c27d855a80130024207801486774054808809b1ef23c3401f833b202616b422f91b90e661cf43e687f1091e10941d88394886b20243e6845f0b5a404423b847b201e406427d917b0cd2164a1d8c33b1e1a4054809809b1ef200fc8dc873310121f342d6845f2f360fbc80784fb23ce0f742ca8593071e06bc390433b81363de4786803f067646e439987cd086a40541cac39520190cee73f833a872b25849c8900e826b5d9c8dc404587d6403a00ac0090812404c80692b90e86459494b8f0d01363de4022851b202a005426c8135082e4ae43a187c722ca1cfc216808700da0e24798823707621c7c373821305d645c209ac09b1ef2045408b8f931f6a4c94b468bf5201d005695c87430eb203bc0228395002a04d228dd2b90e861d6407784db249e00541ca44e988ba10b428d44d181363de427a85172e4a3e4a230c09b1ef23ed478680e9201a4a5c2868bb920250fb604d8f79022e06741f64445856203dc80243ed8ed605aa1bec3f7201d03de07b81c686db026c7bc811708d2) (q (ReplayFast.packedGroup 6 0xd22027c28f032a09b402740c9992e122466440c3ad4621a2060c26b06c20d3a05ec6590da61254b5c40b98cca544205bc233000102c61ea85e10c1d027e6648cc30cc6331a001c00317e1027679282572061026e4d98f24802b026c321809d013e35c400a8d1c813f190404d409d8c76026e04d8d711af201140948d1c813735e45e68045193235ec36f86ff10ca20cc6ba91910c6a35ca022cd1d1af235d40228ceb06be2d5c5a481870da63cb46b885db11c235ea022cd75060626244c58d771af643f4b18866510ca434483f872f035e0a6c347845f01f64b7200acd731af626244c58d770cd200546bc855f20fe571487e962d16fe06bc432829904a61e8a00acbcd042a35cc8d1936d066a5a1c64c401388ba2c72006c57b0afa09ea005c38505c20e02004c6db0dfe2db457940038cd219945f7400180022f44005901501363de40018f0d007e0004004901109b62c2c04e400387fa0006000840f1e1a026c7bc803f0002000c00980092022403c1c6806d001a3f1c0468e7f0cfa251428f8f590fae061439e8fb500fe3fa408b80f30e46401410791f31fbe016491d4001801a3f1c00a8f592026000404f80f50089027e00490110026403c4a287d70e7a00347e380151eb2000404d8f791fd201168808f0c8007004c000900f001a3f1c004901101363de40019013008a4294786803f01ea04d2022c0032026004c8078009202239fc2d58045013e3d6407784292ea9027e9678521089a4622022c00320260024808900f08c6027c7864003800202c4001800d1f8e06cc00492bb02c5000e05880011cfe01140068fc70162171400180010366077c2e589e32b82514437b8885140227fc1aa8365096641fc8408952816300347e380010366000c0f04013801a3f1c00081b30006004c0f084f5001a3f1c00081b31cfe058c022c7c30089027e0068fc70012404404d8f79007e03d404f91b9201a1cf43f8848f084a10a45138f58808b0024b469776802713d40068fc7000206cc04d8f7900263c3401f8045293e0c9409e81271f6a263c2e185cb202e404c0d480f5139d011627a8001201e405427d9017008a007cbe34045a01e405427d9017002613d40068fc7000206cc73f804502c65a343e1898e808b00347e380010366026c73f857d0b8a058c0af801508261f0c01a8f5912124bfc8f9844f07a1004e27a800d1f8e480c000d00f1f26004c0008501202a48541448f58800300047c980092022403c0228944809f0d1cb2c404581363de408a800920220e3423180030f9e1f4c3ed862108325d0ca8f895b2e9a0c0c80b8fb52016024446291812889004e7c9900f0012404404d8f791e1a00fc009804f1289004e78680011f26403c27a85050a02405c80a809b1ef200fc0049011201e004c80980f5023e46e2009c00d1f8e170c0db922a8003026c7bc8f93022a0024808900f08c600347e384250002404c009900d08563d640228f0d0422405c0db85c5016213d491540b1809649bc027c7d30fae188439e80b72d09011604d8f79022a00248088463001a3f1c02789f3081a3ed480a81a50a02493c0a7875480273e4c0009013201e004c7ac8343001240441ff87812029004e7c9800120260024808900f08c600347e3809b1ef239fc69981851f6a0694009900508063c3401f80f3018214048dc814f0e65004e699805b247647ca000c42501363de408a80092022403c1c6806d001a3f1c04680030852109c7ac900d00b64fec4f98fb5034a004c07a80fb1e1a40142038279050640548018fdf0a0200040f792588027069404d8f79022a46c40d2809b1ef2403cb428501202a101c786803f237205a4399400d801a004c80985b101f20024808846501363de4022900f01624034025838b084e027c2478f0d0fda0fec3e388db202902c61a280458026003480981a3001240441c68045201a101480a84fb23ce1f4c3bc96d2808b0024808838d001a004c80985b101f21194213809f091e3c343f680b122ca479a009c00d03460024808809b1ef2004c806804b008a02e420683f31e1a403c07891b90e6e2c8205cd015001240440468013201a003423281a3008a0264786809b1ef2136c1c583f70a4e403a058c00d09f614140e59014808b011400683f5201e13ec5dc404581720114786809b1ef2004c806804b00124044006846523721ccc39c87cd0f8a49bc80783f3202a16bc9d2404580124044009900d0716003404d8f7907ee1034807914d2029004e0098fb5012201140dc834300124044006846501363de40018067007e03c48dc87330f9a1f040aa829501ca11d42389019201e0e34b71867508350116006809b1ef23e4c2018f0d007e03c48dc8733161a0112009c09b1ef231641a1400d80124044006846308b6403c809801307d64032009d01700160024808800d08ce406480a809b1ef2004c786803f2e1a1ce43bc87350efa030c22c800309b60e2c1d7842b1eb231640478fb5037a11140724013801240440068463201e116c075400d80264064006900b0342002c80a901700124044046809b1ef2000c0588f0d007e03c4b8680bd0e6a1ce414d8f490e821de480288bd0256063c0de8f590b663ed413c90130a1a47fc80640b1881e026c7bc901700264064001800d201602c4064816b1e9222f40de8fb5022e07047c981a10016) (ReplayFast.packedGroup 6 0x12542c28587034a028457d8aa52322086c9898ac305f2543205ed0fd10ba41f436c93450e2e43d4561866106aa298463c8889017a05dc36393910bce0d3a1b6c82105b7204c1854271842a0692111c17704e1069650b8a09140e279c501836d034a284c36888ad1416088c16d8a0c84470694509887f0c76088c50a42db93ce06945098a09140e0b6c508836d0da222b450584831096190c31d8a1919fe46d450a436d834a284c50d85b903750b6e5038a0313ce28240d28a1303b6077416d8a1b03765aac05042db8afa18ec2ab91f12eea28545028a1905b61ba40c78a1c834b06944f387b91405069632081a506da3c3c1e1956d13cd0db650e8a1b034a284450389e70c7e0db424a8a0286db28648758867103a127c50541a5943628442de836d141618fc50c8a1b110e06921b6ca1b0b7a287432c8635077e28541b6863f14310db636c85751252285a111c4250bb2155450b82231422287426193531e6e0e8cb1d85f51ba220842c2933e844728642128cff0cc646cc111427184e24d4a058c6e7016103de0d080f686d3558c56c4239836a08e21a4d6a71ed90d162b88be686230c4461b4343809213a219dc1db09490cd62d393130b4a05dc06089de864b01048f48b1e85ef582411242e58aaa4d4a170c4c10fed0b6e5f8800322a10a8610a85fb28520c02144c30d0f622082141c23300020766ab481d884f319a4b16415782e2060c0ab4271898615cc2b7843d0ad903be0778390847f03a49d5910c83d32c1c0528c1c839707a455e401b8aaa006c4ff801b0aaa298c2a8904b039507a610a8a1a839714d42a8855500362b3c0f481cb1512151c5598aa71596232c40a907d07c62b4a0e5c1cb0036155411f8abd04df125451a423f8aaa151c0e583bd03d2006c5538acb0bb62b4c9e386e328ae10549b48a3483d3006c2aa81cb0b0a54fc53141cb803615544ff401b839607a44fe823f03d2072c00d8a4b0a8e09bc55d83c30aa247bc27281f08037072c0f485350a8e2a9436e826f15761bf442f87a7078622fc17489fd0b0209c413c820d060228cc09785eb003509e6997806284df14d42a381cb03d22a9436e86fd10be20dc411823f09a609bc13c93831592097ca2e941f009a08349a785b9084a09ea13cc1cb03d229d2137c1cb03d204a453a423f83d2072c53041e98c7e07a44fb81e90aa2412c52d41e9837607a411f8265814e27b211fc1e909460ef42a894d30423029451041e983d214d42a38211047e2944535820f14f108fe29a82110e06217c411855120962d0c3c142118e06217c411827b041a243a107cb7306aa52820f4c55103962ac40f4863f155507a62a881cb156207a431c8aac83d315445578547153a1b7429a86fd10be208ca0f820d106e072c55881e9082a42dc13d941714b107a6af78ab4839715440e58ab50aa2072c55785350a8e2a74a82885d20fa217c41b96390cca16146e88415260a272c55686351555072e2a3853503962a8c0f48aa10c6a2a7c6298215141d07a62a381cb154614d4a338663260a219420a872f236a0c742428a7d0afe0ef49198a288397072c29a86dd03d208441078acd0a6a1bf4432872f0aa21a3c242818b151614d42bf83bd047d062e0c58a20847f1974a69892913f1083e0e581e9041d084636e86fd10ca1cbc18e820f959a198c56341e98a6a1b7437e885f039618d45668abf1046269a0e5c5350db2072c37e885d20fa07a410783e326ae18d4560420f8786151c29a8a7d154615fc32c863512522a820f4c5350a8e07a410788a9154602e636c86fd10ba41f4337885f106e208ca0f80b90ace58e4225848d03de1634845420f83d214d436c86fd10ba41f40e583e3150a4d0c097967b21e507a629a86d90dfa217483e8547153e0f8c55c41cb8a6a12242a390bf0172161c55141c995562a7c5408abb0de62afa0dcc70310be208c5a1941e834b08bc381418f8f961ea42428932831702944f4418787521764a6d8799104608fa0bdc79b26d6536a0b5c1e9242a31ba0b4c94923ea16ea0b3cff31ff905568188fff04b23c920a7c363070503fe37b9362814f15d432a80ff014e05ec2b2854b0e25047e6008b78815f581463440a7814e195407f811f015e19542ba93cc827b2d7473440af8aea195499580ae826b31ec51640af81fe02bc2558499026a25241a5413581fe1954053811f15e902be32a857501fe029c08f8639015d04ae38986c1069502be32a84532c1a02ba08fc1770a965ae207fc5750caa03fc0538b310e261b04b0b826f02f65a5c24b841d0d825a5c1a688eb1eee0b6c57a40ff8caa15d4389865501fe128ca8c40ff894603fa08ccdd71bbe520c6f940ff8d7e266c97980a7068e15d432a80af020203fc85540a78caa15d408f8119259a194c389898d02da04ac149828d014e09ac45e92690d5504ae08c86550aea1c4c35f899b0ca62634966811f161204ac135827d12d904ae0b686c1131a1954147834b014e2314355849923ea25242dd8b3e8233047c32a85750aca107409587130d8205b4b4b834d06a223ac05384ab023104ae08f841f083a159404a86550066007c17b89c52d2e0d4447587d1014e0a4c2ba86532acd047e0bd85750caa1e5a08cc655051e0a4ca91826d184d045e0bb86650ace272c12f84150fde0d4208ac6650b0619740b340eb8cca))) (q (ReplayFast.packedGroup 6 0x7cc9b087df02a2472c87686d115aa0e8c2bc87130bfe2c4c17482a118c107ce32087df02a21c2c8e5940305d620a43fd82f503e62d5458084b9067e1ac45a242f58fbe472c5a542eb8fbe472c5a587df0e16472c0f987df16020cfc5a2976916d507ce8e58b6282a307cc8e586d113f21f7c0a88223aef64a620a8c15103e6472c4fc87df0446500c3218a93158e2b0c556889f0a6e161c82c93f320bd088ea0191cb154207ce0f991cb21da086e14181a48423532455d41f3a1da27ac0a890ed147e1f7c321821b0422500c8768a4103e6290a10dd1cb21da291a108d0ed149d07ce8768a4b0373161c29b95af0cd2240c43a84891046141c17f937482ff16ac33d8221034a14dc876863b02fe558c55f8a45156e161c119901e82ff43b431d88a1097214dc26984f5277e4a7ca648ac71506161c1d4906c82d705ac37d8241235e05fc2b8853521fa217483e81b9221212b42e68585268a18e456241b9a1fa217483e88650e5e1bec12085350cca58e43478585090a17320b5c535268e05ac9a9856d023a017c09d853526a60f0c0dc816b0ada05dc52d41b98a6a4d4c1da934702d615b408e83a300be130ca0d86d502fe06eca2e893113ae209c432921082ff05ac29a843926a60f0c55c8acd268e4d4c2b6811d076a0e8c02f84c328361b540dd90fd1262275c42f882302fe05dca6d8d0a82d714d40dc853526b215d429a86fb048212848d781f321f619641df863502d507ce0f986fb048214d487e885f10ca27a432e88912212129c326931483e71bec12084a10a6a1f2c6b541b9a6b210e20c5c4c10e4d045e52c81b9037632d43688cb119222c3c4458cb3022e20e4412818b2aa600520dcc2151729062e0948cb50aaa2c3c52c82232551051610a91a281632ce4a508cd480973d7407d80ed1de900664f68019041e297c025863714c1012e510818b14b6086c52c8a65022a06e200cc20f14ba08440a2821b14b2299410780190b0e153c52b401994ca19a437081450a6a086c52c820f11322254ad7887510ee21e443d87f50ffe20c4397881d063a006c2a78a5514ae4dcc2db84b9217602c4284804b1002218c42b861103e60c1400c4145828a099652d818b8c82083a0a2c20f14a243b410d8a5914ca05142c2858714ae1bbc84d92bf20f627b20a2c145041e09945308a650bae062a0a2c14514aa09945308a650752294c4f68a21022a297a0c5c63b14b9051610d8a5914ca083c51088a114a6297c0c5814484cb190c107421b94a2083c2ab8a65041e43b451c86e513da1f2c3d484850b0a297c62882118c862982107c26514b6086c42e907d10ca1cbc42f883710460844530820f14ae2994531889514be1994b1c941f0ace1a44347858f0b2207bcb6542658436217483e88650e5e217c41b821114c2083c52b8a6514c622541328a5f0cca58e499696310c96163c2c8868f01f6179484542658436099452f885f106e0844530965305f1099653184150436217483e88650e5e217c1088a61041e295c53286d9112a297c05c86652c7258c43248a590b0a163c2c8868f01f6422c2b8856905d60bd2108c63f1442294452d821b10be208c53182d70422297ca0f84a716850846532826514c5083e1078a5b042218fc530426594b202e452f421184362194397821114a6083c52d8a6504ca296418e866905f318d452e4265a576298c10d885d20fa2194397885f106e08445298a65112a105452f86d90cca58e49ae864b265a1a3c34881af0bca122c243908a8437299487e8a628423083c52d8a6514c6297c05c8a590c6a24e452e84152b39083e4f68a6314ca43f442f882310ba1b641078a53090629542c08a5f0f06062c17d8a590a8a29a2107ca5114c6299451090fd10be49cc056865d104629540d28215063617e4097931f25ae29620dcca53031702e453185ab03722984332966310962124411907d03163cec9a48a5714b6176c2fa84830746599452a41b98172298c51080bd8cae49da05cd393106e208c36c80bd283e08340dc80b923c202845289393106e02f40dd88230db206e405c91e10bb617d417782110752083c2248a7c842302e49c98837017a43f442e907d03760bbc2d5857702ee31e4224835506d61a8c8c18a8c817302e405e93931046507c106826504f506e64f485ab042102f62d580bd042227a405ec0bd0c7e02e205ec0bd0172195c2d589f714b629bc825941d0aee2bec0bb88f90d7e59dc06091a904ee266a05ec0b9017a125413240bd814e296a05cc5ab017a43f4432885d0e5e41f410d86652c62598cb1c868f05821614242818b01722a0499d89f6817302f410d90fd10ca1cbc42e907d0cca58e434785ad017216ac0c588910cba06e210dc0bd0db22aec2ed9221034902e6537889b017102f62d590fd10ca2174397907d017a0be4b31963907c616140c5821b13dd0be653a80bd817a0be41be8a610b7227f21bed0fd10ba41f4432872f0b56598cb1c83e30b0a062c10d932113e10be687e885d20fa219439786d9111e224c52586652c6258e433787190d1e03ec14d858d25b902f687e885d0f6241f4432872f10660c0c9c988370db216ac05e82e90cca4c64b1c83e32cc61a4438c95210d1e16142c6829b134a062c8c8821b0c6a27e210dc49514a64c4c53e40bda1fa219441986d30b7628cc45f89fd017a) (q (ReplayFast.packedGroup 6 0x1bc0a2402b805641942828fa880df161c54d4057a6a643b407580570e0e18eca9b824d040a483202bc0eb08121c1c037805721da045c27a85812636086c0d286d107de2894954837b06ea50647b2813902420ed40e6820704d901be03780570c024aa2037c06f26a505167d5850120cd01be0758061044a07f40ff87072419015e15585730986015c10d856d09d5015e2b191c52bbe13b2011c5710da2008c2ea8699095e190402b8221281249541428383129201bc11589ec80df008c32080eb00ae088492a828500de0e0a02bc023240e18ec3428057028a4d4c09f80b5832a01de0bb801880af008c31d90ed0292075403b80230baa045c27a90ed0462086c0d286d1144a1c4c91d828700ae02d4a59801883ab008c90241458b9e16142ea848525ae088a03bc02307ea1752011c64101d643b431d80770046051400c407783b601dc876863b034a08d410a89f6804743b40758117034a18ec27a823106f607cc0118377144a495411081d504fe4b44136c99d0031008e01b80230cf609348518a2483e7076c31d81a5022e43b41e989eb13f227dc3758233042a0db49ba41d5a1da03ac1bb81f303aa0dec31d821b0cf6484c94f84130c86495445d827f0cfe0afa11ac9eb13f227dc119878c843722844f48923043508c680096db0b9d086e450821b13d1088e50089fd2e1e27e210dc6d110e6006210bc13f242a4634434421384da0d2a0c7c2dd0d661ac208bc1170349062e2bb8335262616945a841178c76045a0bdc06b2dcd051683c95370d41045e3208643022e43b44fc89eb13fa05444fb41178c8618ec0a2817b0c82062c5618ab721da291c8768117152608540c7812f15060ea400c8213113e10cc04b919684271ea42c28ac70b822b020c7c2e9042a0a84aea83a90f56209caa7418b8da2248c111417b828a05ec320863b1b2a368410a8da30316356408a8d9e831743b46538da30dca367c6d193992412063c2448d9082f7051431d8c4e82af08546264149925a2eea0a2c643028a28cc320814521da287c0a88a2c828b190c87686d10c82051408b814915765dec5258609150e2b440bd4149828a1904321814902a2055c109823305d21ba41aa830903161ed2109c15701d643b40f983351a1107ceb2388d2831720ccb3f8dc882af087c1aa8019115e0cd20a4d0ed029232f433490ed197a1b440ab977b1925055e37090ed126e063c6568489108a0d5419a8c7e82930cec2ec95711046212c87681490cc629220a4d0ed0da21a3cbbd8a3c828b43b452086430c82051455281510292177c6cb41498c862a9433486e10da20544bbd8d57031e05220a2c643028a2a920a8c23305d21ba42ec82152ae2208441587b110261e44184830d0c220c2c12d81ab055219ac1628010828b43b465581451b39052634d8d8e828b1764ab88821102659fc551411fa42a490414941178dde5994260820907de062a075c643022e03ac8e590ed14320a0c525411daace4ec208bc0eb022e0e8c08e8669023e19040a280eb239643b41418a12828b04740758669022e1a2c8e5940321da190420483ef042e05145cb81492b5e21e439781d90cfe1a440008257013505262c28587195a15c45af414581d6047408b86690746047ea6d8821104641f44258156823b03ac87691cb043619048768cbd01d6176408b83a30bea500c8768cab02a2472c2048401173a076408e811f196d0476411884b10521fec345937319460ef464b80c92c2a41d208bc0eb02a21c2c362940321da047408b8cab0c8232f42ec8b9d2ae220a43fd811f196e4dcc65184eb0b022c6208fc7df1631045e32080eb023a500c8768217022e054438586c521da07ca08bc11d01d6054438586d70d8e1b14a0190ed0da2051447d91a3023e084c17d8ad70fbe5dec0a48116842f2e4c0a28ca483e72c443ef9497195a4ddc64d4157ab460d54a23411d823a03ac0a891cb280643b4141815726a62bbc570937715bd055e87691cb0e160544075864105061b1408e86d70d8e500c0ec800100d608d4a4b815717da2f6c9bb8bce82af1b440ab88ad2ef62dea0abc2e902922f845e488e917ad05262ec91a3042e05243b185d72e1e56bc1c4848910ea2f04482885726ee12fa0a4c5ab0b0e05245d2411d81d61c2c36386c52396500c876864105060474571814914b1047636287df26c22bbc57282e915be2b8425c818708622b7419f953a81d719040ab870b0dae472c08e8be317e6500c5ee86431432161c8768b990d8e2eac5f793df01d64e2c88a4157823a1c2c36b91cb280643b40ab8ca7198632e46578c030b0e085465f941f2d022084660907d26b608c20abc11d02a2472c0f982152baa1eac413941f1b6a472c56381f3042a054418d88752baa1eb43fd87ab104e507c175937302ae472c8c1835505ea4d4c62142f5842a507c0a8831b1096472c118837f058236046e792a320ea553a175d1cb2806367a0f9c157023a05448e594031b5636546e2935326ee35f20abc15702a2472c8768641074631846018b8905d20a820abc11d02ae05448e5940315262b1c55693771541055e0ab870b254658ec08e86c5280615cc8eb856882af43b408e940301c20f149a3871b2bbe05dc0ab40eb97e628645f780eb17d5047638586c50fbe07cc3f0936100be04ec175811d254615b2175c70b0d8a) (ReplayFast.packedGroup 6 0x217c3f2808d010e26bc98088ed092a260a0eac04f025220dc046808b265a271c32d86d3283a23da0cec85f124220dc045808d265a24aa05ec0a3033a16e442f80bd039b20dc9838956833b028c42f80bd106e4c1c4764199827e1b549fc40bd817a217c0cc86d3119e06745a789ae833b1f94046808726024c844c140bd817a258c1af94a111ed06664de89c7017b013c046808b2b69028e0518977011a022c05e885f106e25f49968974817b013c87e897c814702f40cc80a312e5066610688d7009e018c24a8916817b25d405e863f12e502f6a0f934b260d028e10a8900809f028c02788d68147013c4bc804f0146245c05e8577128605dc7a8819517425234b1d82e5174202148cb81771ea22234ae68c230aee05dc0ca919702ea15ac9d886cd052623941a640bd817a25bc4bb80ad12ca25d40cc897c809f067402781c98aae008a051c88d280d013e47989d9124a07241aa819d0afa076c046808b12be0d8c1af836113ca24fc37288ef13c253fc32b82d70d82013c49e80a328b60c3c35541c9833a15f40ed808b13ca2494988917913c224444e1821511fa27620cec19d0da22234a0e8882833b257c4ec88f30aee26d44f28089011a02940bb85b9018246a449f86e5033a2784a7f92c90d82392cb4b8479138106760bb89e501120234043808b0d1619940cc88ef130a0d540568889069e39247a94199811a021c04587e3260106360ce81a31f7506267128e1b0d1a38aa0c0c36521c102c68d5829281570eac59b405b80722474b96405780ae1b5402d90c101561bdc2608f8a81574b7cab6805d28ca185c2a384c12392486202bd0c100b61bdc26086d50156015c9ea86ce80af0634ab683b509821f240c081370dee1b5401c90f70162015c02d86f718720634ab684c10f920ed40c08137007202ac05890c100ae016c37b86d502b6081c37b936303320d440c482910d4a0a2a0ccd19529ce19120c6c1810a8e13042b984eb238a04ea0c0c54724e6430402d86f709821b5460481d525be51941048711078a072493c8f13030102c62a392732182016c37b84c10daa02aca3280b1181207541048711030102c636a86f700b6130405590c128ca4f5430b82e1040e3c0402b86448157151c260921902b2016c36a93970bde02aca0d82e112fd02ae60492df0e220f1493c803880af02ac1e1805b09821b5437b80ab0a9206348e28c0502760e5c87c80572eea4bbc06a8941040e0fbc29791a706965194ae08585026e275c66c8cd3173e337440180b08277073409d418d8156016c37b84c10daa1c442bf858128ca0e5c31d81818be233e401086ac815715249a9405b8156016c17982f105de151c96f956d031a04ea055c05b05e60bc417781810afe1974b5380ab2a2600e409d839926d1060602d82f305e20bbc365857f0cba5a9c0558039083e132a02dc05b05e20bcc8ab83c305e20bcc02d8181283204ec1028c0880b7060417882ef0156017c030805b0f7e06343888549033207f20c0c2ef05e206040558547031902ae260865d01560b6402e9340831b13048e287110b021efc27790b104e90606a0d81810a8a15e4466418185e2506c0c082e103c5060695182f105de06340c092a927523d1411289a08303506c10d82f105e600e417784c10e22088c4898181027642bc0f9839b047248bca834223a8360bc4170421b831a0bc4179941b00724a8c17786f706f619ec10d871105c2130436a813b275213c4513886c84370bc417786f709821b5495491cd27525f720c6d41b25460bcc17786cb0cb6478c1dd8607107a086c1bd93a90319086e365865b28360bcc1dd86072546478c41e86d51082042c84a81f327690816388822524f107f613d8b2a83e7056c18f831304e507561da92de8393101437b8159039107360ac86f71fce07261f784cc831b3d14147417f878e02920a5c06100a6104a0a4d1a1070903ae4b580eb029200848be90a0829325ac07593a706fd05160c6838481d7008c19e406f952a4ae2011c63b004500ae0fc910e8047015c876811709ea00ac21b92150046086c0d284090c86103c1fe864101d64efc1748145029214dc548806f152505263758faf1ede41a4838814b010e2a1c28185050b6a4e1440b881b058603b442b872f0d1e182c8aa4145828a01bc55d84891501051644f8ac28057190408b802300ae43b40d2821b0c8603ac015814500df085437384f5277e01bcacd82e90466229c53d88a3152e20844148823102620744259171061613dc8984145805643b408b81a50436008c02b864301d62aec5408a91091214dc4868abe80572adc8768117034a086c01180570c8603ac561802b042a2a4c541889f0a6e0ea47949565086503ae00a8aad155601be37384b909ea08549df82e922e100ae01180570436069408b84f521da00ac00a84b9277e2aac55686eb29a100ae08b84f50436008c32180570056083403793ed26f20e0c1aa80eb27e605fa075ca9715222a4c81f8a9a80df190c02b81a5022e01bc29b8a9715222a4c9b78a9a80df11cc0158057022e190c242817f152e2a4c4868a9a8057045c27a90ed0436008c32193e702c6008c321821b23ee045c27a93f321da093c1fa8401090a015c0d28a25058200ac54386951096214c41187f5103a01bc29b81c9042a31b4aa7406f8ec22a42015c02b0a6e))))) (q (q (q (ReplayFast.packedGroup 6 0x34220aec6d1011904ae00f86d118fa1b4c0948c68814718e4027401f8256028c175816d0e1a0b9c3688339009e1af435d86bf055e56447d0877f2e6e489c299801f02b904ae05182eb02da2bac02786d10e1e1af438685bb19b604acb68906b2e6d0bae36883390da6088442a8e6885cf44a457840a38d761b0436880a3055e0ab49b140a38146299c02795911f42553430484f50da21b541f383412f225a647298ebb1d6e117486e862307ba3ad471a87cf02b21d04a1d95792f2d02fe35e86bb017e2142027c6d30da2013c32242e58daa496a169c6d313ed030e06186730cc63732153cdc125ca370a061c8ff1b8d013e027810702da13d438786d30d761b4436a86bf0d52102420883fd0a5e20fc0b4879f0682548c1bd88a5018627fa107cb5d1c2d013e02780a382da1b4c11088551ddd013e36880a302da083c369822105a61a2c16088a5084a0b946ef8e632b6e39a4033869f01ea4fa41ba8e791c9a39ac153804e85cb05b43698134809f068402742e19bc237b43068df6841f0ab4127940102da083c9c18a22841f1b4410742838c120a0a0b3c1671ffd0b6e33282da85bb068410442db907221dc25442d981da0b1a15bc7f9217509a62ee8b2e81af034c06b85a882a3021c83b4121856e09a434441158242348431a8d1f022a0544693808710be208c16c8d2282a30544090c2dd1a4a0b6c0908d1f05c2190469341d581f6117c0ea42e19a52045416e8d2520fe0d5466682ef06962c5c69142db8cc6348a090cd2905ba34942f9860905c20b6c0908bb485c30b7469286e10cd24f5c4d68bb485b70b74692866905b60b8434742db85ba349433482db0d220b8642588232b362ed216dc45f035e04541818967053603ec96d81d4822b16ec69386411a3e04540dd8d26822b04540a8c63b1a41045668f8c8505ba34945da82e90dd208cc0a882152b3645c408a88210a060b6a16ec2dd0c7e347a16ec2dd1a52348c3218d271a4206ec98b885f10ba20dc83e929b19990b6616c941e85bb348c69486331a3e176c31b82d911c2349a16cc215176903de0d0829b01ee1de4063419b8dea2d5c1af93830b7243245e14087810e066c02b90fd146d066e0cd90fd0dfe1b6c9768ac683371c0c87e819a85af19641e4404f809e4a120bdc04f02f5026602780988557013c89842a1809e4552144c04f229d0a16027842084fb013c4314275809e498a00bc04f002d09ce02792568103013c040426f809e602a136c04f19d908e60279706846b013c8994231809e3c9a115c04f29f9088e02795248437013c9ee4209809e4762103c04f0e450816027871e83fb013c3a940c7809e031a0f9c04f103d0776027916883ab013c3a841cf809e1c920e6c04f0f39007e092812709ea046c0e68513003d073630a816982d23af200fc123006a4f8409395f307ce05640278127024a044c00f8033082217dc30a80011d6e3aec6f38eb925c239a407a82e683971204096413b9b2604ea0cecd3b255e34a20c5c1d31c4505be9d886d5137505a60e98e1c829f06cc4d1414d87320e7c318414586323faa090cd1f1a52200c6904115a6ea08cc14440bd88e6504205ac0df06c605bc0a78193032a3dc47ed834e811b023405a84c313fe083ca9f899b00362dda051c08d014627fc825820e816b0234b0989ff016a2af45678ad31596045451a40b584de27fa046c9ff146a4d2405a808d082a0064056858325864cf4090899a816b028c05a8a77011a10544a38577041e266c0bb92cd12361324060969306e615641208fe2816b2af405a88290ff629dc04684151532028c55988c3017a2a246368aa70316006205ec2d70cae160c05682c9258602c468340b594ee0b5c046841515322b2cbb48a890b0602b4164814d2585023605e8acf016a097c51a8a99159606944ff863f157a4bf410a8839104a02349e140bd816a28d44ff8acb04be06940a28abd092a02f20a2d2fd269656a205ecacb0d16097c0518ab315124f1c32795cf063902d605a81cb01462acc53b8a35016a08347808acf0cb60a441468097058227fc24a8a8926021f9c4299074816b28d405a89ff092a29dc051820f2706293405e82c105ae2b3c4a38ad3278e1b9434983550a9902f653b9383067a196c369828f028a1c4a05aca3515962af453b820f13fe4e0c19e80b5278e4e8a05ac6571e020b5ca5d91cd051e061485c40a393fe028c9a48a34814701dc05184c3017a15b4a1540a394ee076c2be80a3012e02d2051c169017a573497d8abd15122a641d48a7703b6028c2d58afb2cea57740a08f551de63d5c01d8215039d05a653b81db2966083a05eca7713fe077451a40a3803227fc051812f14ee076ca5940a3817a083453b820f014620ac3d789ff03b65aacaea8a4c8147028c55e820d283e2b2a05ec221014728d4369865b1ed227fa046c3a307525684544408ba7522342044c58b0cee4342042c2151431013e02780850dfe013c36c88c6810f05ac38140858146217c41b80bd033a26fc41b8085260e073402781290b7223b2042c04f010a022404680870116253c05388e70aee05dc44687131bfa23e43608e4b1c8e11e463c88b702d209f4ad5419d90be20dc31f808d0116275432885df116502f605180bd10be06740ea804f025226f40278129033a217c0ea88cf0da607cc7b488ec83e7) (q (ReplayFast.packedGroup 6 0x5024ab386450c12022c0a39219067a0d049d8830301b204740a483830c620d948a281ca823b1aec36083771f7e234206cc1472e76047406c8e28823b036489f8eea81171b4c36a811d0da21b4c05d86450c12022c7108e1300860cf40038e1b06060c640548e1881171b4436980bb0c8a559c11094090816001c38786bd0d761c3435f833d068204ac8898319070618c40d9814f02be0a3caf985c501163acc0c2922c82571b4436a86bf243238fc71c84db02d62a6205fc6d31bda102cab38df3017e37640778dd703a613d427d97c71be903be36986d5023902fe36986d50a02074c08e8dd6817702ec75a80b180c2001c36986d50e1a088433d92e107a2111c05840bb800e1b4c35e86bb0da21b5433d8ea11bce010c32283f50816182475b8ebd0176000431882570c56492439984630f9a3ae4aab84f517b2128487440bb800e3a84079921f1d8202d623592d48153095c14c97cf0c55028e4528b5c80e3010c0208e6c800f2454003406b9bd24b54761404f917235fa00fcec900ea3af200ec6d30da21b545ec8db1042a22e46cd4007800e0b0436986bb0d821b44027801f00d600741bd8379016a0cac19689ff14020ab40af80332ace092c7348639014627ec22589fc80d7042c17381de803f013c00f806b0216001c36882e706825e440f391a51d8201c470292ab1dde028c75e83f908163adc75d80f51e32000415690df02da299a051c6d30da21b5404681a5042a43ea038c6d106821b540388d6b1d7901c62d583f9081610142e189b91d7603bc75a401f800e1b4436a837b003d01ae003870f0e1a483c204841107fa103c8c69215032e115cb4694050da61b44386808d026a02840b680710521013e38786d500d6013c03dd21510d1013e035807b000e0b0435d86c10da2028c1a0833d06ea02a47268ddf1cd606841578705045200fc199804f1c2d02a603586d100f6028c1a080070da61b4436a808d034a04d405082150d5e02b487d86268147001c36986d10daa394c6f380f1011a069473496f7042a1ce487d8abf0ef21dbc0e3407b8e1e1b54955918e80d70b0436986d100d608a40d28b9b13ee0854157406b8da2023403582c10e1e1b4c35e86bb0da22e6c500808710ca27a4397816d13fa58b434a866112a612140b985d480d71b5436880070da61aec2ac82411d7a2e6c1a083751e0a0062027c70f0daa5a341dc401f83b625340be401d81c2037c35d86c106f60de4b7f81d1065a02d2009c6d30d821b4475f96971721001e00f804f0c1213d435d86c101460c0c03d80a900260cac1bd801d00d6145c2898405081602ec0788007047a3a147468e8308d24b5205dc0671c9e396472a8e5f1cb6395c15281af08d203d4aab807d8fae07f2003c06b0da6007c05186c100f61aec009832b0da2013c054851708161014289801d00ce0dec0ac815b0c1213d4160870f0daa1c3435f80bb281201f433d82212d5605bc05f918f08b24b147de812b000e0aba095cec71d863b1486e8e06800f03c40bd8733000d02ee7318e771cde39ac7368e7308d20a94095955680d7007400f80a30d8201ec35d801306560dec054815902b60c0c027860909ea1c3c35e86d10daa1c3435f806b2bca5724158874f017e054c0e980bb1c2e59d4a1d808d02bb0d2405040bb808202ec7278e8103421c1205dc1ed04aa08f405d80f122c639620a9ce5d1d163b2473a80f1054a470205fc6d328122654110406b87ce013a00ec04f07ce01ac051807b0d7602a40ad804f0d7a1afcaf295c905621d3c05f810721420074bea40bf80f61af402795e50562028c054815902b613d438786d51be6074c6eb813f287650d405f841280d7007c05186c100f61aec009832b06f602a4027860909ea145c28984111bea37846ee8ded1bd211a403582a508160f746f8812b8fae08e2009c0a9003e13d41ba80131bce041c41f812a8027007c1bc837500261b4436a8ebd05460232009c01f06ea02a42898ebf0a2e3adc1bc8e5301e201ec00080a30606013c304870d080a102c11e8eb51d7639a42d8807d00263812054c07b0146007c02786bb0d820cbc1ba973880f7013c0518245055a08a400f82c10da61b4403d815b02b202340d282af042a083409a88af05a602a4050407b809e189430f80a30606007c30484f50d821afc3b8815d00f6054c2088dd91bee37b40cf911e80f7028c11482c10da201ec157c08d034a464c043407b8d82007c051815d00f6054a0aec37b06f24cda0a9c04f0c4a187c0518303003e182427a8e531cb2398471683751caa06ac88f407b809e189430f801f09ea03c40a98e351c76390c1ba846b1c6e0684154807a82a703c402080a3060613d40cf955b02a504f636986d1044204f2051c6d301460884368833d026a39a2095c41102d1031641f81688147028c0ae40b58da61b445cd40a3803e0b5405180a10252013c36883e7016a0cf416981d10d5e4adc1c040b5803e0b5405180a102520b3c48a86d30da21b54518833d05a649843578ebc8147007c05a80a3009e0b0435e83a5220e5cdc33081290da61b0483f8355069658b468240b5803e028c02782c10da61af40ae81291b9a32f436f80b5220e2204b9b40b5803e2454095804f059e057409486d3016a26545b486bd0142225cb689737017e11ec06240b58da62da438781d1016a) (ReplayFast.packedGroup 6 0x5cba2860900de3b7476a8e79046e47e40a9406f853a1a3450c82591cde01bc736406b801e182400b80070da61b4438686bf00d637c430f8df70d1a379c045807f080a377c1468df3010a5b446e58319243205aa045cdf10d1a0a746f680fb1bd601be11b914b0fa901ae00780170da6019c0358ed70c3e3b743468a1904b23adc737807f0056467c06c8ecb1c163b1471d842d035609b2035c61f001e182400b86d300de01d40358ed5008608dc3e787d70e821cf495c81531c2200ac73c406b800e005cba2800f0c121b4c3468a1904b201ac7348eb500560d0c702406b8da20cf434686d3062a0c640358e2f1c7200ac1a18dfa80d71174035868d053a019c0d5828504da0a24150872b1da610941c38c231d9901d600397450da23ba4767829d05423aec19e831506323b1c0d58e3c80df001c386807f05260a348ba806f1ce63b7c02092e302a501be0378e791dc601040a991f923b901beb68829d0d1a286412c8e711cd21cac03a83191cd606ac717400f8c12005c003870d1d563794312861f01ea3a9c758806f0126380c007828d2da23a8403a83191d4638cc15481ab05421cac0458ea4801f001c00b86091bca1894753861f1d623aac0498e0301ea01bc73390330da61b445118b5d014202bc7508425012e3a948ba8ea923ba43243e78e9122de003a04bc06701ea001c368823722ca1fb419e8697062a0c643388ea31c6606ac0ee4093800e3aac07a806f1cce1b4c368870d012e0a4c5118b5d01421094ba8406f800e1b4c368807f243600ac752803b00de380a045d1751d5101fe030921a802f102c35e86bb0d821afc00b846f08e647ea00bc08b0da61b4400b8e7507ea05b432240178146005c045800702460fd4200804d012602fc08980a90e6601fc733862b1cc501fe00381531cfa095403f40a9800e1c3414687cd226e03c407486d10daa0964bad80a91d06555c4b084f51d1a135c2e2816b18b903c60038e671cc6399412b916a817f001c0ae87330f9a44dc05f8e671cde398c0a480f304ae247c15e8e78817f001c05f80e99d4e39f4752838904aa056a05fc2592eb602a474183892dc6555c4b083d91d0e13d4746846b012a02fc74740938116005c051812307ea100402680e9012608048a0811302ba1ccc3e68e5301e23adc75a92d52aae258423584f51d7e02fc760415d800e5c3472881531c99044e086890a81d30ae420080070e1a0a34089873301d25c34003870f0da61b4438681531ca206d446c8b5d02ba288a0a9c2590a21044e15c84010f9a05240898e951d2e555c4b083892dc613d474e83d91d32070c23580951176072c74f41499cde39b41c496e32aae25841ec8e7109ea39dc235809511a202fc73c41138f9a019c00381ef02923a9c75283892aae081427a8501022638cc1919804829309640798297237e01e2091c6090161028e36886d30146182432240a387ea37b42008deb0116377c6f980071bca005c36986bd0d761b440518de12b260af409182532a4d048eaab96e312c236c46f78df5095e070c61a40a38116377c00b80070da61b4438681230942379c03a8315051a028c19c4123802e1b4436986450116377c6f986bf003a046490c91a71bcd02a60038ea72eb63a1200bc40b0162182404580070da21b541fa80171cce377c7378e6b1cea03cc0338401053601347368389016a39dc07487330f9a5b8caab83d91ce213d4280846b1c5e39e430f8e6304ae02a45ec8303094249c2074c00726fa399a05ac1af08d201f44b0401787ea02c430480070d761afc0b680b51bca37a46f6840100da37ac1c480e904a6378430f8df708d60f648b280171bea14a40d78715003a16ac2cc40e9816a10046f580b107ea37b40038de502da182404584850da61b5450c80e91bc204acbad878b0fae2584aab8df509fe36c425085c5070643140ce40e99bda10046f5838900da37a430486bb0d7e187c6fb846b07b2459400b8df50a521c5427d8be0802f001c6f2808b0d7e11cc0748017291237746ea85c5036e236400e8119048e449490c40e988e6022c38786d50e1a06840d581a71bba37646ed810d0b8a048c2b284b50232537422a40b587ea02c43048007008202d47538ec504b203cc14d80790e661cec89b87a52eb63a1430f8edd06ba052474b8edb01260acc46892011cb102d6200804100ce02c41fa816d0c12001c05a8ec31d4a0a6c12c80f300f21ccc3e6913701d23b4cbad8e830c3e3b54235917b04ea36c42e28e5681d306bc0a940b580821824003838902de05cc12a8e7d0c3e3ac423583d90fae1cf4b868e51016a03a40398e1b2906074c2e284fb1d5d05ce0208609000e01fc39987cd226e0f640ad846b1cfa187c758416f8712010430484850da21b5412c80f3143201e439987cd12c20f641ed846b09fe43142d18bfa82db18240038df31d5a3b64200804104b203cc768807907121ccc3e6913707b211ac776861f1d16056e0f6949482a711a4118414f83a6386a08ec11d1d6105260d7846d046104ae6f58ded1bbe5bf46f0411d800e3a947538e672dfa39f2074c00701e603a470140b18da61b44322404d80e237ac0268dde811702c404540bf8e1e0af40e18d610395022e1fa808b017d036600386d30e1a07e418c96d101774734110408b8176001c36986bd0d761b4436a86bf0816))) (q (ReplayFast.packedGroup 6 0x1b4c35d86c100de367488283550666090c2dd406f828e198403791050376021c003870d10ca20d46d3406f8d761b041aa8333037501a6003800f0e1a1aac369804b0cf601c490f80691bea3abc7468257034901a603481ad0a0a01ba038c47f24b901be007868b000e3b5c7538ded1d0a011c22f829904ae0732025c011001e001c38686ab0cc21b4c368804b034a01d430f9401273e0a340378b5d015e54a42828ea704b237b2037ce770a0a39ba025c00f0c721b4400880070da61b540258bdb17be2f2c547889d15c22f041648b828097001c007806900221c34355807528024e7c1468041080a012c6ef8e731cee399c7328e6f1cda5d140d6845f212e4594798404b8da6055a020c00707c9004600780070e1a1aac38786bb0da21b5435f85350b9a01040a3852d0c722f6400e804b1cd239dc7338075035a13f49699401062a4e7c7498e7308be03ec0088e6e809714d435d86bf0082051c29686d50e1e1734368800f000e18e4369870d0d56088433d98090826052c94f8619015a1452023c0070095010600380470082012eba280fb1bc9011e38785350b9a003c003870d0d561b4c71e8ee7008e38940e984f509f63b5c31c847f07d2520c33d8e72808f046c36a943b000e1c3c36986d10daa1c349d896751d7639cca918293068202845ae40418a6a1b540208df5008e376422f85ad0096375c08d943b2cea37ac1c88dd48097074c26d84fb1bd60fbc6f64041801e01bc02587ed0e6e1e1438785350b9a001c35d86d10daa1afc12084f50a5a14a40e980411d4205a4ba5811b2762010c0a98e688083003c003870d0d561b441a0833d028a0c0c18b8383008203bc70d86291c310106007868b00ea01041f0406f800e1c3c29a85cd0e1a1aac35d86d10daa1afc7578e4104823afc27a8529067a074c0a2830302b238a474693b1064a39da025c5ad08be47ac007404180e200fc01e8041080a385c0398dfe808f37cc6f886d51bea40ac2d68014802f14e40e9400f801e005c00380b10c12011c025806f1bca3a4473e974522d644dc39980070da61b5495980791cce00ec01f95670282386a037c04b008e02c4304800f002e001c369870d00de08848e681eb00fe5d140458e8905325c54bac408b800e5d1438686d3044247340f580212ace286430486d5011601e401f81411c3206241b3861d1c45022e399873b226e1e94bac82c7052e39ea03fc0470e1a001c369806f044247340f5828f009628640588609001e005c6f88de10d1a5d646fb878b0c3a1f5c049404b808e02c40078017000e1b4c386807504420a3c025807f1be237846f38de3053203ec30486d1067a0c0ca3f878b0f0a1f5c3d082cb0d1a37dc30e809280ff1c3400386d3044247340f58021051e19ecab3974504ae3a2473d82970c121b4c36886d500fe3a0cba487330e7a1e4c3e687f104ce08dc742861d07ce0fe47478e8b0d1a560c891816b1b16372c2718da880ff1b4c36a83ef22ea4a7c7428e87015a47740a187d700fe3862025c0470e1a001c369800f00ea08848e681eb00420a3c33d95670162182400b86d51d5637947488e7d2e8a012c752976b22ea4a7c75480ad23ba050c3eb8e1b00ff1cf47f4404b80860a7c13091b8808f005c003807f03f644d49708061008e3aac6f28e03252e3a92023c04700fe07ec9708061226a003c00b804b04ae3a2470092971d05012e003801700fe44d402581fb25c2018401d80b10da237c46ea8deb257210b43a3885b0fe237b4ac1861d1bed011e03f9135002e07ec970806100ba00ec058800f000e1b4450c80470096022c6f88dd51bd61a3495c842d1bee216c30e8dec8117022c11f8e0c81171824346808b1d063b541b3861d1d95022e30482d10e661cd43e68741046e4ae4708861d1c15011e0038eab1bca380c752804705a101fe003806f1cce003c73e81ed1bca010400b97451d561b4403a8a190162182436a92b3047a086439987cd226e08eca4d975d238e0ba430e8bd51d4e4ba411b88430dd612e41c7911880df003c03a8a190162182400b80070e1a01fc0458df11bc21a34bad8df70f1601bc30e87d70526024e6f696e3046e49f2045c0b1001e01d450c807f0c12005c003870d2e8a022c744868d1d1e01bc30e82931d0a4acc39987cd23ba08dc74391751d05022e058800f00ea286403f80410c1247a4bad407f8c12003c00b8ddf1cc639cc1b3868d1cde187473c407580ea01fc6ef82571cc501fe12c830680eb001c6f28e6704aa39f2037c0b10c121b4c368806f001e005c0038a1900ea37947338e7d2e8a08f49598b5d0dbe1ccc3ec9137293501d6304868d00ea377c7318e7906ce1874737407581f61b4c3688b5d015e41fc868829b08be06bc1158de1008209ba037c00f002e001c6f88e891d5639ccba28257120e5d6a007c6d30da2003c322406b800e1b4c38681f90175003e00780170da61894035822100de37c46ef861f1bee1a3446a8c6480df1894035800f002e01bc30f86d10da60884304840500ea01fc3468e791dda09640208b5d18823b7429c92e880ff1aec36886bf143209647348e7500fe14bc042c319067901fe36886d5221101d67748ed71ce60a7412c804102a61ccc39d87cd0f4a5b8c16c8edf22ea3832037c6d30c4a01ac110800f0c12005c30f806f00ea3b5a037c04d000e) (q (ReplayFast.packedGroup 6 0x4f04096838300d71b4c3688b90809f003c02584ad002218e4205806b2456037c027406b800e1c340078639280201ac146804b081612b400286bb0d7e14bc18c8ebd05ca04f2027c00f0096128c25684b1002211cc002870f0d761afc125946b006e0704afa852f23ad012e00280110b0a003c34580070da61b5438686ab0c72487c33095e725a650041468021006e01046ef8e731cce39bc7f78e651cd2019c22e829706320c547178e6b0356425c1048737084a0f44bc640418da61b4402740058022161400780070da61b4438680050c720fd435586610082487ca0080731bbd010600283f91be60fd46f880070e1e1b0436886d5008237742ea85b300960e0cbcc80ff0d01012e1fa8007001e1c3435586390c5a0042020c041000a5e441bb8de6808300440db800f000e1c341fa86ab0c721aec36080410666148c19887868083001400386d104865e62002c3f5001e1a2c003870d0d565d1431c83f907de00147688ead1dca010c0258e750082054c131873b1dc21e9412881211d35012e0038ead001e18e4345870d056a30c4745400580de13d4003800f07de1b4c36a81d3000a012c01d8043009a186471082212ace022caaa404b800a01bc27a81d3000e003c1f786392e8a1c3436986d523721ccc3ad804b0442559c15a807100fa5554045805d0c31022e056939080fb003c34580071c3638947d68e188097001400780070e1a1aac33086390022161436986d100960484039c28d009f2d7486880ae8097001403784f500960044717895b0aca3912002c06f09ea0fbc0258073000e5d1402787ed0e6e46e40078005009901ce003800f0e1a46dc355404f800e003cba2868b009e00140388073001e1a2c0038eab1c2a3aa2038c00f0d16001c03840058e1a1c3c22881d3000e1b4c01d8005008618647528ecf1d063b3471c8e21076e116c14c82231cad01a6007868b000e01c40039745001e1a2c034807398623a1c70a8e88809f013403a807300d2013c007868b18623a1a039c007009a003c34580719d4a30c4741406f800e003c38686ab0da601c49cf867b00e5013e003974500ea01e439e87f1001e1a2c0348e1518623a22025c011001e001c38681c10a46012c355833100e1012e00885230382003c003870d095a2dba00ec31706790046008840b0022003c25184ad00de001c36986bb0da21b5435f808b0a52012c03e804f04d2024c31c840117b2007404b80a31d4a3a8c7538eb1075213ec38a8d6e8147019c079825701463a147418e81053602d2051c007280201ac7498e6d1cd602d47374097800e3abc73b82571d1a50040354093801e1a74008407d8022003c34e8eeb01163b64234804b1d9206bc0038ead053601bc07980670022003c3458eed0c720a14049860d00863a2c118940100d60102025c6bf0d76022c2948011001e127425184ad0962012c0378067000e025c34e863901463bac7568ed91dda11b4079829d015238fc28281ad00fa49ba054c70f0d7e0c5c9c7856a81471b5436986d1009e261c134801d07520054051853b19e647d44a4833881471b4436a8aa10abe35b204bc6bf0d76022c294800f0022012c0378093095a001c36886d508022f6400e8ea504ae39b48cf8e8281271004768408b87ea0042040c6d5027d012e008800f00963afc040808b1ca612b42058ebd0b5e0fd475e8ebf0d761afc75b852909f634aa045c00f0022012c04081b3021a12b40f34081893a12b40038385021a0dfc0df870f0d761b5435f81e1286a0604978840b07ea14a2025c6bb0d7e012c040852c80970044007804b001e004436886d50eda3af2037c011001e1aec35f806f011637cc296804a8117004400786d10daa1db4037808180220fcca97406f802201bc03fc40b1be501be003800f0da21b54386804b09ea074c6eb811b2cea4ec414984ad1fc9012e36886d5095a0902008c07f1bce01fc037804b1bb200446f985171bda01b46f88df508be011c27a86d1010237ac7989165067a0c5c18c808b1bd10206008807f080a37ca03fc06f0022003c003870d0d565d1403f8081000e1b4404983f907de3ab47758ebd1da2117c19e814500860c5c74580971d91024e27a80070d761afc294840501263adc75a8ea10712010c285825904ae39a490f80008127001c368833d062e0c640498ecb1d4a3b4c7618e8308ba0a6c0d7825704e5024e003804301263b6c7538ec51d0a117c04bc1af0536095c11840938086019c003845d1e620e248b2850b0126022c75782571d19024e0038e8104ae3a8a045c007035e086c0ee829b1cf90206003974509ea1b447728ee71d76145c76b8469080a0cf47678317063249bc7638e8922ca086a03fc6bb0d7e14ca037c04b00221c3c35f806f1c7e5a342b5406f800e01bcba28067001e012c345870f0da21b542ac85ab0ba201fc71a8e331c7a39041a0845f06ee124c71b87e90536020203fc00f000e18e438686ab0da6527c01995672bce01ce03a81a480df003c003804b00221a2c36886d51bca37c46fa8dd91be6011c22f83f91bda01b42ac968d1bce16ac6ed88ab092606a46f487e9053607ca034c00f0d16001c7558de504c63aa2025c1470d761afc2998011001e001c38686ab0cc21b4c025820d0442487c034806f0da21b4c6cd870f0d7e3694b6e93a280df1b440a38661000e) (ReplayFast.packedGroup 6 0x7a40dd8c1480974d642bf840b0096436c16b864480974d64205804b0886537a025c57f019642dc3224049a54600141de9273283647bc2618049074217bc511804b17022bca025c2ef03350126002857f246e584c4038644808f00148724043859a1c02020c0050e2500fe0948b5280730014bbd401f800a195ca0e401d85062a8200bc35b0f7a0752009c53d045d00462bc813b2c55003e0029088800f0c0c05540058022001c386870f000a1b5410b800f0d56485400b80130a6a1b4c35e86bb0da20ff43228631227250141498134802f001435e801107fa1aec36886d3000e1c3420786ab0c8a18c489c8039002614d4387921508ae0a4c51180eb114a0c6409e40138022001c38680131e8e0012009c0130022001436986bd0d761b4420883fd0c8a18c40428ebc8027004400280070e1a3d1c008803f1dda001c756829d1c7e001436986bd0d761b4438683fd0812103c76c8ed11dca1a3407d86451432182431882a1227206ac73a801f042a0a346324011800a1b4c386801100a6088497081fb1e2d00460028411002e00740e984f5025e004c00886d10daa27fc12080050da2485496b8340803b004c00280070da61b443868e7516ba48541494017800a1c3c36a82170e1a001c00b829300261b4c368820e802700440028013020a001c38786d30da21c3408f921500aa0d0484288a480271984009858521a20074500403f88220012009c013003b1b54002870f00f5005e90a8004802700142078005082202040098661000e005c00e803f1d5a39747758ee501f6117c4e988df16c203dc882403f8daa136cba98014803b020471380050d761b4436a86bf04820ff429440178daa0074ba980150072005c71040398812001200ec00508123b42009c0050e1e174420685ce8023004400286bb0da21b5435f83fd08223af412084f50a5e05a408d95dc8023003c33080050e1e1b441fe84110baa17342c2808d000a041475e86bb0daa1afc86891af22fe03148fe400f881e001601c8013000a003c00386bb0da21c3435f80110d56102c297801d000e379c75086bb0026001435f800f000e1c34355840b0a5e00e427a804b00fa3b0404580008023004401c800f0c7218b201cc039002602cc0074039801e004c01f80050d7a1aec02586390022001c38786d30d821b44386804106664d8c0e0851302b2010c95884a30d860f041d986ab007212049179175024218641054043800e0e0c00980110a26070400784f5007e012c34580070e1e1b4c36a870d00861aac23984b10802013c917921d2bea0a5433d95cd00ea013403093eb0231010e01f80050022003c38784810d3a24bc91740418d8200fc1a680070da2090c03540138d8201040078013095a004402586bb24560704199806e808300440078013095a11cc0964013807e1c3c35f856f001e001c38686ab0c720044316803f001e001c38686ab000a012c31c81210a96105433080110da6004c02080430b86104c1d1917507820a3c30c8075170e4d345c540138022003c003870d0d56120402585850d761b0436893c116de0e0c0e083330672004a021c00707062942020c011001e001c38686ab000a012c240803f0e1e1b4c36886d50d7e0d142118413006a19ec9f7967700ea09ec576403f8022159402580070082010c01f8075009a011cba280790e7a1fc40344047801e010c01f804d009601d40208011012200143458007096202f434e829527d6047201fc00f007e010400881bd00961a2c00386d3226a186401d805d008e12b4205922b09ea01846188e8b03a63862023c011001e001c38686ab09023dda021c03f001e18e400880070e1a010a020c03f001e18e400880070e1a0104021c40100861aaa020c00f000a012c31c8def002237ac0208075025637dc021c481242d010600780051bda001c6f286d30da244d46ea861901da012496c842b00ba1d0c42d8dd70f8e37c446e807e807f00440078005009618e434580070e1e1b4c360870d0d7e01c4330862d069600fc6f28ded1bc237bc6f4806d0532118c020869d0442559c0218df1051e3d046f58047030a109c16e8ddc808300442c280070e1a377c146804080c3001c0a78eac807f00fc0078639002201c431680430d82012c03a80070e1a0a3493a40438d820d2c003870f0da61b5435f80610cf60884ab38619253e02b47a0403f80ce1b040078005009618e400880710c5a0d2c0de868b000e00fc0219745082601cc0498e851d063a247408e8708ba0a6c213820903560dbc7184093801e1a2c6184073800a104c007804b0c720044038862d0d16001c7558ea71d4a3a8c7488ea91cfa117414f8427041206ac1b78e328087003c34e8070807f00fc021803d1c4251ec7044071802206f4048800f0096001c38686ab096202f415f800f000e1c3435584ad0022102c02580050d761afc91584f50a5e01c403e80731d223a7c73d808b88d6184a039c00f000e1c343558401009601cc7668ea91dc63a1c12b96f880fb001476c818b234e3ada039c00f000e1c34355840100960e344a287cf0fae1f6c39e886f1d623b5474780430c5501c602580051bda37bc6f18df705c2191c9f8404f8e1e024404a80d3245d012e027800f0096001435d86bf00de01c431c824d006620ea038c40b009501be00784ad002211cc00386c10f6e)))) (q (q (ReplayFast.packedGroup 6 0xd641ab80fb090e077203cc15110be1fd429e84dd00d2260413e406990ca1cbc18e822f0cd2276a009cdcf1aca36d44e4801280cf054443288332caa019c034853d0e020bf403594f3158501ae25b809080d336dc2178fc11965019e0a8885d20fa019c0348997218e32da034cdb92c72161406e406782a2217483e88650e5e0174033963907c616149898aa080cf14f40a88867103a219439789cd0556359a02ec997218e03248da4055932e431c58c404f82a22194419804e803f012c00681a5014a007c94c8b03160a265ca054051801a01440528af880a300340a888650e5e20cc00a804b000e069431f89b700aa014424a805d063a361c7e08d8280bb352c7e08d4c80a306940258055136e0544432883300a101566518c9d193e265c6504051969a3f045a5404f809606944fc89fb140246444f5404b800e18d400b804f2706012c00f86fb04be1e52027c04b165a001c00f804b16522c9c4cb86351649012e00b85b90031011e31a8006808b33c467a89b70d1e0c745d9899719c5005e00b801f8c7e001a00bc007002e007c9a4863516822cec4cb8b38803f001c2dd808710ba41f442f883719b218d41778082802f05e4006c007001a018c300806a801b1354003400980124c8400340098ae6001c8bc800d002e001c03180470c7e18d40049298802f00340038063098650ac302805c801b001c0319609098615cc1e192f509e1001e0038017008a2bfa003c007002e01145b44007802e001c0228b64800f005c022800d16ce43f442e907d10ca1cbc36c8017034a1becb1c96312c6e19949ae82c50586117c0d7801f06b60c0c4648006803f01143dd88e3018d0036006801700a1003600f8017008a013c0068055166e013c02596aa80ab013c2dd84ad00964c3c85e931080a30114591401f80ce005c0228b58802f005c03485b9008a340c00f801700d201440228d0501022962028c0510b720152034c069002e1bec03c8051114a128419e9577100a4ca203cc0450bda011403c801f002e01a46d68d031b8e02141aa8c7900f61b346e08991264d021687e885d20fa011487a8b730b0a4c4c6cb407980d243f442e907d003e019c03c407b82ee030463c888902fe0d3c36686c70d96392412493270e9e5cdc0a693c120a2308a03cc6d9008a1bec6d7925326ba16141aa8c4919f501a600b804500f201440348db280f301146344069808a02146e44067808a021202ac0451829005e0228d3b0db2007c2dd808710ba41f4432872f060601140d28d3712e234e4b18963726ba58e416181af002d007e00f857d009e015402288a51851007e00f80450bd9011e2bb817707be4932022c045098606ec03c808710be208c0228047012a09ec04b8139026e01a4a4b83a328ba536c0334069808a01a402b8047012a09ec04b807b026e474ca1581f080f701ec03c8215173d025e03d8045008e025413d8079010e217c4119711074651743ae4095841a01ee043885f104617ec1d18045283e01e418d90cf167501e6043885f1046011402380a1041a17ec1d180792e2204bc18d4079810e217c411804701420834022941f0be62c9c03d938280cf335c03c8d3c808b06ec0238067010e011404a809710c2332c1778d171a3229e436c82da812b0114043885f0fea208c04a818f05fe0f3a04ac0470142011c043885f10460834a0f8ce50b722d1a022c045008e019c6a78cdf1aa61b64043886105de0b6c6a64045812a01142dc8114808b021c432872f00ce33c437d8069012a3334028804519ea598c6774095808e021c42f882304f60834a0f8b4c80cf021c42f882300ce083404a804701460f3c043885f1046507c68b40a3812a021c42f882300ce0834a0f8d2280cf01a4023827b00ce011c04a80a30db217cc08a8ba3012e48842ed8d168147045468d8097810e120c42f4095808e028404a808710be08344119375010e217c411820d283e18e46c04095841a011c043885f2d6a0ea44118818808f011c0344093a8120352034c0950126288c094808710be208ca0f820d01421954053806915e5024e5118129010e217483e885f106e208c1818093012a176ca0f820d0142581436c86650e62159c9ae89cb0b0a06bc0fb84150d7212dcb944095944604a458185b91831024e5118129010e217c41188d5283e31ca028c57d0126485497b92d72516014431740938126461404b81c922da505405184730129028e04b859d0145025625780948147076c0498111230a50540c0809303923ec204bc093039246148b694152aee12bc24d809583020cf2049c2d5059e15f40ed8041050e0654a0a817106a622ec2b19576812315dc0bb9327133603048d482770e39012e32b85bf0096137a045c54f0045021605c8abe8103021c42e907d10ca1cbc1818d091296199436c96372c62434438c858d0536005a03fcf15034901f610387ce80f707ec17b4005800a491a03cc0050b4101d6002839c80e700143e14071800a264a037c00510e101ae0028b4e80d30014a0e4027800a009a033c0050f65018600292ee80bb00147b44055800a2ffa027c00529fd013600290a8809700142e4403f900e00fa024c00510e500fe0258639254601345118b07009618d49ac8551009a14d4024927303761c0c42e907d16b200fc2678b66809b0014bbd93590aa2029402586350092) (q (ReplayFast.packedGroup 6 0x196046806520be489402b813b01d2418404f90d7015a019482f922500ae03a409d9061013e435c8ae80c2813f489402b80d724562e340e08151049e1ff408a809e80cb019455080f30b0e02a2032c67f0b0a061c03281372c5e054c4964137816a1b1c07b86f9026d061e2c2815320c206040c3815d029a11c486b962f143202dc664418787de411cadf905307d201a41fa83fd0cf600ec790905d04c619a40244181849a093c01b927e8277015c9a84083865e0ca4177813a8017002c69c401f8016020a00bc01f002d024e005809282ff002c615417d8c7a005a0bcc00b033905de00592a682e7002c61240138016004a0b8c00b2d3d05be005922882db002cb4d416b801659ba0b4c00b1f4105760058aea82b7002c57e4159801629b20abc00b15e1054e4f1801682a3230400b414f80161d320a6c00b2775052e0058cce8293002c5cf414780162c6a0a2c00b1819050e0058d2c8283002c617413d80163f8206dc00b01b504ee00593b88273002c669413780163372095c00b0e5104a60058ada8247002cacc412180162d0208fc00b2da904760058b32804b002c01241198016308208bc00b291904560058c868227002c59c411180162cd2080d403002d03fe2ab801681ef1bc400b40f58dda005a079c00b1a5d03c60058c8281df002c53540ed80163452075c00b03c903a600582e281bb002c1b840d98016079a06ac00b03c5032e0058a728193002c6a140c7801629c2062c00b1a69030e0058d3e818318dc00b40bf801628ea05ec00b191502ee00582de81731c2400b40b58e16005a059c00b185102c60058d30815f002c64640ad80163512055c00b1a7502a60058d40814f002c66a40a380160452050c00b21e102662a780168077002c00c803b02ee27ba01dc017034a00643208097042a3fe485c822500a600ec02c8f1f10b23d9a04bc00b14dd025600b800b05e600cc378824b065e32249e940398aee59dc01c81928117002c5be4087802e046c2aa95dc80ef002c53c4051806e2474109404f802e002c48e9603279500e601c92a9008e006201cc0170ae6130c2a993610072013c0c186848097002c619404980162efa023c00b0b02004426181772a7e15bc02b804708f24f04025404580162bd2011c00b066d00760058a7126de29b200acb3d0017005c0118709034a005c035800b0032089c0ec8ae90001002e0058017002a022c554400b802e007400a863b0016076c00c8049008a2a6c5458ac711d2190455f401d802a002c0ed8ab4802b005c045800b03b6014454e80170016076c00c801d0c76014403b8045002a2ab40c38641155501de00581db009229fa028c017011618ec043801d0032002c0ed804900ee075c011853500a2161404a40878dc21b8c5504051802e014400c800b011618ec00e81db009201dc0eb80230a6a021c04a905b0dc2199a043c0170c76022c00e8019044e002c0ed8049038a008c29a80870b0e19a40fa8c8e80a3005c31d808b003a006400581db009201dc0eb81c5004614d417486e5012a16142c38aa10aee05dc2b5891b0cd212dc20a805103ea356a04ac1c50b6e4d9c40a835520fa56bc04a866720b5025602e8888803b01140468a97002e18ec00c8227011a190450c801d0972292c1088ac2803b005c0468a190c76022c00e8ca880ef005c2058022801701dc046857700160652022c045002d02467d2906309fa4182046c643002d02260008065296e13f47ce4087954232bc2c38cc2810b02647e740839006322a040c715205d01ee77e8f1d013601e62808aa0800f0004b228007204a3c6a003c07904ae3c8c0038f1c80f3409c003902e80d718ec00b40698c82005a033c57309d5018e00b802315b62cdc5a08b3d167240e4b1788030b5a334202ec05704ed0136261804c80af037c877405589721b8c35c40438ade308c2b54011802e15240218011066e43e2008c0570022160400b854900862bd2008c0570022005c2a4804302f1004660480172c56017c2a480430dee015c260943d00220ed434283ef030614bc8d38919181901462ef95ad2895013e261887d0ade4d842ce963a80970a04a09404786a20d3c0e1938680170e140208101050e002a022c5550045010e27a8116803f3f3c3848fdc800f001c5c74017800e0232009c3472bb1003606182a680135b44126892d2cc1001e00480470026005c60b8017001a004c00384951649005e00680130096001c0d280170c7e12545948055164d005e0a888651066007c60c400d8026012c0068007034a18fc00b401f983e46445fe401782a2219c40e88650e5e2964022853d003e010c4a88016803f32044ac801e80872194397805d00d2339200fc15110ce2074432872f1066005c00f8d0f0556339200fc05d2322344a00bcd0d0556338a009c01f000e013c24a8063043a0834006863f02a2217c3d380510096005c0d28067002657542cf80428027003400b804b00a2001c00f863f02a2013c24a8063041a069410e8067002621743d888650f1e217cb2a82fd026604c403588570bc2178c03c8cc51b7627446e9823321c6022412d825d06b20d5c079823480f3003400b804b00a2001c00f863f02a2013c24a8063041a069410e80670026595417e885f00d6215c2f185e1026204cc432872f00f2357c6588dbd1356087cb148279039e) (ReplayFast.packedGroup 6 0xae001812b2d8606cc0a789b080130234004815b2d863dfa004cf731faa0024014401380165a3400780030036004c00ac1c50be6000c29a804b01de028c8288179056d004e00381c501ee004c52c88b10e5a52ca009c66901de1fcc051400f811a000c00d800b027e035400a8113001e3dcc2058121025200ec40185b10221003e001801b011a00540898a0113ea001c18180a303720472006c4050005002e03481430006006c04680c50156001c1818aab00164d5c43a87f5152206e49b9400981be0384343400780d602fc0d280c7016e002400c4003800601a41108007081e054c006809f011605140048f14801b001c00186a90175001e04f8003011a001c0348013001e0032009c0030115003e2c28788800f00ec0a98069001e000c04680070116000c006c141000602cc001800d100605fa007c08d000602ec0808181001e0fa4881808b07fa3c52007c47f08fa05340348003001a088409a8166800f000c110810100ca16b45c280ad1fed000e0a981010006001c0708162800f001c0808003271e003c046802b013e05840b18035024a037c0ab83e9069a1a1c0a4803d014d001e08094c30007003c046809f0056000c0a692510026001c0d2401382ae05ba003c0010202591400f83e9007a01ec55082572279000e001808d013e19fa001c00f013e00ac0808003000e0fa401880690cf6069400c80131e29007e78a80690cf5001e001800f011a00ac00680d101c20574238847d007658bc00380d92b8616b40ac400788fa11c42e985cd0afa04f2001c00f011a00ac000809f0202003401b804f000e58bc001807a800f001c027802b013e007c0078479111201440d24007809e00ac04f801f2c8e003c01680b50d8e0d2c1a6826b000e0394029855d008209fc03f40538ae25c02003c0b50d8e16acb4b81b10ba606942008006805b013c015809f003e000401b800f011a0404032807b000648942d493c1005a06f40d2803900a300f40894003801a000c04e82570101013e015809f003e591c009c08d02ae05740278012800704040068003012203ba027c08d02ba055c067810b021e00ec02785711ac1013e08080650b52018c0ac40138e92013a007c08d013e00ac007815702ba048c083816f0e92004c1fe801f009f0d2c36380b4803f02340008101001a052c0538149011208cc0348585003e04e201bc1011f3623d481b80792075004e90a800f020e02340ae815702de040488e938f224e05940c8802d028d003e009800f002616ac207803b08120ff4034804f242a3d6c822828b0baa445c2e68105117a014401b912700b900de01d802b00020034029827720de3d8424780370fd1014e0158001013e09ac0a480a7027208548de4051829a2d6a01bc17b06b203c2009d215013e00ac000808d00a200dc08083fd00261054029840f009e4114033938f0add019e0808085011a027c33f810100ca3e7c28080ee80a31024207804f242a411402840638b6616b47e940538d8a02d2027c053009e428202ed03b206e3d7c81a91531f35014632e8456809f102405a86c500ce014c034822503f607fc33d808d0126103c04f8101019e033406880fd020a3d3c08c804f145e463c2ea85a900c500ae04f802b00ba054c0478101049a24b4ab18181298a5b3c0108051029202c404d80a91ff502c60a48ff701530854132409b82920404006809b014e052c334867309ee01a468294c91989026e08080d71f4900ae02e815301365b440be802b29cd026e1569569018205a202ec153013e0da201bca19017a08cc061400d801a027c02481532ad2000401b80a8801b027c00680a8806f08cc057400d80920174046809b0572038c0a9800d205a09341018037280204041a583e92d9e44f40a5400d81360ae40718153049a00dc10182bb280202bc1a5810107d25b3c034800d081e00ec058904f1f4a418406bc501029502c63468d12801b5b3cab1809b05760124a1281551f7200340a584f92991026e058804900bb00041198153015d00f6000809d01361834a564013810a01b404f808d00ca035c074805d27e647dc9f3905501ea30d475989b9053a039c084810d1ed63c8c076803d23721ccc3c981f304ea067c0c6903d1f46004c06e832320423cf4000405d80ca023404f808501ae03a401d80fb08ba03ac0798001053203d4912813b20ae017423c80ed0b520c9c0e08fa481eb19fc83140f381e6015c15d906281e7027c05840eb80ca023404f808501ae03a404f803b011a1a34061809f007603ec22e80eb01da1834000809f02e202c2076c0651fa63f4402b84790aca04b42d48fb31f9a07040a88f89049e1404435800081d70234346809f00ca16cc21740e9a05240bc23c922527e6017409d812d0b5200ec7e590312046070415483271f31035e042806509f603ba058c153049d021604f808d204e02c401d93f323ee4f9c82692cb209e26e414e808520923acc61a8f6301ce042408689dd1e3a3f3c01e81a323721cdc0ee4085811a027c9f9904d00ca02142d7816b1f9d021604680ed23ee4b2c827829d08ca02349f3840f08023c74820842b1ec6040c04281a303523f3c7db818501d50216046816b010902c6813808d01621a34827806b0cfd02c603280b10b6616b47e7904d022e4f02058c08d016102b627d817280cb019404fc0f50169))) (q (q (ReplayFast.packedGroup 4 0x2e0c195de801300041818022800f008c0004003800202e42094001800603fc03580030132001c07b800b0be60004ab3884f05de0062000c009001600041388fc28003002c000800d04e23e3a006c003001602340068001081600ec07c841107f23bfc0cf81a5042a3fdc7fa8f0708ba188cba492d50a0a1ccc03b8ffd03e604ec33c8ffe8013001c07b81710002020c06a824b28020bc4196875702d9000600380f7011a00040048171023e527c0d98033004e053c2fe8a1904963c52004c0012d1a003c00380f7011a000c00585f314321044009815f01a606fc0ab800900e63c5400a806103210026009815f01be002400380032d1a003c2058001011a002c9fa9401133e00e452c88d50d69005600380f7003e3c5419580591261004e00380f7001617cc09380708013001c0018013001d00060078003000e0024000801380ae46b495094b301290006b46800f001200040ba803902fd00260078003014205d4a4f4001ad1a001c07b800b0be6002400081b300dd0006046867f0016003c09781910002000c00d8fd5002a069400e80ee8003000c1fc808d003614d43308669002a005c009860d02ae05745fc80008027000c407840b0075002604680030036004c00486610cd200ac7b9937b0052021c08d804901be055c9d8824b0641) (ReplayFast.packedGroup 3 0x1b4116807d07ad000600c800724f6000c022800f0ae6001427983c509da22d4005800700d6006400092c68017003402640058006002c0068069078a01ac00240038032002c2b980030d0a4aa402380a48017003c9a9400380d6003c2b9800d0022002c27584f30d9a13148c68015000601d408b83e8802b003c2b9800b09d6131426386c909e60034046803f00d2006408680db002a0084017805b0cbe4aa40cc4015801e15cc00584f3021a036c27586cd003200540bb834c802b00640128b70802719cc334808d0191002e005934680030c44000400f81720002005c3b509ce017c01f85730016010a006c0f7000d)) (q (ReplayFast.packedGroup 2 0xc0d2821505de17a40654003834a08549ba8823104200140988133034a00242ec82fd015e0154370800309761ae2002c1a5042a0c6c2ec959b104220a441587fb0f5e0c0435b84e1074e0eb403b8875105e1b8400987170c1e001400184b926e1001617684bd0d71000e43a882f00261c5c307861108d2) (ReplayFast.packedGroup 0 0x100d6031a000c069012e000405180770032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41839 : (runProg 6 (evenMask 217) (s41839,get4 s41839 0) p41839).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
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
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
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
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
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
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h64 h76 h84 h90 h100 h109 h116 h117 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u29 := (R u62 (R u30 (R u26 Z1507 26) 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s41839 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3722,Z7561,(R u1 Z3 1)⟩,⟨(R u65 Z849 65),(R (R (R (R Z4750 u12 12) u14 14) u76 76) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z5216 u22 22),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u116 Z2599 116),Z6050,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R (R Z166 u12 12) u36 36),(R (R (R Z3974 u12 12) u14 14) u76 76),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1112,(R (R Z4853 u12 12) u76 76),Z1112,Z1112⟩,⟨(R u71 Z2023 71),(R Z5428 u29 29),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6414,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4139 u32 32) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z4932 u14 14) u22 22),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2198,(R (R Z5571 u29 29) u127 127),Z2198,Z2198⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6779,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z646,(R Z4537 u117 117),Z646,Z646⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5063 u22 22) u84 84),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u126 Z2393 126),(R Z5779 u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3498,Z7155,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3775,(R Z7649 u28 28),(R u65 Z22 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R (R Z4770 u12 12) u22 22) u29 29) u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u109 Z1908 109),(R (R Z5236 u22 22) u32 32),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u116 Z2647 116),Z6138,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z285,(R (R Z4006 u12 12) u76 76),Z285,Z285⟩,⟨(R u7 Z1143 7),(R (R Z4871 u12 12) u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2067 100),Z5470,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2914,(R Z6494 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4239 u22 22) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1381,(R (R Z4972 u14 14) u29 29),Z1381,Z1381⟩,⟨Z2232,(R Z5612 u32 32),Z2232,Z2232⟩,⟨Z3318,(R Z6844 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z713 7),Z4616,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1706,(R (R Z5104 u29 29) u84 84),Z1706,Z1706⟩,⟨Z2432,Z5808,Z2432,Z2432⟩,⟨Z3547,(R Z7253 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3821,(R Z7741 u28 28),(R u1 Z38 1)⟩,⟨Z943,(R (R Z4804 u12 12) u76 76),Z943,Z943⟩,⟨Z1959,(R Z5271 u22 22),Z1959,Z1959⟩,⟨(R u116 (R u100 Z2706 100) 116),Z6222,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4042 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1182,(R (R (R Z4894 u12 12) u76 76) u117 117),Z1182,Z1182⟩,⟨(R u121 Z2112 121),Z5500,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2953 121),(R Z6566 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4366 u127 127),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z4990 u14 14) u32 32) u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2266 u12 12) u36 36),(R (R Z5646 u32 32) u127 127),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3373,Z6893,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z749 71),Z4686,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1751 100),(R Z5139 u84 84),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2485,(R Z5853 u117 117),Z2485,Z2485⟩,⟨Z3620,Z7400,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,(R Z7765 u28 28),(R u65 Z71 65)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R (R Z4823 u12 12) u29 29) u76 76),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R u7 Z1987 7),(R Z5298 u22 22),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2825,Z6346,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z331 71),(R Z4094 u14 14),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1231 u84 84),(R (R Z4912 u14 14) u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5536 u29 29),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3029 57),Z6658,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4418 u29 29) u127 127),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1581,(R (R Z5041 u14 14) u127 127),Z1581,Z1581⟩,⟨(R u109 Z2332 109),Z5736,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3427,(R Z6993 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z806 u76 76),Z4723,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u100 Z1792 100),(R (R Z5164 u84 84) u127 127),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u57 Z2521 57),Z5978,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3670,Z7494,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3750,Z7584,(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R (R (R (R Z4755 u12 12) u32 32) u76 76) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z5220 u22 22),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨Z2613,Z6070,Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z3978 u12 12) u76 76) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1121,(R (R Z4857 u12 12) u76 76),Z1121,Z1121⟩,⟨Z2044,(R (R Z5439 u32 32) u117 117),Z2044,Z2044⟩,⟨(R (R Z2877 u117 117) u127 127),Z6430,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4162 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1363 u28 28),(R (R (R Z4936 u14 14) u22 22) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2212,(R (R Z5576 u29 29) u127 127),Z2212,Z2212⟩,⟨(R u116 Z3117 116),Z6799,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z683,Z4561,Z683,Z683⟩,⟨(R u1 Z1663 1),(R (R Z5068 u22 22) u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2408,(R (R Z5785 u117 117) u127 127),Z2408,Z2408⟩,⟨Z3505,(R Z7192 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3782,(R Z7691 u28 28),(R u65 Z26 65)⟩,⟨Z917,(R (R (R Z4775 u12 12) u22 22) u76 76),Z917,Z917⟩,⟨Z1928,(R (R Z5241 u22 22) u32 32),Z1928,Z1928⟩,⟨Z2655,Z6158,Z2655,Z2655⟩⟩,⟨⟨Z291,(R (R Z4013 u12 12) u76 76),Z291,Z291⟩,⟨(R u7 Z1149 7),(R (R (R Z4875 u12 12) u76 76) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2071,Z5478,Z2071,Z2071⟩,⟨(R u116 Z2923 116),Z6510,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4250 u22 22) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1388,(R (R Z4976 u14 14) u29 29),Z1388,Z1388⟩,⟨Z2236,(R (R Z5616 u32 32) u127 127),Z2236,Z2236⟩,⟨Z3323,Z6874,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z720 7),Z4654,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1729,(R (R Z5109 u29 29) u84 84),Z1729,Z1729⟩,⟨(R Z2452 u127 127),Z5814,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3566,Z7268,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3826,(R Z7748 u28 28),(R u1 Z42 1)⟩,⟨(R Z964 u84 84),(R (R (R Z4809 u12 12) u76 76) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1965,(R Z5275 u22 22),Z1965,Z1965⟩,⟨Z2738,(R Z6254 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4051 u14 14) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1205 u22 22),(R (R (R Z4898 u12 12) u76 76) u117 117),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5507 u127 127),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z2961 121),Z6586,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z506,(R Z4394 u29 29),Z506,Z506⟩,⟨Z1490,(R Z5014 u14 14),Z1490,Z1490⟩,⟨Z2271,Z5710,Z2271,Z2271⟩,⟨Z3382,Z6897,Z3382,Z3382⟩⟩,⟨⟨(R (R Z780 u12 12) u14 14),(R Z4693 u117 117),(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨Z1755,(R (R Z5147 u84 84) u127 127),Z1755,Z1755⟩,⟨Z2495,(R (R Z5859 u117 117) u127 127),Z2495,Z2495⟩,⟨Z3639,Z7418,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3864,Z7808,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1050,(R (R (R Z4828 u12 12) u32 32) u76 76),Z1050,Z1050⟩,⟨(R u7 Z1995 7),(R (R Z5302 u22 22) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2830,(R Z6362 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z335 7),(R Z4102 u14 14),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R (R Z4917 u14 14) u84 84) u117 117),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2177,(R Z5542 u29 29),Z2177,Z2177⟩,⟨(R u57 Z3033 57),Z6686,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z4431 u32 32),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1590,(R (R Z5046 u14 14) u127 127),Z1590,Z1590⟩,⟨(R (R u109 Z2342 109) u125 125),(R (R Z5749 u117 117) u127 127),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3443,(R Z6997 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R Z810 u76 76),(R (R (R (R Z4734 u12 12) u14 14) u22 22) u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1817,(R (R Z5177 u84 84) u127 127),Z1817,Z1817⟩,⟨(R u121 Z2541 121),Z5994,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3689,(R Z7512 u28 28),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3756,(R Z7591 u28 28),(R u1 Z14 1)⟩,⟨Z868,(R (R (R Z4761 u12 12) u76 76) u84 84),Z868,Z868⟩,⟨(R u116 (R u100 Z1864 100) 116),(R (R Z5225 u22 22) u29 29),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R Z2635 u52 52),Z6098,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z3990 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1127 u94 94),(R (R Z4862 u12 12) u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2053 u36 36),Z5457,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6450,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z386,(R Z4183 u84 84),Z386,Z386⟩,⟨Z1369,(R Z4960 u14 14),Z1369,Z1369⟩,⟨Z2221,(R (R Z5582 u29 29) u117 117),Z2221,Z2221⟩,⟨(R u126 Z3207 126),Z6814,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z699 u94 94),Z4584,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1689 65),(R (R (R Z5072 u22 22) u84 84) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2420,Z5797,Z2420,Z2420⟩,⟨Z3515,Z7216,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3787,(R Z7696 u28 28),(R u65 Z30 65)⟩,⟨Z924,(R (R (R (R Z4780 u12 12) u22 22) u76 76) u117 117),Z924,Z924⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5245 u22 22) u32 32),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2665,Z6182,Z2665,Z2665⟩⟩,⟨⟨Z295,(R (R Z4030 u12 12) u76 76),Z295,Z295⟩,⟨(R u71 Z1165 71),(R (R Z4886 u12 12) u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u100 Z2075 100),(R Z5490 u117 117),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u57 Z2941 57),Z6530,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u26 Z450 26),Z4334,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1392,(R (R Z4981 u14 14) u32 32),Z1392,Z1392⟩,⟨Z2240,(R Z5635 u32 32),Z2240,Z2240⟩,⟨Z3341,Z6885,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z733 71),Z4662,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1735 u36 36),(R (R (R Z5114 u29 29) u84 84) u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2463,Z5841,Z2463,Z2463⟩,⟨Z3572,Z7287,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R Z7754 u28 28),(R u65 Z63 65)⟩,⟨Z969,(R (R (R (R Z4813 u12 12) u29 29) u32 32) u76 76),Z969,Z969⟩,⟨Z1971,(R (R Z5281 u22 22) u117 117),Z1971,Z1971⟩,⟨(R (R Z2744 u54 54) u61 61),Z6306,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4066 u14 14) u29 29),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1212,(R (R (R Z4902 u12 12) u76 76) u127 127),Z1212,Z1212⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z5514 u29 29) u32 32),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6614,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4401 u29 29),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5020 u14 14) u127 127),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u100 Z2279 100),Z5715,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3388,Z6926,Z3388,Z3388⟩⟩,⟨⟨Z787,(R Z4709 u117 117),Z787,Z787⟩,⟨Z1763,(R (R Z5153 u84 84) u117 117),Z1763,Z1763⟩,⟨(R Z2504 u128 128),(R Z5868 u127 127),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3645,(R Z7447 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3880,Z7823,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1070,(R (R (R Z4833 u12 12) u32 32) u76 76),Z1070,Z1070⟩,⟨(R u71 Z2010 71),(R (R Z5306 u22 22) u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2834,Z6378,Z2834,Z2834⟩⟩,⟨⟨(R u7 Z339 7),(R Z4114 u14 14),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1276 121),(R (R Z4922 u14 14) u22 22),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2187,(R Z5548 u29 29),Z2187,Z2187⟩,⟨(R u121 Z3048 121),Z6713,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u109 Z629 109),(R Z4445 u32 32),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R Z1604 u127 127),(R (R Z5051 u14 14) u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z5768,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3449,Z7050,Z3449,Z3449⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4740 u12 12) u14 14) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1848 100),(R Z5184 u84 84),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2556 u117 117),Z6010,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3696,Z7518,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3760,(R Z7596 u28 28),(R u1 Z18 1)⟩,⟨(R Z887 u22 22),(R (R (R Z4765 u12 12) u76 76) u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1894,(R (R (R Z5231 u22 22) u29 29) u117 117),Z1894,Z1894⟩,⟨(R u116 Z2643 116),Z6118,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R (R (R Z3995 u12 12) u29 29) u76 76),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u7 Z1135 7),(R (R Z4866 u12 12) u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2059,Z5466,Z2059,Z2059⟩,⟨Z2907,Z6470,Z2907,Z2907⟩⟩,⟨⟨(R u1 Z398 1),(R Z4211 u22 22),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1375,(R (R Z4965 u14 14) u127 127),Z1375,Z1375⟩,⟨Z2225,(R Z5605 u32 32),Z2225,Z2225⟩,⟨(R (R Z3233 u61 61) u64 64),Z6835,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z704 u94 94),Z4596,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1698 65),(R Z5097 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2426,Z5804,Z2426,Z2426⟩,⟨Z3524,(R Z7238 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3805,(R Z7736 u28 28),(R u65 Z34 65)⟩,⟨Z938,(R (R (R Z4799 u12 12) u29 29) u76 76),Z938,Z938⟩,⟨Z1953,(R Z5266 u22 22),Z1953,Z1953⟩,⟨(R u116 (R u100 Z2698 100) 116),Z6202,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4036 u12 12) u76 76) u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1172 71),(R (R (R Z4890 u12 12) u76 76) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2086 57),Z5494,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6546 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z484,Z4350,Z484,Z484⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z4986 u14 14) u32 32),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2245,(R Z5640 u32 32),Z2245,Z2245⟩,⟨Z3355,Z6889,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z742 71),(R Z4670 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1743,(R (R Z5120 u32 32) u84 84),Z1743,Z1743⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5846 u127 127),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3609,(R Z7358 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3837,(R Z7759 u28 28),(R u65 Z67 65)⟩,⟨Z982,(R (R (R Z4819 u12 12) u29 29) u76 76),Z982,Z982⟩,⟨Z1977,(R (R Z5294 u22 22) u117 117),Z1977,Z1977⟩,⟨(R u126 Z2815 126),Z6322,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4078 u14 14),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1224,(R (R (R Z4907 u14 14) u29 29) u84 84),Z1224,Z1224⟩,⟨Z2145,(R (R Z5518 u29 29) u32 32),Z2145,Z2145⟩,⟨(R u57 Z3019 57),Z6638,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z535,(R Z4409 u29 29),Z535,Z535⟩,⟨Z1572,(R Z5036 u14 14),Z1572,Z1572⟩,⟨(R Z2291 u76 76),Z5720,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3415,(R Z6961 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z799,(R Z4715 u117 117),Z799,Z799⟩,⟨(R Z1788 u36 36),(R Z5158 u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u57 Z2509 57),Z5962,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3661,Z7464,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3884,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1105,(R (R (R (R Z4837 u12 12) u32 32) u76 76) u127 127),Z1105,Z1105⟩,⟨(R u71 Z2018 71),(R Z5310 u22 22),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2843,Z6398,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4123 u22 22) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1282 u90 90),(R (R Z4927 u14 14) u22 22),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2193,(R Z5557 u29 29),Z2193,Z2193⟩,⟨(R Z3069 u127 127),Z6751,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z637,(R Z4463 u32 32),Z637,Z637⟩,⟨Z1640,(R (R Z5058 u22 22) u84 84),Z1640,Z1640⟩,⟨(R u126 Z2386 126),Z5772,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3472,(R Z7097 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4746 u12 12) u14 14) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R (R Z5191 u84 84) u127 127),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6030,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3712,(R Z7526 u28 28),Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3725,(R Z7568 u28 28),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R (R (R (R Z4751 u12 12) u22 22) u76 76) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1857 100),(R Z5217 u22 22),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u116 Z2602 116),Z6058,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z3975 u12 12) u14 14) u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1114,(R (R Z4854 u12 12) u76 76),Z1114,Z1114⟩,⟨Z2024,(R Z5432 u32 32),Z2024,Z2024⟩,⟨(R Z2874 u117 117),Z6418,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4145 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1341,(R (R (R Z4933 u14 14) u22 22) u117 117),Z1341,Z1341⟩,⟨Z2204,(R (R Z5573 u29 29) u117 117),Z2204,Z2204⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6780,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z679,(R Z4539 u117 117),Z679,Z679⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5064 u22 22) u84 84),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u126 Z2394 126),Z5780,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3500,Z7158,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3776,(R Z7688 u28 28),(R u65 Z23 65)⟩,⟨(R Z913 u84 84),(R (R (R (R Z4771 u12 12) u22 22) u32 32) u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1920 u117 117),(R (R Z5237 u22 22) u32 32),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u116 Z2648 116),Z6142,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z287,(R (R Z4009 u12 12) u76 76),Z287,Z287⟩,⟨(R u7 Z1145 7),(R (R (R Z4872 u12 12) u76 76) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2068 100),(R Z5472 u127 127),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u116 Z2916 116),Z6498,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4246 u22 22),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1384,(R (R Z4973 u14 14) u29 29),Z1384,Z1384⟩,⟨Z2233,(R (R Z5613 u32 32) u117 117),Z2233,Z2233⟩,⟨Z3319,(R Z6845 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z714 7),(R Z4618 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1712,(R (R Z5105 u29 29) u84 84),Z1712,Z1712⟩,⟨Z2434,(R Z5810 u127 127),Z2434,Z2434⟩,⟨Z3548,(R Z7254 u28 28),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R Z7742 u28 28),(R u1 Z39 1)⟩,⟨Z954,(R (R Z4806 u12 12) u76 76),Z954,Z954⟩,⟨Z1960,(R Z5272 u22 22),Z1960,Z1960⟩,⟨(R u116 (R u100 Z2709 100) 116),Z6230,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4044 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1189,(R (R Z4895 u12 12) u76 76),Z1189,Z1189⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z5502 u127 127),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u121 Z2955 121),Z6570,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4371 u29 29) u32 32),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1484,(R Z5006 u14 14),Z1484,Z1484⟩,⟨(R (R Z2267 u12 12) u36 36),(R (R Z5647 u32 32) u117 117),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3375,Z6894,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z751 71),Z4687,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1752 100),(R Z5143 u84 84),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2487,Z5854,Z2487,Z2487⟩,⟨Z3632,(R Z7401 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z87,Z3861,(R Z7767 u28 28),Z87⟩,⟨(R Z1046 u22 22),(R (R (R Z4824 u12 12) u29 29) u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u7 Z1990 7),(R (R Z5299 u22 22) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2826,Z6350,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z332 71),(R Z4097 u14 14),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1233 u84 84),(R (R Z4914 u14 14) u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5537 u29 29),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3030 57),Z6670,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4419 u29 29) u127 127),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1582,(R Z5042 u14 14),Z1582,Z1582⟩,⟨(R u109 Z2334 109),(R Z5737 u127 127),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3428,(R Z6994 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R Z807 u76 76),(R Z4730 u127 127),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u100 Z1794 100),(R Z5173 u84 84),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u57 Z2522 57),Z5982,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3671,Z7497,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3752,(R Z7588 u28 28),(R u1 Z9 1)⟩,⟨Z859,(R (R (R Z4757 u12 12) u76 76) u84 84),Z859,Z859⟩,⟨(R u116 (R u100 Z1861 100) 116),(R (R Z5221 u22 22) u127 127),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨Z2625,Z6074,Z2625,Z2625⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z3979 u12 12) u76 76) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1123 u94 94),(R (R (R Z4858 u12 12) u76 76) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2046,(R Z5440 u32 32),Z2046,Z2046⟩,⟨Z2878,Z6434,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z368 71),(R Z4163 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1364 u28 28),(R Z4955 u14 14),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2217,(R (R Z5577 u29 29) u117 117),Z2217,Z2217⟩,⟨(R Z3120 u128 128),Z6802,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z689,Z4563,Z689,Z689⟩,⟨(R u1 Z1666 1),(R (R (R Z5069 u22 22) u84 84) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2409,Z5786,Z2409,Z2409⟩,⟨Z3506,Z7202,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3783,(R Z7692 u28 28),(R u65 Z27 65)⟩,⟨Z919,(R (R (R Z4777 u12 12) u22 22) u76 76),Z919,Z919⟩,⟨Z1931,(R (R Z5242 u22 22) u32 32),Z1931,Z1931⟩,⟨Z2656,Z6166,Z2656,Z2656⟩⟩,⟨⟨Z292,(R (R Z4014 u12 12) u76 76),Z292,Z292⟩,⟨(R u71 Z1158 71),(R (R Z4883 u12 12) u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2072,(R Z5480 u127 127),Z2072,Z2072⟩,⟨(R Z2928 u128 128),Z6514,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4251 u22 22) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1389,(R (R Z4977 u14 14) u29 29),Z1389,Z1389⟩,⟨Z2237,(R Z5618 u32 32),Z2237,Z2237⟩,⟨Z3326,Z6878,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z722 7),(R Z4657 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1731,(R (R Z5110 u29 29) u84 84),Z1731,Z1731⟩,⟨Z2454,Z5838,Z2454,Z2454⟩,⟨Z3568,Z7269,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3827,(R Z7750 u28 28),(R u1 Z44 1)⟩,⟨(R Z966 u84 84),(R (R Z4810 u12 12) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1966,(R (R Z5276 u22 22) u127 127),Z1966,Z1966⟩,⟨(R (R Z2740 u54 54) u61 61),Z6270,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4055 u14 14) u22 22),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1206 u22 22) u32 32),(R (R (R Z4899 u12 12) u76 76) u117 117),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨(R u121 Z2123 121),(R (R Z5510 u29 29) u32 32),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2962 121),Z6602,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z512,(R Z4397 u29 29),Z512,Z512⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5016 u14 14),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u100 Z2273 100),Z5712,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3384,Z6898,Z3384,Z3384⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R Z4694 u117 117),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨Z1756,(R Z5148 u84 84),Z1756,Z1756⟩,⟨Z2498,Z5860,Z2498,Z2498⟩,⟨Z3641,(R Z7434 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3866,Z7809,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1051,(R (R (R Z4829 u12 12) u32 32) u76 76),Z1051,Z1051⟩,⟨(R u7 Z1996 7),(R (R Z5303 u22 22) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2831,Z6366,Z2831,Z2831⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4106 u14 14) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z4918 u14 14) u84 84),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2183,(R Z5544 u29 29),Z2183,Z2183⟩,⟨(R u57 Z3034 57),Z6690,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R Z4435 u32 32),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1591,(R (R Z5047 u14 14) u117 117),Z1591,Z1591⟩,⟨(R (R u109 Z2344 109) u125 125),Z5755,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3445,(R Z6998 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z811,(R (R (R Z4736 u12 12) u14 14) u76 76),Z811,Z811⟩,⟨(R u100 Z1845 100),(R Z5178 u84 84),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u121 Z2542 121),Z5998,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3690,Z7513,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3757,(R Z7592 u28 28),(R u1 Z15 1)⟩,⟨(R u26 Z873 26),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u100 Z1866 100),(R (R Z5228 u22 22) u29 29),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R Z2637 u52 52),Z6102,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z3991 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1128 u94 94),(R (R Z4863 u12 12) u76 76),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2055 u36 36),Z5458,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6454 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z387,(R (R Z4186 u84 84) u127 127),Z387,Z387⟩,⟨Z1370,(R Z4961 u14 14),Z1370,Z1370⟩,⟨Z2222,(R (R Z5585 u29 29) u127 127),Z2222,Z2222⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6817,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z701 u94 94),(R Z4586 u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1692 65),(R Z5093 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2422 u45 45),(R Z5801 u127 127),(R Z2422 u45 45),(R Z2422 u45 45)⟩,⟨Z3517,(R Z7217 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3789,Z7717,(R u65 Z31 65)⟩,⟨Z926,(R (R (R Z4781 u12 12) u22 22) u76 76),Z926,Z926⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R (R Z5246 u22 22) u32 32) u127 127),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u116 Z2693 116),Z6190,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z296,(R (R Z4031 u12 12) u76 76),Z296,Z296⟩,⟨(R u71 Z1167 71),(R (R Z4887 u12 12) u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2076,Z5491,Z2076,Z2076⟩,⟨(R u57 Z2945 57),(R Z6534 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u26 Z460 26),Z4342,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1393,(R (R Z4982 u14 14) u32 32),Z1393,Z1393⟩,⟨Z2241,(R Z5636 u32 32),Z2241,Z2241⟩,⟨Z3351,Z6886,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z736 71),Z4666,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1739 100),(R (R Z5116 u32 32) u84 84),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2472,(R Z5842 u127 127),Z2472,Z2472⟩,⟨Z3575,(R Z7297 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3831,(R Z7755 u28 28),(R u65 Z64 65)⟩,⟨Z971,(R (R (R Z4815 u12 12) u29 29) u76 76),Z971,Z971⟩,⟨Z1974,(R Z5282 u22 22),Z1974,Z1974⟩,⟨(R u126 Z2809 126),(R Z6310 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4068 u14 14) u29 29),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1217,(R (R (R Z4903 u12 12) u76 76) u127 127),Z1217,Z1217⟩,⟨Z2136,(R (R Z5515 u29 29) u32 32),Z2136,Z2136⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6618,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4402 u29 29),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1499 u125 125),(R Z5023 u14 14),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2280,(R Z5716 u127 127),Z2280,Z2280⟩,⟨Z3390,Z6931,Z3390,Z3390⟩⟩,⟨⟨Z788,(R Z4710 u117 117),Z788,Z788⟩,⟨Z1765,(R Z5154 u84 84),Z1765,Z1765⟩,⟨(R Z2505 u128 128),(R (R Z5870 u117 117) u127 127),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3647,(R Z7450 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3881,Z7824,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1072 u117 117),(R (R (R (R Z4834 u12 12) u32 32) u76 76) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2012 71),(R (R Z5307 u22 22) u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2836,Z6382,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z340 7),(R Z4115 u14 14),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1277 121),(R (R (R Z4923 u14 14) u22 22) u29 29),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2188,(R Z5549 u29 29),Z2188,Z2188⟩,⟨(R u121 Z3058 121),Z6723,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z631,(R Z4447 u32 32),Z631,Z631⟩,⟨(R Z1605 u127 127),(R (R Z5052 u14 14) u117 117),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z5769,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3469,(R Z7072 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4741 u12 12) u14 14) u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1849 100),(R (R Z5186 u84 84) u127 127),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2560,Z6014,Z2560,Z2560⟩,⟨Z3707,(R Z7522 u28 28),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3761,Z7614,(R u65 Z19 65)⟩,⟨Z897,(R (R (R Z4766 u12 12) u76 76) u84 84),Z897,Z897⟩,⟨(R Z1897 u45 45),(R (R Z5232 u22 22) u29 29),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u116 Z2644 116),Z6126,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R Z269 u14 14),(R (R (R Z3997 u12 12) u32 32) u76 76),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u7 Z1137 7),(R (R (R Z4867 u12 12) u76 76) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2061 100),Z5467,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2908,Z6478,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z415 65),(R Z4227 u22 22),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1376,(R (R (R Z4966 u14 14) u29 29) u32 32),Z1376,Z1376⟩,⟨Z2226,(R (R Z5607 u32 32) u127 127),Z2226,Z2226⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6840 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z705,(R Z4606 u117 117),Z705,Z705⟩,⟨(R u65 Z1700 65),(R Z5099 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u109 Z2428 109),Z5805,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3525,(R Z7248 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z35,Z3806,(R Z7737 u28 28),Z35⟩,⟨Z940,(R (R (R Z4800 u12 12) u32 32) u76 76),Z940,Z940⟩,⟨Z1954,(R (R Z5267 u22 22) u127 127),Z1954,Z1954⟩,⟨(R u116 (R u100 Z2700 100) 116),Z6206,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4038 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1174 71),(R (R Z4891 u12 12) u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2091 57),(R Z5495 u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2949 121),(R Z6550 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4354 u117 117),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z4987 u14 14) u32 32) u117 117),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2248,(R (R Z5642 u32 32) u127 127),Z2248,Z2248⟩,⟨Z3357,Z6890,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z745 71),(R Z4671 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1746,(R (R Z5121 u32 32) u84 84),Z1746,Z1746⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5847 u117 117),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3610,(R Z7359 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R Z7760 u28 28),(R u65 Z68 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z4820 u12 12) u29 29) u76 76),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1981 7),(R Z5295 u22 22),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2816 126),Z6330,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4082 u14 14),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1228,(R (R (R Z4908 u14 14) u32 32) u84 84),Z1228,Z1228⟩,⟨Z2151,(R (R Z5519 u29 29) u32 32),Z2151,Z2151⟩,⟨(R u57 Z3020 57),Z6642,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z538,(R Z4410 u29 29),Z538,Z538⟩,⟨(R (R Z1574 u29 29) u32 32),(R Z5037 u14 14),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨(R u109 Z2323 109),(R Z5721 u117 117),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3422,(R Z6982 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z800,(R (R Z4717 u117 117) u127 127),Z800,Z800⟩,⟨(R Z1789 u36 36),(R Z5159 u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u57 Z2512 57),Z5966,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3663,Z7465,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3885,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1106,(R (R Z4849 u12 12) u76 76),Z1106,Z1106⟩,⟨(R u71 Z2019 71),(R (R Z5311 u22 22) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2848,Z6402,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z344 7),(R Z4129 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u30 (R u26 Z1293 26) 30),(R (R Z4928 u14 14) u22 22),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨Z2194,(R Z5566 u29 29),Z2194,Z2194⟩,⟨Z3071,Z6753,Z3071,Z3071⟩⟩,⟨⟨(R u109 Z638 109),(R (R Z4466 u32 32) u127 127),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1649,(R (R (R Z5059 u22 22) u29 29) u84 84),Z1649,Z1649⟩,⟨(R u126 Z2388 126),(R Z5773 u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3475,(R Z7118 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z4747 u12 12) u14 14) u76 76) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1853 100),(R (R Z5192 u84 84) u127 127),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6034,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3713,(R Z7527 u28 28),Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3727,(R Z7578 u28 28),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R (R Z5218 u22 22) u117 117),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨Z2605,(R Z6062 u28 28),Z2605,Z2605⟩⟩,⟨⟨Z194,(R (R (R Z3976 u12 12) u14 14) u76 76),Z194,Z194⟩,⟨Z1115,(R (R (R Z4855 u12 12) u76 76) u117 117),Z1115,Z1115⟩,⟨Z2030,(R Z5433 u32 32),Z2030,Z2030⟩,⟨(R (R Z2875 u117 117) u127 127),Z6422,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4147 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1355,(R (R Z4934 u14 14) u22 22),Z1355,Z1355⟩,⟨Z2207,(R Z5574 u29 29),Z2207,Z2207⟩,⟨(R u116 Z3105 116),Z6782,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z680,Z4547,Z680,Z680⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5066 u22 22) u84 84),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2401,(R Z5782 u127 127),Z2401,Z2401⟩,⟨Z3501,Z7164,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3778,(R Z7689 u28 28),(R u65 Z24 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z4773 u12 12) u22 22) u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1924,(R (R Z5238 u22 22) u32 32),Z1924,Z1924⟩,⟨(R u116 Z2649 116),Z6150,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z288,(R (R Z4010 u12 12) u76 76),Z288,Z288⟩,⟨(R u7 Z1146 7),(R (R Z4873 u12 12) u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2069 100),Z5475,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u116 Z2917 116),Z6502,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4247 u22 22),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1386,(R (R Z4974 u14 14) u29 29),Z1386,Z1386⟩,⟨Z2234,(R Z5614 u32 32),Z2234,Z2234⟩,⟨Z3321,(R Z6847 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z716 7),Z4650,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1718,(R (R Z5106 u29 29) u84 84),Z1718,Z1718⟩,⟨(R u109 Z2438 109),(R Z5812 u117 117),(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3550,(R Z7256 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3824,(R Z7743 u28 28),(R u1 Z40 1)⟩,⟨Z958,(R (R Z4807 u12 12) u76 76),Z958,Z958⟩,⟨Z1962,(R (R Z5273 u22 22) u117 117),Z1962,Z1962⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6238,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4046 u12 12) u76 76) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1201,(R (R Z4896 u12 12) u76 76),Z1201,Z1201⟩,⟨(R u121 Z2117 121),(R Z5503 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2956 121),Z6574,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4382 u29 29),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1485,(R Z5007 u14 14),Z1485,Z1485⟩,⟨Z2269,(R (R Z5651 u32 32) u127 127),Z2269,Z2269⟩,⟨Z3376,Z6895,Z3376,Z3376⟩⟩,⟨⟨Z758,(R Z4690 u127 127),Z758,Z758⟩,⟨(R u100 Z1753 100),(R (R Z5144 u84 84) u117 117),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2489,(R Z5856 u127 127),Z2489,Z2489⟩,⟨Z3633,Z7412,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z88,Z3862,Z7799,Z88⟩,⟨(R (R Z1047 u22 22) u29 29),(R (R (R (R Z4825 u12 12) u29 29) u76 76) u127 127),(R (R Z1047 u22 22) u29 29),(R (R Z1047 u22 22) u29 29)⟩,⟨(R u7 Z1992 7),(R Z5300 u22 22),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2827,Z6354,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z333 71),(R Z4098 u14 14),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1234 u84 84),(R (R Z4915 u14 14) u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2166,(R (R Z5538 u29 29) u117 117),Z2166,Z2166⟩,⟨(R u57 Z3031 57),Z6674,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z545,(R Z4427 u32 32),Z545,Z545⟩,⟨Z1584,(R (R Z5043 u14 14) u117 117),Z1584,Z1584⟩,⟨(R u109 Z2336 109),(R Z5743 u117 117),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3430,(R Z6995 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z808,(R Z4731 u127 127),Z808,Z808⟩,⟨(R u100 Z1796 100),(R (R Z5174 u84 84) u117 117),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u57 Z2525 57),Z5986,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3672,Z7501,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3753,(R Z7589 u28 28),(R u1 Z12 1)⟩,⟨Z864,(R (R (R Z4758 u12 12) u76 76) u84 84),Z864,Z864⟩,⟨(R u100 Z1862 100),(R (R (R Z5222 u22 22) u29 29) u32 32),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2632,Z6082,Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z3983 u12 12) u22 22) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1124 u94 94),(R (R Z4859 u12 12) u76 76),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2050,(R (R Z5442 u32 32) u127 127),Z2050,Z2050⟩,⟨Z2888,Z6438,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z369 71),(R Z4172 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1365 u28 28),(R Z4956 u14 14),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2219,(R Z5578 u29 29),Z2219,Z2219⟩,⟨(R u126 Z3204 126),(R Z6808 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z693,Z4564,Z693,Z693⟩,⟨(R u1 Z1672 1),(R (R Z5070 u22 22) u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2411,(R Z5787 u127 127),Z2411,Z2411⟩,⟨Z3509,Z7204,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3784,(R Z7693 u28 28),(R u65 Z28 65)⟩,⟨Z921,(R (R (R Z4778 u12 12) u22 22) u76 76),Z921,Z921⟩,⟨Z1937,(R (R (R Z5243 u22 22) u32 32) u117 117),Z1937,Z1937⟩,⟨Z2658,Z6174,Z2658,Z2658⟩⟩,⟨⟨Z293,(R (R Z4026 u12 12) u76 76),Z293,Z293⟩,⟨(R u71 Z1161 71),(R (R Z4884 u12 12) u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u100 Z2073 100),Z5488,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u57 Z2939 57),Z6518,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z436,(R Z4318 u32 32),Z436,Z436⟩,⟨Z1390,(R (R (R Z4978 u14 14) u29 29) u127 127),Z1390,Z1390⟩,⟨Z2238,(R Z5619 u32 32),Z2238,Z2238⟩,⟨Z3328,Z6882,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z723 7),(R Z4658 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1732,(R (R (R Z5111 u29 29) u84 84) u117 117),Z1732,Z1732⟩,⟨Z2459,(R Z5839 u117 117),Z2459,Z2459⟩,⟨Z3569,Z7275,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3828,(R Z7751 u28 28),(R u1 Z45 1)⟩,⟨(R Z967 u84 84),(R (R Z4811 u12 12) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1968,(R Z5279 u22 22),Z1968,Z1968⟩,⟨(R (R Z2741 u54 54) u61 61),Z6294,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4062 u14 14),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1207 u32 32),(R (R (R (R Z4900 u12 12) u76 76) u117 117) u127 127),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2125 121),(R (R Z5511 u29 29) u32 32),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2963 121),Z6606,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4398 u29 29),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5017 u14 14) u117 117),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2274,(R Z5713 u117 117),Z2274,Z2274⟩,⟨Z3385,Z6900,Z3385,Z3385⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z4705 u127 127),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1757,(R Z5150 u84 84),Z1757,Z1757⟩,⟨(R Z2501 u128 128),(R Z5861 u127 127),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3642,(R Z7444 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3868,Z7812,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1054,(R (R (R Z4831 u12 12) u32 32) u76 76),Z1054,Z1054⟩,⟨(R u7 Z1997 7),(R Z5304 u22 22),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2832,Z6370,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4107 u14 14) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z4919 u14 14) u84 84),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2185,(R Z5545 u29 29),Z2185,Z2185⟩,⟨(R u121 Z3046 121),Z6698,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z626,(R Z4442 u32 32),Z626,Z626⟩,⟨Z1600,(R Z5048 u14 14),Z1600,Z1600⟩,⟨(R (R u109 Z2345 109) u125 125),Z5759,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3446,Z7017,Z3446,Z3446⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R (R Z4737 u12 12) u14 14) u29 29) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1846 100),(R (R Z5182 u84 84) u127 127),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u121 Z2547 121),Z6002,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3691,Z7515,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3758,(R Z7593 u28 28),(R u1 Z16 1)⟩,⟨(R u26 Z879 26),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1871,(R (R Z5229 u22 22) u29 29),Z1871,Z1871⟩,⟨(R u116 Z2640 116),Z6110,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z3993 u12 12) u29 29) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,(R (R (R Z4864 u12 12) u76 76) u117 117),Z1129,Z1129⟩,⟨(R u100 Z2057 100),(R Z5460 u117 117),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6462,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4200 u22 22) u29 29),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1372,(R (R Z4962 u14 14) u117 117),Z1372,Z1372⟩,⟨Z2223,(R Z5601 u32 32),Z2223,Z2223⟩,⟨Z3231,(R Z6829 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R Z702 u94 94),(R Z4587 u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1694 65),(R Z5095 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2423 u45 45),Z5802,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3519,Z7223,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3801,(R Z7733 u28 28),(R u65 Z32 65)⟩,⟨Z932,(R (R (R Z4782 u12 12) u22 22) u76 76),Z932,Z932⟩,⟨Z1951,(R Z5258 u22 22),Z1951,Z1951⟩,⟨(R u116 (R u100 Z2695 100) 116),(R Z6194 u28 28),(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩⟩,⟨⟨Z297,(R (R (R Z4034 u12 12) u76 76) u117 117),Z297,Z297⟩,⟨(R u71 Z1169 71),(R (R (R Z4888 u12 12) u76 76) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2080,Z5492,Z2080,Z2080⟩,⟨(R u57 Z2946 57),(R Z6538 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),Z4346,(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨Z1427,(R (R Z4984 u14 14) u32 32),Z1427,Z1427⟩,⟨Z2242,(R Z5638 u32 32),Z2242,Z2242⟩,⟨Z3352,Z6887,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z739 71),Z4667,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1740 100),(R (R Z5117 u32 32) u84 84),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5843 u117 117),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3577,(R Z7322 u28 28),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3833,(R Z7756 u28 28),(R u65 Z65 65)⟩,⟨Z973,(R (R (R Z4816 u12 12) u29 29) u76 76),Z973,Z973⟩,⟨Z1975,(R Z5283 u22 22),Z1975,Z1975⟩,⟨(R u126 Z2812 126),Z6314,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4070 u14 14) u32 32),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1222,(R (R (R Z4904 u14 14) u22 22) u84 84),Z1222,Z1222⟩,⟨Z2138,(R (R Z5516 u29 29) u32 32),Z2138,Z2138⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6626,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z519,(R (R Z4406 u29 29) u117 117),Z519,Z519⟩,⟨Z1553,(R Z5024 u14 14),Z1553,Z1553⟩,⟨(R u100 Z2282 100),Z5718,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3412,Z6938,Z3412,Z3412⟩⟩,⟨⟨Z794,(R Z4711 u117 117),Z794,Z794⟩,⟨Z1779,(R Z5155 u84 84),Z1779,Z1779⟩,⟨(R Z2506 u128 128),Z5954,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3649,(R Z7452 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3882,Z7827,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1075 u117 117),(R (R (R Z4835 u12 12) u32 32) u76 76),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2013 71),(R (R Z5308 u22 22) u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2838,Z6386,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4118 u14 14) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1279 121),(R (R (R Z4924 u14 14) u22 22) u32 32),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2189,(R (R Z5550 u29 29) u127 127),Z2189,Z2189⟩,⟨(R u121 Z3059 121),Z6726,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u109 Z632 109),(R (R Z4455 u32 32) u117 117),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1637,(R (R (R Z5053 u14 14) u117 117) u127 127),Z1637,Z1637⟩,⟨(R u126 (R u109 Z2382 109) 126),(R Z5770 u117 117),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3470,Z7077,Z3470,Z3470⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4744 u12 12) u14 14) u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R (R Z5187 u84 84) u117 117),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6018,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3708,(R Z7523 u28 28),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,Z7615,(R u65 Z20 65)⟩,⟨Z909,(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),Z909,Z909⟩,⟨(R u109 Z1899 109),(R (R Z5233 u22 22) u29 29),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u116 Z2645 116),(R Z6130 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R Z270 u22 22),(R (R (R Z3998 u12 12) u32 32) u76 76),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u7 Z1139 7),(R (R Z4869 u12 12) u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2062 100),Z5468,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u116 Z2910 116),Z6482,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4230 u22 22),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1377,(R (R Z4968 u14 14) u29 29),Z1377,Z1377⟩,⟨Z2228,(R Z5610 u32 32),Z2228,Z2228⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6841 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4614,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1701 65),(R (R Z5101 u84 84) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u109 Z2429 109),(R Z5806 u127 127),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3545,(R Z7250 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3808,(R Z7738 u28 28),(R u1 Z36 1)⟩,⟨Z941,(R (R Z4802 u12 12) u76 76),Z941,Z941⟩,⟨Z1956,(R Z5268 u22 22),Z1956,Z1956⟩,⟨(R u116 Z2703 116),Z6214,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4039 u12 12) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1175 71),(R (R Z4892 u12 12) u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2093 57),(R Z5498 u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2951 121),(R Z6554 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z488 u76 76),Z4362,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z4988 u14 14) u32 32),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2254,(R (R Z5643 u32 32) u117 117),Z2254,Z2254⟩,⟨Z3359,(R Z6891 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z746 71),(R Z4679 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1749 100),(R (R (R Z5123 u32 32) u84 84) u117 117),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2482,(R (R Z5849 u117 117) u127 127),Z2482,Z2482⟩,⟨Z3611,Z7367,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3858,(R Z7762 u28 28),(R u65 Z69 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R (R Z4821 u12 12) u29 29) u76 76),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1984 7),(R Z5296 u22 22),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2818 126),Z6334,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4086 u14 14),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1229 u84 84),(R (R Z4910 u14 14) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R (R Z5520 u29 29) u32 32) u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3021 57),Z6650,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4414 u29 29),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1578 u32 32),(R (R Z5038 u14 14) u117 117),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u109 Z2325 109),Z5723,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3424,Z6987,Z3424,Z3424⟩⟩,⟨⟨Z804,(R (R Z4718 u117 117) u127 127),Z804,Z804⟩,⟨(R Z1790 u36 36),(R Z5160 u84 84),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u57 Z2515 57),Z5970,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3665,Z7470,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z3895 u12 12) u76 76),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1108,(R (R Z4850 u12 12) u76 76),Z1108,Z1108⟩,⟨(R u71 Z2021 71),(R (R Z5312 u22 22) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2850,Z6406,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z361 71),(R Z4131 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u30 (R u26 Z1294 26) 30),(R (R Z4930 u14 14) u22 22),(R u30 (R u26 Z1294 26) 30),(R u30 (R u26 Z1294 26) 30)⟩,⟨Z2196,(R (R Z5568 u29 29) u117 117),Z2196,Z2196⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6754 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u109 Z641 109),(R (R Z4467 u32 32) u127 127),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R Z1653 u94 94),(R (R (R Z5060 u22 22) u32 32) u84 84),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u126 Z2390 126),Z5774,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3489,(R Z7132 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4748 u12 12) u14 14) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R (R Z5208 u22 22) u29 29),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u116 Z2590 116),Z6038,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3716,(R Z7528 u28 28),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3729,Z7581,(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R (R (R (R Z4754 u12 12) u29 29) u76 76) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1859 100),(R Z5219 u22 22),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2611,Z6066,Z2611,Z2611⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z3977 u12 12) u76 76) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1118,(R (R Z4856 u12 12) u76 76),Z1118,Z1118⟩,⟨Z2033,(R Z5438 u32 32),Z2033,Z2033⟩,⟨(R Z2876 u127 127),Z6426,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4151 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1358,(R (R Z4935 u14 14) u22 22),Z1358,Z1358⟩,⟨Z2210,(R Z5575 u29 29),Z2210,Z2210⟩,⟨(R u116 Z3106 116),(R Z6796 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z682,Z4556,Z682,Z682⟩,⟨Z1659,(R (R Z5067 u22 22) u84 84),Z1659,Z1659⟩,⟨Z2407,(R Z5783 u117 117),Z2407,Z2407⟩,⟨Z3503,Z7167,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3780,(R Z7690 u28 28),(R u65 Z25 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z4774 u12 12) u22 22) u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1925,(R (R Z5240 u22 22) u32 32),Z1925,Z1925⟩,⟨Z2651,Z6154,Z2651,Z2651⟩⟩,⟨⟨Z289,(R (R Z4011 u12 12) u76 76),Z289,Z289⟩,⟨(R u7 Z1148 7),(R (R Z4874 u12 12) u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2070,Z5476,Z2070,Z2070⟩,⟨Z2920,Z6506,Z2920,Z2920⟩⟩,⟨⟨(R u65 Z428 65),(R Z4248 u22 22),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1387,(R (R (R Z4975 u14 14) u29 29) u117 117),Z1387,Z1387⟩,⟨Z2235,(R Z5615 u32 32),Z2235,Z2235⟩,⟨Z3322,Z6866,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z719 7),Z4651,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1720,(R (R Z5108 u29 29) u84 84),Z1720,Z1720⟩,⟨(R u109 Z2440 109),(R (R Z5813 u117 117) u127 127),(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3564,Z7258,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3825,(R Z7744 u28 28),(R u1 Z41 1)⟩,⟨Z961,(R (R Z4808 u12 12) u76 76),Z961,Z961⟩,⟨Z1963,(R Z5274 u22 22),Z1963,Z1963⟩,⟨Z2735,Z6246,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4047 u12 12) u76 76) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R (R Z4897 u12 12) u76 76) u127 127),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u121 Z2119 121),(R (R Z5505 u117 117) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2957 121),Z6582,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z493,(R Z4386 u29 29),Z493,Z493⟩,⟨Z1487,(R (R Z5008 u14 14) u117 117),Z1487,Z1487⟩,⟨(R u100 Z2270 100),Z5708,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3380,Z6896,Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z779 u12 12) u14 14) u32 32),(R Z4691 u127 127),(R (R (R Z779 u12 12) u14 14) u32 32),(R (R (R Z779 u12 12) u14 14) u32 32)⟩,⟨(R u100 Z1754 100),(R Z5145 u84 84),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2493,(R Z5857 u117 117),Z2493,Z2493⟩,⟨Z3635,(R Z7413 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3863,Z7800,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1049 u29 29),(R (R (R Z4827 u12 12) u32 32) u76 76),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1993 7),(R Z5301 u22 22),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2828,Z6358,Z2828,Z2828⟩⟩,⟨⟨Z334,(R Z4099 u14 14),Z334,Z334⟩,⟨Z1235,(R (R Z4916 u14 14) u84 84),Z1235,Z1235⟩,⟨Z2171,(R (R Z5541 u29 29) u127 127),Z2171,Z2171⟩,⟨(R u57 Z3032 57),Z6678,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z599,(R Z4429 u32 32),Z599,Z599⟩,⟨Z1585,(R Z5044 u14 14),Z1585,Z1585⟩,⟨(R u109 Z2339 109),(R Z5746 u127 127),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3441,(R Z6996 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R Z809 u76 76),(R (R (R (R Z4733 u12 12) u14 14) u76 76) u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u100 Z1799 100),(R Z5176 u84 84),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u121 Z2535 121),(R Z5990 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3677,Z7503,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3754,(R Z7590 u28 28),(R u1 Z13 1)⟩,⟨(R u26 Z866 26),(R (R (R Z4759 u12 12) u76 76) u84 84),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R (R Z5224 u22 22) u29 29),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R Z2634 u52 52),Z6086,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z3989 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1126 u94 94),(R (R Z4861 u12 12) u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2052 u36 36),Z5455,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6446,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4176 u84 84) u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1368,(R Z4959 u14 14),Z1368,Z1368⟩,⟨Z2220,(R (R Z5581 u29 29) u117 117),Z2220,Z2220⟩,⟨(R u126 Z3205 126),Z6811,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z696,(R Z4575 u117 117),Z696,Z696⟩,⟨(R u1 Z1675 1),(R (R Z5071 u22 22) u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2418,Z5796,Z2418,Z2418⟩,⟨Z3512,(R Z7205 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3786,(R Z7694 u28 28),(R u65 Z29 65)⟩,⟨Z922,(R (R (R Z4779 u12 12) u22 22) u76 76),Z922,Z922⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5244 u22 22) u32 32),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2659,Z6178,Z2659,Z2659⟩⟩,⟨⟨Z294,(R (R Z4028 u12 12) u76 76),Z294,Z294⟩,⟨(R u71 Z1163 71),(R (R (R Z4885 u12 12) u76 76) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u100 Z2074 100),Z5489,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u57 Z2940 57),Z6522,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z440,Z4330,Z440,Z440⟩,⟨Z1391,(R (R Z4980 u14 14) u32 32),Z1391,Z1391⟩,⟨Z2239,(R Z5633 u32 32),Z2239,Z2239⟩,⟨Z3335,Z6884,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z725 7),(R Z4659 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1734 u36 36),(R (R Z5112 u29 29) u84 84),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2461,Z5840,Z2461,Z2461⟩,⟨Z3570,Z7283,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3829,(R Z7753 u28 28),(R u65 Z62 65)⟩,⟨(R Z968 u84 84),(R (R (R Z4812 u12 12) u76 76) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1969,(R Z5280 u22 22),Z1969,Z1969⟩,⟨(R (R Z2743 u54 54) u61 61),Z6298,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4063 u14 14),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1210,(R (R Z4901 u12 12) u76 76),Z1210,Z1210⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z5512 u29 29) u32 32),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6610,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4399 u29 29),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5019 u14 14),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u100 Z2276 100),Z5714,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3386,(R Z6907 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R (R (R Z784 u12 12) u14 14) u32 32),(R Z4706 u127 127),(R (R (R Z784 u12 12) u14 14) u32 32),(R (R (R Z784 u12 12) u14 14) u32 32)⟩,⟨Z1758,(R Z5151 u84 84),Z1758,Z1758⟩,⟨(R Z2503 u128 128),(R Z5863 u117 117),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3644,(R Z7446 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3875,Z7822,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1060,(R (R (R Z4832 u12 12) u32 32) u76 76),Z1060,Z1060⟩,⟨(R u71 Z2007 71),(R Z5305 u22 22),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2833,Z6374,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z338 7),(R Z4110 u14 14),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1274 121),(R (R (R Z4920 u14 14) u84 84) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2186,(R (R Z5547 u29 29) u117 117),Z2186,Z2186⟩,⟨(R u121 Z3047 121),Z6706,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z628,(R Z4443 u32 32),Z628,Z628⟩,⟨(R Z1603 u127 127),(R (R Z5050 u14 14) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z5760 u127 127),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3447,Z7027,Z3447,Z3447⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R (R Z4738 u12 12) u14 14) u32 32) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R (R Z5183 u84 84) u117 117),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u121 Z2548 121),Z6006,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3694,Z7517,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3759,(R Z7594 u28 28),(R u1 Z17 1)⟩,⟨(R u26 Z884 26),(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R Z1893 u45 45),(R (R Z5230 u22 22) u29 29),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u116 Z2642 116),Z6114,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z247,(R (R (R Z3994 u12 12) u29 29) u76 76),Z247,Z247⟩,⟨(R u7 Z1132 7),(R (R Z4865 u12 12) u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2058,(R Z5463 u127 127),Z2058,Z2058⟩,⟨(R u116 Z2905 116),Z6466,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4203 u22 22) u32 32),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1373,(R Z4963 u14 14),Z1373,Z1373⟩,⟨Z2224,(R (R Z5604 u32 32) u117 117),Z2224,Z2224⟩,⟨(R (R Z3232 u61 61) u64 64),Z6832,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z703 u94 94),Z4594,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1695 65),(R Z5096 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2425 u45 45),(R Z5803 u117 117),(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3522,Z7224,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3803,(R Z7734 u28 28),(R u65 Z33 65)⟩,⟨Z935,(R (R (R (R Z4783 u12 12) u22 22) u76 76) u127 127),Z935,Z935⟩,⟨Z1952,(R (R Z5264 u22 22) u117 117),Z1952,Z1952⟩,⟨(R u116 Z2697 116),Z6198,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4035 u12 12) u76 76) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1171 71),(R (R Z4889 u12 12) u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,(R Z5493 u127 127),Z2083,Z2083⟩,⟨(R u57 Z2947 57),(R Z6542 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z473,Z4348,Z473,Z473⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z4985 u14 14) u32 32),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2243,(R (R Z5639 u32 32) u117 117),Z2243,Z2243⟩,⟨Z3353,Z6888,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z740 71),Z4668,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1741 100),(R (R Z5118 u32 32) u84 84),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5844,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3606,(R Z7355 u28 28),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3835,(R Z7758 u28 28),(R u65 Z66 65)⟩,⟨Z976,(R (R (R Z4817 u12 12) u29 29) u76 76),Z976,Z976⟩,⟨Z1976,(R Z5292 u22 22),Z1976,Z1976⟩,⟨(R u126 Z2813 126),Z6318,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4071 u14 14) u32 32),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1223,(R (R Z4906 u14 14) u84 84),Z1223,Z1223⟩,⟨Z2140,(R (R (R Z5517 u29 29) u32 32) u117 117),Z2140,Z2140⟩,⟨Z3018,Z6634,Z3018,Z3018⟩⟩,⟨⟨Z531,(R (R Z4407 u29 29) u117 117),Z531,Z531⟩,⟨Z1571,(R (R Z5025 u14 14) u117 117),Z1571,Z1571⟩,⟨(R u100 Z2285 100),Z5719,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3413,Z6951,Z3413,Z3413⟩⟩,⟨⟨Z798,(R Z4714 u117 117),Z798,Z798⟩,⟨(R Z1787 u36 36),(R (R Z5156 u84 84) u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2507,Z5958,Z2507,Z2507⟩,⟨Z3651,Z7463,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z141,Z3883,Z7845,Z141⟩,⟨Z1103,(R (R (R Z4836 u12 12) u32 32) u76 76),Z1103,Z1103⟩,⟨(R u71 Z2016 71),(R (R (R Z5309 u22 22) u117 117) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2842,Z6390,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4119 u14 14) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1280 121),(R (R Z4926 u14 14) u22 22),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2191,(R Z5552 u29 29),Z2191,Z2191⟩,⟨(R u121 Z3060 121),Z6750,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u109 Z635 109),(R Z4459 u32 32),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1638,(R (R Z5055 u14 14) u127 127),Z1638,Z1638⟩,⟨(R u126 (R u109 Z2384 109) 126),Z5771,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3471,Z7079,Z3471,Z3471⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z4745 u12 12) u14 14) u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1851 100),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6026,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3710,(R Z7524 u28 28),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,Z7627,(R u65 Z21 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4769 u12 12) u22 22) u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u109 Z1902 109),(R (R (R Z5234 u22 22) u29 29) u127 127),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u116 Z2646 116),Z6134,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),(R (R (R Z3999 u12 12) u32 32) u76 76),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R u7 Z1141 7),(R (R Z4870 u12 12) u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2064,(R Z5469 u117 117),Z2064,Z2064⟩,⟨(R u116 Z2911 116),Z6490,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4231 u22 22),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1379,(R (R Z4969 u14 14) u29 29),Z1379,Z1379⟩,⟨Z2230,(R Z5611 u32 32),Z2230,Z2230⟩,⟨Z3317,(R Z6843 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z710 7),Z4615,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1704 65),(R (R (R Z5102 u29 29) u32 32) u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u109 Z2431 109),(R Z5807 u117 117),(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3546,(R Z7252 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3818,(R Z7740 u28 28),(R u1 Z37 1)⟩,⟨Z942,(R (R Z4803 u12 12) u76 76),Z942,Z942⟩,⟨Z1957,(R Z5270 u22 22),Z1957,Z1957⟩,⟨(R u116 (R u100 Z2704 100) 116),Z6218,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4040 u12 12) u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1177,(R (R (R Z4893 u12 12) u76 76) u127 127),Z1177,Z1177⟩,⟨(R u57 Z2099 57),(R Z5499 u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2952 121),(R Z6558 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4363,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z4989 u14 14) u32 32),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z5644 u32 32),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3372,Z6892,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z748 71),Z4683,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1750 100),(R (R (R Z5126 u32 32) u84 84) u127 127),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2484,(R Z5851 u127 127),Z2484,Z2484⟩,⟨Z3613,Z7398,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3859,(R Z7763 u28 28),(R u65 Z70 65)⟩,⟨Z1023,(R (R (R (R Z4822 u12 12) u29 29) u76 76) u117 117),Z1023,Z1023⟩,⟨(R u7 Z1986 7),(R (R Z5297 u22 22) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2821 u117 117),Z6338,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4093 u14 14),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1230 u84 84),(R (R Z4911 u14 14) u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5532 u29 29),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3022 57),Z6654,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4415 u29 29),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1580,(R Z5039 u14 14),Z1580,Z1580⟩,⟨(R u109 Z2330 109),(R Z5734 u117 117),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3425,(R Z6992 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R Z805 u76 76),Z4722,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1791,(R Z5163 u84 84),Z1791,Z1791⟩,⟨(R u57 Z2518 57),Z5974,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3666,(R Z7491 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z3903 u84 84),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1109,(R (R Z4852 u12 12) u76 76),Z1109,Z1109⟩,⟨(R u71 Z2022 71),(R Z5425 u29 29),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6410 u28 28),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4136 u29 29) u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R (R Z4931 u14 14) u22 22),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨Z2197,(R Z5570 u29 29),Z2197,Z2197⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6757,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u109 Z644 109),Z4531,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5062 u22 22) u84 84),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u126 Z2391 126),Z5777,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3495,(R Z7136 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4749 u12 12) u14 14) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1855 100),(R Z5211 u22 22),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u116 Z2598 116),Z6046,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3719,(R Z7530 u28 28),Z3719,Z3719⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41839 ok41839)
