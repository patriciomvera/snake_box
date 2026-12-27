import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s37078 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293521) (lf 57349) (lf 57349)) (node (lf 10846892702916925472774) (lf 131948911951896) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 42336231399437) (lf 8265123235300205346880) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407143526599) (lf 6272559594774731063308) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 9740061023700435124228) (lf 117656804573195) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11879702695) (lf 125351036878888) (lf 11879702695) (lf 11879702695)) (node (lf 5839167571) (lf 8412724223781565628506) (lf 5839167571) (lf 5839167571)) (node (lf 16175194287) (lf 972878684514615316) (lf 16175194287) (lf 16175194287))) (node (node (lf 11879456905) (lf 102263909990452) (lf 11879456905) (lf 11879456905)) (node (lf 16711688377) (lf 7822284272944942678060) (lf 16711688377) (lf 16711688377)) (node (lf 1777753) (lf 1103478675795738646) (lf 1777753) (lf 1777753)) (node (lf 206716307161176) (lf 8781623041275036631066) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14832279693) (lf 1035944469373550603) (lf 14832279693) (lf 14832279693)) (node (lf 15235375299) (lf 1035947767908483124) (lf 15235375299) (lf 15235375299)) (node (lf 105785658228184424664121374) (lf 1103500669115629636) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195163) (lf 7453376409769309945894) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1204357) (lf 3473755) (lf 1204357) (lf 1204357)) (node (lf 2751766537) (lf 1035940071326973976) (lf 2751766537) (lf 2751766537)) (node (lf 8707854109071898132676) (lf 9371981922920320254016) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8121098343) (lf 738667307118886924) (lf 8121098343) (lf 8121098343))) (node (node (lf 9887797105876965343236) (lf 123151744958475) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 62126769446953) (lf 1008911876090232872) (lf 62126769446953) (lf 62126769446953)) (node (lf 48933972254741) (lf 9371981942711529554020) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856716849) (lf 972859988789952534) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14161240211) (lf 136348502523956) (lf 14161240211) (lf 14161240211)) (node (lf 483373) (lf 8855464070661142249516) (lf 483373) (lf 483373)) (node (lf 136903762043093) (lf 134703462531104) (lf 136903762043093) (lf 136903762043093)) (node (lf 140204310388927) (lf 909835981346619424) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6375858207) (lf 1035947767908483083) (lf 6375858207) (lf 6375858207)) (node (lf 14295801989) (lf 1117024657037197364) (lf 14295801989) (lf 14295801989)) (node (lf 9371954918371161194654) (lf 5460866824533992112136) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3326247) (lf 7674737340853250474026) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483101701) (lf 3424613) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 1144031961552699416) (lf 1417261) (lf 1417261)) (node (lf 14027448519) (lf 8855401042256591503444) (lf 14027448519) (lf 14027448519)) (node (lf 15235375275) (lf 7453376395475658784780) (lf 15235375275) (lf 15235375275))) (node (node (lf 647199) (lf 116557561364520) (lf 647199) (lf 647199)) (node (lf 1080969475564880016) (lf 1035945568885194792) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 9003002017000365523092) (lf 1103486371437723656) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023669) (lf 7969786155846221561878) (lf 2023669) (lf 2023669))) (node (node (lf 10671546515) (lf 1035930175722176523) (lf 10671546515) (lf 10671546515)) (node (lf 12953575583) (lf 1144016568389681204) (lf 12953575583) (lf 12953575583)) (node (lf 122610379350219) (lf 1103512761596231716) (lf 122610379350219) (lf 122610379350219)) (node (lf 3383707) (lf 7969786163542802956324) (lf 3383707) (lf 3383707))) (node (node (lf 10625756967207516176400) (lf 1117019160485757030) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 15503909063) (lf 8043744288718243676218) (lf 15503909063) (lf 15503909063)) (node (lf 1013431976714764496) (lf 7674521149379438624776) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3211583) (lf 972885284000301124) (lf 3211583) (lf 3211583)))) (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (node (lf 1062946280693907620) (lf 1144050653250650136) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14027448525) (lf 8486484176279750525014) (lf 14027448525) (lf 14027448525)) (node (lf 1957999) (lf 936830091722489876) (lf 1957999) (lf 1957999))) (node (node (lf 1695919) (lf 837764092583575563) (lf 1695919) (lf 1695919)) (node (lf 12819308695) (lf 837764092583641132) (lf 12819308695) (lf 12819308695)) (node (lf 135804250415303) (lf 1103490769752735756) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147495) (lf 828753601236353050) (lf 8121147495) (lf 8121147495))) (node (node (lf 10404224882845061103626) (lf 1026926277217255488) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115624272048) (lf 963886874261880884) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101305045) (lf 1103500667773452336) (lf 15101305045) (lf 15101305045)) (node (lf 3260687) (lf 828755801064947750) (lf 3260687) (lf 3260687))) (node (node (lf 1351717) (lf 136347495235608) (lf 1351717) (lf 1351717)) (node (lf 118761216065672) (lf 8486421113790339317824) (lf 118761216065672) (lf 118761216065672)) (node (lf 1876069) (lf 7305658325498614562824) (lf 1876069) (lf 1876069)) (node (lf 3227975) (lf 8781541999571487998020) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548869) (lf 3424597) (lf 548869) (lf 548869)) (node (lf 10847144907794593103878) (lf 1008908577555300376) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912724082885) (lf 9371927879724791709760) (lf 114912724082885) (lf 114912724082885)) (node (lf 135805726941351) (lf 7231790286609372577804) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 79174032212100) (lf 2684551179) (lf 79174032212100) (lf 79174032212100)) (node (lf 12819226795) (lf 139646432870440) (lf 12819226795) (lf 12819226795)) (node (lf 14430150867) (lf 8855464095949909688410) (lf 14430150867) (lf 14430150867)) (node (lf 140203907735759) (lf 8191246162823429537812) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1204243) (lf 117656804573236) (lf 1204243) (lf 1204243)) (node (lf 34638576050203) (lf 8412580083304722071596) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769431) (lf 1103500666028621846) (lf 66526963769431) (lf 66526963769431)) (node (lf 1121531563521802424) (lf 891802890870751264) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 120956615032972) (lf 1144030862645379156) (lf 120956615032972) (lf 120956615032972)) (node (lf 11953868503918561476612) (lf 1026943867054456884) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 123710025195727) (lf 1103496271203270726) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326235) (lf 7674755353052736733222) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1335431) (lf 3244383) (lf 1335431) (lf 1335431)) (node (lf 90067113590792198824411146) (lf 1008922871206674456) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 7896161338824648720460) (lf 1695823) (lf 1695823)) (node (lf 7584129065) (lf 7969732107153134878732) (lf 7584129065) (lf 7584129065))) (node (node (lf 11611021453) (lf 126450682494987) (lf 11611021453) (lf 11611021453)) (node (lf 91882494649641645491159056) (lf 1144019866924613672) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1531270608053633044) (lf 9150666050922397696102) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 132507191877809) (lf 7674584207470803320854) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10182836929063844724740) (lf 139646432870411) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1564735) (lf 9371981911925203976236) (lf 1564735) (lf 1564735)) (node (lf 15101272277) (lf 134705073340448) (lf 15101272277) (lf 15101272277)) (node (lf 140204243140798) (lf 999917870841004064) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 12819095703) (lf 1117012563684425818) (lf 12819095703) (lf 12819095703)) (node (lf 8412670172895966150788) (lf 7822284280641524072506) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1843297) (lf 6124985639985762959368) (lf 1843297) (lf 1843297)) (node (lf 3260715) (lf 7969930282029413957674) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630618117) (lf 3309929) (lf 4630618117) (lf 4630618117)) (node (lf 3020251149) (lf 1026943867054456856) (lf 3020251149) (lf 3020251149)) (node (lf 14966972619) (lf 8855446078252865290324) (lf 14966972619) (lf 14966972619)) (node (lf 129757540335786) (lf 8191327223218675843084) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1187975) (lf 125353386082344) (lf 1187975) (lf 1187975)) (node (lf 1532083) (lf 1035947767908483112) (lf 1532083) (lf 1532083)) (node (lf 52232775720983) (lf 1103496267042521096) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023651) (lf 7453376400973216923670) (lf 2023651) (lf 2023651))) (node (node (lf 18143619768341) (lf 1116994970222805003) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819325103) (lf 981890277923356724) (lf 12819325103) (lf 12819325103)) (node (lf 122610245066955) (lf 1103496269055787046) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260681) (lf 7453340379872779288612) (lf 3260681) (lf 3260681))) (node (node (lf 2886000675) (lf 1144050653854679160) (lf 2886000675) (lf 2886000675)) (node (lf 14564253893) (lf 9150566947541339553850) (lf 14564253893) (lf 14564253893)) (node (lf 123709823844560) (lf 747672307484590088) (lf 123709823844560) (lf 123709823844560)) (node (lf 3326271) (lf 999907981276201030) (lf 3326271) (lf 3326271)))) (node (node (node (lf 188423) (lf 3449251) (lf 188423) (lf 188423)) (node (lf 1433647) (lf 981879282806915112) (lf 1433647) (lf 1433647)) (node (lf 15101206733) (lf 8855446079352376918102) (lf 15101206733) (lf 15101206733)) (node (lf 69826572574767) (lf 6493992585651732906004) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 2214731789) (lf 954857684640038923) (lf 2214731789) (lf 2214731789)) (node (lf 12819259559) (lf 981879282806980652) (lf 12819259559) (lf 12819259559)) (node (lf 122609976631447) (lf 1103503963892465676) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986798679) (lf 7969759136447480545306) (lf 7986798679) (lf 7986798679))) (node (node (lf 10671579283) (lf 1080969471201902603) (lf 10671579283) (lf 10671579283)) (node (lf 1597507) (lf 1080980466318344244) (lf 1597507) (lf 1597507)) (node (lf 1810645) (lf 134703463465030) (lf 1810645) (lf 1810645)) (node (lf 3195157) (lf 7969786164642314584102) (lf 3195157) (lf 3195157))) (node (node (lf 55528894341157) (lf 954857684640038936) (lf 55528894341157) (lf 55528894341157)) (node (lf 99739700883462732043010058) (lf 8043735284817523802176) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130307497435301) (lf 972878683709308936) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162443) (lf 8191264204709729747014) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 286731) (lf 3490135) (lf 286731) (lf 286731)) (node (lf 26940786663461) (lf 981890277923356696) (lf 26940786663461) (lf 26940786663461)) (node (lf 121509793849541) (lf 9150593972437638709312) (lf 121509793849541) (lf 121509793849541)) (node (lf 1108016365720846502) (lf 7969660049559096819724) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 352267) (lf 102258473893899) (lf 352267) (lf 352267)) (node (lf 16040583343) (lf 1026922976333217832) (lf 16040583343) (lf 16040583343)) (node (lf 14698602707) (lf 8855464099248444571744) (lf 14698602707) (lf 14698602707)) (node (lf 16040911023) (lf 8191327227616722354196) (lf 16040911023) (lf 16040911023))) (node (node (lf 10134659219) (lf 123154631229492) (lf 10134659219) (lf 10134659219)) (node (lf 102816351084699) (lf 9371810775139363586092) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332287332377) (lf 1103486372645683226) (lf 53332287332377) (lf 53332287332377)) (node (lf 2007261) (lf 1071946878649925664) (lf 2007261) (lf 2007261))) (node (node (lf 2214846487) (lf 1026938369496236043) (lf 2214846487) (lf 2214846487)) (node (lf 14295802051) (lf 1144037459110920244) (lf 14295802051) (lf 14295802051)) (node (lf 123710025162911) (lf 1103496271471706186) (lf 123710025162911) (lf 123710025162911)) (node (lf 3277089) (lf 8781623047872106397734) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597579) (lf 3375457) (lf 1597579) (lf 1597579)) (node (lf 102816082665643) (lf 1117009263874179096) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449747535) (lf 9150548943038434689100) (lf 7449747535) (lf 7449747535)) (node (lf 1621361843396968488) (lf 7674611223571009454092) (lf 1621361843396968488) (lf 1621361843396968488))) (node (node (lf 13758734477) (lf 139647037456408) (lf 13758734477) (lf 13758734477)) (node (lf 106114751766673) (lf 963886874261880872) (lf 106114751766673) (lf 106114751766673)) (node (lf 117112149942421) (lf 1103458883646619656) (lf 117112149942421) (lf 117112149942421)) (node (lf 1085498367919390896) (lf 7305658333195195957270) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 116558232961156) (lf 954865384644313146) (lf 116558232961156) (lf 116558232961156)) (node (lf 11732417495893935505438) (lf 954865381221548084) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1117015867454570708) (lf 134702523777060) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3187075) (lf 7010510435711887654948) (lf 3187075) (lf 3187075))) (node (node (lf 53328528793625) (lf 1080987064931844192) (lf 53328528793625) (lf 53328528793625)) (node (lf 12027664488512300269574) (lf 8412580091001303466042) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 53332287299617) (lf 7674512142180183867400) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244337) (lf 7453376415266868084784) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10000343173) (lf 3260783) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292621) (lf 1144037459110920216) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 8855464092651374805076) (lf 16040845519) (lf 16040845519)) (node (lf 1941709) (lf 828744804740546580) (lf 1941709) (lf 1941709))) (node (node (lf 1302667) (lf 131948911853579) (lf 1302667) (lf 1302667)) (node (lf 12550824083) (lf 1035953265466703912) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151174) (lf 1103466580496564236) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1859763) (lf 7674755344256643710998) (lf 1859763) (lf 1859763))) (node (node (lf 48930482233367) (lf 918839882200645639) (lf 48930482233367) (lf 48930482233367)) (node (lf 17114325167) (lf 1080969471201902644) (lf 17114325167) (lf 17114325167)) (node (lf 999920078253867210) (lf 1103490771766001706) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3195149) (lf 7453376408669798318116) (lf 3195149) (lf 3195149))) (node (node (lf 11476967587) (lf 105557411561496) (lf 11476967587) (lf 11476967587)) (node (lf 14564253833) (lf 8855464078357723643962) (lf 14564253833) (lf 14564253833)) (node (lf 1876195) (lf 936823494652723208) (lf 1876195) (lf 1876195)) (node (lf 3547567) (lf 972891881070067792) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1237127) (lf 3219847) (lf 1237127) (lf 1237127)) (node (lf 7449485359) (lf 1116987273641295912) (lf 7449485359) (lf 7449485359)) (node (lf 123709085556881) (lf 9150611998930776129622) (lf 123709085556881) (lf 123709085556881)) (node (lf 13503584177088541540398) (lf 6494001592850987663380) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 3288473609) (lf 1026915282100977708) (lf 3288473609) (lf 3288473609)) (node (lf 16577454247) (lf 1080958476085526572) (lf 16577454247) (lf 16577454247)) (node (lf 135804653068439) (lf 1103478675661520916) (lf 135804653068439) (lf 135804653068439)) (node (lf 2040055) (lf 7674701303260138422298) (lf 2040055) (lf 2040055))) (node (node (lf 14698111123) (lf 1144019867797536832) (lf 14698111123) (lf 14698111123)) (node (lf 13356277955) (lf 1008923970718318644) (lf 13356277955) (lf 13356277955)) (node (lf 69825498701915) (lf 134705074077790) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162391) (lf 909828290939273254) (lf 3162391) (lf 3162391))) (node (node (lf 94569074278532) (lf 102258474123288) (lf 94569074278532) (lf 94569074278532)) (node (lf 13893214411) (lf 8855392024062220468288) (lf 13893214411) (lf 13893214411)) (node (lf 9003074083391570215076) (lf 7969903241739952013320) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375437) (lf 8191327255104513048646) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 548899) (lf 3342681) (lf 548899) (lf 548899)) (node (lf 3288670247) (lf 1116998268757737496) (lf 3288670247) (lf 3288670247)) (node (lf 130306155323589) (lf 9150611986836148224064) (lf 130306155323589) (lf 130306155323589)) (node (lf 9076870067985174806694) (lf 7674521151578461880332) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1400971) (lf 116557292929048) (lf 1400971) (lf 1400971)) (node (lf 62126769446959) (lf 1144016568389681192) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698569875) (lf 9150666047623862812768) (lf 14698569875) (lf 14698569875)) (node (lf 9372026984762097385646) (lf 101165136347158) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10403111059) (lf 126450682724363) (lf 10403111059) (lf 10403111059)) (node (lf 102816283967642) (lf 8855419034664868462636) (lf 102816283967642) (lf 102816283967642)) (node (lf 12691900407449987498008) (lf 134701985955872) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 69826438225983) (lf 936839987327189024) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 4228112411) (lf 1117010364392734806) (lf 4228112411) (lf 4228112411)) (node (lf 14295867589) (lf 1144039658134208564) (lf 14295867589) (lf 14295867589)) (node (lf 140202699579599) (lf 1103500669920936016) (lf 140202699579599) (lf 140202699579599)) (node (lf 3211559) (lf 936849888971980842) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550774955) (lf 1026938369496236056) (lf 12550774955) (lf 12550774955)) (node (lf 6375989319) (lf 9150666036628746534988) (lf 6375989319) (lf 6375989319)) (node (lf 15906463915) (lf 891813890684928012) (lf 15906463915) (lf 15906463915))) (node (node (lf 647185) (lf 102263641554984) (lf 647185) (lf 647185)) (node (lf 864788446912544912) (lf 1080980466318344232) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 121510330671253) (lf 1103472077786349576) (lf 121510330671253) (lf 121510330671253)) (node (lf 811091) (lf 7305676347593705472022) (lf 811091) (lf 811091))) (node (node (lf 10256524826167014998022) (lf 981886979388424203) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 106115691405487) (lf 1026922976333217844) (lf 106115691405487) (lf 106115691405487)) (node (lf 1558297154224275482) (lf 1103492970386636836) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260675) (lf 8781397866791225835556) (lf 3260675) (lf 3260675))) (node (node (lf 10625756950164884619280) (lf 1144037459715145824) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 98531217821735768159698950) (lf 9150503897146556252218) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1585320401054597152) (lf 6051207670890045292552) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3391797) (lf 8191327243009885143088) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074117765) (lf 3482023) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577765) (lf 1080990361923141656) (lf 130304007577765) (lf 130304007577765)) (node (lf 12396644407632502292496) (lf 9150666041026793046100) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16175177901) (lf 738671705165398036) (lf 16175177901) (lf 16175177901))) (node (node (lf 1433735) (lf 94567060111404) (lf 1433735) (lf 1433735)) (node (lf 12819308723) (lf 1080990361923141672) (lf 12819308723) (lf 12819308723)) (node (lf 119311441748167) (lf 1103475376589717516) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007269) (lf 8781587010278994346006) (lf 2007269) (lf 2007269))) (node (node (lf 48929945329673) (lf 963875882702389312) (lf 48929945329673) (lf 48929945329673)) (node (lf 35738356162593) (lf 963882476215304244) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101305051) (lf 1103489672657010736) (lf 15101305051) (lf 15101305051)) (node (lf 3326221) (lf 7969903257133114802212) (lf 3326221) (lf 3326221))) (node (node (lf 12013854883) (lf 123151745089560) (lf 12013854883) (lf 12013854883)) (node (lf 14564335753) (lf 9150666026733141884986) (lf 14564335753) (lf 14564335753)) (node (lf 15504007363) (lf 6493992579054663139336) (lf 15504007363) (lf 15504007363)) (node (lf 3260741) (lf 7453376422963449479230) (lf 3260741) (lf 3260741)))) (node (node (node (lf 22541666164741) (lf 3408255) (lf 22541666164741) (lf 22541666164741)) (node (lf 4228243495) (lf 116553870114856) (lf 4228243495) (lf 4228243495)) (node (lf 16174948497) (lf 9371981935014948159574) (lf 16174948497) (lf 16174948497)) (node (lf 13503584176538181550126) (lf 7969786154746709934100) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5436219409) (lf 1116987273641295883) (lf 5436219409) (lf 5436219409)) (node (lf 1107989974287270038) (lf 8043618180232095678508) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 9076798002144061571222) (lf 1103503964429336596) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781975) (lf 7674737332057157451802) (lf 16577781975) (lf 16577781975))) (node (node (lf 8043618172539877081226) (lf 1008922873824018516) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 13624729795) (lf 1117010363385823284) (lf 13624729795) (lf 13624729795)) (node (lf 52232909938767) (lf 1103500668712976446) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293463) (lf 1071957877524906022) (lf 3293463) (lf 3293463))) (node (node (lf 1026915284114751620) (lf 117653515960344) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8043708269824413548682) (lf 8486466149786613104704) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449927719) (lf 5682263784414951669772) (lf 7449927719) (lf 7449927719)) (node (lf 3178833) (lf 8191291228506517274698) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 90117) (lf 3342673) (lf 90117) (lf 90117)) (node (lf 88859811084653856798556166) (lf 136347495333912) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 8412697187890150195264) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407143526567) (lf 6493920523659648335884) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 9740061028098481635332) (lf 126452897726475) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12819243183) (lf 126450682724392) (lf 12819243183) (lf 12819243183)) (node (lf 6107603027) (lf 8486511200076538052698) (lf 6107603027) (lf 6107603027)) (node (lf 140203907735783) (lf 999900282278887444) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14026940553) (lf 105562176487476) (lf 14026940553) (lf 14026940553)) (node (lf 16644571321) (lf 7896071249239915102252) (lf 16644571321) (lf 16644571321)) (node (lf 53332287348821) (lf 134702523662358) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905775325369) (lf 747687700647411744) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10335977612) (lf 1117009264881107028) (lf 10335977612) (lf 10335977612)) (node (lf 8338874188302428700867) (lf 1080983764853276724) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 105785658228184424395685918) (lf 1103503967650562116) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244315) (lf 7674737338654227218470) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335429) (lf 3490139) (lf 1335429) (lf 1335429)) (node (lf 3288670217) (lf 1080976068271767576) (lf 3288670217) (lf 3288670217)) (node (lf 8707854109071898132620) (lf 9150666030031676768320) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584145449) (lf 765688905285763084) (lf 7584145449) (lf 7584145449))) (node (node (lf 81000834017446539126980612) (lf 125353386082328) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91880723694654925561987088) (lf 1026926274868150312) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1531272257522516036) (lf 9150666049822886068324) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 7583965233) (lf 999881586956828694) (lf 7583965233) (lf 7583965233))) (node (node (lf 7748434236364146507923) (lf 136347495333899) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 532533) (lf 9150611975841031946284) (lf 532533) (lf 532533)) (node (lf 15101272279) (lf 134703730999328) (lf 15101272279) (lf 15101272279)) (node (lf 140203773386943) (lf 999907975236206624) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10671579287) (lf 1080983766396960858) (lf 10671579287) (lf 10671579287)) (node (lf 15369543813) (lf 1144046255204073524) (lf 15369543813) (lf 15369543813)) (node (lf 9371954918371161129118) (lf 5534689829625983565832) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3162411) (lf 7969885246033140170794) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630585349) (lf 3457381) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131685) (lf 1008926169741606936) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966989007) (lf 9150548947436481200212) (lf 14966989007) (lf 14966989007)) (node (lf 130857723248842) (lf 7969885229540465754124) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 647215) (lf 117656804573224) (lf 647215) (lf 647215)) (node (lf 1080969475564863632) (lf 1117010363385823272) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 9003002018649834291348) (lf 1103489669972656136) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007267) (lf 972878684648833046) (lf 2007267) (lf 2007267))) (node (node (lf 14429642899) (lf 1080966174210916410) (lf 14429642899) (lf 14429642899)) (node (lf 17114341567) (lf 918839882200645684) (lf 17114341567) (lf 17114341567)) (node (lf 122610379350171) (lf 1103478676869480486) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178761) (lf 891813892295540772) (lf 3178761) (lf 3178761))) (node (node (lf 1335331) (lf 1117019159478976523) (lf 1335331) (lf 1335331)) (node (lf 127008023044291) (lf 8486466146488078221370) (lf 127008023044291) (lf 127008023044291)) (node (lf 123709958095064) (lf 7969669054559328321544) (lf 123709958095064) (lf 123709958095064)) (node (lf 3244351) (lf 999906881764573252) (lf 3244351) (lf 3244351)))) (node (node (node (lf 7231862348606289805445) (lf 3375481) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1062946280693907596) (lf 94561490010152) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 123709085573325) (lf 9150566962934502342742) (lf 123709085573325) (lf 123709085573325)) (node (lf 69826572574823) (lf 972858889278324756) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7600842271574581133446) (lf 837764098019508268) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12416508055) (lf 864785690750517292) (lf 12416508055) (lf 12416508055)) (node (lf 119311441649815) (lf 1103492968776024076) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147479) (lf 7305658335394219212826) (lf 8121147479) (lf 8121147479))) (node (node (lf 10404368998033136959498) (lf 1035933476472012864) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953567416) (lf 1008922871206674484) (lf 12953567416) (lf 12953567416)) (node (lf 15101305037) (lf 1103503966308384816) (lf 15101305037) (lf 15101305037)) (node (lf 3293455) (lf 7674611237864660615206) (lf 3293455) (lf 3293455))) (node (node (lf 29140078370853) (lf 139646432772120) (lf 29140078370853) (lf 29140078370853)) (node (lf 118761216049288) (lf 9150503900445091135552) (lf 118761216049288) (lf 118761216049288)) (node (lf 6778560549) (lf 8781397851398063046664) (lf 6778560549) (lf 6778560549)) (node (lf 3260743) (lf 7674755369545411149892) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 155655) (lf 3490133) (lf 155655) (lf 155655)) (node (lf 15503515811) (lf 1035930175722176536) (lf 15503515811) (lf 15503515811)) (node (lf 121510062301387) (lf 8412724209487914467392) (lf 121510062301387) (lf 121510062301387)) (node (lf 131407143297191) (lf 7305577262904345001996) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1138699) (lf 94560952975371) (lf 1138699) (lf 1138699)) (node (lf 16040452267) (lf 864793387331960872) (lf 16040452267) (lf 16040452267)) (node (lf 14698586323) (lf 9371972930014716657754) (lf 14698586323) (lf 14698586323)) (node (lf 140203907735727) (lf 8781541973183208931348) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1543675923) (lf 119855827861556) (lf 1543675923) (lf 1543675923)) (node (lf 105015911276715) (lf 8486367059599694495788) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332287348761) (lf 1103472078994309146) (lf 53332287348761) (lf 53332287348761)) (node (lf 1121531563521802424) (lf 909817289648668704) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14765162636) (lf 981902375571374166) (lf 14765162636) (lf 14765162636)) (node (lf 11953940561512599404548) (lf 1035951066443415604) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 140202833862875) (lf 1103500669249847366) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178785) (lf 7969903258232626429990) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597575) (lf 3277151) (lf 1597575) (lf 1597575)) (node (lf 10994466657705893576714) (lf 1026937269984591896) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5436465227) (lf 8265096220299510841420) (lf 5436465227) (lf 5436465227)) (node (lf 8120999977) (lf 8781388846397831544844) (lf 8120999977) (lf 8120999977))) (node (node (lf 13758505101) (lf 131950455947288) (lf 13758505101) (lf 13758505101)) (node (lf 106114751783085) (lf 1026932871938015272) (lf 106114751783085) (lf 106114751783085)) (node (lf 1531272257522401300) (lf 9372026979807314968678) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 132507057660081) (lf 7969732112650693017622) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10182981044251920580612) (lf 864793392096739386) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 35738356244527) (lf 9150666019036560490540) (lf 35738356244527) (lf 35738356244527)) (node (lf 136904298930389) (lf 1103473179177041956) (lf 136904298930389) (lf 136904298930389)) (node (lf 140203706269886) (lf 1071975465952673824) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 14966579351) (lf 1144034161180262490) (lf 14966579351) (lf 14966579351)) (node (lf 1630279) (lf 7896071256936496496698) (lf 1630279) (lf 1630279)) (node (lf 53332690018385) (lf 6493920521460625080328) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309867) (lf 8781623050071129653290) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630683653) (lf 3342697) (lf 4630683653) (lf 4630683653)) (node (lf 26941055082509) (lf 1035951066443415576) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 9150593983432754987092) (lf 16040714443) (lf 16040714443)) (node (lf 130857051963562) (lf 675621310113693716) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1302673) (lf 126452897726504) (lf 1302673) (lf 1302673)) (node (lf 1466531) (lf 1026943867054456872) (lf 1466531) (lf 1466531)) (node (lf 48934106488855) (lf 1103500665089097736) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023635) (lf 7674737329858134196246) (lf 2023635) (lf 2023635))) (node (node (lf 13745439023113) (lf 1116994971498381370) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819325087) (lf 1008911876090232884) (lf 12819325087) (lf 12819325087)) (node (lf 122610245066907) (lf 1103500667102363686) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293449) (lf 7674701308757696561188) (lf 3293449) (lf 3293449))) (node (node (lf 3422871587) (lf 94560953106456) (lf 3422871587) (lf 3422871587)) (node (lf 13356277897) (lf 9371927876426256826426) (lf 13356277897) (lf 13356277897)) (node (lf 6913040483) (lf 792708304429383688) (lf 6913040483) (lf 6913040483)) (node (lf 3350935) (lf 1071965575314260038) (lf 3350935) (lf 3350935)))) (node (node (node (lf 319495) (lf 3506553) (lf 319495) (lf 319495)) (node (lf 3288719403) (lf 1008900880973791272) (lf 3288719403) (lf 3288719403)) (node (lf 16174948557) (lf 9150593984532266614870) (lf 16174948557) (lf 16174948557)) (node (lf 69826438291535) (lf 828752501322055700) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3288473613) (lf 963864887317676076) (lf 3288473613) (lf 3288473613)) (node (lf 12819259543) (lf 1008900880973856812) (lf 12819259543) (lf 12819259543)) (node (lf 118211661586583) (lf 1103464382010146836) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114800375) (lf 8191120065332397817882) (lf 17114800375) (lf 17114800375))) (node (node (lf 12550660251) (lf 1116998269764829248) (lf 12550660251) (lf 12550660251)) (node (lf 4765294659) (lf 1117009263874179124) (lf 4765294659) (lf 4765294659)) (node (lf 1810637) (lf 134703731900490) (lf 1810637) (lf 1810637)) (node (lf 3227925) (lf 855785095410728998) (lf 3227925) (lf 3227925))) (node (node (lf 88255274378863047984037892) (lf 1008900880973791256) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12175202411205714526218) (lf 8265096213702441074752) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1099008066820260036) (lf 999900281473581064) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3195211) (lf 8781560015069509140550) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548875) (lf 3178841) (lf 548875) (lf 548875)) (node (lf 22542605918217) (lf 1008911876090232856) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713566560397) (lf 9371954901322555981888) (lf 112713566560397) (lf 112713566560397)) (node (lf 1071983720075411622) (lf 8191020978444014092300) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 614411) (lf 105557411430407) (lf 614411) (lf 614411)) (node (lf 1450033) (lf 1035930175722176552) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 9150612004428334268512) (lf 14430134467) (lf 14430134467)) (node (lf 17114718415) (lf 8781623037976501747732) (lf 17114718415) (lf 17114718415))) (node (node (lf 10403094675) (lf 125353386082356) (lf 10403094675) (lf 10403094675)) (node (lf 104466155454634) (lf 8265096202707324796972) (lf 104466155454634) (lf 104466155454634)) (node (lf 66526426865689) (lf 1103489671180615706) (lf 66526426865689) (lf 66526426865689)) (node (lf 1941725) (lf 792724797103849504) (lf 1941725) (lf 1941725))) (node (node (lf 4228128799) (lf 1035945571099918422) (lf 4228128799) (lf 4228128799)) (node (lf 15369543875) (lf 1035953265466703924) (lf 15369543875) (lf 15369543875)) (node (lf 140202833862815) (lf 1103500669518282826) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326241) (lf 8781650069469870669862) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1335443) (lf 3408225) (lf 1335443) (lf 1335443)) (node (lf 11745468587) (lf 1144030862041055256) (lf 11745468587) (lf 11745468587)) (node (lf 5302214727) (lf 9150593979034708475980) (lf 5302214727) (lf 5302214727)) (node (lf 1621361844068073512) (lf 7969759128750899150860) (lf 1621361844068073512) (lf 1621361844068073512))) (node (node (lf 7527046280383705464964) (lf 94567060045864) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132504104607917) (lf 1008922871206674472) (lf 132504104607917) (lf 132504104607917)) (node (lf 121510599237829) (lf 1103463281693196296) (lf 121510599237829) (lf 121510599237829)) (node (lf 132507124760752) (lf 7674593214670058078230) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1237015) (lf 954865381221548043) (lf 1237015) (lf 1237015)) (node (lf 11732696719620923834398) (lf 963872580610506804) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1794139) (lf 1103486373316771876) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 7453232293481722200100) (lf 3195139) (lf 3195139))) (node (node (lf 53328528744465) (lf 1117015860944044039) (lf 53328528744465) (lf 53328528744465)) (node (lf 12027736546106338197510) (lf 8855301948771138011194) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1585320401457315920) (lf 7969660047360073564168) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260721) (lf 7969885249331675054128) (lf 3260721) (lf 3260721)))) (node (node (node (lf 11074084997) (lf 3285391) (lf 11074084997) (lf 11074084997)) (node (lf 95119232770189) (lf 1035953265466703896) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 9150611997831264501844) (lf 1712209) (lf 1712209)) (node (lf 1941677) (lf 7674521155976508391444) (lf 1941677) (lf 1941677))) (node (node (lf 1433739) (lf 136348502523944) (lf 1433739) (lf 1433739)) (node (lf 29140480991253) (lf 1080989262411497512) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215151126) (lf 134699569905676) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1728691) (lf 7969903249436533407766) (lf 1728691) (lf 1728691))) (node (node (lf 48929945346057) (lf 918839882200645643) (lf 48929945346057) (lf 48929945346057)) (node (lf 17114325151) (lf 1116998268757737524) (lf 17114325151) (lf 17114325151)) (node (lf 999920078253867162) (lf 1103500667370799146) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244301) (lf 7969885242734605287460) (lf 3244301) (lf 3244301))) (node (node (lf 12013838499) (lf 116553870016536) (lf 12013838499) (lf 12013838499)) (node (lf 14564335813) (lf 9150611983537613340730) (lf 14564335813) (lf 14564335813)) (node (lf 15369789635) (lf 972852292208558088) (lf 15369789635) (lf 15369789635)) (node (lf 3178821) (lf 1071971072872398928) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1368199) (lf 3416479) (lf 1368199) (lf 1368199)) (node (lf 3154468903) (lf 1144008871808172072) (lf 3154468903) (lf 3154468903)) (node (lf 132505178579089) (lf 9371972927815693402198) (lf 132505178579089) (lf 132505178579089)) (node (lf 13503521126143398363182) (lf 828753600833699860) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 5435957257) (lf 1026915279751708683) (lf 5435957257) (lf 5435957257)) (node (lf 16577454231) (lf 1116987273641361452) (lf 16577454231) (lf 16577454231)) (node (lf 135804116066455) (lf 134702523645972) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783975) (lf 7674728324857902694426) (lf 17114783975) (lf 17114783975))) (node (node (lf 14698373275) (lf 1035940071326973963) (lf 14698373275) (lf 14698373275)) (node (lf 13624713411) (lf 1026938369496236084) (lf 13624713411) (lf 13624713411)) (node (lf 69825498701911) (lf 134706147819630) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211543) (lf 936849888703545382) (lf 3211543) (lf 3211543))) (node (node (lf 125355869642914) (lf 105557411659800) (lf 125355869642914) (lf 125355869642914)) (node (lf 14698520779) (lf 8043744292016778559552) (lf 14698520779) (lf 14698520779)) (node (lf 1099008066820014244) (lf 8191327221019652587528) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3391821) (lf 8781623065464292442182) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2751782921) (lf 963882476215304216) (lf 2751782921) (lf 2751782921)) (node (lf 114912724033677) (lf 9371972915721065496640) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584145509) (lf 7969669056758351577100) (lf 7584145509) (lf 7584145509))) (node (node (lf 1663115) (lf 117656804573208) (lf 1663115) (lf 1663115)) (node (lf 35737416605737) (lf 954868679756480552) (lf 35737416605737) (lf 35737416605737)) (node (lf 8043744303020015894674) (lf 9372063005305799114848) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1974385) (lf 855766396733489174) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 131950455947316) (lf 12013723795) (lf 12013723795)) (node (lf 855786745484361882) (lf 8412724198492798189612) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12691900407449987481624) (lf 16443179040) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 1720444884563640414) (lf 972874282441244704) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 6375596059) (lf 1144031962157006934) (lf 6375596059) (lf 6375596059)) (node (lf 15369609413) (lf 1080990361923141684) (lf 15369609413) (lf 15369609413)) (node (lf 140202699579551) (lf 1103512764549021776) (lf 140202699579551) (lf 140202699579551)) (node (lf 3227943) (lf 972878685991010346) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 12550791339) (lf 1035945568885194776) (lf 12550791339) (lf 12550791339)) (node (lf 7449731143) (lf 9372062994310682837068) (lf 7449731143) (lf 7449731143)) (node (lf 16040878283) (lf 972878683977744396) (lf 16040878283) (lf 16040878283))) (node (node (lf 253963) (lf 102263909990440) (lf 253963) (lf 253963)) (node (lf 1080969475564880044) (lf 1117009263874179112) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 9003002018649834406084) (lf 1103473177297993736) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 811059) (lf 7674611229068567592982) (lf 811059) (lf 811059))) (node (node (lf 84023517438318590189256710) (lf 1008908580172857402) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106115691405471) (lf 1035930175722176564) (lf 106115691405471) (lf 106115691405471)) (node (lf 1558297154224209946) (lf 1103496268921569316) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3318163) (lf 7674611236765148987428) (lf 3318163) (lf 3318163))) (node (node (lf 10625756967207516225560) (lf 1035953265466703883) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 14430036163) (lf 8265096210403906191418) (lf 14430036163) (lf 14430036163)) (node (lf 123710025212121) (lf 6124994647185017716744) (lf 123710025212121) (lf 123710025212121)) (node (lf 3473717) (lf 8781623053369664536624) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13221601413) (lf 3359091) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577741) (lf 1117019159478976536) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396716465226540220432) (lf 9372062998708729348180) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 15906676941) (lf 747678904554356756) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695879) (lf 94561490010123) (lf 1695879) (lf 1695879)) (node (lf 12416606375) (lf 1117019159478976552) (lf 12416606375) (lf 12416606375)) (node (lf 119311441748119) (lf 1103478675124649996) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007253) (lf 8191327228716233981974) (lf 2007253) (lf 2007253))) (node (node (lf 48930482233353) (lf 981890280943468608) (lf 48930482233353) (lf 48930482233353)) (node (lf 4362477601) (lf 1026932871938015284) (lf 4362477601) (lf 4362477601)) (node (lf 14832853205) (lf 1103490772168654896) (lf 14832853205) (lf 14832853205)) (node (lf 3162383) (lf 8781559996377811468324) (lf 3162383) (lf 3162383))) (node (node (lf 15235080355) (lf 125351036780568) (lf 15235080355) (lf 15235080355)) (node (lf 118761216065732) (lf 9372062984415078187066) (lf 118761216065732) (lf 118761216065732)) (node (lf 15504007331) (lf 828752500516749320) (lf 15504007331) (lf 15504007331)) (node (lf 3342661) (lf 7674737351848366751806) (lf 3342661) (lf 3342661)))) (node (node (node (lf 22541666230281) (lf 3441023) (lf 22541666230281) (lf 22541666230281)) (node (lf 7449468967) (lf 117653515960360) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353681) (lf 9150666042126304673878) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194343) (lf 882806691967041556) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731940489) (lf 1144008871808172043) (lf 9731940489) (lf 9731940489)) (node (lf 1107986675349635222) (lf 8264979109117012951084) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9076770979996205891734) (lf 134700240994326) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023655) (lf 7969903251635556663322) (lf 2023655) (lf 2023655))) (node (node (lf 10403094669) (lf 1026937272333533268) (lf 10403094669) (lf 10403094669)) (node (lf 14161600707) (lf 1144031961552699444) (lf 14161600707) (lf 14161600707)) (node (lf 69825364451415) (lf 1103503967247908926) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326231) (lf 7305766428382346068006) (lf 3326231) (lf 3326231))) (node (node (lf 125355869642884) (lf 123151745187864) (lf 125355869642884) (lf 125355869642884)) (node (lf 1679437) (lf 8855401031261475225664) (lf 1679437) (lf 1679437)) (node (lf 6912794663) (lf 666609712812425228) (lf 6912794663) (lf 6912794663)) (node (lf 3211601) (lf 8191327257303536304202) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 155653) (lf 3375445) (lf 155653) (lf 155653)) (node (lf 10847144904496058220550) (lf 139646432870424) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1495239061920104460) (lf 8855419045659984740416) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 127008828350631) (lf 828743704692031500) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 9740061028098951421958) (lf 136348502523915) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 16040468655) (lf 131948911951912) (lf 16040468655) (lf 16040468655)) (node (lf 6107619411) (lf 9150593986731289870426) (lf 6107619411) (lf 6107619411)) (node (lf 132507192058063) (lf 1071957876316946452) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14027202705) (lf 105557411659787) (lf 14027202705) (lf 14027202705)) (node (lf 1531963) (lf 8043645201829859950636) (lf 1531963) (lf 1531963)) (node (lf 66526426882133) (lf 1103489670912180246) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905708437720) (lf 792723697592205344) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 14765211796) (lf 1117009263874179083) (lf 14765211796) (lf 14765211796)) (node (lf 1613893) (lf 1117012562409111604) (lf 1613893) (lf 1613893)) (node (lf 105785658223678075989245982) (lf 1103512763743715396) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3277083) (lf 8191246172719034187814) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597573) (lf 3162463) (lf 1597573) (lf 1597573)) (node (lf 32438747504683) (lf 1117004865827602456) (lf 32438747504683) (lf 32438747504683)) (node (lf 8707854107422429315212) (lf 9372026958916594040896) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121016361) (lf 6125057699778824273932) (lf 8121016361) (lf 8121016361))) (node (node (lf 9887797121270329483274) (lf 125351036649483) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 91882494582086001678942224) (lf 1035933474257109032) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1531272257522515988) (lf 9372026978707803340900) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 132507192107217) (lf 1071939182068498454) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1220629) (lf 136348770959412) (lf 1220629) (lf 1220629)) (node (lf 532525) (lf 8855473077860397006892) (lf 532525) (lf 532525)) (node (lf 136904298930391) (lf 134704133701664) (lf 136904298930391) (lf 136904298930391)) (node (lf 140204243271902) (lf 1071965570347876384) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 12819095707) (lf 1080983766665396314) (lf 12819095707) (lf 12819095707)) (node (lf 125908377247941) (lf 1144050653250650164) (lf 125908377247941) (lf 125908377247941)) (node (lf 9371954918370892693662) (lf 666607513789169672) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3195179) (lf 8781541985277836836906) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1409392645) (lf 3506533) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131661) (lf 1080983764853276696) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040730831) (lf 8412724220483030745172) (lf 16040730831) (lf 16040730831)) (node (lf 130857723248810) (lf 8781541968785162420236) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 81605370723245044590002182) (lf 123151745089543) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466419) (lf 1144031961552699432) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 1103490769484300296) (lf 1761367) (lf 1761367)) (node (lf 2007251) (lf 999900282413105174) (lf 2007251) (lf 2007251))) (node (node (lf 14429708439) (lf 1080966172666970123) (lf 14429708439) (lf 14429708439)) (node (lf 140200686117039) (lf 954868679756480564) (lf 140200686117039) (lf 140200686117039)) (node (lf 121510733439179) (lf 134702523793446) (lf 121510733439179) (lf 121510733439179)) (node (lf 3211529) (lf 972878685588357156) (lf 3211529) (lf 3211529))) (node (node (lf 2617548835) (lf 1144040757645852683) (lf 2617548835) (lf 2617548835)) (node (lf 8486466157489704943750) (lf 9150548933142830039098) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 123709958095056) (lf 8191029983444245594120) (lf 123709958095056) (lf 123709958095056)) (node (lf 3277119) (lf 909835988728627270) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1105927) (lf 3408249) (lf 1105927) (lf 1105927)) (node (lf 1062944631225090188) (lf 837764092583575592) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101206735) (lf 8412724221582542372950) (lf 15101206735) (lf 15101206735)) (node (lf 62129856897071) (lf 999880487445200916) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1187857) (lf 864785690750451723) (lf 1187857) (lf 1187857)) (node (lf 16577405095) (lf 954857684640104492) (lf 16577405095) (lf 16577405095)) (node (lf 135804250415255) (lf 1103496267310956556) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800679) (lf 7674593216869081333786) (lf 8523800679) (lf 8523800679))) (node (node (lf 10404369013426501148682) (lf 1035933474257109003) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12953567408) (lf 1026937269984591924) (lf 12953567408) (lf 12953567408)) (node (lf 1843421) (lf 134702926594110) (lf 1843421) (lf 1843421)) (node (lf 3326223) (lf 828759099599880230) (lf 3326223) (lf 3326223))) (node (node (lf 55528357437477) (lf 94561490010136) (lf 55528357437477) (lf 55528357437477)) (node (lf 1663051) (lf 9371864829330008408128) (lf 1663051) (lf 1663051)) (node (lf 1603336999258325028) (lf 828759097586614280) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3293511) (lf 7674755370644922777670) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548871) (lf 3359063) (lf 548871) (lf 548871)) (node (lf 15503581351) (lf 1116994970222805016) (lf 15503581351) (lf 15503581351)) (node (lf 130306155323595) (lf 8486511185782886891584) (lf 130306155323595) (lf 130306155323595)) (node (lf 135805189808295) (lf 7453151215494289850380) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 106507) (lf 9060122648) (lf 106507) (lf 106507)) (node (lf 12819226791) (lf 954865381221548072) (lf 12819226791) (lf 12819226791)) (node (lf 14295916739) (lf 9372063002007264231514) (lf 14295916739) (lf 14295916739)) (node (lf 17114718439) (lf 7674755343157132083220) (lf 17114718439) (lf 17114718439))) (node (node (lf 1812111379) (lf 119856096297012) (lf 1812111379) (lf 1812111379)) (node (lf 105015911276699) (lf 8855301941074556616748) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426882073) (lf 1103478676064174106) (lf 66526426882073) (lf 66526426882073)) (node (lf 136905573990584) (lf 936838887815544864) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1302559) (lf 1008923970718318599) (lf 1302559) (lf 1302559)) (node (lf 11953940565910645915652) (lf 1080987063388209204) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 123710025195679) (lf 1103503967784779846) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211553) (lf 7969930279830390702118) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1204363) (lf 3318163) (lf 1204363) (lf 1204363)) (node (lf 10994520702001000833034) (lf 1035944469373550616) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 5436465223) (lf 9150539935839179931724) (lf 5436465223) (lf 5436465223)) (node (lf 8121098281) (lf 828753600296828940) (lf 8121098281) (lf 8121098281))) (node (node (lf 11610988677) (lf 136348502523928) (lf 11610988677) (lf 11610988677)) (node (lf 132503030849709) (lf 1035940071326973992) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311307530437) (lf 9372063008604333998182) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507124990160) (lf 6494001593950499291158) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 14295408787) (lf 864793387331960843) (lf 14295408787) (lf 14295408787)) (node (lf 69823350956091) (lf 864793387331960884) (lf 69823350956091) (lf 69823350956091)) (node (lf 16711885013) (lf 1103475378200330276) (lf 16711885013) (lf 16711885013)) (node (lf 1148553160883421374) (lf 6494001601647080685604) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 14966841503) (lf 1035951068658057312) (lf 14966841503) (lf 14966841503)) (node (lf 56630687883331) (lf 8043645209526441345082) (lf 56630687883331) (lf 56630687883331)) (node (lf 53332690018337) (lf 828743704423596040) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178801) (lf 891813893100847152) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630814725) (lf 3162479) (lf 4630814725) (lf 4630814725)) (node (lf 3288702989) (lf 1080987063388209176) (lf 3288702989) (lf 3288702989)) (node (lf 14966972615) (lf 9371954912317672259668) (lf 14966972615) (lf 14966972615)) (node (lf 1974509) (lf 6124994653782087483412) (lf 1974509) (lf 1974509))) (node (node (lf 1433745) (lf 126450682626059) (lf 1433745) (lf 1433745)) (node (lf 1466515) (lf 1035951066443415592) (lf 1466515) (lf 1466515)) (node (lf 47834326425623) (lf 1103503963624030216) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023603) (lf 8191246163922941165590) (lf 2023603) (lf 2023603))) (node (node (lf 48929945346069) (lf 1144016568994218042) (lf 48929945346069) (lf 48929945346069)) (node (lf 17114325179) (lf 1026926274868150324) (lf 17114325179) (lf 17114325179)) (node (lf 122610245001371) (lf 1103478677137915946) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326217) (lf 8191210142822503530532) (lf 3326217) (lf 3326217))) (node (node (lf 6644097059) (lf 3489988632) (lf 6644097059) (lf 6644097059)) (node (lf 14564335815) (lf 9150593969139103825978) (lf 14564335815) (lf 14564335815)) (node (lf 6913024035) (lf 101164196823048) (lf 6913024035) (lf 6913024035)) (node (lf 3506497) (lf 936859785516154954) (lf 3506497) (lf 3506497)))) (node (node (node (lf 581639) (lf 3539321) (lf 581639) (lf 581639)) (node (lf 3288719399) (lf 1026915279751708712) (lf 3288719399) (lf 3288719399)) (node (lf 14027432081) (lf 8486529212276024311894) (lf 14027432081) (lf 14027432081)) (node (lf 69826438291503) (lf 7010501419716539875348) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5435957261) (lf 981879282806915083) (lf 5435957261) (lf 5435957261)) (node (lf 12013854871) (lf 1026915279751774252) (lf 12013854871) (lf 12013854871)) (node (lf 135804653068487) (lf 134700106776596) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712130791) (lf 972878684917268506) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698143899) (lf 1116998268757737483) (lf 14698143899) (lf 14698143899)) (node (lf 5033730115) (lf 1144030862041055284) (lf 5033730115) (lf 5033730115)) (node (lf 1826911) (lf 134704134553680) (lf 1826911) (lf 1826911)) (node (lf 3277077) (lf 882806693175001126) (lf 3277077) (lf 3277077))) (node (node (lf 125905692565667) (lf 1026915279751708696) (lf 125905692565667) (lf 125905692565667)) (node (lf 12175256455500821782538) (lf 8412670166292385923136) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1099008066820260004) (lf 8191246156226359771144) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3244363) (lf 7969930297422576746566) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 286739) (lf 3227993) (lf 286739) (lf 286739)) (node (lf 2751782949) (lf 1026926274868150296) (lf 2751782949) (lf 2751782949)) (node (lf 121509793849485) (lf 8486529200181396406336) (lf 121509793849485) (lf 121509793849485)) (node (lf 1108012517094375590) (lf 8781316788803793485836) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1155211) (lf 105562176487448) (lf 1155211) (lf 1155211)) (node (lf 35737416622125) (lf 1080966172666970152) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430134419) (lf 9371972933313251541088) (lf 14430134419) (lf 14430134419)) (node (lf 17114718383) (lf 747680004065984534) (lf 17114718383) (lf 17114718383))) (node (node (lf 12013707411) (lf 125351036878859) (lf 12013707411) (lf 12013707411)) (node (lf 104466155454618) (lf 9150539918246993887276) (lf 104466155454618) (lf 104466155454618)) (node (lf 66526963769369) (lf 1103500666297057306) (lf 66526963769369) (lf 66526963769369)) (node (lf 16376496348) (lf 101166210138144) (lf 16376496348) (lf 16376496348))) (node (node (lf 6375612447) (lf 1035945568885194763) (lf 6375612447) (lf 6375612447)) (node (lf 117111747289283) (lf 1080989262411497524) (lf 117111747289283) (lf 117111747289283)) (node (lf 122610245099727) (lf 1103503968053215306) (lf 122610245099727) (lf 122610245099727)) (node (lf 3227941) (lf 7969786166841337839658) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597587) (lf 3440993) (lf 1597587) (lf 1597587)) (node (lf 102815948431523) (lf 981902372551442456) (lf 102815948431523) (lf 102815948431523)) (node (lf 6375989323) (lf 9150611993433217990732) (lf 6375989323) (lf 6375989323)) (node (lf 1621361844068057128) (lf 8191120057635816423436) (lf 1621361844068057128) (lf 1621361844068057128))) (node (node (lf 253969) (lf 9060122664) (lf 253969) (lf 253969)) (node (lf 132503030833297) (lf 1026937269984591912) (lf 132503030833297) (lf 132503030833297)) (node (lf 121510599237781) (lf 1103464381204840456) (lf 121510599237781) (lf 121510599237781)) (node (lf 132506990543024) (lf 7969741119849947774998) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 47830433718291) (lf 963872583899070522) (lf 47830433718291) (lf 47830433718291)) (node (lf 11732696719070832476190) (lf 981886979388424244) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 52232909840411) (lf 1103489671851704356) (lf 52232909840411) (lf 52232909840411)) (node (lf 3219847) (lf 7674593222366639472676) (lf 3219847) (lf 3219847))) (node (node (lf 53330676293657) (lf 1117015861950873696) (lf 53330676293657) (lf 53330676293657)) (node (lf 12027736550504384708614) (lf 9150449853951027707962) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1585320401457315872) (lf 8191020976244990836744) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3309873) (lf 8781541988576371720240) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221568645) (lf 3309935) (lf 13221568645) (lf 13221568645)) (node (lf 130303739125901) (lf 1080989262411497496) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192783) (lf 8855473099850629562452) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177957) (lf 7969669061156398088212) (lf 16175177957) (lf 16175177957))) (node (node (lf 1695883) (lf 139647037456424) (lf 1695883) (lf 1695883)) (node (lf 3557072917) (lf 1117018059967332392) (lf 3557072917) (lf 3557072917)) (node (lf 103367511405016791359471638) (lf 1103472078054785036) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1108019663920054450) (lf 8191264178321450680342) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 18143619751945) (lf 954868683179196480) (lf 18143619751945) (lf 18143619751945)) (node (lf 9371810785588751483038) (lf 1144019866924613684) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 999920078253801626) (lf 134702523875376) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3260685) (lf 8191246171619522560036) (lf 3260685) (lf 3260685))) (node (node (lf 15235063971) (lf 117653515862040) (lf 15235063971) (lf 15235063971)) (node (lf 14027366537) (lf 9150620990736868098106) (lf 14027366537) (lf 14027366537)) (node (lf 15369789603) (lf 999873890375434248) (lf 15369789603) (lf 15369789603)) (node (lf 3195205) (lf 999917876880851032) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1630343) (lf 3359103) (lf 1630343) (lf 1630343)) (node (lf 4228243499) (lf 102258474123304) (lf 4228243499) (lf 4228243499)) (node (lf 16175079633) (lf 8855473100950141190230) (lf 16175079633) (lf 16175079633)) (node (lf 13503584177088541343790) (lf 7674593213570546450452) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 3288604689) (lf 1035922479140667403) (lf 3288604689) (lf 3288604689)) (node (lf 855785096216887446) (lf 1144008871808237612) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 9076798002144061571270) (lf 1103496267847827476) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114783959) (lf 7969876230037792391194) (lf 17114783959) (lf 17114783959))) (node (node (lf 120409073901723) (lf 1144026463994478603) (lf 120409073901723) (lf 120409073901723)) (node (lf 14161584323) (lf 1035945568885194804) (lf 14161584323) (lf 14161584323)) (node (lf 69825498701903) (lf 1103489673596534846) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227927) (lf 972878685722574886) (lf 3227927) (lf 3227927))) (node (node (lf 1026915284114751620) (lf 112155286732824) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410416439491) (lf 8265105220901695832128) (lf 120410416439491) (lf 120410416439491)) (node (lf 1892455) (lf 8781650052977196253192) (lf 1892455) (lf 1892455)) (node (lf 3440973) (lf 8781650087062056714310) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 1106053) (lf 1106053)) (node (lf 26940786647049) (lf 1008918473160097816) (lf 26940786647049) (lf 26940786647049)) (node (lf 130306155323533) (lf 8855473088855513284672) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121016421) (lf 6272586616372495335436) (lf 8121016421) (lf 8121016421))) (node (node (lf 1155085) (lf 119855827861528) (lf 1155085) (lf 1155085)) (node (lf 62125695672361) (lf 963875879145439272) (lf 62125695672361) (lf 62125695672361)) (node (lf 1744981) (lf 8855473108646722584676) (lf 1744981) (lf 1744981)) (node (lf 7584211025) (lf 891795194289324054) (lf 7584211025) (lf 7584211025))) (node (node (lf 14161207443) (lf 131948911951883) (lf 14161207443) (lf 14161207443)) (node (lf 532539) (lf 9150593961442522431532) (lf 532539) (lf 532539)) (node (lf 123709622509781) (lf 134702925594656) (lf 123709622509781) (lf 123709622509781)) (node (lf 1720444884563509310) (lf 118759604551712) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 4228112407) (lf 1144031961552699403) (lf 4228112407) (lf 4228112407)) (node (lf 13758931077) (lf 1117019159478976564) (lf 13758931077) (lf 13758931077)) (node (lf 9371954918371161194702) (lf 1103503968992739416) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3260711) (lf 7969876238833885413418) (lf 3260711) (lf 3260711)))) (node (node (node (lf 872488965) (lf 3375461) (lf 872488965) (lf 872488965)) (node (lf 12550758563) (lf 1080981565829988376) (lf 12550758563) (lf 12550758563)) (node (lf 7449862223) (lf 8265105231896812109908) (lf 7449862223) (lf 7449862223)) (node (lf 16040878251) (lf 7969849200743446724620) (lf 16040878251) (lf 16040878251))) (node (node (lf 385035) (lf 105562176487464) (lf 385035) (lf 385035)) (node (lf 1080961229026328720) (lf 1008923970718318632) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9003002018649834406036) (lf 1103478674856214536) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 679987) (lf 7969759134248457289750) (lf 679987) (lf 679987))) (node (node (lf 10256777031044749778950) (lf 1026922978682372154) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 140200686117051) (lf 1080966172666970164) (lf 140200686117051) (lf 140200686117051)) (node (lf 1558295504352788506) (lf 1103500666968145956) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3350935) (lf 7969759141945038684196) (lf 3350935) (lf 3350935))) (node (node (lf 10625756967207516225552) (lf 1117018059967332363) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15503777987) (lf 8855392020763685584954) (lf 15503777987) (lf 15503777987)) (node (lf 123710025212113) (lf 6493929528659879837704) (lf 123710025212113) (lf 123710025212113)) (node (lf 3506485) (lf 972881985465417790) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11074183301) (lf 3391859) (lf 11074183301) (lf 11074183301)) (node (lf 130303739076749) (lf 1117024657037197336) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396716473473078771728) (lf 8265123247394833252438) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 15906676909) (lf 792714901499150356) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433759) (lf 94567328546860) (lf 1433759) (lf 1433759)) (node (lf 12416606359) (lf 1144040757645852712) (lf 12416606359) (lf 12416606359)) (node (lf 122610110881991) (lf 134702523580428) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023543) (lf 8781623039076013375510) (lf 2023543) (lf 2023543))) (node (node (lf 10330573015638421438472) (lf 981890277923356683) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1441187619047604256) (lf 1117004865827602484) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14832853197) (lf 1103492971191943216) (lf 14832853197) (lf 14832853197)) (node (lf 3211535) (lf 8781587017975575740452) (lf 3211535) (lf 3211535))) (node (node (lf 12013887651) (lf 126450682626072) (lf 12013887651) (lf 12013887651)) (node (lf 114362498449544) (lf 7896125303430559924288) (lf 114362498449544) (lf 114362498449544)) (node (lf 1859779) (lf 6494001586253917896712) (lf 1859779) (lf 1859779)) (node (lf 3162439) (lf 7969930293024530235454) (lf 3162439) (lf 3162439)))) (node (node (node (lf 79790579942186610048679940) (lf 3506559) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7449600047) (lf 119852807651368) (lf 7449600047) (lf 7449600047)) (node (lf 8855446076609906966672) (lf 9372026971011221946454) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 17114734831) (lf 891813891221798932) (lf 17114734831) (lf 17114734831))) (node (node (lf 11879456909) (lf 102263641554996) (lf 11879456909) (lf 11879456909)) (node (lf 1107989974287171734) (lf 9150422824656682041388) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 9076798002144061472918) (lf 1103472078725873686) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023639) (lf 7969930273233320935450) (lf 2023639) (lf 2023639))) (node (node (lf 14832328853) (lf 1026937272601968724) (lf 14832328853) (lf 14832328853)) (node (lf 15235342531) (lf 1008926169741606964) (lf 15235342531) (lf 15235342531)) (node (lf 69825364418639) (lf 1103490773510832196) (lf 69825364418639) (lf 69825364418639)) (node (lf 3490073) (lf 7674701309857208188966) (lf 3490073) (lf 3490073))) (node (node (lf 56627600613411) (lf 125351036878872) (lf 56627600613411) (lf 56627600613411)) (node (lf 44535388921925) (lf 9150548936441364922432) (lf 44535388921925) (lf 44535388921925)) (node (lf 61029808365639) (lf 6051198665889813790732) (lf 61029808365639) (lf 61029808365639)) (node (lf 3244369) (lf 8781623067663315697738) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 286725) (lf 3391829) (lf 286725) (lf 286725)) (node (lf 10847144907794660253702) (lf 864793387331960856) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1495237412451287052) (lf 9150566950839874437184) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 135805726941383) (lf 7010429357724455305228) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 9731907717) (lf 9060024344) (lf 9731907717) (lf 9731907717)) (node (lf 11745452199) (lf 136347495333928) (lf 11745452199) (lf 11745452199)) (node (lf 5839151123) (lf 8486529214475047567450) (lf 5839151123) (lf 5839151123)) (node (lf 132507192058031) (lf 7453376399873705295892) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 936845489248239752) (lf 116557292929076) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 4228341787) (lf 8265006130714777223212) (lf 4228341787) (lf 4228341787)) (node (lf 48934106603545) (lf 1103496267982045206) (lf 48934106603545) (lf 48934106603545)) (node (lf 136905708437688) (lf 855774093314916384) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14765211788) (lf 1117009265149542484) (lf 14765211788) (lf 14765211788)) (node (lf 55531042086981) (lf 1144034160575987764) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025195735) (lf 1103492972668338246) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293467) (lf 8781541983078813581350) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1204359) (lf 3211615) (lf 1204359) (lf 1204359)) (node (lf 32438613270563) (lf 963886874261880856) (lf 32438613270563) (lf 32438613270563)) (node (lf 8707854109071898083468) (lf 9372062987713613070400) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8121098341) (lf 7010501415318493364236) (lf 8121098341) (lf 8121098341))) (node (node (lf 9731940485) (lf 126452897726488) (lf 9731940485) (lf 9731940485)) (node (lf 91882494649641645491191824) (lf 1080969471201902632) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12544182333624451366932) (lf 9372063007504822370404) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 132507192107185) (lf 7305649325995941199894) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 46732801155093) (lf 139647037456436) (lf 46732801155093) (lf 46732801155093)) (node (lf 434221) (lf 9150620983040286703660) (lf 434221) (lf 434221)) (node (lf 16711885015) (lf 134704670638112) (lf 16711885015) (lf 16711885015)) (node (lf 140204243271870) (lf 972888576092618784) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 14966579355) (lf 1117012562409111563) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182341) (lf 7527136375461634375738) (lf 125908377182341) (lf 125908377182341)) (node (lf 9371950412022486253726) (lf 6051198663690790535176) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3244331) (lf 7969903260431649685546) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483134469) (lf 3228009) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 1144034160575987736) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 8486511196778003169364) (lf 13893198023) (lf 13893198023)) (node (lf 130857723052202) (lf 7969903243938975268876) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1187979) (lf 123154362794024) (lf 1187979) (lf 1187979)) (node (lf 3959857203) (lf 1026940568519524392) (lf 3959857203) (lf 3959857203)) (node (lf 52232775721031) (lf 1103492968507588616) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007219) (lf 7674728322658879438870) (lf 2007219) (lf 2007219))) (node (node (lf 963857191810515078) (lf 1116994971229945914) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 140200686117023) (lf 963875879145439284) (lf 140200686117023) (lf 140200686117023)) (node (lf 121510733373595) (lf 1103489671985922086) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227913) (lf 7305766427282834440228) (lf 3227913) (lf 3227913))) (node (node (lf 2885984291) (lf 1117024658043895920) (lf 2885984291) (lf 2885984291)) (node (lf 14027382981) (lf 8855419042361449857082) (lf 14027382981) (lf 14027382981)) (node (lf 123709958062288) (lf 738665108095631368) (lf 123709958062288) (lf 123709958062288)) (node (lf 3309887) (lf 936857586492899398) (lf 3309887) (lf 3309887)))) (node (node (node (lf 73735) (lf 3424633) (lf 73735) (lf 73735)) (node (lf 1062946280693858444) (lf 864785690750451752) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16174948559) (lf 8486511197877514797142) (lf 16174948559) (lf 16174948559)) (node (lf 69826572574799) (lf 6125057704176870785044) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1140957193) (lf 918828887084204043) (lf 1140957193) (lf 1140957193)) (node (lf 16577405079) (lf 963864884029063212) (lf 16577405079) (lf 16577405079)) (node (lf 122609976631495) (lf 1103500665357533196) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523800663) (lf 7674611231267590848538) (lf 8523800663) (lf 8523800663))) (node (node (lf 85232590957989897410068490) (lf 1080969472745799744) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953518256) (lf 1035944469373550644) (lf 12953518256) (lf 12953518256)) (node (lf 14832804045) (lf 134703329247300) (lf 14832804045) (lf 14832804045)) (node (lf 3178773) (lf 7305703377987562766374) (lf 3178773) (lf 3178773))) (node (node (lf 55528894308389) (lf 864785690750451736) (lf 55528894308389) (lf 55528894308389)) (node (lf 50033081294923) (lf 7896161332227578953792) (lf 50033081294923) (lf 50033081294923)) (node (lf 125909316706469) (lf 7305703361494888349704) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342663) (lf 7969903275824812474438) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 155659) (lf 3424599) (lf 155659) (lf 155659)) (node (lf 1035923583015338118) (lf 963875879145439256) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724082829) (lf 8855446067257749012544) (lf 114912724082829) (lf 114912724082829)) (node (lf 1108016365720846534) (lf 7674512144379207122956) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 221195) (lf 102263641554968) (lf 221195) (lf 221195)) (node (lf 16040452263) (lf 981886979388424232) (lf 16040452263) (lf 16040452263)) (node (lf 14295916691) (lf 8486529217773582450784) (lf 14295916691) (lf 14295916691)) (node (lf 16040911055) (lf 7969903248337021779988) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812127763) (lf 123154362794036) (lf 1812127763) (lf 1812127763)) (node (lf 105015911211163) (lf 9150449846254446313516) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769429) (lf 134702523695130) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007277) (lf 999889283538255904) (lf 2007277) (lf 2007277))) (node (node (lf 2214846491) (lf 1008923973335646294) (lf 2214846491) (lf 2214846491)) (node (lf 11953940565911115702276) (lf 1117015860944044084) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 140202833862871) (lf 1103512763877933126) (lf 140202833862871) (lf 140202833862871)) (node (lf 3244321) (lf 8191327237512327004198) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335435) (lf 3342687) (lf 1335435) (lf 1335435)) (node (lf 10994520702000933650442) (lf 1080980466318344216) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6376005711) (lf 8265105227498765598796) (lf 6376005711) (lf 6376005711)) (node (lf 1621357445350457384) (lf 7453250294686092181516) (lf 1621357445350457384) (lf 1621357445350457384))) (node (node (lf 13758472325) (lf 136347495104523) (lf 13758472325) (lf 13758472325)) (node (lf 132504104607919) (lf 1117004865827602472) (lf 132504104607919) (lf 132504104607919)) (node (lf 119311307530389) (lf 9372063014101892137072) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507124990128) (lf 828753600967917590) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14295408773) (lf 918836583665713163) (lf 14295408773) (lf 14295408773)) (node (lf 69823350956063) (lf 918836583665713204) (lf 69823350956063) (lf 69823350956063)) (node (lf 16711950553) (lf 1103478676735262756) (lf 16711950553) (lf 16711950553)) (node (lf 3162371) (lf 828753601907441700) (lf 3162371) (lf 3162371))) (node (node (lf 999903581552459926) (lf 1035951066443415563) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 56630687948871) (lf 8265006138411358617658) (lf 56630687948871) (lf 56630687948871)) (node (lf 53332689952801) (lf 7305577260705321746440) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211569) (lf 972878686393663536) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9463472261) (lf 3244399) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292645) (lf 1117015860944044056) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 8486529211176512684116) (lf 16040714439) (lf 16040714439)) (node (lf 1941733) (lf 6493929535256949604372) (lf 1941733) (lf 1941733))) (node (node (lf 1695889) (lf 131948911853575) (lf 1695889) (lf 1695889)) (node (lf 12550824099) (lf 1117015860944044072) (lf 12550824099) (lf 12550824099)) (node (lf 52232641372183) (lf 1103463281961631756) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859795) (lf 8781541974282720559126) (lf 1859795) (lf 1859795))) (node (node (lf 18143619768329) (lf 1144016568389681163) (lf 18143619768329) (lf 18143619768329)) (node (lf 140200551866527) (lf 1035933474257109044) (lf 140200551866527) (lf 140200551866527)) (node (lf 120410684874907) (lf 134702523826218) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178765) (lf 8781505953182282924068) (lf 3178765) (lf 3178765))) (node (node (lf 11208532131) (lf 102258474024984) (lf 11208532131) (lf 11208532131)) (node (lf 14027382921) (lf 8486529196882861523002) (lf 14027382921) (lf 14027382921)) (node (lf 15504023779) (lf 891787497707929608) (lf 15504023779) (lf 15504023779)) (node (lf 3522881) (lf 972888582535184458) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122439) (lf 3187075) (lf 1122439) (lf 1122439)) (node (lf 4228259887) (lf 1080958476085461032) (lf 4228259887) (lf 4228259887)) (node (lf 132506252353741) (lf 8855464093750886432854) (lf 132506252353741) (lf 132506252353741)) (node (lf 13503584177088541540430) (lf 7453223277486374420500) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 2214731785) (lf 1008900880973791243) (lf 2214731785) (lf 2214731785)) (node (lf 12819161239) (lf 1035922479140732972) (lf 12819161239) (lf 12819161239)) (node (lf 122609976533143) (lf 1103472078591655956) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130775) (lf 999900282681540634) (lf 16712130775) (lf 16712130775))) (node (node (lf 12550627475) (lf 1144019867529101376) (lf 12550627475) (lf 12550627475)) (node (lf 5033746499) (lf 981902372551442484) (lf 5033746499) (lf 5033746499)) (node (lf 53332690034775) (lf 134704671424600) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326229) (lf 891813892429758502) (lf 3326229) (lf 3326229))) (node (node (lf 125905692565637) (lf 1116987273641295896) (lf 125905692565637) (lf 125905692565637)) (node (lf 12175256455500754599946) (lf 8486457142587358347328) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1099004218327990436) (lf 8781541966586139164680) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342667) (lf 8781587036667273412678) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548883) (lf 3277145) (lf 548883) (lf 548883)) (node (lf 26940786663433) (lf 1080969471201902616) (lf 26940786663433) (lf 26940786663433)) (node (lf 130305886871693) (lf 8855464081656258527296) (lf 130305886871693) (lf 130305886871693)) (node (lf 1108016365720617126) (lf 7305586270103599759372) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1269899) (lf 112159246352408) (lf 1269899) (lf 1269899)) (node (lf 62125695688745) (lf 1116994970222805032) (lf 62125695688745) (lf 62125695688745)) (node (lf 14698569923) (lf 8855473106447699329120) (lf 14698569923) (lf 14698569923)) (node (lf 140203773452463) (lf 792716001010778134) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161191059) (lf 126452897726516) (lf 14161191059) (lf 14161191059)) (node (lf 104466155389082) (lf 8486484153190006341676) (lf 104466155389082) (lf 104466155389082)) (node (lf 12691792317210438565912) (lf 134701180551200) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 2089087) (lf 891803990382395424) (lf 2089087) (lf 2089087))) (node (node (lf 2080595991) (lf 1080981567373705302) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182403) (lf 1117018059967332404) (lf 125908377182403) (lf 125908377182403)) (node (lf 122610245099679) (lf 1103512764146368586) (lf 122610245099679) (lf 122610245099679)) (node (lf 3162407) (lf 891813892698193962) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597603) (lf 3473761) (lf 1597603) (lf 1597603)) (node (lf 11611234467) (lf 1008923970718318616) (lf 11611234467) (lf 11611234467)) (node (lf 7449731147) (lf 9150621000632472748108) (lf 7449731147) (lf 7449731147)) (node (lf 16040960171) (lf 7969786150348663422988) (lf 16040960171) (lf 16040960171))) (node (node (lf 385041) (lf 3489988619) (lf 385041) (lf 385041)) (node (lf 132504104607889) (lf 1035944469373550632) (lf 132504104607889) (lf 132504104607889)) (node (lf 119311307415701) (lf 134699301470216) (lf 119311307415701) (lf 119311307415701)) (node (lf 974931) (lf 8191102048734865047574) (lf 974931) (lf 974931))) (node (node (lf 47830836387863) (lf 981886982408585274) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953575611) (lf 1008908577555300404) (lf 12953575611) (lf 12953575611)) (node (lf 1558297154224275530) (lf 1103490771363348516) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3252619) (lf 8191102056431446442020) (lf 3252619) (lf 3252619))) (node (node (lf 10625612834976808763408) (lf 1117015860944044043) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 12027736550504854511622) (lf 9371810782835944980538) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 12986944728738332016672) (lf 675614713043927048) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3326257) (lf 7969903263730184568880) (lf 3326257) (lf 3326257)))) (node (node (node (lf 10000375941) (lf 3342703) (lf 10000375941) (lf 10000375941)) (node (lf 97318390243469) (lf 1117018059967332376) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192781) (lf 9150621005030519259220) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177933) (lf 8191029990041315360788) (lf 16175177933) (lf 16175177933))) (node (node (lf 1302663) (lf 139646432772107) (lf 1302663) (lf 1302663)) (node (lf 1387137825643986964) (lf 1144039658134208552) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610110882003) (lf 1103473177566429196) (lf 122610110882003) (lf 122610110882003)) (node (lf 2040053) (lf 7969930271034297679894) (lf 2040053) (lf 2040053))) (node (node (lf 48930482233365) (lf 963875882433953856) (lf 48930482233365) (lf 48930482233365)) (node (lf 1581121) (lf 954875276826345524) (lf 1581121) (lf 1581121)) (node (lf 990912328639266970) (lf 1103486374122078256) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293453) (lf 8781541981979301953572) (lf 3293453) (lf 3293453))) (node (node (lf 11476983971) (lf 119852807553048) (lf 11476983971) (lf 11476983971)) (node (lf 14564237449) (lf 9371981919621785370682) (lf 14564237449) (lf 14564237449)) (node (lf 1892579) (lf 6125057697579801018376) (lf 1892579) (lf 1892579)) (node (lf 3227973) (lf 1071975470918910040) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 7449468971) (lf 105557411659816) (lf 7449468971) (lf 7449468971)) (node (lf 15101206673) (lf 9150621006130030886998) (lf 15101206673) (lf 15101206673)) (node (lf 110621361578709332299202606) (lf 7969759133148945661972) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 5436088337) (lf 1080958476085461003) (lf 5436088337) (lf 5436088337)) (node (lf 1107989974287270054) (lf 7084387488397454164012) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 8191327264458147414166) (lf 1103500665894404116) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2089207) (lf 7453376403172240179226) (lf 2089207) (lf 2089207))) (node (node (lf 120409073868947) (lf 963886877550231636) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235326147) (lf 1080981565829988404) (lf 15235326147) (lf 15235326147)) (node (lf 69825498701855) (lf 1103490773108179006) (lf 69825498701855) (lf 69825498701855)) (node (lf 3277079) (lf 999900283486847014) (lf 3277079) (lf 3277079))) (node (node (lf 125355399856260) (lf 116553870114840) (lf 125355399856260) (lf 125355399856260)) (node (lf 14698504387) (lf 8412679173491640680512) (lf 14698504387) (lf 14698504387)) (node (lf 7449927751) (lf 5534689831825006821388) (lf 7449927751) (lf 7449927751)) (node (lf 3457357) (lf 7969930299621600002122) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138821) (lf 3440987) (lf 1138821) (lf 1138821)) (node (lf 3288670245) (lf 1026932871938015256) (lf 3288670245) (lf 3288670245)) (node (lf 130305886822541) (lf 9150620994035402981440) (lf 130305886822541) (lf 130305886822541)) (node (lf 6913040425) (lf 7969687071156861091852) (lf 6913040425) (lf 6913040425))) (node (node (lf 9887652990688889487364) (lf 123154362794008) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 62126769446957) (lf 981890277923356712) (lf 62126769446957) (lf 62126769446957)) (node (lf 46734814781461) (lf 9150621013826612281444) (lf 46734814781461) (lf 46734814781461)) (node (lf 7584210993) (lf 936831191234117654) (lf 7584210993) (lf 7584210993))) (node (node (lf 12013756563) (lf 131950724382772) (lf 12013756563) (lf 12013756563)) (node (lf 483381) (lf 8486529189186280128556) (lf 483381) (lf 483381)) (node (lf 14564384981) (lf 134703328296992) (lf 14564384981) (lf 14564384981)) (node (lf 140204310388959) (lf 122058139484192) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 6375596055) (lf 1035947770123173978) (lf 6375596055) (lf 6375596055)) (node (lf 15369674949) (lf 1144040757645852724) (lf 15369674949) (lf 15369674949)) (node (lf 8265145767599913156766) (lf 1103512765085892696) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3309863) (lf 7453376411968333201450) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409359877) (lf 3391845) (lf 1409359877) (lf 1409359877)) (node (lf 6862972516324592599178) (lf 1117010363385823256) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027448523) (lf 8412679184486756958292) (lf 14027448523) (lf 14027448523)) (node (lf 16040681643) (lf 7969876222341210996748) (lf 16040681643) (lf 16040681643))) (node (node (lf 385055) (lf 116557292929064) (lf 385055) (lf 385055)) (node (lf 8855301943827497320592) (lf 1026938369496236072) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 9002984002601856041108) (lf 134702523547656) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1666396739890462770) (lf 7305703369191469744150) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10256777031044682629126) (lf 1035930177937129530) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953575599) (lf 1116994970222805044) (lf 12953575599) (lf 12953575599)) (node (lf 122610379350227) (lf 1103503965503078436) (lf 122610379350227) (lf 122610379350227)) (node (lf 3514795) (lf 828759099465662500) (lf 3514795) (lf 3514795))) (node (node (lf 87046201075363972919787536) (lf 1080990361923141643) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15503843527) (lf 9150539925943575281722) (lf 15503843527) (lf 15503843527)) (node (lf 123710025179345) (lf 828744803935240200) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162431) (lf 936856486981271620) (lf 3162431) (lf 3162431)))) (node (node (node (lf 13221666949) (lf 3424627) (lf 13221666949) (lf 13221666949)) (node (lf 792728653582860428) (lf 1144046255204073496) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396716473473078755344) (lf 8412697199984778100822) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 15906480301) (lf 101165002129428) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695903) (lf 837764097751072812) (lf 1695903) (lf 1695903)) (node (lf 12819308711) (lf 1117024657037197352) (lf 12819308711) (lf 12819308711)) (node (lf 122610110881943) (lf 1103489670241091596) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523817079) (lf 765696601867157530) (lf 8523817079) (lf 8523817079))) (node (node (lf 1269787) (lf 1008911876090232843) (lf 1269787) (lf 1269787)) (node (lf 106115691389105) (lf 1144026463994478644) (lf 106115691389105) (lf 106115691389105)) (node (lf 1810651) (lf 1103496269726875696) (lf 1810651) (lf 1810651)) (node (lf 3244303) (lf 8781650068370359042084) (lf 3244303) (lf 3244303))) (node (node (lf 15235113123) (lf 131948911853592) (lf 15235113123) (lf 15235113123)) (node (lf 118760544960648) (lf 8265060184905422045248) (lf 118760544960648) (lf 118760544960648)) (node (lf 1859747) (lf 828753600028393480) (lf 1859747) (lf 1859747)) (node (lf 3211591) (lf 7453376426261984362564) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9739988966106397196292) (lf 105562176487435) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879702699) (lf 123151745187880) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 9372062999808240975958) (lf 1728595) (lf 1728595)) (node (lf 16175194319) (lf 936849887495585812) (lf 16175194319) (lf 16175194319))) (node (node (lf 14026940557) (lf 102258474123275) (lf 14026940557) (lf 14026940557)) (node (lf 1107989973884518550) (lf 7527136367765052981292) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 9076798001593970114710) (lf 1103475377260806166) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 8191327230915257237530) (lf 2039929) (lf 2039929))) (node (node (lf 14832328845) (lf 1035944471588290644) (lf 14832328845) (lf 14832328845)) (node (lf 14161633475) (lf 1026940568519524404) (lf 14161633475) (lf 14161633475)) (node (lf 105784551419033653416149022) (lf 1103496271069052996) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162395) (lf 7674728331454972461094) (lf 3162395) (lf 3162395))) (node (node (lf 56628003282983) (lf 126450682724376) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535388921869) (lf 9371909865326282195008) (lf 44535388921869) (lf 44535388921869)) (node (lf 61029808136231) (lf 6124985642184786214924) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260753) (lf 8781623070961850581072) (lf 3260753) (lf 3260753)))))))
set_option maxRecDepth 524288 in
private def p37078 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17223b6c8530ed942ee03380c500ce42ea8bdc6a108b545e61ac81b6a2ef024486c51758fba1d0a8b9d0f3037d45c61b783eea17b42f4062516f84e6423a8b6c105217d45ae3ef87eb90e21faa85fc09904fe038a3adc067018a1d6c43787430102001c89d47e1856a038a2c2c7190b091d7e06290bf027501fe062875b0ebe21bc43087430fc201fc00483b0a2d303f48b3c0730502038a042c08522cb43740df515f8332023c8af51638b5211628b0c5a908b9457e08790d8a2bb08bc00a8160a2b711b40715159819e0b028abc5e103e9455601e80a2a28703c42199142a2a710ac033836f0765454603383b2a29f03143ad886f0ff2116a8a6c067001201fa3b2c7650189452e38c8334a293019c0a7813aa28f0ae41ab8330a03716bc80d51458e8e1ff28a1c2230e6f019c39b51418e760eda87ac14f21e944fe3ad80c4a27b03143ad886f0e86020289dc1fb0405447e88f80c490bb21cc42e86bea273053c89bc0ef226b019c042513380ce084c020807ca2630c24198512f8e8e1ec2896d089010944ae0a780ef042e09b43cf512980ce01fa893c067008601fa892c3590551448e2d7845ca13b063406580dd0e3219dc199869b06ae0b023cfc067219620b43cf8201002a001c84e50cb80ce1d2c3bc90caa17b42f410351218e320cca88fc7610f8b214c3e250a3818a428c0df511d8eea1e0a853c01b018a429c39947ab905a1eaa88dc0710356137c0a351178332023c88b47d790c21f5a88cc1d104c51f9e3e587e6a22f0cc40b087c7105a1e1a39ec73d0189445602c8253222707440f8475d8eba0312854c309018a42a40b0501b818a117480d875aa2230a14356510f807e019c077807f0ed204a2886d0dd036d442e1af82fea2130b7c1b25107863e2f42882c06701ce027c03f91038e8e1d4a114c3090451440618182f8a1ff12142b78538a1fb15bc64a50fb834a43e61418354a1ef120c25150f580ce03bc0c881b7027243ce3ba878ea07701bc028903aa1e3200c3e58758a1df1eac4168756a1db03f412b82b8a08f120c2899078903b21cc40e47a78eea1e9a81ac5b5208e1c02433c86910cd1d8e3b180c49023204441d887c900f21cc40347a38f4640d415150758dce15cc38e487590ee21d483a47698ed221c43a250eb888a038a874c4510b451e9606290a70f49439e43787a2a1cb16fc27d50e3835a038a870c1c90bfe082286fc8610f3543763c7874790c21d1a86dc14f036d436603480c5217e04fa3d7c7a50f5e0a923a8c8710ea1435e84582a4a1a321c43d250bda17a1e6a85bc06b21a11e5e0c780c501421cf63ad886f0e9d1cee3f380c50e7a1d92398c7970f3e1cc439d87430fca42da86ac75f01891cde062875b0ebe1cc439b87430fc242de85b8080a1a721843f050d18392080a867c36f099e0ee2866c10f2181432e03e8005027142e685c80c4a1931d443d7c8710f5d431e0288088a18b026c21f80e2a18742fc06250c1a17603123bac8610ee942fe3ba90bd90c21d7a85dc761205e04e285cc763054e1ed639d87b4a16f00241d9477190de1dc239ac0690e6942d6034804101de053c859c07d2113031484487428f0b214c3c250b183ce319284cd0990f2d42be0cb8138a15b21bc3cb50ab90e21e023eec86f0fb942a63c090a790e21d72852c78b0371428e844878aa143032c15c4735821e03143ad875d0ebe1cc439a87370f161e043ba81b902c615bc09d509f81f602223bbc77710a61e7284ec13900fa426e3b8909990de1d0a84bc78d212b21c43b450938e761e7a848c0f7036d07ee3cf80c50e761d8a0f9c1f3004607ea0bcc09702f1423e0e4820082f304640bc508d8546422e06287ad211321bc3ad5087804a00dc0f85085812e05e2841c6df21031404380507f8d061c9a83ec6db0732159c25d41d983b2076c36a507b8dae14b43825079894a1cfe40587010e7e21aa3a0c74110e941de0558426a0eb1b7c38e47b990e61ee23a0c74110c61c02839c1ad06aa41c607085a4a0df1bc436b83010e1141b683085b4a0d71b7c3805069a05a00e2833c5b5090220d4832c8090949418e2d99061900e21cc419505f86462bb282ec4830949416e23986b0901321a440450598dd61c9a3bec73f0ef9415e402881b90ee206a82ac6d70e09217e35f881f10d2217a829c4d1100a203643b880ca0a30d94827c2b7055e038a826c289047d412e328855d07e61082824c5b3208f219c4348834a08b1b642f587130975410e24084a2a083074c0e88318a07f13bc2738122a07b01bc81dc101011113f61bc84fca0730a9481bc797206b21bc3d65033889a06ac277859e8f7f21bc3df50318fc640be4298776a05b074c0ea86d4a05711440715029822e126a744ce911cae132c744470b8dda1c2a813c06f011120964378824a04b158c213470d8a5e1c32811c6d70e19408636b86eb0e11407e22c901d8fba406e43787f8a0330a1434c44fd8136111c1fc44f789fa1b2c27b50178b7a1c52809c3c709ed168604d8373202516762d080df0b39405622185a2a027102421f83f8a023197c807c6c5201b15ac38a500b83ae08fa41fc873107d402636986cb0346401e0d282f888cb119423b80e2a00b21dc43a4c698dc614343804c41988231242828c68988314242878c40891f12342478038a00715bc800c4850a6d) (ReplayFast.packedGroup 6 0x1f1c198526581d6100402480a2a4c715940c5526180860ecc92fd175225116562ca84910aa1497632f8424a4b7033c2eb91d4a4b31a742fb86728b7b150c2de85a30b3e495e37a8726a3fb027c8fe81b8a4ab067409c525381da012420180a2a3e7193c8f947af8486071c3d7511f808202027fcc5df223d3f967fc842f08723f927fccff9085a3fa2928c035022a045c1e2924f8c02181c36a524d8ace1b6c38a524b812a0622924c5690e29491e84f8182a48b15ac059524385ba0b9c920c37d06f61b5291fc09104ea42a23b0c09104ea0c243b044218ac6108291ed099040546e612d91b8a32f013c12b9196a47715bc0dc5239a1be0802899c1c5226642641005237864e04a291ac44d078948ce217883aa4631bd42c78728a45f00f4201922da25248ae88180a0a453194432452278042409a912c5d10bd5488e32692218cfa191a355c6ab0e29487e13b90d4a43b0c2413a877f21ce486400a822ea437195c38a5219861206640b0521786aa0b2418c52158676038a909c283035a4612908c1ad2055483e34c920d8bae1922905c51f091241f2904c5b108b1481e1b583b0a40b19fc0715203898a051a900c67323ff1f2c3d051a3835201c48d151fd8ea21e328fdc20323f300641d951e988a247a28fbc2f305d61b528fac26d0bf21a7c339502b852240aa8f9c5d10c9147c63b58752a3df175c30a51ed8c9a19228f5d0dd03713ff67fe843d1ff547a639191d4a3cf1d1c89451e38ed61d448f151e5880602828f1c129064e027a8f0c5b10371477e3bb8208a3bb04ec817801aa3b720ec3b287430fce020400483b0a3b31b5c38a50f38b5a13240dc90f3027540e613685f90d3e40e410151d7899e04fa852c83b214907ae2f181eaa3ab0a4434c51d3894204aa820d04103e1474609d911d02c5473e2d88a4ca39b0dc41e251cb898a17d41e251c984ba1c528e3d02d03f14716040909922dd470e3a38080a383014c81351bf8bf646f61b583b2a37711041e251b9883a02ca8dbc6f50e4946d63298260a36711d435a51b1852246be22780e2a35b11ac35a47af84d61ebc11551ab83e2075432451978166464e2b58184a30f00cc0fc517f831e00fc886517b81fe106c05947a38122090c0e387a286ef0ddc1ba86d4883f016412e841f016545c60cd883aa2bf01f484d90aea2ab01448135151907216ca8a4c1310ad2061a8a1c2fd028d44fe0a790aea2770c7c09442fd8dfa0bda17ac2f50d9a0bf284ec43d21391e060c787808e6b066c39a408580ce02123d1c26b0f4544ae046917ea24b01ac89d50bd80d642f23cbc0e90f2d448e07c917aa21f024c8a1473180da1cc285ac1912169441603591968453024411450e181e61162867c42f2245431e137912490ef024c8b84585887a1612439c27922bd21c603690e090df10d48674869821a443a430c08d2209216e0c8919290b301d48c348578322452242ac1912255214e2169150909b02348aa470d8dae1c32040c067010101f6033807c8107019c0414161811e0582100c06b0401028e04680a2845702441154163811e058a0b3c08f02cd0ed603683b4876701b41d9409f811a027a1f5c09307d50ec603683b0877301b41dc43b780da0eda0b2c08f02c908160358204841301ac104420380d6080a103c06b040d04fe034813e827701a409d413d80d204f209cc06902710fa604983e887db024c1f640a1811a0282052c08d014908be048822e87df024c1f7422d812208b2382c6d70e09212e03890c6901f21a4407484190d221023f9c8730fe5211e4308846902b218440a479590c21e523b5c8610ed520ee437913e8e5f21bc39747e990de21323e8c86f0fd11f3e3e887ce907320ec41c48239076208a405c83b10151fde42c87f69087216442146bf90ee1afa3e5c7cb10ad21263e5884a905f1f2c41748198f962062401c7cb10051f6e3e587da905b20b442a482b905a212240bc85310551f5642988168f23214c3c8473390e21cca39cc8710fa91afe42d86be80371ce400d47338e66006a397c72f003544360778067221946a6184819904ea0cc28d3c067031e03c40aa8217007e44328b7c06b22dd42be0878069215d45760c7915ca09b0264826470b8dae1c2a1fcc09b07f102ce04a80b28bdb1b642f6420f80e6083a11fc099047d402e04c900a897b1b6c25e414780e2051a2f5c6d90bd517ce36c85f28bdf1b642f745f18db217c2261c6db098512fe36d84be89771b6c25d44c18db61302383c6d70e0d1c2636b8708a34b1bb482a51a3852243aa8d0c78f036d1e8e3d1822aa33f056c0dc510da21a01f28aec08f021a0582042c5b10109447e2ee80388f0305543c081b68e0b149c37787048f5309bc07a835905451e0604887910f1a214c43887a90f0245722bcc57b0af2447c19a43c580ea0f128cec7750f85466e2d185a5233312442ab51318ca6098a847d0cb0f8f20b43e3479b84f201ac0cc91310f36423a8cbc27903320c2484783350f371e6c43087c28fdf1f2c3f7477f90de1dfa8cac08d01d6092c023809ea327042c0a48138a32300d41d4518f812e069c8c2518d806e0ea23d2c1cf03ed1d863d2822e818b1d84062509f809e01bc84f518b80a640f28c4c04f2079461e082844101c5461608291838886038a8c0c101011300a40118088a2ff1cf4051517d88ea)) (q (ReplayFast.packedGroup 6 0x4abe14082bca537096c161c0fd01650aee16180cd05754a6619b82c90625412e2b5904a9387270c4e2c9c5150e18a45cb49c58c5a189c54049c397422a143158b94935f26bc1b349bf932a15cc40289bba00a1c6a4d7d2130b9126862819066932b120428184a49303198c7c94941890225024b9c50312cb15cc83a85b5107221f24a0c50320ea129448cc80910f523d63788706904312442a944bfa53212fa295c56523b112fe25f89af0aca246225fc52b255e268494d89c5011e024c95a881f104220243fb88f51302120c4b28941137612fc4e1870520aa265436485030bd60e142514941a55e2684049808f2536271495a88210fee259447a8981011a24642b5894112e525963268651137e4a744b94919897e47644e148f5897e270c36b856911e922a636785ea8a574abc4d084bf13864a6c4e2808f01264b144b2852b135e4ad4411887d11522604290899520ea0ca41808362915314048328919115114ae25f89c3255e2684280852aa58b140425f89c3258a26bc295c52b115226048328919824e2462962d29b138a140404780930ae24ad440e88330b6a06d445452af897e270c2af86d711e94a5e24584baa517193438a528981fe11f2841c6550d6923d694b88f52103194c38a507981fe02ca688c5710b691ade2ad848b097912fe25f86b7137525061c384068fe7120440384a28b13193c3f944bf8c9e12fc432881d0b1226bc95787f38db21c522c4c4bf10ca20743f985891a2226044a0907912e6024c04692c9080941e604984bf10ca207404785891a22260494489a10aba4a5c47a904b8162062a4a0c093097e219440e808f0b1234444c092891342193c2878863200a201c94d89c5094611fc82589730aba1b7c2e883f30aa22504321504b897e21943f98093011a101a688d29b138a023c049904b256a26842ad839f0981334637e84fe91071bf417c44bfa536271436f9081110626bc2c4929b138a1b7c380850f0a1226044ca839f091212fa441c58919a234444419045873e130a688d29b21062712668c5611107260444192c4928319842b6871a919b122425e48838a2622a235bc62b1199162694c858913421adc4d78125011e024c2b287150db61b644c089bb2512120c832881f0a0220242e484a908d20e1c4b94589a53241e435b89af0ab21c5494589410ab2220c045808f011a2464191832712ca23d482281731a22154c668833b0672162405480e2a59f08e418c5079824a4a6c4e286df08fe122c2488981132a141483c52c78ba2190a822c3290ab205cc18a88678d8e1c5235bd0451302143c09286b7024a219c82289810a1e4b1c83289a1012602342d9856d259e21943f9840512e64ac62ae92b0a5a3157c7fd52cfa536271482289810a1e41aa963d06513424a6c4e2847f092212944ca88070ae64a42822c86725362714822848b0912412c4d08995103a15c42849291906616ca822c8672536271436f8569123222a428a870110d620e418f85b3128215b42b889a11ff705cc2a9486790ce14544544ef5873e4112433c86713021b6c94d89c51106022c04680911ff64a444d092c70ada15cc4ca8ef50ab6122c2a9855100be12dc1b98113007205ec71981dd03be4b2e37e86d49deb023c046851f1de94b1e229929b138a1b7c9638700a5234a6c4e286df011e024c2b892910a753bd671f817b1de93fee433898108a60e1496583db1ff64b362b484ba9ff716a494d89c50126122c1bd8489134216741e28571088e3fea965c8671302114c94d89c50dbe147c45489950ae631a4963c863200a1c6c330869d137e4afe32686aca56b15c429d504b811e024c23f848b2569219e22981250a1e41944d088671066201c25583852095219e092850f20ca268443392bea0cb023c04992890906419440f4867a58e219a825d2c9209625ca963c55f0b5e143c94d89c50dbe05cc0c38057258e1c02964c38508ae0e1c4df89bb0caa4892963c1252536271436f8883011621944318807200a129438e847f0652155c18a8115059e0fdc01c52bf8a1e4afc2da52c5a53641ac4e252c385120d52960c7390ff54afe94d89c50ae626542b889a1092215b42af855302e6219e94589408d6f20cc41a880710ce129435b8700a57b06d42dc52bb825e130295cc5d50ba600e295bc4530b654a862458550a5374a844d7856525351f8615687e0a56b14f44d052b38d16038a958c3f30aa14abe04780930ab215844d0928913014ab61598364a5571b0c32252a984721912953c2b30d694a962e885eca5434a8494dd29925361c543638919063e0c9c4a088f5254708e4189529b92320c7c191929aa5434a640478093011a15a42af856b254226044d08973137e4a2433e88210fee101422986aca543023c04985690abe15ac4c089a112e64a2494e87f710414a7e15986b0a53b024c0469294a537250419e8964a533194c47a9297864e246294ac45708094a4e87f9291903e4a3e4338700a51b110c23d80e2a5170c7c48c5289890614f2396c6f50e594a1e03587e521a6424c86a801104054a16049843710754a0e01081f0a5030c2419a527f80ba07da93ec7510fbd49ee111927986de49de1d99275a2ea0202437c069099e21bc818813ea4e71dc43a7527184de0d64198526f8db207da936c04301e249ae1118080a4d3175c32152678ec6) (q (ReplayFast.packedGroup 6 0x1c8c17f4899804e0074465852d12fe04c448b81271cb5225e9f780c90e064fa406c807500e601bc013801d029214b437881311b5236bc9e685fb278a08646d582c1277e4f42381cfc927d21c0c28085b708a61b5c03a806f113e149c29683dd113622641c2848109462014802888700ea01bc22983dd112e0e6c45193f90c5222aa9fcc56b2435225e229802b003a225c1d48457274222ac45386550dd21ab4330871b0cfa22c27e4c7070dda4f6c4538fc900e617ec7bb53f787f60ea29fac6550bd54fce1c587390e894fc61598366a7ab01c403793d4a14f49f4050407980f2429a9f7c6f106021c1a9f6c1f70cba1c529f4c5b708a64f9e03a806f07c149861b59260a7bf1bbc9f249078646241a897d12f054916de9ef93db0b6e41529eec0db01ae01d403885a527ba168a9f2c07500e2122427d53db81b6035c37793daa7bf16dc9f280711db64f7c9f18f29029e01cc9f38f8ea7cb16dc9ef93e527d14fae39c8388a7d34f8c03880731d6e3a8c0ad93e78436221a9f2d3df099616dc9f18153110e01cc03a821b1f094f8e03a807100de37cc6e284cb1bd94f7e9ef830100e216dc03a84f712ae4f861918908a7bf16dc81153dd892213ea9edc6eb0b494f666f481511b7d4f569e993d51b5a01c403793d7829236fa9eac07127a601bc6e653d3a7a6053c0aa8e50a7a7397c0a58e98a7a3258c0da89ac9b8308243bb813e9b6337040a48db0a79f009c00e81309b6b01c40378dc51b6a37529e6c0d701b61694013801d026201c403793cd1b8a36d60a48db4a79b01c49e681551cad4f1646381b5117916de2db80d701b6149c2d293c50a5a01bc0388027003a4f3c6e28ea302aa04c472b53cf8b6e035c06d85270b4a4f1429693cd01ae036c2d2806f004e00746ea8149026236d29e6c027003a052c0a781311cc93e4e9e58f850bee3e4a9e5c5fb0bf23fd29e4c96f0646249a4ddc9bb10613f2603a8fc8a78b4f1447a53c78e3a45468a8887ca78b4ebc1808894a787157c0b98184a783053c0aa8e52a77f01d403986830c2d4ec645e8323116916de9d385010e0a14b49d888871186231c45f8301117a06d42db8833100e4e6c45a53bd9b9208646e553bb8436088c78953b18dd60c049d853b9911a223e18f888e91e30c7c49848c9919223640f181e711e14ec6013801d02624ea49d88e5b276e0c749d653b7926223f4093888ea76b157c38a4e5b80e601bc72d821b1b494ec69d8893b063e243a9d9cdab043639c29d8d3ad036a4ebe191888ca75b240c9d5c31f12554ea60398071069a0b2417f53a78dd61c1a9d2c21704263cfa9d1c65d0be54e8603a8073273f173c30a539d803a00a40fb539b824e26528a6c7490fc645341d853998c7e19043075271832649c29cbc26d22494e563988202a7270b2418a53918346138c0a3538f8abe062a9c6c1c5271709ec10152cda59a04c28e1d1c30ff91fb63eb87eca7131a3c9c3c5d70c1d4e16209938386e60fe29c0c10d02c54dfe37b8726a6fb09c407590d4a6f7152c84253798a6a059a8a5c1a104fa452a9bbc197021e04fa9bac3810da94dce2a684fca6e309cc104536f80be0ea425b83e0a6db067409f533da67a19ca9b5c32316794da631d86d4a6cf1a343934913828e0bfa464d3671192078c489536783d2079445a536580e6083c01780e2a6c71a0c9b0c6f30e494d7e24492caa3770f7c8dd83e2a6bb15942e2535b8dee0d0c394449f8d72127c2f253598e264d5e0c3818500ae02ca9aac5cf0bd54d4e2e882330c894d4637e84f48a6f15c429b523d8cbe02c4131520d87260e8c01c519180424642480c09b01324832471d23d0101237646e890111c54d3e402880d09a541fe379907ea69b026c04b855f0aa9237619088dca69711a42e452218c9a48829a4c6550e294d1e2b584228c971924325864d0d31237618f88dca68b14a425d5343812a02641599330a6831c4c131533b812a025c99d4901864e240299fc5610a3a233299ec82d0ec54cee2b28186a673144482e53378902141c2525149812a00b400f80972292060a99ac713030d4cce9378264a66319641315279886649e2997c265265b007c01781f6a443026c04c9220a65715c429c5329807a44a4881884ca64f1bbc384473b8e760ec2992c28703ae083a991d1272643426c09c531f85024c5298ec05b01654c6e0ee81df0da94c662b79317903a20cc2da5315839e083a989c5a5019611f28b5c43306de0ee48b583eea623041423e530f886e0dbc2ff83b8a61b17fc1db530b812610d441d530984f2068486a437b89d60dec1e2530780ae4c02982c15302794c0e2d58582a60303f412880b2a5ff09fc97f51578482455a97fc24f25fb074411f52fb90ea218a97cc4830a714bc603892f09ff712447fd52f787fe0ff4704525fa4be0ec297ace1102a637da979c64b0ca20fe2978c07509ed4bbe01e83ff01414bb629a83e8a5d7017409852e9832e043c0b052e785060ae2972d103013d474e02591d2a5c7026414480e2a5c3168470652df8942145a3b4c4a10ed244a296ec10b021e37e23b4c7690255107620e80b30cb211f296dc11f21091d7e034875ea23b065c0b0911d02754b660308038a5af1bec36a52d584d6071c121822aa5a710ec2fb83b2a193432415252c98d420aa2861c191218604f2962c30f2099) (ReplayFast.packedGroup 6 0x51ae37286630e3551a608282c0a8cf120c29b546580720b44a19c4950da9319e2bd8c66a85b01840fb5427804a07daa02c44b0d614ff60118130a7d30ac413353dfa7be0c7c1918ba8a7bf2cc418e8b4496830c745a052fba5f61c029e6c57320c62652861c06921854e4673f8e5f0b5e3a0a9bec3cd0c254dee3758728944f1424513439d873a109a9bcc50f0a062de293dc43324f547f607491fca1e70654879523f833248fa3b0c1990ec1465e07e9196810b03cc042535f81e650fa9a9c0f528094cce3879332a29b03cc8a65345811a4df2964c0f925914c260359308a33f03bc8cf49bf8dce26fa989c44326254c0e21793028b7b069c2de486f833e21ba940c2752501496621d9258a4a3113c9285039843240e2891c431224540ae04a902aa61b194ca1352c7821a4fa2957c04727994a960cd9378a53b1b6c9af441d81fe1072917c43b2619479607691e4a23b043c88e51b9808a027a8d6c657235945fe076922ea19f05548bf422984ea08a2863c0f7219d402e07a90c69ff710dc1f749bd886621da2c2c1a10b0921c613b887090d305544344861807a21824c8c561268923ee2ad946491ef10aca1948f3834e50b2477c04527f9232e2b588ca91db194c9a948e982324e42473c101255d23962af8ffa91c3195495248b781fe46e242dc06910b52136073884c9117193c9634841834e4dea290c52127bd20de143900a85ab22dc16a864d0ca623da3fbc5ff27291cfe8e190ce8a77154c3698318893f1144203c28b01c5101622b85b285ab1cfc45b8653108215b4389808f01260c7c19388e1080a1fc43fb881b106e14ec476817305aa23a424585570c724a6216ac49f11ce0fec16a840711de115c2d985111115101e38985c9030e03fc9ac4405893e194c4738093011a101c202838711d11016049808d11ce1014229929d11de1c4c29485c88e7f22dc39f8840914b0c8c18f892c9083194c3fac323064e239239fc8b711ce1cfc477929d0fe2206c3fa8653114a210419e8729064e519a452c71302e6154c2aa86d30c720c62420c327011e024c47d92b511d91fd6329831f064e238239fc8b70e26170c294946905aa193c280852f0a4626f445289910dc61cfca30449f8ca6193c47942d58a02239c049808d070e101c3fa8841101212ac25182d5093d51a6329832711d123be329832711dd519e37986eb097e188447c546582e650ea47bc32711ed239e19386530ca2239aa31c2c905ed51860939336923b147c25d48b7916e193448e491589761b2c82a48b7916e193c3148914a8bf0d0c9bf545d806600840fb407f80fe000c009925ea8b720ec00983b09133226410254598da21852a2bc5d10c9e17b2979d2f30c8951560a78616a8a71b4c17d5451a13644a2a27c36b0769513612187a8a72b22649ca544b88a206b439185a2a6e307249b85449863e0c744f954478dd21b8c3738caca88b1bec2e7860ea887040416054418dfa13bc17d5431807a50c29bdc12126f540ae03780fb205550fe2d8845ca87b07440fa543b8916154aa1cc6d506ee50de2ed8038a86b2e5c18f8bd2a8670db41fe83e8a863039c972807ca85f01342f1838aa85b11242a685a2a8570ae432c82c0a85315949d0542784720982a12c281041d4b06201804901da10b41b592c1240e1f7c86987390ffa0e242888458a583100c02480ed0a0e142c1c492c108b1508e283850b0a1a312aa10d0d30761507ea0f89790a1225daa0fc50f0a0a263aa0ec89f00ea01c4281850f113622b427b856d094d4e2e2ff938aa48b032400e9244a83715ac0c544ff8d8a1b0427f47418e821c6aa0cc5bf282f14cc2cf54158cf6184aa09c19101ea1d7a2f8c1f10be1504625388aca81f20e43e6540d8d961b4c17f540b88221c52a04c19f280f133c09d54058496027aa01c3250549500624e812aa7ff157421153fd81d202829fdc6fd05fd4fe62b488cca7d3011409545638ac6486a9edc40101411cc602280e90e614f4603a80730df218529e6c24b01454f1603a80710d9e1b2427f53bf8dc61c029d4c1c9224942de13990b6a267084c89953a18cb21c5293bc6eb20a947c60a88191037d41b6013801d0db604c27e4c17327253a9637b93a8839b0c7c4a341cb839a072c35f4e9d8fc6434c81790d5001e04ea74dc5cf0bd93a5636786c909f51e5e04787969bab1fac3cc461784f21e7a309c6170d92184a6e7c1911bed37167cb82451f5936e637c93a092ff1b7c38d48cb8cbe02c421348a38de64efa44bc8390b691cc605091f102551c0e9d788948b6f14b409844a7a7d2149c9f4852d0e621c0c45188970296053c9f485010b6e114c03a806f004e00741ee83851196129c0988e5b117d129e240906d094d232e013801d0262396c46348a3912e1c0c398814b029e4fa428085b708a601d4037898f0a5a0f744bb83850b6a418425548998032001c93b47318b6e225c07980d727de1c0c9f480db00ea01cc03888991d463a7474a85a5043610b42fd8731040e09ec13c8ea50e463a6a44cc07300e2009c00e81550a5a04c4726821b2789225e06b93ef0e064fa406d80d900e601c40378027003a225c6e28dbb1b6e167c2968131278a086410a8dbd1b72157c876818a912f035c38193e901b601bc44b8dd527b6169403780751b9e01cc6e485fb00e2226430a86170da2)))) (q (q (ReplayFast.packedGroup 6 0x291c2b78a409bcb3d949d28de480ff01b403f4cd180be04c25a9cb5306460c7459f4b53a91e2d4a608c14519a1301e603857118215236a468b54ab9f045408b86d4ab9b194c8ec55cba93218b45455477a8ee3d9410d8de4a4bb15ac92e55c986060bdaae3c55f0aa157162e886d90ca6192422585eb06e656ac9da83f8ab870c7c45c55c1863e24faadfc8c70c4a26b2adec8bd0c4a258a49dc93b0ae624d2addc8fd063a240a3b0c1c90ec156e603880d706aa0bd2adbc4990aa554be181952e98f31b8463c55b5863e2f62545c31f151556ce1918aa6a8ef08641118dde8a77174432982390c8a56b4a3b81730abe14ec18b82910e4606b490b54778ba2194c11c86450c92112ca7f947707f156c636c9080ab5f439c3c555ad84724a62ad5c6532019485636c93b486730ce490a55a982d60c5aad3c6532b4b159438a55a381520ac413155a184fe0af2acfc44d07c156763158a6e881b103438a42d385a612a2acdc3e12936409a63ec6df0dc631f2accc1730aad565e1259430ab2b1b2c25d559386060bd2ac8c30305f554961e0852307bd2c36a928b0cab1f1bec308558d8c562a9aac5c48309022fca9a5c52326955626291917cab0f1bc4a5c55858dce204438d55838fd61feaac0c6ed297155fe06785a688e30d3c0b5831488c711c423180e298cb29242868c64aaf71424abd557d8a2a28aaabdc515147155e62848c3eaaef413c1b355758d46435aa1bc5d9286d55ce0b98314aae343a4307556f8a262762408c81109a5299e191832714cd55b640394bca5f71b7c97d528fa0ea4a3c43d556ba9022e12949c5092525233628f88cca983195ca60556987820f6aab3d0f108b1559634193630d5e484c35655638fa21d3a566c61d0c562b32ab0cb1d064e2e3aaafc32716c555762898505146d556e06288170afd2d2e9bd95570b3d2c1e5838b4aa30f01748c3549f8a06527aa84d50917052c961938b24aa4b0c8ca924b0d961a2d424ddc9bb0b6928d62b885731469415e82b9338aab307944e64b0d864e2c32aabd05908a24deaa62c4490b3d456e230915aa35f01d48d7505fa0be53145a654dba9b6535282fc32520bd555635a918b07b9554e92083c4aaa306140c3954f80ae04c2aa6c06103e14d3e240934eaa97033c2d252938dc64a4aaa4c4510b3d551e06f847ca97b20cc43c94bcaa8b124c36a481fa12a1f7a404c81f101243daa5ec6e70ae652f2aa1c2df062523962b688e4aa83049c99c553f8d12119c35654d98df25362a9ec51113dd54ee1e083e0aa73173c2f7553787825272a9ac6551d3553661e08614a96305ac8285049a0921c0296bc6d90b9e4b5a995c48326552c3e58794d8989b52c45724a33989a14545194ae595ca0c945a255338c4a535aa98c4490b4954be0a382f4a52343fc2b79290aa5b112422594beaa572b9c1928b4696df2dbc5c3856f16f52dbe2b9857116dd54a653b9527864a298aa92caf1064a2d42a91c27f01fa0af2a90c62d0c4a2e6aa8fc315062e0264167551d812e026418b551b819e167a167c2cf05a200e2925c0972495546607080cf0579545e1c18038aa2b114439355138626544631e86d4aa1f04ac84b81b8a6931b649a4550d864e2caa48ac52d1229542e2b792912005433603490cc923b122448e5509864e2c62489c3370592244aa83c28f0c2951c632d9470aa0b40b40f84b07864e0c8c583453d82be14f2a81c2c9069a0c52a80c2c9069a0c4a833c50320cd53fe36c865b201950e6379943898bf15c462f4a6b83d2079c53554fd85021abaa6cd4d916a5176e37d85db0da953ee0f481e714e153e62bd857118d52bd61928af4a9ef0c9c58554f585924a72a79c57b18c953c63688312a9df19549aa54ed83c62b2aa75c2c906920c4aa74c06100ba13022f8c6550be1539e36b82c90de21b5294fc659253d5396356942b0d65538e164831aa9c307a40f38a66a0ef15ac83b54df905a1f92582c32316092c7e1938b1ea9af2d3c1928aeea97b1c6ca5e85b2961f0c8c5874b4ba9ae2d2aa6ec32716452c3e1938b0ea9b70c8c1938b04a9b30c9457954d7864a2baaa6acb49064a2ba2588d4d506460c9c58854d595ea0c945aa54d38d821b0c30754d1899e384aa67c82b0fc953362b9871aa223444435a54cb8df60bea9a8c49126a153262a786d4a98f0c8c5cb54c5864e2c22a61c6f9078213d2a60c46b0d5952fe3758724a97b114ca5dc6610d5952e62979054a6eb0dfc9ba54b78a0a143c63245f1806e00942f854b5820a0ae2a59c4750d5952c61918b01864e2c02a57c44b01c552b61648337062952ae23f84a48be30e041b985f0a95312446685405887e5012a53d20d0bd552961a694a38dee1ca2833c57320cd5286649850318e1527e1c39042a93b1be4307549b87b601541f05491a92224a262fc57318bd4a3e36f928ea9330c7c5d95291903a4a42a4bc31d1669525659b831d1695524e18f8bbea9230c8ca46548f863e2ed2a46c31f176d522e191831f1759522659a831d1691521e1918bf098070c8c6014c0586463012a42c15f030d520e0938a5ca08f049c8234c0986463022a40c323180d51fe1818d30a8fb00d40128130908b202c422547b8de61862a3cc38128ef0dcc2f5547583be07442f654738d9e1b2427a547187364d52a37c38526a951b680190571329) (ReplayFast.packedGroup 6 0x578a0d8c32312ad04d603c86f7279101e644f86fd00f2262c37b890f026a266c4d5929302be52b44e041359c9a37b448786fd1276262c44f807906ae1b7403281351102226c38092fb0e8221ac13e88390b6a16cc0d881b3086203143e2831f066104d645386fb25f61d0413e83570dba1b0409a899f0cc615a494589a2826b31a4431880d090a4a4c2698135063e445a453c89d0df6229c36e86c90e021d0443286610cc6207445590030c9a3c8e1f286429c9b39346f6c6fd00f2271e6f6889e921f227c03c86fd1bda036c37e80d70dee16944c586cb138e036c37e80d70dee16943658e4d00f21b7437d870110c64014968855b12761b04791893f28d6243a791c31f1315393606d86fd01ae1bdc2d2893b00f21bec37f807500e601c40378027003a04c42988f8f1db637cc7f88e91029617ec4534df5a5a224d249dc6f7127537b62848daf8a2a226a6d1c31f126924ee4c586fd1b5e266c6d1893a9b5f227c2b9898b1382368e37e83af0ada1b2c96849c7a5a2270618f894c92770c7c49d498b8dee262a4dcc48109a1262e44f86fd1212036c06b807500e201bc2d289270ae6262c7668ded111a053c791498b913e1bf44c58078936b053c2da498b9212249c2b985090e821bec2fb891680f31bf444f80791242242425386eb130315cc49340798dee01e2469c0ef036e221686e912880f31bf403c86f1113e263c06d80d70b4a2664a0f8983004e007445681310a62049c74843af913e26e42b9857113150eb64588573113501e637880790d8207f6326924880f31bf403c89c7113e036c06c80d700e61bec37b89c10b4a27244c78699130101e64e386fd11a626d44cc8885113e036c06c80d700ea01bc03286fb0dee270445685a51392263c34c866303fa07fc09a81371fea37d41d683af00f601e24dac89f01b6035c03a807300e21bec37b89c10b4a263c75b85fb1d9926b61cf93f4931f27242b9899892f3143c81a494381de06440db878f0e8e1dd489480050275243e9458942918f147c9f2489f918e01cc0388027003a26b44da84a70e0a263c378890f20f6227c4bc8131024e396c6d78da31c9936be03a806f099e053c6d74da380e201bc10d8da2ac6b133c8a655bf85924a8a4d6c9ad2b7d58ce32c82b30d5d26b6b1989ac8fe741ac3f98864ac6701d40399414ac6301d403980710df6547c36882fe935b58c437d89acac6326b403a807323dd4aa64d8823929e126c632992a8935b26b431189b0ac5f1954b16c39f26a9507e262941f1306140c4da562b8c16575a9a9c04526a54b2613892c88b7b110c2de528183324a0292fc14924bd589e37796269fcb15b47f256098c9a582292ec0b124b956662af9598a05706b481552af81d64aba8dcc0e9237105c62af8170a9f31974a7c52978ab64a5a8a3c281228d479e0a691e6a13b09f484e50c180d243023c0c0ef0f011cd604787349d3b01a474e525f8322374a8a6c14f229a40bc42b8017000a497ab14c05320d10aae15882ab01c558862ac9620ac4f149482a5625a1a60eca34bc6f30d2e1c9ab11d3630d0641fc90986aea5671a249594345868e0d1407156218b161712b0fce811bd2052c76153e981524fa2b0ec05b00be060ab0dd6010579586604b809b0aad585eaec9432ac2b025c04a8182ac271b2c3668122ac2303ec059560f8ba60e5c2f545958abe16526dec155029236f2b06c6d10d920be2b05d0ab0e89571e30486d4aa8b06b41aa4595ab8e155c2ca81a701c5547e37d8614a9f317540f685ec990b062c0c3811325d5318ea7c8c631909519e01c816f2a3d124e2498382a88f1bf4aa24c79a88e31e2404c80928cd4f5e17386d495c30c7457053d3a7a637349eb8dacac1319ec3224f9b812e026418c4f958caa17b27a0cf9b1f5e091471d4e638136398a79ec1ad062938a67148f951c6e091c7a04e299c52090c1258e329c5338a41228f3cac0f57649655199a3321554b02c4430b49580e02e9112ab6f031c06982b882e305c4adb52cb89224b2a8cdd19b0aa957ee07095faac0309fc1428644abff068c0a355e18ba217b4af095fd80c217aa850c0dd214157ee06782b8a3cb01248f255f9834a4212941c033250537c67c58df1042e3eda731c37300712bee1938afa9b870c7c5e44db39b86398c6d9814f1ca93a86007883a9ba7042c09d4dc39ba6370c0aa8ea09ba705240a58dd29fcb10d47f255f786fe0fe2afac2fb05ee06a40a3548da91a0c8c5a055c58ba25712abfc0cb2afd57ce146820eabe305a40c25143a2860bd2af7cfbd1faa1c647eb55ed82da154aaf5c6fb2bb21b52af4cbcd0ae62f129d2c321152d37966f28ddb274a3cba5d4cb45063e2ea25ddcb63063e2eeaaf3c2fb2bcb047436a55e38dfa54ba7a2cfaf1e8a090c7cd54338dfa50caaf0c5d10c92444c2f655d9859657628bdc05b22f5577e16e86d4abbb139426d86d495f70c7c57d55db821643d2aeac4912b8d3796aea8de4ab8b571432255d9859a00e2aebc28f041d1d0636f874098c715cc63155d5843a08446ef49b9937226ac2b7899aaba756ec19193aaaba31bf424a82cd0da9524e2b4848f007204b425e4a8b95160c741918a7495172a2c53b53fba896168c2ce81ab27f5523ea498b6aa68f02c49a34a478da60bda521cfbd1f5e0d6478e4a35946a290c2bd8a369483)) (q (ReplayFast.packedGroup 6 0xecc726c013003244926fac28522b240626f6d4df0ce536d621e84310b65186632786188cf310f433c4daf81e244bc0404da380c246340fc4b1d8856116a58ac06103f127a610581f09393142494749c78bb20f0c30a49c18abe47624dac44907f1268e4d189eb0a1e27a24d5cb152a7a2c724d1c5150a262c4a413c57f02c642ac413499f8ca247624cdc6fb1333175c3084997891e12ea4c9c57d0189263ea02867f0c8511ce23990e293170fdc2a849898c160f7a4c0d35d15d525de20792888fe714143f949478a6a3b8249ec3150d8e24ee328900c80370db4026801a926b019c89e4931807e043407781632c1644a2495c3fd285d245e0cf84c91ba5243e21c9206921310b4265920691fb040c03781ad230523ee04c828701c523ae219836f0761237e086818f02c52356200922c918716b40ca919e8ed300fc3b448ad832e04ea455c19f23ad1ee625083888dbb23bc939885a8d7f05540a78e4e8c33174432245fd8cfa1aba2dbc67d0c890ebe2ad943a836306c448481351d4a368a162c0f1010106c609a81b103973a94ae941b1836215b406b80db0b3e04d4253807900e601c4752834305fe1b1c0e588fd0abe0b120e5c89f1d4a4ee403c807300e20d0c17f86d3063e251c6348865100e157c9cd81cb12610b1638a83210ca623620e5c6db00e601c47528343128e0bfc45c8c69058a21943dc87150396130409282d7064e079c46f865d1279072e1cf862b127906c609a935b026a06c40e583ad9d4a4eaa0e5c135064606c675295ba826b01e444f807500e601c40e58501075a1bfc09a93bf10c640140d889270ae641d43a083290cc214c436d856905fe1b4430c891728d64a2c48d41b1875e01e40e583ad026a06c4280889f277e218c80286ff01ae01d40398071004e0c0c48989c10ae641d43a083290cc20bfc36886192b810ebe03c81cb075a04d40d8889f0dfe036c06b85a500e6009c1818913138214049df8863200a1b8c03a807300e215cc83a87410652198417f82c527960eba266c74922510ebe03a807300e23e1475b85fd099a1afa0d8c5010362227c06b8073004e0ebc48989c0875f4efc431900500e601c483a832905e906c606c807300e21b74adc4135875a072c2808909026a04940d8899b113e036c06b85a520d60c7c432886310d624d4403900510720c9c47585b7075e1d042d9866108a64a7c4cb946b1326226e2eb89b08b6f24d447d8df5295625da09ac1cb075a242406d80d70b4a04d4458889a826b1bfc06d80d70b4a0ebc298848b02690eb60e583ad133222ac013801d0b6d22ae1d6889b075a266448481cb1156049c296897691570eb44cc84a7075e242406d80d70b4a01e444f88ab0602230c4ab81b51cb522ae039807105f61b4c09a43ad913e0eb449089270ae6129a1d6c8ab075a072c06d80d70b4a01e444f88ad131e22c60388db5116239940a78e569163052c0aa8ea2915b227c2538573115a25bc0da88d51cb614b40938988915b227c2538573060222b2455c1cb113e009c00e8131115614b44c748ab80f2129c49081cd01ae01cc0138913115522b6039807105f60b244e048ab864625aa36ec2c905f50eb644f88ad075a129a0e5c6dd01b6035c2d2889f00ea01cc03888ab11621b7c487906b10c64014495857320ea4f8c7f88f8f1db63a2413c84cd0bf6042c0ce814b0272072c8ef492b916222ac487906b10ca201c36e80db01ae1694484892b075e1adc4bb889b024e0c7c252847f1be924ae03a807300e201bc7f88f8f1db637cc748874125f617ec21d83b7021606740a587e3205e04ea487c9c71163227c45588b1121e15cc2859410921f22c444f86dd1332129c1d786b712ee1444a0e48b191561b7406d80d70b4a01c403788b11b66226a458c89f00ea01c42b984a727c63b6c744814b115922ae36e899b113e01c403788b10a1636ca36ec0db01ae169436e892713364f3c45588b1121e272425383af11f62702487c99b01b6035c2d2889f00e20c7c9df894d10d623ec41c83af27c626d476d48ab913e142c45846dd804e007436e8130913b039c01e915e8dbb01e444f88ab075e129c36e8909133201cc038889d06520bfc1648da2913b36bc97d46dd91560ebc06d80d70b4a1b7406d80d70b4a4f8c253889f00e222b428589811db51b7644f850900e63e3c0388edb27c6243c0a780ef0322227428486e725f609e436e490f913e142437390349157227c06d80d70b4a24ac253890f27c622ac490850900e23b6c4c0888c91574f8c253889f00e224ec4558edb115a26060a78f2892774f8c284848b00e23b6c9688f29029e223a487c48b121d24ae24580db01ae169444f8573121f242409ac31f1be901e644f8079026a243c37f84a70dd61bbc45383ad0a164f82487c89f026a243c28a8079112a227c09a890f0a2a4eba487c135121e22ae44f850b115904d603c8135114e22ac2538323124122ae09a88ab0de2243e37e899891571bc409a889f098a1bdc4c748a7913e25ac25386eb0dde25bc440c57312ad04d603c8881026a1bf44ab413580f2220409a856d113e1b2c2b7895b12060c7c968892a91030c8c09a889f0dfa1bdc4c089088dbb1c04435883910c62034432881d090a4a4c80185b309a6023c21590cc890f042c24384d2826b1bfc03c80d700e6009c09a92fb0652) (q (ReplayFast.packedGroup 6 0x86c10a8ddaa7773cbc1108ddea7674eec9de519b87b2375a71cce391e06086c6e34e39844208546e44ddd8b46466c0714dd9a766598c10c8da89baf377471c8dd71bba38e46ec567194ee53845514ddd843e088410a8ddc9baf08646eb566f8c9a580434086ae882310442a09182acdb017c0888130a957193493b92210cfa52aca5f86ad0ada16fc253566b878e17aab34c09b013247b22dcc4570b71129624085050949599e294917caccb0e7c48e50458ac214a4822464b81323e6ca8e833d0da24fcc325519b81aa034404d80972335598e10d82231ce124063298900acc31b34368860eacbf00f431a93bf10921d32b2ec09501324cc2796c6f120f538e610d822304423cb26f7c5fb1bdd37166e28e38a8b31b34a2c565b9bfa178c70456598b4a15642ab5657a8561ab2b2ac7890fde0fba325c0d501a6026c04c864a8a3b122428e84faa3df1f9c8f756118de6175cb08565385923e6a18cc65b0bd505de2e8803504720b444d891f30632112c0bb83f8aca3026404d91f2ac8f1b64b23564fa3160d9a8eac44b23a923765b5838716b9007e363802f0132007c04a8f9b26662372a76c6d70db653b45b0564d81e603c46af564ba2ce1842102c1c504260812b24cc5303ce2aeaa76d37916e12c6e53f8b8903ca2baa535ca6b29da2c6a858d0b11579591e12b81f2ac8b1f7440956438db21b6c6228ab303ce2d8ab20c173295958fe388818b213e32dab1ec2ab06c958ee6f683b6ac7345d447556378d821b142cb814509f155f60e2950784da080a041d1750105520e3ee87d2a497104c1d44e6589de396a62bc0ed11d60ffc8534b9796e20c8c5fa4a4181e6449a4bdc5010db229042898c5712f62e5c529862114a9315e289850f189e18745244a418a021b6436d8a4112f628b430e957d188928b662385151459295e50181e914ad313e287851314952e5e52086270c3a2e5a526c50f0a2629325cbc51314b1290636c86db148218843138c4e94831b6436d8c510c3a31524f0c6c10d8a01c403a84fa92f71c448be48c1918229044f0897a94831b5c36d8a411885278636c86d713c22de40938a3e93c318ac4bec513147125ee36b86db13aa2ac42898ac29183140436c88c112f6278428989db0c4e18744ef897d13b927864bd850111821b5c543812713c1296e23c86b492f7140446086d90dae25ec30f862b0c52296c4be9483138525f636086c30782183c36284f508a213ec0d5870f0d0e58e44be4a5b8dae296c0938b9c930f1a1c357497b8a02230436c86d712f62e5c0938a56930703fc07d83e092f71404460850f0c4a18b4289897b0a02230428986250db20f04529497b8d8a1b0428084f509f606ac36c86c312f6260c221897d2a0e1b6436b86db1cca11d456d498388f211dc648497d80e20494388924b01c525ee38886d90b922922460c6d90d861b0436b86db0e1e1b14460898312fa314c4bd86250c5a313cb1b963b18a1260e36186c10dae1b6c38786c50c3e18ac3148c571306261cb1e8c5891831b6436186c10dae1b6c38786c5117e2ad44608abb0c4e187455c8ab72c7b0f04b1dc4fb0c1e13d40d584510d0e038cb1cc4790d6a04041f056378db21b6c1e08c4e94831b6436d8c3f0c562ac251aca351482294281ac0f92069588e37d82feac2f147c27c5609847208f40fa54ab8c9a19f435694ab0d5d492636d924894270d4c0a349eb93d627ea504d5cf007127ae34685d71412191419389eb04725822504c6f30d1a194c39389eb14260c845044a13867a284ab08c68d0c1d541ea83860e94270c94509560b8cba17b2b04c31f141157fe2b383a50975578eb0b8038aba71a0c32a96230d59570637a859b0e513cf60d38f3cab771bcc3468610ab731244afb553d8a520ea2a87c5af0379537e03380f104d60312a64c1cf24fd52aea5f921320b125fe2b8897e9023120437390750ae6140c408543b82160644a8749978ad2265a3f6c36d07d61fb41c5542f809e5842a0fc05920f1507699f85610a3a504602f84baa0a7410c2409052a80b532418c53f38bae58229f2c65b0be51306207805720f111be2b484c0884311bc21053e38cf649a29f0c71103094f6613c8206948f1b2c52347f788761fda9e5c4cb24bd4f26021836d08024fcc9dfc0e7010147be0c980f70ec93cfe79f821f042a3d9279fcf3f04323cba654c3450e51327e2b384c295bf47bc34c4adb95a6327c56a8adf0c362b6a64ecad5150e07a45384ad983c607945cb4ad3993a2b64569862115a12b6630e862715b13276312862b0c5a327264fcca91946188c64f4ca98c3e18a4654513d808244f29dcc22322694eae0209128a63706f43c887b2a51f4f640ad814f1d854a2610782e503b149ce01e809ea45b043c09d51e1821e058a8efd31b047d475e224854d2705460e2249382a2e706440a788d2a27b087403e51178436438e2fd9394a1bb0dbc21983b29b7b00f489446bf8d7e36f46d550cd8f6a402a845c091011e387258ac5e7162940d6138908b259140567018dfd0f463802801c19120053fc60c88ff1200745cc09c4ff1829238127c7c7db0eb13e1602981f703e219742f54eb793f627e42b98a049d4b06ac80a4ea381ee4782748c1192bfd3a2602881309ccb323c627850f193d396e22383790789395e2fc938d0f4221243174e4fa50e) (ReplayFast.packedGroup 6 0x29cc09f8005021633d439f8cb294e71dec3ba902f10061e3c3a48a73162e2c9e07790da962f3494676814b2cc529ceb1f8cc9218e33324c0c9ab00e6034455683790c16396c0a2962b00464ca4227864d13024aac534d00f2b712606120860b051e0514b1581cf098a063406581a709ce4a246bc8d3d1a2a342413a824306124ddc6b0919d228d1e9e4d5807301a22ab41bc860b1cb60a3c0a2962b00464ca40e184c51302069c26e84e72512354c6bc8d151a1208a43d3937693032ab43058e5b028a06bc0b689ab00e6034455683790c16396c0a2962b00464ca40b5935d0c165704382866106064ab45348afb130129a658b8a6914e618945944b1794e22c9c30f8b2294d31d042b88a690c4a2c5a4d5caad0c16396cb158023089e1934065850113564aac36295b908d646b2a05c42f2c8546b6813940b07c526ae03980d1155a0de43058e5b051e0514b1580232652073c2cb84e709fa26ac944494391a6250c0218d0493571314460846b0066008c0c680cb235a006c8508357204e04c46768cb319ea33bc0ad82210109268e4d189aaa7ef0dec999c4f30da94cbe2b58426a653576444152ab828a1bf427c4af78abe57b2503c323064e0c7c57b49f1a892281c19189f09d1b4aac74684011c1d4aae20183fd1c192ab63268aaca477076cb1551c3861208ba857c0f323862c726a7c14f02792ab6b1581db0c910ad607b81510b6211743fe8775215d0ab61b592d28037353c159801b155a0ad415686592cee008c10790078cf61ab200dc01b079a1aa46a78aad0d861b0415a82ad0566183c10780232ced006e00d82b3200e1b6c744923aa31b113c8c6524b8db21e928c6d62b0c1600dc1e24d4f955a0accb398d4f056a212c8c6523b8e221b5c181918b2be235bc8be94ed1a614636388909f031543b60c884cb0279401e55682b32ce535fe216943e9ae71b0436382fa9a9f1b0436382fb0dae0acc1814cf982164302556c6d705660c0c6a7871122fa1b6c00d8cf92a9e0acc68d95f1155a353c2d487112cf2171488d8d030322055407791eb2755353e67c8aad00361b6c159869b1a3603bcaa795f102aa53b46b796791ada4eac6a7874d0ee2200c6b990c71ae135ce36b86db0a62446c262925f1a05353e07780410e86353c6b7815b2755353e3fc874301de1b5c36d85312252431c0a78d7109be340a67ccaad00820acc1208cdf01ce088497293be99d301841d44cdf8dae0c0c66e4cd780b61b6436d923a99a70ff458e8ad18ff61fac1f54aad855a0acc55680ef01ce345c8768cd2955b353c556801b0db21b6c15682b304822b4469d8d7f1a4a43b412780611ae6339499993f726512b466a7801b056609048c690b115a2347c8038cde95a31b5c1598ad10db201840fb81cf0052093c00d82b31ae61b6436d933307520fec3888241030e218466b8ce90ffa1d1c10d913499d31a6c863845b19d210a40d38cf8a4770dcc9255217807e33446774d4f9a9e4636159825721631b5ca3f4d4f85662ab46a78043070a006c38886590d36109c8588ce519aa093c6b9933322521d3440190c719d24aac2288b1d19c60fe42a68186963b0ff458e50b180360acc12086d728fe401e4308d738db6055497595f09a9f1b5c568c3031a352ab636186590d522ab45688d16955b1aa436186c10cb22ab430783cd0d86353c12886449a9f1b0c56882411a7a33540ad8860955b1aa43618659155a4c943224aad8d5219643618d4f155a2b46127864495272a0c18f8a92955b1b6436d8d411a5634d42fc821b15a22adc23583871559353e35486d90d861b04156846b078e183c6a7820f285a350469b8d2b04f6086c3fb4d4f8db21b6c011918c9a1f09ec10d875a99f31b6415a86590fc242fc04a932e80371b5c159830319f2006c0778d1a8037009c016801b0fc210a480381111a06044c6878197011e33e40848711055a0acc68d814f2162061c1288d4f242e1a246b982772181006e06f90070222340c0898d0f032e1b64a2e8d3119f2019c084803500421c4436290b1035a35c42a9801a9ad7065c81787850f2204ec91d81628037343c04787110db21b6c0c382510162353c1d483f9038e359c6b5801b27c314d43c28162a1631b0436382f8a00f009c01686c10d8e1b5c36282b5055a0acc18193e1024642c480380e2a16359ec67c82b30dae0c0caf886d928ba34c48588d6f2cf235b40799648a7c304649f0567b99f20acc36b83032cf657c2b3cc2b30dae0c0c11096792cf7055468d56798db2276c2f183d31acd592667c8041085201dc01a80210db21b6c32c869b2c9244a43a6880308b60fec1d483dcac93113c35650b1856642c426288c12be31b5c1818cf2a163009c0168711056a0ab415990b108ce57c407150b18a021c442e490b0ac8703cc22e9145225153b664988c0a1631b64a2e86d72162324ca3f4cf980420ad4159967699271b5c36d8c9319f2140c2848b6a99f3324c36b8cf92c85324e36c86d729da590c2828c9303ce2b3aa76c6d90dae1b6c28185092c9142c636c88c129da33bc67a8ced0b6242c263bc505157d2b0663b862b158159de813967299f314145c7473f81e633bc6768cf904421cfab3ad0f108b559ce36b8303197d4cce01b80252665598e07993ab224e34d24ccc67b13314ef63af8e9d2777005c1d84ddba776))))) (q (q (q (ReplayFast.packedGroup 6 0x382c216836b2c7e1f7c86987392cfa0e2c70093991d190ad67078dfb229201cc70883db0b62054430583bf1492385407185c708621a740d382b51bf15aa602a8e090bea37ec1ec8e1102a20f3c70584cb21da40c4a2756a780e60bb436a8377023a123c24d56a588560db41f556a385de0d8ab50d16f0f421f9c265944ead3f0f3c7074e579bfa596c72b569d87a238428d8d1490bf617e470591b11c2937060ce80690022435486c90df002a0822008c00f00223702b4dc269050237fc0e4969984121ddc9bb569383225a62af6d6971bed435e048860b1c1601b407280cf0196033406396931b42040cb408e0f1bf6380c21686a304d6090c10f90d7054a06543db8e13100657b46bf8e10ad270394020822101021d0c873969325aa380ab49c1051c1e5a4c21684311c16182c70a56939bf6041470780e50ee21f742fa80912d26382c42980172d3602fc13a8e0705de37dc0a78138abcb046caf2569b80ce42d441d96999bee064cb4bc2ef1c0d5a4e6fd81051c1e0104a0585f503c21d0c3a5874d215a20ac40196931bfe182c70a82210d3a18bc9af965b2d2b0f247085693838e09cc1098202ad2342640405161820236846fd81051c1e039406696911bfe4584b49820ea2c303940808da11bf65a446ff80cd22c2382cb4a820ea2c337ec0808da1029e06440488067020a383c07280cf0196453426793ab098a384c3a1874d0e8e20ec401967d04ee381c70a91e90e461a6c8b085a4ad2b03940808da11bf600dc0a78191019e0f1426293ab0e861dc409e5693999e10ac216842f1c1a382c7098a731cb55a460a78273226549661498453020e5a1492c568f89de384a80dc42f20355a360728e0f02060f346fd8da11c22056c9dc568b8862383ab44c1ad0e4618fcb2c85a6ad0f0c3c4208ccf264a1bec17486050da95a160808e0322fa0864b41d2c91bfd45f66fd81031c1e040470183d11c221a8c0a885b113be276435a871322f95a06037810101c559fe0c9826f107559f6048827521a959ee84c8206a2db09b41398e0322da3802b3cc4450e4616fc2d256779c0a0b8c6ff52d986ee4b62b31c073199e44f403e8dfd0076073c021803906ee3822b24c2e31bed58fe1d992d30bea17ec70a8dff0112575ab1bc0f90ffa585e3518b1cabdb06340c8818f1bee37e426f8119028d53b688d8e10a9a306ac0a354cf8082502aa3fc4311c2950fe0e78dfd03b6022212fce011bfa380c12f8243287d076e0ed81d71c0207840808e0304be090c1e585ef2cb650fe10f8a6ca85b4844a685039887240e4709540b81e6020298dd31b0765500e70693d98c7e38029d4c0f90d4611729acc19d267b37dc994c2e31c094c6ea67862ea5930b7c70252ab86de0db470583cb1c1144960358765224a1fbc00c83eea40302449d451f581ea065486d5039886610b47068e0f013623f22a1c5431c02480485b4543889a06b40378ccf05124b8c18788411bf606446fb81790a860bcc59491de8ce302d42fc8219216e1e843e5867090930f3c705467186521a7c2fc8219229209b48fa8671086210f47078e1320720724700828911fa37ec6d08849040d40e634f85f9043209b481c820321be1ec419282a890931e8485688490e8618cc9dc815b25f5436e34f85f9043209b4955801121b54aae136806b2679343e2fc88e31a1d49666fb923b85c238128ffcdfb020e064c9088e06a33b383c2fa826d11c6452403b8293199e1d6c2168431085e382c70a8e1300ea37ec08392111c0e21546fb81ab2339238e001801111c546b6049842b0eb546761de83c12292086430085f500ea4f648568743010200ec0a3811d2bd5464e0ce8df709de3a428a3cdf725ea1e7a86dc67323fe080a74cd3251c013a0e13880f9085a01b47418e99259208647028dff05be37ec703819321b64b4c00987650f96496286dc2710fca20b492c4e999d3208647028dff05be37ec807c3591c0d3a6674182710d4203e4a014e8384e21eb43f492589c97424c4384dcd842a462c6fe4d25a2921a7434f8e0f1c060a0c42c4cff8bfe0dac21d83b899eb1ea41ac819326352cb612b917a965302a40c549818cae4d6239fc60b089e1cfc1e28e5b06fa47b239fc73f034a06b40d480cb01a201cc34d83bb05e20b7c5948b2d0d9e124424a91ed09fa11ac4c08039039e13f467a902702624f4c7358dad1cfe3a0c9c88041281533d609291928f5f087c3d74b2d8e7e06b495583c9079a0f4417881a916521cfc16f82e905e206940d4818d24761b543889551021235b465f8d031ace346c079814f26452ca62449616962f144c28a8c44955b281c1908325165929ce27384ed03b1250e0ab81511ca11cfe55689430e7d29a678e8dcd02a63a624c0c0232c551cfe147860b155a193431d89810e7d26ae0a9815902b6392a4c0d3150bd9250e3058e5b2416147c24484fd0b2e4aaa39fcaad0c16396c31d837901a201ccb1580230e7e0f3423584fd2c6e581a3d3c59715ed1cfe4d5807301a22ab41bc860b1cb60a3c0a2962b00464ca40e78033089e19342628705031a1a6c3d38a692512354c67f84dd07920f44181813106ae1cfa3d3c7a700e6034455683790c16396c14781452c56008c99481cf00661314382818d0d36260426e83c909b20f44944830302620d5c39f8ceb19f632d40aa89428e7f) (ReplayFast.packedGroup 6 0x6341e683c71c12010c6878e152166458613993d8a1674bcc0178dff00d60634859808f1bf2068c8a34d0f843609ec6874857805e37fc10d91611c2a02e47508e130872382c42b8743226a0f349794ea1805e37fc0c681ab035a37dc7508e06a2c302e4061802f1bfe063421e92e11c2606ac8a350c3818600bc6ff85fb040d215e85680c3005e37fc42b85f5040d37d631f8e0c90af1dc487380b9005e37fc0c688571c0e37d470981ab1bee3a86a2a8dfa90af06a40d281ad1bf637dc96e8e1310ae10d42628e5b1c1937d605c80c3005e37fc0c684351c1a0f348a381a31bf218fc70081c9238524ae07a8dfa8f7f06340d481a5035a37dc96e94071c251cfe13896b8811306a40d28dfb1d4237da017d329005e1cfc70a8df501961efc70585f7011246c449547bf8e7e38546fb806901ba50fc10782b50df61814701869f1c0a38541388dfb01ea37d40c680df199e0b7c16d8e0724821b541ac900b0f5a1efc94283331c1a1c5c38c8e1309ce45842a483cf0c72167427e83cb204924ae6fd873f1c2a37dc04482b51c0603d449596ac805f1cfc70a8df71bea06346d090c31bf603bc0178e1123824c144ecd02f0e9244d239fcdf71bea032c06e873f041e2764b1585f51c1646c498dd0b51b4146c66fb9027056a37ec02980551c060544704965b1c220f641b58e0f0d4610b498d473f8196008c8138dfb1b4237dc0a7802f0e7e38423d4c439213900be6d08df501de053c8d88e1513b2073c6fe804100fa1d0c3b887a9031a069401792dd027546c66d0814f01de0634970944d0006001402090c11bfa09c413b87a91c0646c4700544d829e37d4077818d289a01f40079320a89b430c0338df5031a03bc8af90b31bf209f40d28e06a383368470892f309925af47094089819602226fad33d2382368485a8df4a3835134065820b02660ad4701821f238237f2a26c0cb01ba02241074df59c0a0b8c16f944c93b30374107962b1c1617d40c680cb13b237d4b5e8e1308724ca46fb84cf2d755af60d581ad289b37dc3d48dfa9beb409c1eb80532a72596c4ed49d9ac56382c06e820f1c2217d406589d91bea384c0d58df71bf61ea426590ed204e1dec02a87e7289e38226fad62b1c1610e426396bd13aa05146fb49d99c2206a40d68df709ee384c26489d48e7f36840c681cf1bfa0104b5f873f1c0e06a40d281ad1bf637dc96e8e1301de132403e909b02751cfe6fd81d71c0209d41948da1039e5afc0488dfd0082019c0c680ef00fa42cc3a4874b0f221ed4a268e030e7e384c0d587a91bed1cfe0c685ad13b210e470581bf0c16463439f8357246237d2b5fc2211bf95af6264818d01ba083cb1585f51c165aee09e96b78ef61f9c84e53979c2237ec0a88df70346060a979ce1102b637ea861cdfb02b6381470892e1218637fc85a9648a5c310ec2188e0b24e30f3470750c3843609ec0c68dfb01de343a85ac14f1bf5427626783b6a02b4a04700492b831a09f421d892b099e384c0d38df925ba023c860492b9d3a430c04888d7802638041dc85f526491ea66d080ef1c0e063406b80d1199e235c70a87a9125608846fe8e05039e4c7cb5d82e505b617d43018e0b0daa5adc70981a71bf24b7489f93230ef640bc70487e70e924b6489484990012214c1d98e0f08664b82495c8d71c2a3684077818d202a37f4020915f00fa37e43a18745034e1dc439c8e131a9e04e426284cf0992005c7058e110c160f2472d83cd1c1238344958e0ea02b235c70a8da101de381cb5d8e0b2d6e44d47098743034e1dc4750d13f1bf11ea646b8e151b4203bc703818d01be0374701826f06b2088c84790cb0e2e1f1c3da92710f520aa418282410d3620dc34c8e010c160c2470590151bf25adc0d38e1291af36840778e07031a4bcc9cb8df9034e384c38c88d7211e380a46bcda101de4e5c6fc81a71c2610f49798e07031a035c0688067199e235c1108dfd1c0a073cb5b931f05ca0b6c70586050daa048496c8e09224e4c8c750874291af381c7098719087a1984077818d21961f1c416909d0bea1cac98f88d7216a37f2847c0ef06b2088c8478332ad7703743059314ad6f03bc0c680cb01ba133c21c807f229a09f413782751c1e38547018e010d52093c15e5397a5e63684b5b8e0b08764e5ab5bc10f25e636849cb84312d6e383ab5cc69f05515ade0c68da1264650b61e38e08a72f043c047818d21754bce6d080b704ee09f41388e011c0e380c0d481a51bf637dc6fc814f236237f4020822122bd46c61a592fe8ce301d48a480e325c60a341418e011bfe380c04881c9236203c433893968aef09ec10d8429089a110422386771c26383c70680f3235a15dc22e40838bee020c1db51618a924bca86bd0271b4100be0eb8e01039e37f4017802922c2182c86b942d1c1545860eb8e01039e37f42628037005e00a4b598e0b099e132c7098e11242206b48b09679020d5ac60eb8e01039e37f42628037005e00a413b8e152d62484470984cf1c165ad630596b3889e0f12b58c2771c2a09ac70190d722c15abe8a496a92d5b4b2470356ab83ae4ca415a56a984de09f47018e15020a11148b34899843617ec44c563f8892384a15ac1010502083c81386fb1bee37ecb49803b00a60154b2d95391c0a0b7c70396a91c12383c6fd80f700d2040414082b507a2)) (q (ReplayFast.packedGroup 6 0x9cc700827b1c2a030c05b80350066333c826863d05624b0c16694330e464f5c3468e13023a5acc6fb96351c150bce0138dff22da383c1398e0104da380c13c8e0704f6385405b8269021200bc66784511c26500ca038355059a37ec1ab835f0c7a16bcaf382f31fe237daa03c27b1c2a112c706844f1c160dbc2288e1304e6380413c8e0701860424182830f1bf214d4b2a92a4a80709ec3498e14a2db09ec70a802f088a45b29ebc7212a214e5e39286c90c854c161708e06a5e7067c0d08df723ff48ec70351c3805e051a746c4992bd52b4621884531c1a3a34732836d15a1406e0ca901a8aef17e413d821b04061e8440187cb0aed46fe13d84cf0bfe5a628d8c431087610dc7078e0b1c1a026c42c508f8e2e37ec0c880c71c0600bc03b814f020e381416f8e072d52423a74cc14f032200148864853833a01a4456814f236246fc3a187470fba1dc46a78139098a003c00b91611c2a4634705842d10a659f42fa8e98a37f22b489451b1833a01a445680030012001402081391bfa1dec3ba931f0fce17d44298e0b0c1638548b0c43104fa435288bc217058943ce70585f71c160dac21683b321a61ff434e90c6a1d73824705836b085a01b404d88ad005e11248758e151bf643cc03781012d02459c85f82831bfe380470385ff03265894b3e50f388a60f72875c44908a600bc14290c3ad020f72423c7e71c1222b40178ccf108e382c2168d7f1212481c3508df7098a385431d81471c0a403e166811d27ad211e2d888471c2610bc9d4484786f216c428088ad08a6333c1f186a32752117c21883fb1c2a18ec27e88470a9237f480796b30c0e40b47c2500f80a601d466796069ccb22b42298e0d1d1a10ac22c484788a601d41499149108e47fc8074847843e45240f0807507963824b2d88471c0e496490848478d4616c4456845306b2402c3d887b30f6e211c3c888030c5e47c422f85f51bee3994746500f88a60a4c6d08107043a056c908900f010942ce227802f050a4524b404ea1850a43aa74ec0ef0f7f056c894475b84ee08aa05ece9d07610226017826904e25a04701402f8f7e383c456802f1bfe02242178e13017a368410d8ea0817b430c705969d0f7e383c044842f1c2606b470381ab1bee37ec0d392dd2186382c2158e0d06f210c470a88ad0b62054492a90030ef6445c401869b08be0fec27e867b0b2e5aca044c7bf1c1e22b46fd875b1b42022470381a9034a06b46fb92dd1c2602f485990f31c2142ce3ad8da121860f4470540bda186382c0a8969c81131efc70788ad01121d6c6d080bd1bf6430c705802f1bfe01ac0c68279018a1e448598df70356384c2d7901b0d36445c0df83d1272d445e06580dd06ae0d641608e02a16700bc6ff806b0f7e383c45680bd031a09e486a90df2186382c104801507a243046b5c1511c2102f63df8e0f115a430c705802f1bfe023c05e8df9034606940d38df71c0e384c6e084c92d391d6e6fd87bf1c1e22b43ad808f0006003c6fc81a3034a37dc703814f28a249523adcdfb0f7e383c4568089005e37fc0c6821b1d421d6c70982791c0e06a40d291c31bee37e496e91351ad61d22456c0f71bf502262fa90c31c161efc707802f1bfe02246d08dfb07960f447048e110bf216c470a90ed2186382c3df8e0f005e37fc035818d115a396c26290b3018a20ec40b87f908b20fec27e85330b2e15fc70950b3805e45846ff48ad8f7e383c7068e8d06da07fe5688458811322b40178dff04f207fc70391c313b20222456c02f1bfe445c70892f3043622b400190b2a22f430c705802f1bfe06341e48e090436343c0218e15126a43b604880932805430e3df8e0f005e37fc21690c31bee06a47038dfb04f203dc87691171b41405631f9014a1db1efc707842d218637dc0d18df9011e06340178dff00d637ec07b81a91c0e09e4062881721aa434c0d58e1301be037480d869b228238442639303076e48bc38b85f50d323852861c7bf1c1e10b40178dff00d606348618e111bf603dc87684cf1c2606b40d38e071bf24b7413c808f21aa4304869814f1b4245061eb91bf1c1143b63df8e0f1bf603dc216802f1bfe01ac0c690ed1c0e06946fc808f236245048d887bf1c1e37ec8768e07035a384c2d7842d01ee45346d090c31c2200bc6ff827b04e6385470083d7076e382486987fd08b218fc74651b1805e17ec6ff50ed8f7e383c6fd842d01ee00bc6ff82790bf63702861cdfb0f7e383c0c6815121da21263ba878f1d451efe0178dff0f7e36848618e031b9a1efc6d08dfb287e38448d8877b260a37dc42490ed82a243b2982d0c31c061efc6d09407005e37fc0d4918b1c0e37f413c81c5260a080aa1fc7bf07b23682a03c7a123631f9c3df8da1005e37fc1ec83cf07aa38447058e090bf6513c26384cb2362384a861c7bf1b4237ec0178dff031a086413680f507b20f3c1ea8e111c1638242fd836b1c9e430c21c87a11c261f9c0d583b5099637da982c5fb109146c60d58df68f7f1efc42bc0ef1bf51efe42b802f1bfe086c0c691b11c1617ec72782791c0e470c4ec87bea38706a48e0cdfb029e37da456c02f1bfe086c75088ad1c2546c68d88e0d012600bc6ff821b1d42384c42b83cd1c224bcc456d1350e861d1c3b893091c0e06a40d28df71bf2132496e88aca36300bc6ff821b10ae) (q (ReplayFast.packedGroup 6 0x1d8c3b280c50f8e1f9c81788ab26ee384c262845107660dbc70690150e2e3a342d34bd7ac26598430786cf0245211e2208e0e8cf3047c090860c899b0f3cb45420180f637dc03482f302120804214844d088e11042278e131c1a383c70a819f012622b43b290d91006132470883c91c121a7458e420180f619e48178749108e36841008dff099a380c39692f50792282e9368e088e5b24ac9dc44cd806600bc26682810e5908064238da10cf240bc3a4877921260bcc43b82011c0602e426648478cf21dec401802d079e0f2c1e88dfb1c1e382470885b11cca211c70184cd216651fa100c2f3043608040404877842e445c100c007040119e603d8df70cf21ece0c88dfa8f5719c470a467980f637dc08481390cf24c6a3c3c21b11c642f233cc3d11ad637ea266c07b1bee01a41798109006a13341428281050609fc70a8dff1c0e38040ce80910cf243544568e0f079a17e49b89093079e1de46d092f524a91dde3bb9370899b01ec6fb82f30212009c016802f01c65a040728da11bf6053c0c88139218240bc00184cc8e5b46c470a860b041d19e63ba90df027e472c9b8431b8f0e1f1c3d5878321be07241148201053646a203dc67900f638541478dff06360a2c7008021019a0a14701862fa2de085c86b431b8cf201ec70a828f1bfe04646fc82911c0e0a2c700830903920bcc999407b8cf218bc701827f050238046ff88770f3201ec2fa90b71b9a086c6d0407b90ee1e6433c862f1c060a046ff806b023237e41418e0704fe380418481c902360c6c3d9808f05e6501c3ae872d1c1617fc9c58dcd1b4201ec505472d8cf218bc70182811bfe04646fc82831c0e09fc700830902360c6c33080e1006a0f1481f872d1c261c642fc8bd690ef04646fc86790c5e380c1418e0704fe380418482811bfe072417993028c5f59dc10c892b05e600840198877086210eca038e0f1c1617d41e383cf1c12368434f926d1cae1d2c3da882b054a455c31748778f6624ac86d47b3823237e40c78dfa8cf319e48ff47618852113c228844b1c16384c3d98e0c8cf34ca46ff806b023237e404782f3033219e491787610852113c228844b0eca382c7098e0d0fde1ece29a88768ec319e491781191bf206649948dff011e047408d82f3005a00bc66787610bea493c70592a527ae38043d9863f1c26383421c853522494f5e17981c9061242dc999c7992607434411752a5805e086410d8e032d0236823d9c63d0c7e1a3436a86f92cb24a923b0c02d004e00bc0718679245e04646fc93291bfe047408d803526661d849eb8e0c8ec300d433c87b32606382c91781191bf2023c1798199265237fc035811b023a00b4013802f01c64ccc3b287ef06de01ac0178ccf07de14cc95286d50c7a1d82952c71f09e2169a3d9c679245e04646fc808f05e606649948dff00d600d408d811d005a009c01780e326661d943f787b30f0a04246678e1327b2383429a92a50612380431e86d507de0dbc70584f32d654f666fc93d780d618fc3b0c7611c014cce66793d71c2610e421a8e0b1c1a5acc31d9332a7af00bc66793031c1610b470793d7086638329ebd3d708f618ec33e86d509e21692981c4ef2d651ece33c922f023237e40cc93291bfe01ac047811d02360bcc013802d005e333c3a480c50852038c9818e130f6610b42158e0b1c1a13bc9278e5a8f67046c08e86790e9204646fc8199011e0bcc9948dff00d648bc062802d004e00bc21480e32606384c3d9879d199e383c8c281031bf6380c6d08359042e0aa434d968d1c1610cc70693d70bea42dc9ec53d78d3218ec38f86d4a60710bc21c8e0f1c160414b468e02a45f009c016802f01ca22b407184451c1d19e608c8df903324ca46ff82f30212009c016802f1c2a48bc07288ad01c6383c22084431c16384c2ff87192606214433c5303915a383c2218e13087e4f84706522f9c2a04646fc8199265237fc035808f05e64f5ca0380c521aa205c8699433098a4c0c9178e0aa607131408c8df90332009c016802f09de138c7098e110e32161498185330a6a383c706915b09f950ce08c8df9011e0bcc0cc93291bfe01aca038763105a50cc70985f90e320bcc33c5433a80e00d491a8e0b1c0a4ca46ff85ff00d604646fc808f05e606643b19093023a046c0108ccf05ce4dc410490bd0daa38040e282191bfa380c2e8960925fd501e08d8119087a10ec21b8e131c16383481f8e5aa7af1bec08e811b199e175c36a460d8c0a183436a52c39c1e04140818dfb1c0636840a793b885e74b0c70a93d71c160bcc0618109005e333c16694070bea180c346868f07da50cc08e84991bee169c70996b71155501e1798269280700cc10752c384fa4b0c70353d785e65ab416682f3006a333c13e82751c2a3804305863d28665aca961d2c905e545b64378df69fe3083c1f6c6032b8d0bce6ff82731c0209e47038ff1061e00d4016802700420b3c179827b1c2a00cc0178ccf0c7a0fb4709916d092a51942788122a2db1c8cb4484990b4d0fb66ff82731c0209ec70a863f1c1a09e47038ff1061e37e4182826d1c0600bc016826905e65a046d080271bf645b470780c3021214d495287830f121d1c3f783ef07da00241b792f71c160f2474e8e109fe337fc1368e03005e00b413482f32d02368413c8e07004e37ec071916d1c1e) (ReplayFast.packedGroup 6 0x38542ff8dc11c0e0a0c1448e031c02086474190b71c1e1e843f3930f19fe38342d08e08827f07ec15a8dff0402382c03d8df7021202d44958e03050a09fc09f8e151c02392c3bc43b983f601ec6fb82f302120a441458e071c0206748bb433383f6004470981231bf201ec6fb82f302121534706809306660ee470a82911c0e067486c43b9824637e40088e130a9a383429981fb056a37fc1008e0b0bfe45aa199c1fb0022384c03d8df7021202d409f87730fd60ee20fdc2b51bfe004470982011c1601ec6fb802f098a132c70881fb115a24ac1788e0f1c0603842df828504fe167c70a8e010bfe4dc46ea83b883f701ec6fb87b30402382c26282b51bfe07ec70a90ed0bf601ec6fb82f300d2435486f90d3056a37fc1008bd71c1507ee0fd82b51bfe0804705807b1bee01a417985ff1cae080470582b51bfe17fc33080111c26048c6fc8027005a00bc0488093097e380470684490a9a038cabf864128f507ee15a8dff0022384c0918df90402382c01780e103f602440498e011c1a0a2c2a68e150b4e19042ff947b097d07ee0fd8e03019a0ad46ff807b1bee01a4179802121aa437c1998e15051618bc70043338402382c17985ff0432081a0fdc2b51bfe0804705807b1bee01a4179828504fe385470085ff012207ec9b842b58022384c15a82871c02024417982811c0624ac03d8df700d20a34703819d0eca1fbc1dc87630f8e0384084802f1bf60d6486c819d098a169c38b83328773048c6fc82011c1614cc2a689bd1c190ad615a82011c1601ec6fb8109280617d41db87e3205e4db4b5642b5877201ec6fb87610eee385415a931a8eef048c6fc8121023e00cc6678ff08ec30ee40088e1305e201ec6fb82f302121d846d08dfb03220ad470a90ed21810ad61008e0b00f600cc15a8e831c051d8603d8df7098a0ee40088e1305e20bcc084876121760674b5647618022384c0918df9006a00bc04980031c1a44a4224854d07f21d342cf83fb1006458a1dcc0111c260bc40918df90402382c03d8df705e60424013802d005e383c2218dfb01c606440818da1029e0ee426284cb1c2216fc2cf854d1c1a024c85d43b98402382c179807e85e3009c016802f01ca22b407184431c1d00460088dff07720a3403d8df7033e080470584cf024637e4090811f05e60424667876121b202440498e011c1a190417886d48ec300cc3b043b9802237fc01983b91256380c140876190de17d410743b99c0e0ee41008e0b021201ec6fb819f099e048c6fc811f05e643648768e1505f2220c37b871913390ee61008e0b021201ec6fb88ab0ef61f9c3ba80111bfe067c267806905e60ee486c967d11ad0ee60918df90242333c4958e0305024a242fa886e80230ee470182011c161d8470a85ff0eee01ec6fb819f099e0bcc084886f002243623bbc2011c1601ec6fb810904fe38043bb88aa8ec30ee4701807b1bee067c1008e0b099e0bcc0848285245e43b486c43b980f637dc0cf82011c16133c03482f3021224ac1dc8da11bf61d8470a90ed0ebe1d940a887e710e345047084761925601ec6fb819f0402382c26782f30bfe086418d43b9925601ec6fb819f0402382c26782f3042e0c6c2ff8e1521da01ec6fb82f3033e080470584cf0212436218dd2871c9a0ee2091c12310e2385403d8df7032e023c1008e0b05e60424013802d005e0a14917831b01c65a040828da11bf6383c0a7842d21810c6e4388e1500f637dc0cb808f0402382c03482f30852112c22887651c1a384c3f3836f099e0ec2091ce030636048c6ff82011c1601ec6fb87611c0e21cc81c8e6490e7380c3b08e07125621c470a81231bfe01ec6fb8197011e0804705806905e60424013802d005e1d9486c87e7098a133c2658e131c224844b3c9141020d1d8618d892b10e238540918dff00f637dc0cb808f0402382c03482f3004e00b40178e8d0eba1d8c4398d6b0fd61f1c26284cf1c02384c3b080e30c7e38341b783ef0a6655fc38b833306b237ea746c2011c1601ec6fb8027005a00bc214842d01c6383c0818e659b4221546fd431b925621c470a81231bfe01ec0af96131bee065c1008e0b05e6042401780e105220a2c7038e0106120c6c6b58167087210b42998e131c1e1a542d390e9092a4392438c8711c0624ac74648719cca03841008e0b024637fc2ff807b1bee065c084802f04fe0a0c7008e0703925a6c18491bf098a132c4388e8d1c2638443cc88ad2156383ca0c81669d1b0804705843b00f637dc0cb82f3011e01a43b287e70ec6424c0918dff0bfe2f5a732c2011c1610ec0918dff0bfe01ec6fb8197011e01a4179886f1caf1d8c3b290930fce2f5e8fc820890df0804705807b1bee0424013802d005e039445680e31c1e110c21f8e1310de3832091c03317ae048c49594251c05048e0af81231cae0a1c1468e011ad6381a72bcbd72805048e1008e0b00f637dc013802d005e10a421d8439085a38547098e0f051e461407182cd0206048c6d08499092a423cabf4bd7a5922f5a6e6c7232afd35ae03d8df7011e065c08482f300d242a25ebce0702be0804705807b1bee009c016802f17ae0a3c9178d6b085210b40718e0f2586040c6fd87431b421dc489f4d6b80f608040af8bd7051e48bc30185f51bee065c0478e0b00d20bcc08480350042009c016802f199e)))) (q (q (ReplayFast.packedGroup 6 0xde47048cd31c19076e04485f71c1617e46ff85f5041203340ed820e841302242fa85f71c160f3c707869d086222b42fc8dff264a380413b91491bf600bc1e583d11c1238442d8845d15a2200422387b522ce380c10f8243054902260448e0f0412382c21d83d51c120dac1d987e52126097c6ff827b020601bc017820726e2086410a8e011c0637f485f827f049e119c15e425f899a12fc1048e0b0876022470783d51c120dac1d987e7020601b48a48dfb005e4c9470082772d261d944958e0322ce0a0498f8467041e097ca7c82bc899b0824330914900de004430984cd00a6073c01c85d90df6183a266c6610412184c705843b0112383c1ea8e0906d60ecc869810300da37ec037802f1bfa54e412f96ab11f6380c233892b0d3e087c4689693066b09c486a425f8112383c1ea965b1bfa0824705843b1c120dac1d987df21a2040c8a4802f1c02097c0e391670502119c15e82410eb502260448e110412382c7418e030d3a22b46fd83d71c1221dc87990d31c261ff4875822e81130cd425f82091c161a74456843b00da45246fd8d7f0ffa200c86983b3076e0dbc26284c71c1a384c455844901121d9219ac2091c163a0c70181010d3a22b421d8661229237ec017861322ce0cd470483d71c2235fc3fe90d307660edc1b784c72c7e383219ac2091c1619843099149005e3a0c701810122ce1a744568dfb10ee43cc8698e130ffa1124117cb1d1c19082610483bf04121104707869d1bf6113470985af045e325c1e885c6845f082422094bb0e26062a104d14900de004411782091c06086410f8dff1bfa014c0e7803906e20df47c24209a29202246fd806f005e040485f968122ce38041418dff01220724703806b03260f3c7078209115a437c8b0422fa29200bc1178dff066a380c0809166866b08bc6ff8dfb2592381c0c98359079e383c218869f0526198470786b311a2233c81a422fa29202246fd822f1c2606542668e070a86380c495869f066a402a2a1c22f1c2637ec0ca843d22920224037802f020242fc7009201115a5a7a266c43d229237ec01791f51c060a0cb40422fa29202246fd802f045e03040c9818f1c0e37e46928542845f08bc701892b099a436a19ac06b229201bc00887b10f5a437c9428203271a38340e18dfd06f2014c01c422fa2920224037802f020242fcb408e010506381c85b879d0f8a1e643f58011005e2f5c117910514e60cd2117d0b70f3243440e4832d045d2f5e008802f0f360cc4539cdf9060a4214299854d1c1a10dc95583ee937b37ec80591fe933b09b421685fb27521ff486990df23f502f6216819102a2132c05e8013277902f60a880bc91af112c1429680917700448e148ab9bf600bc0ca818f1c2637e422492630a9a167a441cdfb002216bc2d894ed1c2502f60c884cb017921de21691bc90e737ec21684511c2616bc9d448719c1637fc13688ad08523a0c70a84511c264bcc2fd8e4e8f5f380c351892b041e073c0eb8dfd0f5e3802437c19f034257b2396c13d1c2610bc456931f1bfa0104396844f088e385470682210d3a0204857874d1c12200c22e85ab2d291cb63bb802f26c904f6017844d027a0a043bb9364827b21bc2268ccf1c0621c41e284c509de29cc6fb92f50e5a1d0c3b8820f051a04f40ce8e0690e322b401b836906e20de47048e0d0856575c70a86a119a521be22683c909ba38241e28e5b008600c470688531c06088c35190ae90a700bc3bb91668fdf1de4b498e03125600449648e0706b21fbc70282e305ca0b6c6fb96631d324c823f7ce071c02025c6fc94e3061222ea3bcc14f26791dde6fd81050ec3383c3afce0505c60b7c6fb88531c0d18be0208e9d1bf51616136874721be21da1dcc453042e24ac8ce43339bee06748a342f3828e136c27295de827f064c09f42f190ae368212cc011005e051c26284ef1c261c648a58585220a0c142998258856b00bc07288ad1c1e45244958e031d42385442c80e31c1610fc969836f1c1909668428df883f70654985413f86b206fa091c1051d4101ee6fd8da1029e048c03d8e030d5201d470584331c1a02e406180731bfe03640648429199e44cc6fe82bd04b21c5480b840b08f9048e8a4802f02460a148c2407b80e601ea091cdfb1b42380c091814f01720304214802f01c621546ff81fb1c0e0d64847813f0b5216fc80181bf1c220014100c78f0e8e3a7209fcdfb06b2368409180c1085200bc66785a50b4604fc2628df91a9e1de43e391a91c0218f496582db1c0904fe214802f199e04fc2d241fb9bf6368442a9682827f23cc70684331c16182c539820e82470a3c03dc8551bfd004666780350402382c0918df9023e04840088429087610e4219842d1c2a384c7068e0f0a9a0fe431d86d50e3e11a44794011824637e403d8df705e60424013802d005e004470981fb027e0ccc70a90ed08a2038c15a8e0f231e040c6fd8e031b42053ca0942b59bf604fc1998e1521da004470982f103f60ad46ff82011c1601ec6fb806905e604240c8914d0ebe43546d0815121a621c2199c0111c2604fc17881fb024637e41008e0b00f637dc01080270666380c8c78e0f1bf6453481e8da08667080470582b51bfe17fc0088e13027e0bc40fd807b1bee0bcc10c87b3063504fe0fd82b51bfe0804705807b1bee0bcc199813f0772) (q (ReplayFast.packedGroup 6 0xad610481c501123684111828f1c2a1a7c1438e01051a381c178835b0f5a0ad21adc091125602246d080672cfe37ea178c28f1c2a0a3470380891b4210ec70583c71c1249b43a587b5056b402c6fd42a980820874040874321ce4b5212cd35912690826039802f0412383c8628e0d0552096470542a98412383c039802f08820aa212cc2091c1e01cc01782591c26110c154d14901c509661048e0f00e607140448da1005e452407184451c2a17dc13892f3221d082603981c5052600bc8a480e30f5e08241df8e0a84130714741868f1c2907160e28e02840f010c85742058ebe37ea0e2c0891b4245240e285f5055208146ff8853263e08246fe8041040e382c2fb8e150102112c22887431c1a384c3ee88eb1c0a133cb244207850202246d0872d108d08160e29149005e17e42fd8e151c16072614291ae838b02246d081c500e637fc10d81c883b708140209690839301c46fb80891b4242d444341c5a29202246d08011005e333c0e2821b04420aa46ff8dfd1c0a459c0e782e508520b6c42b92d91c120efc70592610ef237ea0e2c1db1c2a45240448da1005e07241038dff0c2609ec0e290bf01c638041788283216e381c3ce90ad0f8a205c3a1913504b237dc97a819d25c21e1a103c1c903b64524017916708520efc7059661040e383c21f84432d5e383470980891b42024c43788570e6d081e0448da12292004466788ad040e37f40e786fb25b2382443b80430fce1d34a0541c9a29202246d0802f039237fc4298281263e37f410482071c1621643968e0e8413022417841d983b2083a103c0891b4201042149279010238343a184490fba384c84e933c8393076c70a914901123684017827b038a42fc0718e0105e20a0c85b8e070f3a42b43e288170e860724705843b272907260448da1226a020402182591c120f2497a41c584f645240448da1005e03842148207272a382c42c844d088e383c7098e0d0d3a46b42bb819b034207246fc8e071c020c3c97f81c51bf9081e15a87e52126081a0edd149011236840178123050a383c07188ad0852113c2258e0b1c1a454c3f2909304120aa493c80411bfa4c7c0ed8dfe855302246d0821b044237fc98f8dfc841300bc8a481231c1e02246d0844b1c1a113c70591530fce1d343f2909308a2384c21488ad03b637fc3048209265247048944209811236840088ccf000a010c0208e091bfa073c96c82ed22d9076e04488991b41022610485f5055202242668e0281130aa410485f503b6382c0448e15229201bc008802f06b6383c22283d501c63824147828b06d637fc70083d9043242dc70887a12d421f9c6fb920307690d6e15482090bea076c70580891c2a4524037802f085a1a8c3db828f01c6112c4398e0d0ffa0dbcb1242a9841217d40ed8e0b011238548a4806f0022333c08081031c06383c21685431bfe1824154821f1bfa381402981cf05b600e41f692d906d20dfc70483b31c1a434cb1b42a98a8637fc0808e030206383c35181db1c1610b46fd82a91bee220c9d488010f6a402cb4b42a98a8637fc0808e030206383c35181db1c1610b407282090bea01b46fd806f0022064415493a90ffa20043fc90d30f6a0ecc43b83b72016004c1b78e091c0e20ec70680552d62398a154c209011238542a18dff0c06040c70781011c06039406785f503b6382c6fd802f199e16a42d78e13055209bc703872328960ba496585a485530644216806d05521f7441d801307650aa635187ad06b60aa22a1c1db1c16040c707842d0202380c07280cf019a08242fa91491bf64a941368871133908260ed8e0b229237ec1048dff0bf6150c06680cf01ca040408192a51c06383c4ce826d085a21c64418dcf1c9d150e0ed8e0b041237fc2fd80891c2a45246fd806f005e150c3db8e0302460a1446b8e0f01c63834216845106de384c1d9901d218d1ede6ff81db011238548a4806f005e08643db80e3088a21c470747b78432076c70585fb011238546fd828b0522380470390b7206e402a2a1c1db1c1608246ff85fb011238548a4806f002200bc2668e030d460864707844507aa038c704828b1c020f6485b8e110f425a843f38df72406513a266c1db1c16022470a91491bf601bc0178123050a235c70780e31c1a22b4216845106de384c1d985af21a61ff422c92f7045f01548134209811238546fd828f264a575c98a96931c02008c6fe90270122076c705806d01ca04040818e031c1e09ac121821f085a55d20edc0891c2a42cc70181db0206383c35182091bfa087c6fd822f10021ed426642098a86022470a90b31c06076c0818e0f0d4603346fd93151bfe086411788010f6a0822117c543011238548598e0303b6040c70786a3125637ec11796b322fa431c3ccd68f1bed150e0448e152166380c0ed81031c1e1a8c495914900de00442fa860b1bfe09b410c85430f621edc86f88030406070c0e28dfd00a600e4117c37106f208bc7044543811238548598e030c1637fc10c81db0206383c3518dfb099b402c92c8e0684bf014c8894209a01626f470396851bed076e0448e15089e4524037802f01c637ec0448e150522381c1458e012166380c1478dff04320f3c70786a320161ec486f916e811345240378011011217e42fb8dff1c160f3c70788ad08621a740ed8dfd00a6073c01c836906e2) (ReplayFast.packedGroup 6 0x37e489a909b227d04f606980cf019a031c05d92a51bfd04e612782ba817737ec03d80d3018e02246d0802f2592381c13796a90ec2380a03dc0bb018200646fb80d301ca033c06680c70112368403d8dff1bf6053c952879e80f701ec70580c1003237dc06980e5011236841018dfd027a383c0828dfb1c06053c10e813921961fbc96e87b503ae0814b158e14840b034c09e8e0f020a380c6fd807b1c161a7c21e900b1c265a1c703413d80f6382c0448da1085e10c47098e150c1604f2101c0d3019a01ec7058205039e00640448da1041e080c701860b1c2a10c434f92e11c1e4bd423c89de80f700646fb8089085a10ec21c8e0f00f63852102c1cf01a603340448da1041e080c1118e028407034c066802f020a46c47078e15085a182c70540bb817637fc9648202817700646fb80891b4242d410280191bee02ec3d98205056a034a05dc0191bee034c07280891b4202ec3cf42b581ca02246d080672259081606980cf019a031c95242039c0e080c1028dfe827304e484d913c840b08140078003003237dc0ce80d301ca02246d08dfb029e4c848944205803237dc0ce80d301ca02246d0806710761d0c3c582e5040a0ad45058e0285cb00646fb819d01a602246d08e0f020a37ec7018359164d0ad600c8df7033a02246d080d301ca03240638011199e08147018e0505b60b941438dfd0082087449a4287839e4b62102c089040a3682101c0191bee381c0ce80d301ca02246d082030436185a101c0191bee022498d41c58a4e0c0a00cc0d301ca02246d08067117613146fd82030fba00640e2815b0ef238147088dff05c2138c7038e0b032609e4a2d401981a600640828e0f117610b4217968f1c1507169948dff0112368410d93291bfe080c85680d3003237ec0828e0f01ca02246d08067038a22248b787471c0248ec703819304f2458441d8e15085637d2104c5af0b05080e06980891b42006410187771bfd080e3a180891b42086c0e2c0d3003237ec0828e0f1176131407280891b42080c70884e309be382c709842d032a071413c91fe8407056c89a40198112368470193291bfe16143c788bb0032382c2778e1309c6384470180891b42034c0728dfb02b606542d681bf1c0a0d6498240199c064ca46ff826d0112368410b88bb098a08243a187dd215a17ec1018019076908260448da11c064ca46ff82171176131406980e50192031c0088ccf0dfa082470984e909be384431780811bfa010c18d902d25b23822104c26d0112368410b843925e6071606980e5050d034e1048e0b0666034c22692f31c25034e19980d30f6637da069c8bb06b6381c19982f10412382c03a80891b4207140698dff042e00bc15a8df7032e067c6fc8e13012e48443d542b5856a383c17882091c16034c6ff81c50112368427184ef1c22384c2d585850ffa4ea21adc3330412382c0ce81a10f310cce1ad8e0101320bc41048e0b00ea07140698dff04da02246d082171256019c017833321aa024c706844701c60a2c70a837f0bea238a1bfc0d31bfe17e425f435b85e207140698dff04da02246d0892b00ce024486a8333811236840e280d30b0a37fa197c04328150ad617882091c1601d40e280d31bfe09b40448da11256019c0178441065e4524071828b1c02024419990d50e8e0ad2199c32f0412382c03a8441005e452407182911c0e06840cc8e13232637e2197ce150412382c22082f1038a034c6ff826d0112368410b892b005e161468787b1109e1a7c2fc86710e7e19dc1978e0686370b7470242f18412382c03a81c501a637fc13680891b42085c495802f08520bc418d833325ea381c9718e0106b6383c1bf8e15078e3824021807d0e8642b42fc90b686b70d6c70981c501a637fc136892b0112368410b82f106360ccc70382091c1601d4218842b1c2a383404d921086ff0d6c70981c501a637fc136892b0112368410b82f106360ccc70382091c1601d48a4921086b707140698dff04da24ac0448da1042e0bc418d83331c0e08247058075005e10bc21e84351c1e3854706829121890c6e1048e0b0636384c21792708637082470584dd24e202246d080c10412382c0e280d31bfe10ac70683b91cb50bc61048e0b00ea02246d081c501a637fc10b8011005e051c2778e13085e10f421a8e0f1c2a3834862828b1c0245bc8568743056b49b4a164209802200bc15a80c104110ad60448da1038a24ac0698dff04b309b410b90e284130964901825900e20ad421982091c190ad60e280d31bfe09b40448da1042e24ac143c5fb063508261048e0f005e43140e280d31bfe09b40448da1042e24ac3fb8e15051617ec70090b70f4242b43f38743076a002488b42598412383c0e280d31bfe09b40448da1042e24ac6fb82590bea0a1c70a9395087201ee03d8e12850f02246d081c501a637fc136821712561fda12cc1c501a637fc13680891b42085c49582591c2a17fc21d84bf217909661048e0f038a034c6ff826d0112368410b892b0bf6443c706863f1c0242dc8568743226a49b497a83d31c1108260e280d31bfe09b40448da1042e24ac21690e281a708241478e15038a0ad470782871c0202441468e0704d2034c49580891b420aa46fe82f1086224ac0448da104b2073c03980891b42004401d8043007238241c981f685e302246d082230389))) (q (ReplayFast.packedGroup 6 0x8026fdc1ad2cf102f607b80bc9a9f06446a74d7f81ee35fa6fcc6e7299937de04894de9beb03c49dc498f8c9a263a64fcc9f20fd37561fe96a49b9f10b49034dc984a2548a1e1c6f90785235e04d88d6955b09045564089820a02226e3c09522d1108632b8420962b175cadd41d583aa2c526dec0e71b79370601e93be938f1be44e34977887e25da48bc14d122d243e263890e8b6f19342db48fb80e623ea48ac6ff122936fe2ad92a09b5b193c9124da18c9a4f8a6b5c08d21153496244941c82f3068c0bc4d0f80de58a22cac4910b2933fe16695e6999f11449fd4c9f9146559263cc0f124f502160ad8084922b1b7c63c45db873e2452227c2cb0bb5101e3218649089e101a64bc1f303ee07449a046098a9a1822641c05d20d131ae07481b898c3065c9164c4f84ae034a61ec43507fa16bc47b958321c12f5e1229272932f01a40ce87628a87017401c92eb03f20e5c4cb430b80e202640e8811100ba00e482681a90616150c0a34b2984fa4482593c0410442502a57ec1a525c52b4607590c9013d29ce365945294d31a141df944494b704bc0969436946315cc9e34a2d8cb24922269c20f263e17542f644a5856e195452d448789021b8c287870112f22194431886b100e203441c84a52086134c24385b3009606440a4812901ee1dac8d04a2787c647341f04a13836a14442da49af8aca26bc1b14a0b8aca17224dec5650b8526ee3789054933b1be427d49818dee0bdc50982fa926311d4298492b8ba2238e1cd93f485171924321828b0d3112ee2b384ba851b033c06683ed0d31076617c82fb051a0762468cf151d5e053c6ef48bb9ec20c247b548ab86462792441c64f0be5217618f8afc85a7201c169885c90e710b422d487180920e247c780a08d4f145483544d7827a1842231c569031510967fc91ec8057114443981ad030e135c0c5802b10e21a9c2128097209e1b6c0898e8908f2041a212c6a70db61c3c015887105221c8c43981870316044c228888308c64d2c4798cd10849118e04b81ad056a55fc231854d27fd220e35386db0e1e00ac43882910e4621cc0c384d70316044c22888832afe1534907813125d6008c9f492c4910747a435386c30db61c3c0158291035a1c8c439818709ae062c089809708a2220c1e088f3241e22ac15593fd258922ae1b382df2a3d220e36d870f02261c8c0d6829108a2161c842830f1106483a353c02b10e206b43918873030e135c0c58113012e114419b884111561c5437d86a70daa0ba416c957706ce0404155864f27de07cc45d8ddb1386233e18f8a94917707cc6ed89c311760c7c54848bb8c4e4e9453846a5ab6a2e8228ec12f096e545a015c873030e062c03a807300de00ac4398723035a0a44228851d0b4a1bf456f906d0e2a1a9432a8657115b4dbc1ee451d90e641b4455807500e6007408987230522114437d81312cce2b7a26bc291035a1c8c439818708a20d540b9816f0316169ca2586fd09ae007403880750a3a04c2455d28b23d1135e14881ad0e4621cc0c3835502e6512c228818b061e05bc04b84d723d24a34945864d24921b0c668864928fa226699783f889af21c43918451035a0a44439818706aa05cc2d386fd031605bc164809711321c3c35384d70da91a9ea1b925b00a21a94353810689af1c8c4398291035a061c1aa817308a2169ca25887109ae11dc2e44899852206b43918873030e0d540b9944b08a2169c0c5830f02de0b2404b85d7253a1924441846319a2109a44bc42d229922260c881b8910751f41fc48738abe1594a2548718e4606b49088097030e4cec2af90e890df055c751485982ae474a42bc1551261214e11085e32cbd211e36882cd059648349fa481787364f9240ac67d28bd097e127825e9003145c40988150fba1e3c1d880c1017206e23fbc4390b5a131c1d896450a2d1fbe21f83f88403080446147e582ae3a8c84b91d28ed304343b447b7886a4bb23d9c18700ae06123d7d27511d51eae2b889ba8a7315c498b85388f43112c9c2479f98c6326a3cec79d0f3e372c1098f128f3f08741088dc88f3b3c146e382171e051e6632c89808f0f1b9ca669585137e21f40a488968ef3194c11c82648eef19f439347618c9a4f8c9f984fd27311d7e33d889a8d03196495345d98d0248121e1c5d90786183a338d4230ce2144c28a8c3c8e7f026c039828f295d1cde6278a2c8ce3508c3388c6a8e5b11a48124671a8461444621462f98c215cc64145778aee293c5188503147d185e07793228c13069ca62458585924b6a2c1d61f0b0639440ac8dbe8b07054c0a68dac8aef15dcaae8a288aef143c51345438bba511a266c073050d12fe9478a6885cb0b2417243b98732327a1dac76b02550dfe327823d241a48921adc10f23a10cd61c287f2866715a425e83d308dd0c6e32785ea85e30c8459b42e5a5a2566479e9530856b06b42d242738ca608e4324420587e648a2101c65f268d04f636886c905ed034e07e8059201a02ca05dc0f50669022614286a9057d01ee07b9232805f016c7314011802202ec6ff4019861e4b14842855f1651004600c8df7011236846fd814f01a603941018dfd008201ec13c8e0704e6380409e8011005e457c6fc830f271e4212101c07b04f2381c1368e0304e63804069813d003237dc0448da11bf6053c07292ff061e) (q (ReplayFast.packedGroup 6 0x62c00e80db083a0324039802900de11ac9a48715016607dc00d919a80df036c06c80c900e601bc00e802908fa412c15e8074837700740138131040a01e425381bb0ac6062c039806f1bae0194039807104b61c54363910b053906ee032801d004e04c406c80c900520af40f881bb03820d9403283370f39129e032818b06ae0324038806f003a00a49a481f7094e232405986570e2a33bc68b8cb92bb633f2253c68100c9081603284a708ea1a042b28205094d0706039806f03821c0c6d482111b551c0e109821d1ce1081603280d7019201cc0388027003a00a477a95890262554409a92630d8e1b0436180b305fe244c96282052109129e2b284a70e051e7618f93b68e0701cc0378029003a07c406c80c9057a375a253c065094e01cc038806f0ac6194c38a86c70d820bfc1af8dd68bb7053c0a48cb28ac70074014926f27d9129e14e95a701b20324039806f003a00a415e81f11bc90a7603980711ae50706039806f1cce369c10b8e688377036406482bd00e601c4037801d005222340f881bb0d7e1e720ddc91b053a236205ac1c1016a06ea19ad08105790536297906e826b032400e92632852158c05940658052007403293b100e601bc06480d9057201d60f88dd680cb01d49d88065094e04d443f80710e0601bc0a681c51b6504d609a802725d60cd418144a780e601bc71c407580ea176c00d942880cb019438181b5113e01d425381348bb701d432c91b30bb501d69d880d9019201cc03782c11bae01d49ce45db8e064ec4032807300de227c0da93b280eb04d403780c901b601d418181c50de20f7c1f094b90bb5229e8568743222d228e21683b0912b14cc1fc48818a66058a43fc30302690536038806f135636dc0a68da48e1b15bc2024707a81e0d722edc39b08f9148684d8c60826b019409a93ae839706540dc413580e201bc013801d026a127409893d2826b072c032807100de241c25f851f0a5204d21d6c4b719a10cd629081b0838b149c29781b080cb071403280d9019201cc03788bd058251da0e2c3ad12c6176c451896f038a007401481f72c5e36e4a778955066a255a2edc06500e601bc6ed88bc875b17d4ade81c592d6019438688a70e0d0196032896f075a240a032c0650bb621fc84981c512ad21fe38b81350e2e01d403892f11d2a4f7443f88a68bb7176c03283030d361c5c06d80d900ea01ccac0852f12c61a643318ff30bf63e422edc0650a0222042ed8956910301d40388e9510fe589c4b5487fa7a218844b145db8aca019443f896b2b02258c44a850712aa176c30d896080cb259c253806490ff143444a44a79c160c0a032c07500e2227c849895700ca15b42b894a912b501964b384a712d6227c36f90972126255c9f385010e0221ac41c8865100e147c4aa88950e2e21fc06d80d700ca4bec3a08979209209f46da81930366453c44085a3279e4f0c9d6488192aa225401393c51162049497584ab1f2a0e1c4b044a7913e1c1444084a6a12f114c36f909712aa143c824856d0ae6255c97893c507a64f449fa89630c3a258284bc6df212e41242b6857312ae147c97850978a2a2252705c47500de14bc70550938e2e131409a4ef58ac2599a433c65310ce4b3a188c6d50622477a18cc39b0631130e2b484c297231b24365852d1de92c6e2ea81cf0bd929ae5358b1a96fb1c3c3564b6f96de2e445be508f8ab2158424d508b880601241b5887729060e2a834c6d5209b152422495f68b0b161481fc313210940e621d83b68cef10c413886a10ced30d65578c390c5230d2051c42b07fe116487880a29dab15842614ecda88e578a2bbc6710aed3b2676a8ec9086a3b3276ac43908663b5281bc4a10fed06660cc928106121f048558164976b0c245da4be9890a2fa2806c4a100960e32801c6d51f0b126424b80388cf30ef433c8038850f014c81380cd262a0a1c0e790030c063e12801d00300a6409c066900d2629400e0299027019a4c5414381cf0c0a3e123d2c65f0e590a1e0378053039e45248019027019a4c5437d924b050e1e94ae785cf2991400e1669002a06b0d6485c4abd8a0a143c55e500d839e51140fb47a5a48e0f2c029924b039e01bc81380cd262a1e94301900d03ed1e96a2287a4a03b305cac68c22a02b10c4350845ca01b0e4c04b920d024257aa801d20d03ed1e9602987a49fe309cc22589b09f1f01640fb4c7b9882326463d850318b13c4e32985df046e19124ecc15313b204ea782c0811b8200fc0084ea1847244c274cc0f92c2d3a366e7927d24a5127e04c849e9cf3023c8b84e7781e2088c897926c97232e442bd8b70992b53cc64a4cafa9a20bfa504c06f00a22822656c0550751329e0088e77048a39e264dccad195e186c6534c5b98b6144464d4e8383520d8c8504e519ca2060a732c1830316157cafc4e57807e03bc0aa807c9ca34e3c0bc4e4f812209ac86a4e0f8cba383ca7c920c9c9b1b3436886109c97112c9c1469786a21a5a70ac6e50ae21c72709c68d24d1384622583f89c1f383c2f54b6794f22da43118b669c1f4ae40f785f29c1b53e4a534e0b80ea0f82704c4fd2bee13ea703c6d1059a529a702cc990a2231625e7cbcf063a305213ac27904ea3d82701cc171c030c8c5ca4dff890a15ec2684c8d98c63232635c18f18d52ca60d08b2890af063c42b4dfd8086) (ReplayFast.packedGroup 6 0x26be639862b1589263e2d2898b834e155a466c30305f206ac014426384c23e3c1314703803642821aac6db09121c0c18183548e07182c301899d028a0bb496590e886ab452438181ad28960d5435b88d929e90f0e10583c3091245240a182ef007241fc25e87130ab63a94356479d8c263934a2044bda82212f2381c6fb05ee0bd427794588d2f1b3c275951e8d1f1a141df86128b1f06b407143958dfe2b6c1ca862b0c4e163c37f89c3063e0c9c54a868f14dd17f60d480288b274d6c228945e8b23114414280e28b1f0e5431386ff131e40722c3c5690da61b841d092ba889f04b448543958dfe2b6c2fe8593089e163c65286df0a460f042c38c8914aa45242b289bd0b9216441ca8b95041a411c34b8c508b271bfc2c98ada8d2f271c8a486db09124cfc69288d91165164e22785fd0b26163e1e085232462163ca3984f705de547a2c9c44f078217f4291862d2292276c56b85650b262ad448e88cd1a4a0e4446c879d0e05164e36f85fd089e148c1e085870c5a2b1c37f8a908b0f161c9a8458b8a1a1414515444f8dfe2b6c8a485fd089e1a5c4c58c6f0dc61bec2c9858b14aa14a46448c51208e2e52227c98b18de1b8c37d85fd229232947018a55172a143463489af10c631444068529137a15b43a08661089e32246ff8ad387564e1a227c529089e0e4494b498b8df617f437f91490c5a2afc371898b15ae1a5c2c9858b13b614a45638ab51523411c4e1498b8c5a2afc37186fb0bfa15944c589db0a1a2a4455a86db0a5226f42e4856d08ee4bec3a083290cc20d942eb87150c22194c10682bc95231bfc4ed89c3208e0c7c56396411521263e19189c28b27159450585c30b260e522c5c58b2c421ca41a98394889f14a436d848b14b6113c09787028d230b244c783148bfb17f434849ab8592540c1a6898f9d220bfa3cec20b2a3d17f64c79149172a2b4c4d585fd18a20c8c60b8b4b14a917f61e086fb22921b6c2b484890a3e2474466899d29860e841c8812d11b2051437085fd0f3a55c25a5c9af0dbe0c7c1938ca517a22c8457ed45f06864d6c164847108a222d24d5c98f172a31bc4d5910694b71b6c245846f07420e444f0c5d7116526be18f904717a2590464449ab859226aca818315194a0ca44e449ab82be05cc9498c88931f263c31686ff15220c7c4e1499f95220c74551498f8c5a262c19b94ad1f92057c5698ac725262afc1e089db0a2a263cb088ad6931f1b7c2b887410d3a41224c5c62d0dfe270c1918aa292f333fcafa496f8682038a4b5c5730a121d02348cc910c5a2b2a347c9010ca608e444d95a30d1e1a4419c95a901c5259e0a4943a918f4cec46389bc831315ac0c449638d1e1a4407149618d1e4e24223926892b70adc82d41fd8db607f24abc16b055525562cc80e2929b164c394493f86860d9249bc2c9069a11c4ab98b4a90cf05cc433449f81fa0b0200ec01d093d249e00e90028cf3007433c4921803a3e1248dc01d1d99242e00e8c82920f00747074407803a101a481c01d1c1923c600e8e0691b3007452d48c9803a2bf2463c01d135d150e00e8542884b0074212451d803a14721bfc01d06fd211e00e8846917f007482845d9803a176245ec01d218900be00e802e9173007496c4123803a048a45ac01d2c7922ce00e95ea9163007495c489f803a3772447c01d1951223600e95d2855700741554345803a0d12443c01d256521fe00e94668b2b00742ca47e1803a398a3cec01d2c0d0ce600e83388e070074a4946e1803a576233ec01d22b50b3e00e82ce8bfb0074a1c45a3803a52c22b1c01d241914f600e90be8a4b007497144a7803a1f82247c01d242111ce00e921288cb007482740e3803a038a1cac01d08c900e600e8038866b0074247429d8cfa08e4064872484b7193464f42298b1e14942e1421181b226c2102c01d2b56006cb2e923d0d861b0432b867d0eee263c11986b108e61c920c4c0b124ba06241f2853c838b15ac4cf40c9a44603242db407980f2071435641cd803a193433e86ad00f248849cb864324261b243bb41c5803a1bdc9bf92130e4907063799366836308e4a788272826b00747c2898b0071036e36a80d9803a3fe206bc5590b8503262ee89b480f319342fe40758d1a4d82039c395097501c60238247038e027c877822880df082cac740658222051a014d5e5028d0076014801d20de0192014c1c50039009e1b58388803b01e4037801d117e1584038906d005203640648ef5066900760388027003a1274098407180de221c9ea807900520194039807106be035c03a86c705fd035e01480790d8201d606c80c90aca498c09a80750e2901e6037807901b622d2014c06f116a01bc06b80290db2197418f88b90382569403c402980de035c00e802903ee4c34ae140db8382570a06bc327116501be037820500f222340e0888e80df081403c806f00ca035c013801d0362231c09881c1042242140e6892101b60d0c032818306ca4914159862d1235036e485889f01b6035c12d8926839b081403c81b10422070446381cd11e1096e2d185711161073603281cd063e24dc82386df0dc2253449f83432c6108462af806e83830194039807105920cdc17f406f80de081403c88c7036106ee1088cba80eb096c15e406f840a036c013801d036204c40c581bb083a01bc4f0871480df)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34e031865526aa1beca9a82870746173cb179149108e1b6437f80d306064b5c26b89790a6215dc10584cd124e573c08e859d0b0628d47ea40d38caa4d541d18a692a6a58bc8a488470db212940ba834106ca4ab406981f12506444c9758b1b25323944b11428787960a1c9cf4605ad661ab2301c4ad0da90e961d288a92bfd162e32a8b1b2bae58cc0f8455b85024a2226bc5cf0df61b648a492d72ba2133434b9590897b1bdc1a9894c8917162c4be8c3e872b0c741918b3882cf0c8ca6b415d821a059a031c3950c0612fc1ca806302ba1594245897b2515122e031839502ba12f424586030aca11d416485c52b1215b497d8741065219841898fc90d661ab4abf827f28550576301839502ba12fe1a686f70eed0f0e8a4868482bb018c26b848b0c0612f42ad8683078612fc35381b510d621b43be88390f9e34443028625190e3f249e18329024a0d74111815c8c0b018c2ad83c309ae1a0c24584bf036a12f4353886b107234443018ac71f920ca44e492fb11ca18122adc063097a135c24586030c3a18ac56689dd154a06d4353886310d6401441c8d1115923f2419492fb11ca156a342c659094e1ad2301c48b00c6180c4cf8625179d180e30e862b1525135e26b861d0c562b3428a89dc89af1a0c28a83c2897f30543128aa283eb00dc01281f4891712fc19b94ad072a45242458475137a4d740b58451117d122e25f8337072a452426b860309161934342448b89ae198403184bf25324c9419b82c9295a3cf40d1935b05fe1bf424546038d520d9226bc395257e12fc19b94ad072a452423385a2897b12f426b44bf872a452425f80630c05122e3438acd097a25ac245468789ae18144b583c28d0b1ad433f846487870f0c565468393b6189452944bf80c60e5495684be8c0708343014605957e189463646038d0212fa2c3cc951901156e56684bd20ea122a26bcad70c4a328225fc2e90c56189458f8b92897b18743158adc89171bfc30e8ac08787189464743bd8abe05b49ab43a189221e9a1aac037047d0cce39b86250c3a2c5c4ed42ef88ea233215bc2b70d69018e1ca806308d60bba0bad14908ca261c071406386660bbc0318395253252b437d846708f2266447d81750ec10cce1ca86fb00c64fcc33d89992c6620da177c8cd07290ba6174831f064e2992174ca750642298a172ca99063e2a2212dc0cb2a9508361a0833f138d06761a98351138d018e1ca867b0dfe0c0c1ca819d06aa1bec8a48063041a1acc1e181ad05063bd412d86130c1e1b3c30182e5193e1964a1595fb0202167c1ee84b714b50b960d690f905ca167212dd149077e096c2d2420d8df6452423a846708f21a1483f868f0b3a1694105848b0ab606acb0682f90c1e0b341de83cd097a00e2031c39500c60384067846729c9018e37d83c305de4e1c8a483950d66067426b82e90416083436d83bd0c0a18342c38a4307424524b4084a71b8e0f8c0f984af00c50bbe1e18395033a1bfc1aa830326c6135c177820d0df6452423a89c7031a06941d784bf0c1e1b3c46c8332897f0f3c1e683c7097e28d47628deb1f863bbc4d78f1e89af1bec4cc43c38dfe0e540ce835506061bec8a483c32cc2183c17c8e910ad223640c243c38dfe0c0c1e1819d2292082c1de86050df61bfc1ca83550606135a2c3c6db066a22ca26bc6db0ad2161c36a82f9066a3a443d943c38df6135a1aac4890a3e0c0ca6183c30d0e1a0c77a83548787122428f94c3078226743ce949d078611d43014a438196595a504c28707b9271e233847901c523363269006901b154438886d48dc70ef424d860c8dbb55e462246179562142455944d5863a2cc20cec395158a13542b689c70df60e5437f91490dba2a442bb85310dc61b4417682db05d23b0c83f85a50196069c776808f021e185c7e8959b05b63c7407b82e91f7a0bb4761819d077a46343708fd7086209f486084bf0292014474046179f7a3b0c0ce907f0c2e183c33086a90e82290c52a46179e3a3b0c1e783c71bd212fc30b8fc08dc7271c37f8a910a6215dc36e84d5072a1b8c3019149060635bc406825b0569203637d88cc8dc7271c37f8a910dba083426a86fb072a452423c868501c606ac88046dd8df626641ca468fa0fe16940d595928d0b0ad40d6835101c513564e386fb072a1bfc548853109aa119c34283bf0d1e180c30744d596960e549b18a910dc6271c37f85310aee1bec181870110c6203433d899909aa0b2417495ef291913561ca8603041635bc37d914909aa46341f083db2936427c1bb83a9124e5a9c71d8a0907f63b0c78e86dd1d01135637d8d6f072a180c36a847f04163f447ea869b2292183c1d583bd09aa0bbc7618f1d218e1ff43ba885b1d02573c5048cd107c5180e302860307c2526c81e86b2869740a46d98a3486930d241a54b4b872a11e4235936315221b8c4e386ff0a6215dc37d83030e02218c40685d727e619ec4cc876111f6183c1e783c71f822d2c3698af6969737a437d860f075606346b786d508fe402477684d505de3b0c78e84bf135f043c30b44d5872a4d8c37186fb05f257bc09984d5135d0d2e1a580e2958b038406784670d0a539254ac70f0d692a461ca867b0782175ca4e49c7872a19ec4e346e38dbe1b8a537ca8906462aa252acaa90c56306a4e3c395137b1934a5946e38dc6) (ReplayFast.packedGroup 6 0x1974a7c80d302ee53e48a4865d11e21bdc2c9945f2bae0bfc0a088b483df067409e81ef0d0a082c0e0800722924a0c84381f10dc2073c0bb86f7195e4d6a0e0c1ef000e1bdc012806100a646ec0e08729246a16fc1ee41c183de1bfc298419d8382001a0bac175033a0c7453a862d1679067653b862d16a105d619195ca827b001c031865500f21a248a4888d03de0bbc09e8061033a0ba436c86f70bce452442386d502ea223439482a5023a5342152d31505fd06768a488470caa01e4344888d0b160a9209ec00700c6195403c868902ea452444681ef0dee1b6437f93f50da21754aa98683054a04f41a9819d21861ad209ec13d27e901e68a4807885df001c0ba914900c6223432a86ff1f2a1b442ea86832a7e0a9409e82e986a60d340ce83c30d2d0a960ba86f7094a0d0c9ad80e3050f06ac17f413d860604f2105d5210a8907be0319149054a0e8c1c9839b0dc2193c1054177864605dc3168625183905d61a8868b26fd01be5268c490a2a28ba003c06302ea001c2b0806f03de41141cf8529132212348dd85c908ee45520f7c00700c6193cb16406f8ac259940314007800e018c037862d0c4a07bc62a8b9b1956163436f86250c5a2e6c0318a590a26049c2e882e884171a3ca2b41ef80c6193c003806f00c6173c31685eb070a07bc5b48ba305de082a0f7c0631d36173c2f58061000e01bc31681750db245241c982ef03de0c7c5de88b3290e1c54a568121211d07be63e85eb070a0a1c0f7812705d107be0f787f314bd0bbe8a482e59d36173c2f5806107261b84a38868e84171fcc5bb406f80c61744003806f0a8a0b9417781270a26018c10589150c9e0ba63808865100e17ac1c284aa8417018c3278063054a0e6c105868f0bd90b9655b86211571082e031914905960b2417488f080df018c327868500c6173c37d8175000e45249aa806107261b8403789030416140417283c1092a050c27d42e5850e2ac428689d2850f141428981ee84171a14031935500c21b648a483930dc2173c0ba86ff04160c0c0378903070a22cc23f8121295a0b948358865100e128c53c831f151901be9aa839300c2173c37d86d9250607c458d806f273e0f041e383c9249e423c24d95e10a921702105d14900c64d541c9868500c21b8437d82870b9e001c36c82fb0ac60be428088b30416573c08e858313a614140f742f98df61a14031935500c21b648a483930dc2173c17d89270ac60a1c031935500c60e4c1c291490dc2018c2e786fb000e1b64459820b2b9e047417c93d30652278c4e989d703de43dc2bd887510090bee8a493550726018437094710b9e1bec36c8b1b05ee0bec34785fc8417173c37d86d922920f0448d820b273d185e08b8cd08bdf56cc542458d8cba2c922a2ca830c422a120bbc177154d134e32e890282eb018c343817486ff037406582bc85df277431089de82ef188455241758d0a001c0ba80632292193c6d6838507460e4c1cd86e10d1e05dc3168625195631543f98c7482ef018c00381751b5a0e6c342864f22921744269817712060dfc17795e123aa19120bbc17725050bbe8a480631b5a0e4c1d186e10c9e1744481837f05dd134e266862115250ba632e82e8899b233c542446f8502113e08282bc85df0c4c174428d819a038423e417580c61a1c0ba41ef947a18b44ea41758df6018c1528175050e515a0bac0630db2001c2e78175051a452415283a307261b8422786ff0a6211bc37d864f12f222cc181835705de53e44818927021204740f742ef80c6173c36c86ff0a6245241d183930c9e0f841df82ef116511be0318175051a1bfc29883e1231a51c437d85cf0db20a941d1914907261b84105892709fa222a227cc410c5a0d2e55e861685df51c4af083f90a8a1c52152cdad00c50a362e786fb22920f049cf820b051a0a942b1428d941217ba0f7c59d06963ca476d90f51be505d603185cf0df6001c36c86ff2292113c177865d29f2582c2f581ef07aa51c4481962d2cd623c41c983d3262211f4a22939f124e260c065828d21d20a9408b811d024215dc1a58db31f7205d41118df285df018c32782ee889f1104222944485df173c37d8e9b0bd659ac1d189e9273d001e031800705de1b64a1442ef80c6195400394b308ea44448d99149108e1bfc22782b92bf6428407e82ef09a61744a2b95e111c64a0c347908707f215642e2802b2a5d113e031800729fe1954a598475094a19fc32a91112292038ca2b95e1210e0fe42ac858d0b890a9636c85d12ba108362878505185d05d67248df31db6227477f40d3a292158c45885ea800f018c32a86d922921a14003839f135a583c36786c9089e11ba003c68501a61bfc03194ff2292211c32a869b02ea36b434783a30a6208341818737048253e429d95c5099a4bfc88a8f751f5e38ec10c826d01d62b44152800724721ec239bcdad0ba2195494195e122261a5c975864527861aca106cdad0726195436c9149094a4a2c39b855f041a119c9c192ad2bc11cde302959a8d6719fc9c146a795420c8c53f469785d2281ca99468f8dfa1b648a485d11b5a574448186d50746578488995b908961912343c39f1b591a16a2b80628d07083caeb94fc82eb1cdc312868302ea14544e946838a1e55ba09ec5d5041e04f226bc31d1665133610795d711d905d662386251565)) (q (ReplayFast.packedGroup 6 0x78c58442658e260994133827f28850ba620682e918e5181630283dc88cf119c5284a9983e60744aa68dac95274b3c36882728f0f140c2b984810f0d219627484f120590976a0f825d202d218e201901f10ed14de4328863103a401429b40eb81d6393a12cc0f104b12a4621583fd21c12a3618692da95131dc43ee84cf08724eeca04486d808644a452080ef1e311036174886c8817102c2064a7581ba29d2542d24101a529d606582c094db16b451b40e181c24562534d37507f1299e141905894cb1afc6ec93b3044608640a48dba94af39846e8814b1d3d27be52b89ee94c33dbc21c8f7694bf4c94af9831283b31bf437081d9007129762b8906320b9296e688906120b90e761ce88ca94b3396c6df4a55870a36b2529cb4d036a27f24f1c6fb13c5294632685d90d59293698c90fe8a73120c29c4a439196080c1c283e5101128ce1938a71063e56b454b4a3197f6250461249cb85420a6c57841e983d2272a4f2c4db23ed272e4e581e713c921761a08362864321745798321167d2176193885c944f307c1918b9c9413308c1918ba0940f2e3c9bc8b6a93d30b241a692a287e3195c44585d907e107a60f495588a133adc4fd840513e90836106850893c7532c08895f483cb17840f249df8c9a222a4eec237026922ce2ec88b293ab0cdca3149d393860c9c4c3439d816215ac82589af030d02be2b580af073907e60fc81d1235527268168038937b440c6e041358abe05c409a450f8a1e28ca4d7c11319a10fc6321823b07e125fe088955092d700dca134339ab460ce237fc6ff0bc2270a29bc97f12d614da48ac573080912a61c384a8892f14cc27e42f195f60bc21d0c031074112362af8496859b0b3448a4073891a01ca371cb9120f519e61e086e28a3b025c33c412d825a14722e4c565030915662ac85c8935703dc80d462f86da18ba4bec6f7135504d64be8134933f1b9c51848f1859623c2154c0f105512676b238c4e8ab7156c17f49578ca64c343bc93e9012a02b44ab83391fe21b4406c816f259d26661398ff107f1264636d85692101255e11c81b1062e4aa42258956930f261c313959c930f29b43168b20930747bc1d8497d812e026c2aa497b920600720ecc14303b1028e07680a28ec31d842e44979863a2d0a4b5c6611e451ace2e8864f0c921acc30c486b8dfa21aa358c56526ad16962d2960508a21ac225ec3430b2612f445a487f86860d8a1d1c3a3072621fa178c2f115d5144e0d380e28a1f143c289495ba64a550a4aac21b1ed1253606595469243493c1ee49158dee245247dd501069a1bdc47d9513111b1bdc523888d05fd246e33e83e0922b0d4c0a082fe9207032ca8d48fb83060c3c39345b78a62566a1f8c3f101c50a7611c85b7053923b65958629164523965e68bbf0a062f12471c6950d26038a46ccabb18a618a462c42c380b20b0a46aca9717b218a45e948b1916230ca467d4a118a522ce4e3929e86970d2c5678ac30a062aea458c503186122ae23487ee9153312c1c38c328de71bcc32985d700ea41a4709489dab3e289a44bd3c11b6116de36485b68e5757e484281a70e55191e32286470bba0fe2446c4e905c21ca235fc6bf1cba372c0a58e9690d721ac18a488b8bb2191224bd34d1242154a1fbc1730abe125c1fb8556910f17e42fb8f7a8d3303340678698857f0a1415f447f88fe326a43ac6512049188630d8a5c88ff11fc3108627194121b687e8c8a8a27144c528459598b629821face0514b90e861d083f50b291e7e631879f191a15bc63f486b9d220bd21fac3f501c5209e29a8c5c82a73dd40a98eae8fe71fcc2fc85fb1f951fce7b785f71ef11e9e3d38de10bee378a3e7c6450c8e026c06c47a78bf237ba3cec0e921451df67978e2d048e3d823b4c03f007a00423b0c4430b851ae635c84a88313417487b812503111d0604c809504c91cde18f8ba68a1330ac2848c2887870f0c5b0850916c51586ac585608e4b0c944f24701968e0c9c58146f986462d8a36fc05d28791b7619288aa8d2f232c3f0820283cb5384b3881e515c51a3e2cd89548d1703dc4b3460381ce180a344c65712b503e607c90148d0b039c5eb4209885e08222c5c0f70b15161e07b85868cb703bc44b46178962185a28ec4af0a39192e03691da8c5f10ac6694019834a0062041c43b0105189622896888c07012446a45fd8336209a2d1c64b0b4517ae01f91e68bab05643b445c181ea59fa03dc19500f508260ca820883b7084c0ed458d81ea33d22c5c42d2411161e0ca950e8b07193caf0457b80be0ea22b1c5010b9215da2b0cbe917cd151653395288a2b495c2cc834482cf059ca7b94d68a1b285c1918a0083130e140c445058a0a52645a84505863a4daa255ca15064627f21cac39517620c7c5a644a597e226545fd4495aaf631921dec0cb077911fe652861d19550b0e12b82c288ef31443158ab8874b196c1d243c38a1e14145b842fb8dfe270a17ccb8d0a1e2da2177c61326fa18441e3959485d3317c2c342b78c3a28e2152c479056d082eae0888724ad07bea5b86dc838318bc2b88c66833b281c5568ae115c505de37c83c11d2a1852031caf106422cf2003c0630d0e001a0bac11129a104f636c85e70c05034eb5992350e49001e00380d3068604f41a6817481a71a140ce813d04160704003806303de) (q (ReplayFast.packedGroup 6 0x1f743a3846d1ef2040c6ef806701fe38b40468f15020a3d94065843311d643742e080eb098a131c2fa8f6b1ec23ddc8f487230c6e11ec2d2424d88da3de478a80ff1c5a04147b28763049a39cc1e68696849b1d143a8824d23711d8e0ca819303223ddc7b58eaf09be37ea34bcf6f0e921e443a1877103be11b47bc81031bbe019c78a80ff1c5a04147b280e501961a5c2198a611ee216fc3e084c509be3abc6308ee111e61c8c3b147c19bf61d8e8bc8f6a8d2f1d0c3ee8747011a17040758f6b1ec21a5c2628dfb1eee2a2437ec0651d5d1a5e47586398c7e3dc20efc1031bbe019c07f8e2d007a023478a81051eca032c0638d4502b623440aa8f751ce6019408884c509c6137c7b78a611eee065431c87430e8e1f742e080eb240e0ec47b58f611eda0da44f281df00be00e231cc0e524d511b60818ddf01fe38b401e8f1501ca18e47ba86971eee11b489486c991a2055426f81751ce511b63648f6f08761a5c7bb81051eca09c40818ddf00ce03fc716808d1e2a03943a1846d1076063c77046c98c720f347ba46978d2e3db40828f650206377c03380ff1c5a3c5421e8195268a1ae63a3926c8c7304147b282710206377c03380ff1c5a00f40468f1501ca3a743a186391eee10f40ca883a8c730394082810301fe38b478a86971eda377c01e8e9d0d721d143a8874702b6019c7b2846d1dc2063c3018685013e17549a28f711ec20904739843b00ba3dbc32086392cd650f2236c7450ea21d0c34b8f6d020a3d9413881031bbe019c07f8e2d007a023478a80e508da170441d8f6b03223abc05084011ee215340bc8685061e3d82236c43b086e3dbc7b8846d26e51ae63a287510d723d9234bc1051eca09c40818ddf00ce03fc716803d011a3c540728d45078e3dbc21d83d31eea3a743a187450b8220ec3a88f6b032a063c0c88f771dc23abc34b86b9a32a3cba34bc119018e3a4437e82eb10ca22e2348c0651ce51a264778e72837f1fe43c580f10b6206fc150935e8d031bdc657937a8cff194c13391b5015a277233ec1ab2c090bf637082fc8ce719cc51340af8cbe19f405786968cf3271c34046758bca202c35c467380d62f5418f8b9c8bff142c52645f181de42922dec57322a237e22d1c04f116e405a2c7c54d1369151e1b684010f6e558c050451d8886163a1f8c5070a0627ea1d1cb4f13fe06d45c543378122487a13dd02b005509e634e845a82fb1e34855878f0eea043c6308163098a04be299859c8227048c22885c4814f30dc61c946b187501ae94c806b0c7e56b4053812f03e61a6c11e82c91f3652b419b93ef06ae05ac45f8429088e112421f800726ba0a2c13c81131ebe3d740be8f1084f33c1c7a68f4b02fb16bcab04113860a09f408988510f8a0cc459481931e1d044e13e86750ce61c642fa8f5514be17fc79b406b814e0b247cd94ad066e05ac035867f117d01ae94c823d0592029c6d08a5f066e044c32694ad02de56b409781f31f364fbc18283570c861b0c36480d90e2a0bfc3488007007605fc0be85a3051610a413d8f391eb63d3c7158f1100d609e404983a284f710a434d835707e214747988e271e0e3d24035827b011a03a42a38f4d032a1d8c41685f90ce5151e26285bd09de3d2c62b8f468a3b131434d835704fa14741988b2903263c3c7108f0b0b7a13bc7868c571e11147613e84290f821f243a887cb0cea19cc38c85f91e66389479b8f0311de16f41ff8f3487e339b47378e670022396413e809300d60e8e0c980e924cd04bead68583014e4a6431f95ad0be24d24a568547025e033c34483f8825f029c9a494ad0a8e56b42f882c91f3604bc06f892b07f104be2e883f103d9029e05393ef025e1b6456d428b91063272097c0a727de04bc3278ada825f0a2c38a4113866e0b2443589d4814f001cb2085d70df60a2c94c823b047a0b247cd95ad295a0cdc4d681130daa1c5409086371226183c28e8679077e04bc0534113a7de56b41d18583138622640f98337295a26b42eb828b25320d5c36d8d3111f6044c7448131122632e468b803b05c645cc67e48fb86ca37240c54899a9f62662053c0e3014e062a1d1c6fb253208ec1648f9b2b5a0cdc31c83a3135a2584071488393322b64a7d8af287474a6431c964105164a64a5683370e2a1b6c067816f06ca3724082818b28fa334444c428bac820cdca5695ad253208f41648f9b02fe05f41b2951914661744388893b0e260b241d1908703e20fe4030935514be0a2c47d897c87470e8c4414a33ab5a001c9f78a33138654344e1862929b9244e37d951f0782244a519ca33150d26b61bf836493332b5456c8b2290ff144452d42298aca08a2180c30110fd22c636c8655276a23840e28dad15321aca348c2c912b61a423b4c96b133107b604d8655026a51e40f683f9019e037c52845958ed244a22adc6c90da2156cb06450f8a1e16520f6c655242904d66d6945700c210fc9c18aa703da04d2445c8b1185907b632a843f1b5a4e0ca2b8aa708f207b44d686cb013617440e88af7111526b6a2b86d90136174442389ad0daa12642a792eb030507b6030931d03da04d2558cab1044608646f04ab19bce086c7b3425988720962553cdad08224d221f6c28f25120b6c1f64aa580da024c21990d4954704441bb890a881b062c0c381131d1107960f29671169a) (ReplayFast.packedGroup 6 0x260758f73085a3c5407d8e2d017e3dd4065858b0ffa1fec869875111de39cc1dd80090762131426586fc877703ec1878e2c84f33c5407d8e2d01d63dcc07284030092162c3fd8751014102fe0758f7301ca02fc7b782791c5a0eec0808f650a923db420180490d4621cc3fd8751061d15261eb83bb84f202fc7b780131e2a0c2e7168ddf007a03ac7b9842d01ca0c2c14981ff0ea61e0c3c787fd22fe3db41dd845918d60fec1ff846d9dc20fa68eb8f70877703ac7b980e50b52240c299830f07fe3dc42a68ee1031e06dc18e8164861f03940504279802603ec07e8ddf1eca07fc6fa80eb1ee6004c05f8f6f01f6377c78a829301fa3d9421680e5019e1d0c3a5874d0fd21ed4401827908ba16a4a3b900b1ed60ad438b87231ef21fcc33b4293898a137c32d8eae84f303f47b280eb0d463dca103cf1501fa3d9407d8ddf01d63dcc7b7842d00da03940219261225217d43a1874d0e8e1f4440182070d361a847bc91e91ed6064cb3e8dd50c723d82103c0eb1ee61f746e784c51e2a03f47b2842d00da039458e845d1ee216a43048ee1011e063c05d8e4f08f507fe78a86c91bbd02fe00980eb1ee60f2426e8f6d017e38b407d80fd1bbe51dc7b2926d0d461d2c103882b1ee2396c2fa8107800e18ca05fcd45019e004c1e48f6d09ba03ac7b980e5080602fc7b281011bbe07fc12d8f79020e396caa98f710e3e2c7434d901884b710c413c41079eda03ac7b98403013a004c0728d45249e041c7b8842b08b216a4346825a83ff3c543fe87fb0e8e1d441dd8688820f15248268875120502fe075809d05260f44083401381d63dcc7bb80130b5e3c52009cf77017e3dbc0098e2d1e2a023403680eb1ee610bc072819503fe26ac86a830b1bbe04043518f6483ff07fc0758f73085e09246ef81011eca09bc1358f6b1ec211b43fe87fb21a61fac31f8f7106de0ffc47587b707d2133c77085331d5e0c3c0bc446d81d63dcc072845907fe18e2124c1ff01d63dcc21780e5007a0c2c3a987fd08b20ffc7b8863f1ec2092404f430b807a01dc0758f730196434c3a38dbd1d3a23440aa8f751ce6044403284c51b9e08261d68f6c83ff03ac7b9842f01ca08247b8836f07fe07fa104cf7906163d940808ddf1e2a01b40758f73019611b433290c70ffa1fe43a38697104a36f4336820911a2055426286908ccb0c2c7b28f15032a04046ef80eb1ee610bc07280cf0cca19a44318f6d0d2e1ff441484590b020fec29993828d2f032c869874720721ea46de84c51d5e0554348446d9e2a3de404680eb1ee61a744d5430b811a01b40758f7304e21a844d58f14802702fc7b7806d1eee03ac7b980fd1eca3c540098f7101260c2c7bc82710d4226aa185cf7101f6377c0758f731eee11b41858f6c88db2a443fd87eb1ba90c2e7b880931e2a03f47b2806d01d63dcc1858f6104d61a8c4d5430b80b63dc478a80fd1eca03ec6ef80eb1ee60c2c23682530b0650f2236cddf1bca533c797430b86de024c03680eb1ee610bc07280cb1a8a1d0c3a687dd0b82200c8a983b11ed611742fa84c5099e1a6c34c8eaf0e4218f401441d98c7e3de2009c0fd1eca03ac7b9842f27523c5407d8ddf00da03ac7b9842f01ca1ff43fc90d308da01ec0ec8e790026234477083b1049b131474840bf9eee09341858f71017e38b4236c0fd08d902fe7bb824d06163dc405f8ddf020211b634b8f64817f02fc0728f1508da39cc0aa86dfa3d636f234bc27104d611ee23d8f7888db03ac7b9842f01ca3c541dd87490e9a1e44401845908063db41e488c31ee90eee78a803d00ee032c2368dbc861703ac7b9842f01960eec3fe87fb0e8e1d441858f6501fa04047168f151bbe0ffc477803d1b7a39cc236ce9d11a23dd42718064861703ac7b9826f04d63dac1858e2d23ca3db423685c78796377a236c2231b810c2e7b0829301d63dcc6a280fb1bbe3c54a3b8df5164e395c4688f2f1ce6094c18543bb81d63dcc072845907fe38b407e93a91ec909360758f731eee10bc0068e2d01f603f47b293a91bbe019c78a80eb1ee610bc07287f903b239e40ad88d11dc223a47ba41d980ce1ff43fc874700f6000c894400d81d63dcc7bb842f01ca02340068eaf00d2067c41d87650ff220bc22c83fb08060ffc7b68f7109fa14cc2bf84c902070f247ba400d801a3c52043c8032751003604680eb1ee63ddc2178087098a040c3e8807b001a07647b883ff07d507660338ddf01d6396c1e885c70e16001c4d9410381d63dcc07287430ff211642018f6d07923dd41e58ddf007a1efa043cf77032a02340758f73085e0394043883b2ab61fe4299845907f60ffc081408781d6031c6a280671bbe04041e883cb010e171c462898d1e7e55a41dd84f309d640b40ec41df80d23aba081c4fd1ee103ae07280ff020638b46ef803d03be44a42368f7901fe3c54075819503263ddc0158f6a81d71d243c887450ea21d0c3bf81df0206377c78a80ff1c5a04147b280e5019a03ac7399353237206dc3428f2f04820d647b092fd03a23dac18292c522ba3b82075c24d01d51696122847b8c7e3d82126c7450ea211b47bc81031bbe03fc71681051eca18fc3428f6081d71d143a881031bbe03fc71681051eca3dc40758f6f078e51dc7b6840124ca4f249578241048a178479786df1ec103ae1268f750e86)))) (q (q (ReplayFast.packedGroup 6 0x3dcc2d780191c5a002407280cb001a06e42c383591eca04046ef88d11186046c0a38f7509c609247b7400d80063ddc0ca80eb1ee616bc046842f01ca1e2c3c988251006160422c871907fe3de47b8863f04ea003441d806d1edd00660758f7300063ddc217800901ca03ec07e8ddf1eca3c5403385af032a004c1758f6b06b209bc2c3878b104a39e42bf824d1dc1004e0758f7300063ddc78a85af01f6039475788d111121e3c3a380f88007004c7b680091e2a04540758f7301ca00647708003020203ec7b28e2d266a012420191e520ee1d543ac87911006448c7bc827b1ed60d841ac826f12a206f43cb85b1085a3dd4055c3d11edd000e00c8ee100263db400480031e2a04540758f7301ca377c0a9886d008645fc3a1874911a638b43bf879101fa06e47b285a906b2240c7b5853305d6058c02ac10f1d5d00660098f6d00123c5408a86d10d9a1b4c0758f7301ca03346a280191bbe054c033886d22fe1d1c71680fd040e02a40558f6506224dcc7b08f710856393a00cc0131eda00240018f15022a1b4436680eb1ee603940658d45020203ec7b28e2d0092100c8f280550eaa1d5c3ac87910f6a200c8918f7904f63dac1ac826f037a0a9c22a802903be44aa009c0131bbe04fc00c80131bbe03ec71680091e2a04540758f731d461e4c4018107018e0dc41b98f6f1ee20ffc2c5410781d63dcc00c8f1500120454751878d0ea216c40098ddf01f638b40808f6501ca47f40508107037f0ffc1b98f70822b064c0c882931ed5031e07d8e2d00121b3436980c71a8a011c0228f2f1ce6045468740199e2a000c00486d10d9a032c6a2815100523aba009cf1501d63dcc03b8153037e3abc0c8801900263dd20eec4cb0cb5047e42b8ee080333c540df8eaf032201dc0a98067001203ac7b980e507923dbc216830b01fa3d9418787471c9e3d840ee80190126023c7b88ee1023e00ba00cc00900ee3c541e48f6f061603f47b28067037e3abc0c880eb1ee610b40728153061e1d1c7278f6103ba000c36982791ed602ec7bc8625023e05ec00c430f80ee03e213cc0771e2a0f247b7830b01fa3d940758f73085a054c03385c10e8603e20dfc0030012046ca6841538006002436886cd0196351401488d0820f002406680c70482092c1228f2f1ec2074c03082cf047d015600486d10d9a1b4c0668d4504820914187400381d63dcc26280551eda000c0a98ddf14821d0c3ee87711b9e3dbc27781071d5d054e00180551eda03ac7b980e501f6054c7168f151ede13742778f751d5e16c413c87550f222222001c0031e2a054c7b784dd09de3dd40a88eae82a701547b680fb1c5a01240758f73080613146e787df0ea20eea001c0551eda00240758f731bbe054c7b7842d11a2137c7ba82eb25823dac0018e2c82a71374277815280ab03ac7b98055018210b47b783c909de3dd41e58ddf02a606fc78a430f86223d820dfcddf01d63dcc009c5b1002603e66ef8dbd226e38b407e947680ab03ac7b980551eea0f5c6ef80bf1e29015602a80090a0203e46ef81bf05d6054a07cc50100121b3436980f9079613ea0dfc0550012377c0df829385d63aba0dfc0eb1ee63c540c88849020f3c542628d4e81f30bac00440559e2a3dac07c8ddf020201541b08107027f0f5c7ba410781f2377c0808f6506b209bc0c980031c5a0234262800901d63dcc06385b1020e054475784ef1ede1b8403683691305041e04688930f3903e60c980031c5a03ac7b9803d017e3dd42d880859d3a004e3a48791233d000e0758f7301ca03ec07e8ddf1eca3c541ac8193017e3dd40428013000606fa05fc4dd05263dba009c5b102b6459474e400981d63dcc00980f900123514218842d08563de47b78f7109ce13b49b44009861e38b405f8f750012377c78a815b01d63dcc2d880fd1eca041c3519642820f03e426285491eda3c540048ddf002603ac7b980c71a8a001401f80411ce63cbc0838f6f0cb63abc27884e91545041e07c84c5061e38b478a80fd0012377c05f8f75002603942778eaf28ee06444ec40f9817e3dd40048ddf061e38b478a815b01d63dcc2d880fd1eca019c07281071ede10b409f8f7904e21a8407c96430ff2000c01f883b1ce6063c0bd8ee0827f03ac7b981071ede10b41878e2d017e3dd40048ddf1e2a056c07e8f65002604fc74e9137000606fc2ac8f6a837f056c03381930b8206fa09fc0eb1ee60c3c71680bf1eea00246ef8f1502b616c407e8f65002603943a487910ab204fc7b54559819e1c8c6e685590569041e2a48f6d017e3dd40048ddf061e38b478a815b01d63dcc07e8f6500260dc491a85f528ee1a8c6fa874b1056041a2a4c0bf001203ac1c283e288bf10ac7b8430f861e3c521f4cd450e290c3e0048ddf007a02fc7ba801301d63dcc2d88e9d02b61d143a487510f2231ac770845f1eda0c3c1fd83ff07d1117e0048ddf017e3dd401e8e9d0e8a1d4413cc0eb23ca3dca004c0fb1c5a03ac7b980091eda100c05f8f751e2a16c40808f6501ca47943ac88030d46117a004c009018b0f2c7b7400981f638b40468f1502023d9405f8f75002603ac7b980e5018e351413c8f6d00aa00241fd83ff1ee20dcc82691830b1e14cc770818f018a058c084810f01b63abc27894d0818b10b403685b10f121e143bf8803018a1e2c6bf82990379) (ReplayFast.packedGroup 6 0x3f47b7836b02a2054c6ef804301d629020a9c00122a9054625b8f6d0002100c71680571e2a05ec7708151204e377a0a8c18f01ee131400180431482234c3a187490efe1e440dc85af1eee05d4757831d25d103f629684b71eda12bc24e80031a8a0f446ef80f3008629048a487450e9a1ce440180fd08060ff47168f7100ae0de44f08e5a81fb000c512838f04b618743138f79144219ec51140eba7d61d1203cc07901d63dc40cc8151252e03f40a941999eda0db424e8003098a24740c08e2d009210041c487d30fb61f743a688eb1b7a3dbc0b2c3cf1bbd054e7ba813f2042000c0008dad039a2c5423e8103088611047bb84c71edd054603c80eb095e12d428f852d02a236b40e68b1515b5054609f81511b7d03ae07e80011a8a10fc23e80eb1eea12d4945413f8006167451a8f7681d703f4000843f08fa01e424e8501252e0fe427e803506d20e047b780eb098a132c2638eaf29a23dda075cf6f0a0210fc04d800307be59bc08a8f150fee3ddc47e813e80f303f40018001096e12c41e38f751ede0f541cf839101d6168421f847d0c9a408c03c811502a63ddc1d781a31e2a404c5364153831a377c7ba80030b1e3b840d585971e2a3abc077810f147228fc31589d8822b1a6c8a48f6f0002038c2ec82691ef21fcc21d963a80f3452400084c50996131c7578f77035658142ec807881d70f546ef80fd00020f1c7b784b71eea12e4258849d1ee204547bb844308fa073407584c50b3a05464c5960481d7000c6a288eb0fce1d346fa80ea822b0dbc00187f71e2903f607e81511ede045422080730ace000425d86cf09120f14177914914e6468c523415181fa3dd424e80031e2a0e647b684bb252e0dac24487f71eee11842cf81ad027f06ac17a412d98c23b8208ac4192499041eb1c8dbc81fb0fec24e84b71eda0f646ef80fd1e29040e51d82b7147d03f6077804300060f348948f6f0e8a1ce4013400380063c5207dccd11ed903ae3558f64814b09141258f6115323cba051cf6f11d60edc7b887a10fe5021e000822e80e304441d6406f8482028a023c06f20460fd2004c0ed2cea0282001c0010006377c0048eaf0292455473940198002409a006c40310e100260018ddf000200247398157001a3dd2009c001001b489c1eb8f6d22363ddc1ec83d11ee6298407b85af018e427c71640098006377c000884a800701dc0aa815b11a239cc7ba811103fe3ddc004800309c6051c74889e301be3b848e68e5b1eda3dc41e68535187a3dca001c00900ee056c7ba81ff02aa39cc4688071003206a418a80df01a23b847bb8195022203bc1d68f6d0086000c4c08a4705ee2bdc378800d28fa553c2988e2d266a1cb42a383f91ee100367708a611eee12d40c3849d03523dac06e8f6f032a03bc0338077008e004c006804301de01dc0e880870e8a02046f282511d05021e0e88f2f06d61ce42f1838c808f12747b7836b00863dac0ca80ef00ce01dc90380470a521f7c3f3800d16de1ce43a681d1071a02040f38f2e80073db45308f6f0222351426284db09ca000c716805701b50066038807702b63dd40ff81551ce623440888147003238b428f954e80333b845308f6f1eee0654077803d0222051c262808f00ce00041d68f6d240e151c3ef90d300323dc2038c07702b63dd40ff8a611eee06540aa8e7311a203bc0bd8e2d1d2213147b78111007a01c47b883ad1eda23ac20090a680e3023474884c5034604440338001075a3db490387df21a600663a890d523ca09a445e8f72801301dc0ad8f7503fe3ddc0ca81551ce6234408880ef00ce00046a286d30d9a1b440048e2d011a00f417582c905963dac1d68f6d00e23dbc53080a500323b8404b817903463a44aea83a1117a1314043890b1ee61df47464019807a3ddc0ca80ef0a8e00647b840a581ba09a401490d5098a434c903401982be3dac01e8f7700ce006404380139ec209d40094087811a08fc31f82411ef2027c13e873c80e304446a284e3028e3a440688ee10a8e3dc41bc8e5b12161844797863f00e23d8200cc20900073b847b5803d011a3ddc0338547240e000c7b8400980ee056c7ba81ff1eee06540aa8e7311a203bc03380190011011e7b78f61247e59f400b94208033068c770808f03523dac06e8057012a3ddc0ca82c905961b840a28369091a00347b082750612004c5e085351ee20de47b78a610e75004e184808f0af20c24047816503321e144c9400d9ed608fc120825104a63d941b08de506b2163454f856f1539002602b80950da21b340ff88d10222351401482eb05960bf426284e31ed605ec09883691ede2984770812d011e0ec4001d0d32cfa43547b0827d03b100060008e2d01fa3d940018f771e2a03ac7b985af085e0024043879280130004716801301fa3d940018f771e2a03ac7b980090b0e0d6400c400180063ddc78a80eb1ee616bc21780e5011a003422c87fb0ff21ffc3a887910b0e02840008047007a01ec7978ddf23163d9414a80a4801b03ac7b984031eda00340758f73019e0fec1ff93831ee103e68819252801b14cc0068f1480330bac7b5400d803238b40758f7300063ddc217800901ca16bc0ca800d1ed60bac75780c71eda03e42bf882f0f2606e44688151027d03e60018f77099e13240818f6e818f100cab391e4801b000c7bb819501d6)) (q (ReplayFast.packedGroup 6 0x3ddc7b58443119211cc7b086851ec902f604e80050aca5212052cf15018e3dcc00280271eda029400083d71eea16a400180bc820f03ac4258eae81d7064444484cb01d61e2a063c027017f0f547b640a581da01261ea8f72804f009c0748f14804f00142d480271eea0294757804907b20f447b98f6f085a031a024c5a90006377c78a8049111102960138f75000a16a400180010222446c7bb884b1bbe3c540ca86de80931e3c3a38dbc804f00040138eaf0092029477080050b52000c6de87490f2231ac78a4049804e3abc088800103463c54024840308023dcc7b888bd1096377c6fe8f770a9a421411d94ea80930124001800100be02964258dde804f140402480050b52000c01384cb09923dbc7bb80a51e2a22243c6875101420fec20093731ee102967708005118e012400180a501421d3c3bf944925d10296024800308063dcc1e78ddf1e2a21841929172804f001428088c70092000c05287e30eaa009c8f280a11ede3dcc1fd84011ee213f429980bf1dc2065c1ad40bfa6e63ddc78a8dfd02c9029600285a900061e44038c8891e29009e1b580490b52000c48483b111d63dcc060843b1ee23de478a91fd048202242d28f64800b351400280710816009a02fcdbd01ce48aa013cf15000a01c421f800108fa02fc716805f1eda000c0838f6f06d6009c7ba83d91bbe36f4430874304821f749698f790d5202947b2402780be3db40028071087e000405f81071ede0dac0368e2d01d2012404680030a020f7c811884b1d5e132c0c880272b7213dc27d86f511e63b840878c61223a47743b9877b0ea21f9c04f92d3044e11ea013c0270aed041e1e683cf09fa3dd46ef855f1bfa3ddc9b9818682070f0c50340bf800a01c421f810280e3017c7b6800100e2212c6ef80431ee2000c05f8e2d1b7a039c200922a817f01c405f8f750222446c7bb8f71000a0f347b784330002212c6ef805f1eda000c0c0817b1e2a3b842aa80ef0a6a49844eb87f30c4651dc3548a44817f000400280711096017c28083df088202fc716810380ae10740c083e8817f0004038884b00be377c7b68f710006180a03cc26901c501c67578f7100f201c47ba4079800a000c1ec83cd1bbe3dbc05f8005079a3dbc21983d91bbe024c02f8f6d098a133c7bb8f1500d3110c0218f6f229201a4001800101de06448b9912724c21d0c3f9877f107637ec1348f6b01c60cac0d392e91dc101c603884c50a02009c811857680e33abc7b8805f1eda00140018071079e3dbc47587df0fc61d448178c611dc205ec78a8e2d009203a49ed40719d5e3dc46ef805f1eda010c00186031c5a05ec78a8ee10a423a7202fc005004e000c02f83d307aa0f1c7ba8ddf1ede01c475784cb00f23dc405fc10711d638b43f1902f02f604b203ccddf1ede3dd475784cb00f200041b9843f075204d423e4071804e59b2002cf73000a01c40cc8f74800b02fc7b680711eea3dcc00180011e2a03dc00280bd8796212c7b78eaf099610b405e819104d203ac3c587f923e235fc9d483570d36510c7b240eb8fba1dc41d88017027500166ef8f731e2a03ac7bb80bf1eda01c47ba800301f638b40bd8ee1031e3a8c3c78775000a3abc0ee8c6102fa3dbc26289eb06e248d207dc0f7000600f46de87450e921d443c880a125de31ac1fd846c800b377c0758f7700e23dd47b9800302f63b840c78ea30f1e1e343a390ab1d3a00140b1853320660f82075c02701d63abc08880bf01f503ae7b980711eea000c0cf84c90206377c075877102763c540028200820701c47ba84c902663dcc2d5856d017e3db400183cb09ee28da075c4c9000603cc21785ab0e861fe4409913508ba18b428c40bf817e054c6ef40bf80e20e1403b83e2810f377c00180010e8e04fa038cf730002054400180711eda29043a688030e921e443a1877f0ee201dc78a80f7004e0494000917f1c5a05ec0c08ee1011e063c0dc85af1eee02fc0ba85311d5e021c63091e101d628bc58e946c80e33c5408180711d5d040e1e48f6f07ae377c07b80270006000432d84c5099e14c47bb93a702061d2409fcdbd226a38b4a3b8ddb083e2672081c59d0a660644013878523c226bc77040eb81ee000c0008ddf00ce010c52088d30e861d241ab87910372115441d826905320b047b240878f32476203cc0030836102471681071ee1009e0138f7500f23dcc00180eb037a0e7c0438103079604fc0cc8007149d04fe810870b027e227452c4103804e3dd403c8f7300063dbc0ec8a1b146e115c51e9023282a040a0ecc4c709963ddc0ba8eae810f009c993807901d606f41cf8f751ee6000c043953b1e2a16c45248a4b0c3a293a043c02700f203ac04381bc839b287c512861d144106f67ba8f7300063db494b83db09fa3dc41fe8a1d033316c478a40eb804e3dd403c8f73000635142b3907d24160e641d286cb1eda0f8c38488cb01d63cbc8c58f650d463c5490d91ce81d7178c24a89ee804f01e47b9849d000212dc2578f6d0a3e03ac1fd802702a345546ef40fd8c3a1882013c0031a8a03cc0218a410e8a1d3439c8803004e0e241c78f6f06d20db47b8809b1cb6096c2f18f791e5e4944303890a81d703ac25b8f6d00f23dcc00180010a3e286c51b840308ae38b451e805701664fc4507832313f103ae25b8f6d00f23dcc24e8003098a) (q (ReplayFast.packedGroup 6 0x42408587e11d5e190c0d18122801b09040308164801300246ef800d000a39cc023810d1dc23dcc022800300be0fec1ff8f7106e6163c0cb4009801a0014739804702163abc0868ee10346031c7b9804500020f5c78a8f750b62002434e86a31ef23d9446b82851ee201bc15e40099ee600340028e7307963dbc21683d71eea3c5402281cb037e0022023c0051ce60114001800d008e377c6de8745212a04ac24e88610482017c1fd80c7014201846d185e701da3d940b2c24522263d82076c64f0002586a050c241013a00040be95a10ef9011e00683cb1ee600340b28f7503320014739804500063dbc05083fb008e04ac3b3876f0efe20640768f77098e16ac28b40ed86e60014739858f0391011e7b980c702ca0664006837301420fec24e8047195a03b43518f652316515a076cf731ede10b407680051ce60114001845d0ffa478c3fd4047893a3dd42d48457008d02867b98f6f02ca3dd407680051ce6011405087591006162c78a419982ca3dcc07680051ce601140018f7107fe02843a9876b0256003400180051ce601147b98f751ee20ffc02f8ddf01da02843ac8803085611642818c57018905960cc8ddf1ee603b40028e73008a0274001859502ca21820ccc3d7001b3dcc7b6800322fe377c0028e73008a00347ba80ab23ca1d4c3eb90d3080606f41b588770c360e2a006d1e50ea61dac07684a123a6005c00640c79ee603b40028e73008a000c0cc8f75018e3db425091e5001a1d4c00b83b4818f07640cc8f751ee63c542d880c70b8d07660cc8f750d363dcc0028e73008a3dbc216800907fe3dc41b98f15039710b40028e73008a00241ff8f7107f603b400185b11afe1ffc3c881b918d60654770858f1eed06f621681ca83330664055869b1ee600147398045085a06f47b681cb880600220dec3d703331a6c7b980ed000a39cc02280031bbe45fc7b68dbd00be1d0c3a683fb07fe1dfc4018f7103320f247b7842d08ba16a40de8f770c1207268c18ee10a66237c78a41bda18e3c520becddf1e5e000c7b28de52b2d028e0be83c9014505f600293f90002104c1b9931d00b60ea432e817d0abe392c2e88619222a17b20bec00108264c7402d8373075219741f440a39ede016c2098001263a0dcc26280051ce6000c1eb83d30a3e377c7b983a9007e03cc21694f9225200bc3a187dd02fa028c75784df02e1066626283c907ae0f4c7b78ddf1ee605f475784df032f3ddc78a85af018d05f632d8f1482cb1d1484a9236803300641ec8dde803305947b780ef02fa1d0c3a487dd0f2210fc001800107a63db40cb847d055a3de4354876302ea3d9445e813f0031065e00185a90b7e06e40ca8f7682fb03bc0028e73007e05ee001912882cb0014739800307b2377c01f80ef110a3dbc1ec8ddf01de0014739803f1dc2063c280845307ca000c0dc83d32252215c7b687430e8e542c3ee8771017631849038eaf0356298205fc0051ce604340018f7502ca474c05f8dde8177000445e843f000a39cc3c1915d01763d9429e8283117502ee0028e73021a063c3c181630a66000445e81751ef2000c07a81b902f63dd405d83cd1edd02ee0c7808f00da10ec05d417b8b5216847b680051ce6043421f800302a6474c2d687671eee1f742cf9033098a3dbc21d920682eb000c14282911eca04fc7b54165800a39cc0c7886f1ee603bc2ea8f6d0b4214cc42b4153831e0014739810d1d5e054c6ef80ef0bd617543c18f6d02c614cc2d04153800a3abc739810d00060f547b691d30ece1dc49e58151879e3dba09fc0f522f104ee2d48f15011a10e403680051ce6000c000819501d242940dc82690f1e22f43ba81a31d5e133c6e94135800a39cc022808d087201b42d48003021a066c78a80e918d647f4852878d048209a4855816322ba14cc18282250fde0d547b0412d921e207c8e940fbab6254f205ed149000211749d4869d1eca07247bc4071800606ac0388eae80ab29048a28a90804f010c74e4019834a3daa002c0050b52000c0138e2d00ae05ec78a8ee1031e02f47b680551ee603dc0dc878f0e8e290400c8dde80ab02f47b680271c5a3c540bd8ee1031e00142d4800300aa377c02180ef110a06e202ac3cf000a3dbc23480bd1eda0dac1ec8f7500da009c7168f1502f63b840c7808f00ae00140008d45016603ec45b82572602405c7978f611eee01340e3890f0fbe1ccc425805481f709042d480031a8a3d9407a81b90f1e434c3ca890f1eee097480b8f2f04aa01347b08f3f038e07aa05ec0271c5a3c540bd8ee1031e001405e83c701f6041e1ea8dde81f716a400180ef03721e3c3c8874701f64eac79740fba2f6106c6a28b2d04a609747b28f6114c237da05ec0271c5a3c540bd8ee1031e023c00285a900063dcc07b81b90f1e1e4c3a38803017a3dbc036842d214a03ec6ef91372756029422e82971e5e0b0c7b240fb9ee602f47b7842d1e2a00142d4800301ee00041eb81071ee902f62e380271c5a3c540bd8ee1031e00142d480031ee603dc0dc878f0e8e00046a293ab1e5e107cad240a587f6104c22f8458804f00142d480271eda02946ef8f15017a3dcc063c0e7000636f407d87491eee1e440e540bd817a3b8478a80a51bbe009c7b68005018e0f4c7ba40c7812e039c2d48003000236f43a287490ea21e440dc88c30326) (ReplayFast.packedGroup 6 0x3dc41fe800110e63a6412d869b1eca3de41428257057900d60078f7100060f247b6836d079a3dcc21583fd07a2377c5208743005f1f441f54019931e1672007c00f006a38b400483cd006a38b478a80051ce600240178f6d0096003c001801907f60f6402f8dde806b01fc78a8003008e3dcc07b8035089201ea01ac0471ee63c540178f6d001e0014739807d006a131426e84df1ede3abc2169207010740c492f403580fa3c5400780051ce600d47b784fd26e614cc1e88ee110ae377a01ac07d001e351401a8ddf285e020c2dd9080810700d46ef942f0482013c0238f73085a01b403e8f1501ee001473986091dc20614047810d031e157c2cf81ad1ed648fc7b0863f26023de47b2827d0d4240d201ac0471ee610b40178f6d06d601b403e856d1e2a03dc0028e7300960f940018a4124c21d0c3ee877f1b9e1ba401a85a90c123b84047810d031e21a40b1915d0e5e400424282c70b9a217a01ac003008e3dcc0178f6d14821d243c8842d00da01f478a80f70136000403880e304d2020c770854d0b1e169c01a80250702238c39589b10165020e047818f0be101f678a80471ee603dc001807b9eee06542d781b9005e3db400780030f1e1d1c5208ddf01561e2c001802f1eda1e3c3a38a411bbe3ddc78a800f1512004e0098eae808f3c5400783cd003100be0178e2d00120f4c007402f86e6003c0028e730006028c209805b008e377c01f83d31ee603cc8948745212a00bc1d4849d0256042c0868eaf1d223b82017c00108264c74a7c802f00fa4e142af807a80fb01f400783d31ee6011c05183c91ede377c0798087109e10b4224844b1eee05c47bc87f30c261a740e0866e80f70004209807b263901f6007805b0002104c98e83730aca03ea023c3d7001f011c041800f00f30f2c7b6400f81060de4223800f1dc201e47bb819b000a39cc086807d1c5a3dd400191d30ece1dfc0b1853307f2103c7b987e51e29020e03c8f771eea3dbc2638a61008e0014739800f1dc2043403e8e2d000604b47b680a308260f547b985ab0bfa14cc72587f30c2628ea023c0791eee0f946ef804701de3c5203cc07900fa38b403fc417082a0fa203cc0791eda3c540028e731eea003c770810d0006474c3b5818f0fca3dcc04181ab02a501ee6a2908080f301f471680011a8a4c742089080801f02d47b98f7500fa38b40078f77089215349c28f6d000a39cc250804b00f23abc78a85b10d1501e60078f77034e1534224809b000204640bc82c90692450a007c0b51ee601f47168f7507ca001473980030b5602ec78a8195017a03dc0dc878f0f261dd440189171d5e068c08c800f1eda104c863807f0136000405f80e2801f03dc2d58003032a06e43c988030f1e1dac3c5809b07ca0014739800110b2431c005800f00fe01e403d40bb9bbe03cc02340b58176153c6a2800100fa38b405a8af7000222f405d8d45000201f471680b51eee103c7ba809b07ca05c478a8195017a02fc6ef80ef008d02fe134804f285e00e4120823303863c4c7b0822b2b5e05d205ec5ad000a39cc001836906e60de47b68f6f0942131c40040bb9a8a000403e8e2d016a3ddc207843f1eea00147398003270a13f41fc8f6d1ede0da481b8f14816b103c04d854d034e163c01a80250bba421405986531362405c47190e880fb3dd40028e730006000404e80451e2a03a403e80091eee10fc05a8ee10a9a069c2d088bd1eda128405d8eaf0216259c39885a907f623cc30486f51c1102ee2a6941b02f208ec93188f301920a3205acf1500fa3ddc0028e7300123dd4086818f02a606ac041876b10b202fc7b6878d0b4242ac44040838f1e02ea03ec3e500fa3dd400180e9032a16b400481b907aa1e3c7b690d3121e054203ecddf01ce011e7ba8f71000a39cc6ef803f0006011c7b985ab085e590c03f807d07c501fe7b8844b0d3a3de203ecf75008e3dcc2d58ddf085e000c0028e73007e44a43a6880308b20fec9c185331bbe3dd47b980051ce6000c01f91290e861dc448b8eaf00de1d3440185ab085e02f41f0406f800a39cc0d1811f1e29011e2b68f75000a39cc6ef803f0006000421f804700de11f489487430fba1dc448b8eaf00fa0f1c7b78a61098e04541db818d03521fcc03f8f6b0c7e09d203ecf75000a39cc0018f6d0942243c7b784fd0d6e3c542d68a2880df35142054047800a39cc6ef803f0006011c1fd840f00be38b2023c5a91eea00147398ddf007e000c023807d0e861d243b888250faa245c757806f1eda1284003851a80df16a47ba8ddf0b4214cc2b6809b000a39cc01f800300020f1c7b78a61098e020c2bf8f790342468c7b540479bbe011ca3b8ddb078e0b0c7b78e2d027604d477040478b523dd40028e73007e000c7b68ed5094244a43a487d50a3611d46d680178c5a11da006c009020e452400480051ce60114001800101ce017c6de886107f61d0c3a2874904821f743bf90950f2200347b280171dc24b1c24e81d51b46011c09186a9057e06341ab81b71e29011e2f480051ce60434000861925fe09fc1828643117a06340b040179eca09048a480051ce6000c023806f1ef218641e38f6f25a60da400b940119d102861e38f6e80df000c00084450d520afc98883570b5202d478a40479eca090403080051ce6000ca1e81d10bd2179c91b80051ce6))))) (q (q (q (ReplayFast.packedGroup 6 0x6540078f71000a39cc001800d1eda012c000801507b20f346ef8f6f01de44a43a38aa4802b3dd40078f71012600347b68009086a0654000805f1bbe001473984a106da000c1e787f71edd00060048035000200546ef40138012131c26780131ee900561e783d91ede131c7ba4001816e09a40028e73001a3db4025800f1ee2002421a8003002a44a43a180011ede49845448eaf003a01247b2914902461fca000c0051ce600041e684411eea245c8a48eaf01c601260078f710346251c0374035816e00d46ef80051ce600347b6804b001e3dc40048435000644a43a187490fba1f549038f6f079a3dd42d692de806b003c7b8800d1eda0db400480051ce6000c1e783d91ede40dc7ba401d800209bc13582711ed63d847bc8099234500568178749016e0014739800d1eda012c0bd400d801a3b8404b80150346041c0078f71001210d40ca80051ce6000c0008067007e03bc89487430e921f743e881fb0f2209a40dc80e308823dbc1b788eb0ade0fba00ac009000a39cc0018eaf07aa377c01f80ef22521d0c54480a0801b00240078f71000a39cc29a8857020d002e01f80848013003c7b88009086610ac7b78f7300160f1c7b6400b9eee00d40078f71001210dc7bc8f75000a39cc0058ddf007e3a743a487910e8a1ce40608429000212841b6838908020f9c7168857012a3b840d3817501c5002e0078f71001210cc7b7842b00f5002600a8f79001a3dac0c980351eea3ddc0078f710126001473980010016377c01f80ef1d3a01243a2874904de09d43a887911eca00740048071034e38b42d88ee104a23dcc2ea917b1ed9002e00a8f79001a3dac01a8f751eee003c7b880051ce60004027800b00d209bc13a8f65003a097c0d38f2f1dc2043403c83d51eda178c1b68859201a1f6c3b74079800a39cc7bb80151ef200040068f6b009e002c0348275003a069c770810d03563abc0c980351eea000c7b985b10fca03ac0628f6c801700d47ba800f1ee20014739800b00da3dbc03e8f7307963db425083fd00f101f60368150809f3ddc22880351eea001473980031a8a03dc07480f51ee638b47b28095009e048c35488b7034e465c1ea85a31e5e17cc7b693110bc60ee42508a2a80d300547bc800d1ed600d47ba8193001e3dc4049875d0ea220ec3c580091c5a43543eb8003027e3a8c7b28f7307aa01a47b64009832600147398003001246e409f81b704823d941ab80888093019c0244015801a3dac13e8193006a3dd40078f710126001473980151bbe019c01f80ef0093422474e4015802a3db40068f6b04fa00d47ba83cb1ede01b40248193001e3dc4049800301ee16c48524015801a3dac13e8193006a3dd40078f710126001473984a100be377c00a800b00da3dbc03c83fd00f70f3c7b94079801e3dc41b680051ce6012c00183890fb21db40954015801e3dc404980351eea00347b5819304fa017c6ef801501ee03a407a8f731c5a3d9403487d30fba0ab40a84069801e3dc41b680051ce61284025900d0712178c1fd82c31e5d00560078f710126064c13e805f1bbe0db40028e730942012c00190d50eba4a143b587d721a21e2c1c483fb080238b4027942f048204fc8e98f65002a4c043ad8f6080bf019c0779089004d003601a8f751eee003c7b880051ce600040d6805f088614947b0800d1eda012c250836d00d2377c03380ef004e1d0c3a287470fa21ce41c484011c5a02542478f79066e3fec0c781910a663b84757834902f101a60028e73006a3dd40068f6d09423ddc0078f71000600040348f792056123c716809708021cc40868ee080d300140068f77035a000402f84430a4a01a4b0a847280d33d947b082771eda1a7c0a882ad0bee37b2006c05f020e03bc0028e73007e3ddc0d6800100be110c29280351eea3a743a2875100d238b404f800d0ef901a63a290950e86439c0028e73007e06b400084430a4a3d84001809522f6123c28e82411ef209a43ad822d002a44ea02fc0351eea3ddc0078f71000a39cc00180011ee6002407b85b11c5a02542478f7900be377c01f80551d3a590c7b687430e9a1a8402d90e710063d9405280b326020b0c1208f611e5e071c3ad405f806a3dd47b980011eee00247168095091e3de407b805f1ede003c7b8836f0d3a4b4c86987fd1afd017e0008095091e3de40d6800f1ee2113407182831eca1a843178078806b00d47bb4047a01617043d64035806a3dbc0078f71000a39cc02f8069008e131426f88eb01063aba034c0051ce6017c7b6804b001e3dc401a8f6f06de10cc00185a90b7e14bc7b980f707fa11643fe90d30fae21dc1c585f50bc203f421081cc80bf003c7b880351ede0dbc219806d000a39cc001800107a60f5c7b98ddf01ee00fc8949149010e1d0c3c187dd07661fcc2478f6b032659f47b0801d034e06ac7708eaf22ba0c748b94047801e3dc401a8f6f086601b4049800300023db4023844307b2377c0779261224e45243f987430ec620ec13480e3035601a47574047806a3db40078f711ee60ff407b8f6f008e3b840d3805f10e61ff43fd90d30fd621dc47b87f30a66552202fd14900021a8c34e8f650b223de2023c00f1ee23dcc1fe80f7000a39cc025843300060024716805f008e3cbc2f187ec80bf063c086804b0ffa1ffc3b5879102520c8c8484047801e) (ReplayFast.packedGroup 6 0x4c1c18b40a58ba20accb37867906820d92049c03501d601ec0358a18802b00545218833256d020e0038082811f140ca5e40838106023c4914091840a0a72047c14d01060c8c4b64083829a065c041408d824e004a041c083011a0c943fa88da811b020c3fa89048117103c83c40838116071405280830dae024c04686eb2a5a29a411c817f061a35aa046c09302ca029404186d7011a0244047818f047235ac71a80c5016a1bc453440b5810602340088091087e38c40c58e230b5e15a400988a1024e02d20c7c083014a024c0bfc7790a764aa431d8768811f023c046809111e605fa049c083011a024c04882391c5d059605280830ef2059429d927e82ff08e470e40a5801e022a041c08301172294482831d11fd020e052817f015202b404592cf04720b4418b834f010502960bf8199014a06ac4a740a5831e19644e08a2d014a06f441881bf038e15c418e8933142622420c7c17f0162063c0cd81c1014a024c04681bd0fe206e20e0c17f015202b40e0895f064602d20e0c08b011e02449678653152608e416889770f9e3b9c18b848f1dbe16bc775419b8336066616492ce831f05fc0e080b10abe07240c78969001e06620e5c1ad113d063e058808f0122003c0e381cb031e3b9c778825304a20a24aa2867e831f115c0c741cb8162072c22b8975065a24ba0e5c6d7011e02447738255276907264bb894d2331071e496831f1209070600780a483734a540dc41bd837a06fe4ae831d127106f640d808f01264ad4a4841b9831e254a052c95f063a02920cdc96903330c744a2418f863a24ba0bfc17f2b9905360cd814d031d065e16a852a831f066c04581970332248cad386c3031e3fc40dbc65304720ce20cbc92303360c7c4a481972b4e1b1c951419ba7de22bc0cd81b727de269c49181bd037226120dec1270a2241920dcd3ef124626440cb41b7a7de26da0cdd3ef033506ae18f89288337248c045819b07ee05cc19388f90472255c9678d6b00b20b3a0cdc18f124506664918197864e23e20c7c31f129106260da8d1082fb0cfc4b7417b82ca07da0bac89714ad05c688c826682cb00dc32985df046e05820b1d4e903ed05863228e110c91054e2e98492800b03cc37a888f000a1a543474151a2120d9a09fccf30e2904ee0e78f8e826b1b5c3758a84825b427c206412b806a03ae18f80ea825317a40f9411f83ce0e1c16b87bb0f7a210c33a411599d246ea086d45d25d5042e3c38034820f142c4cf40fd8dee540c1a69501294a069c4bd872681f70a1453340f3819e0354349800481d703ac9f789f081db1bb48d293f31b4223341e6939881d7001c506401987e6006495840cd8a0655b2064c035063e273c191806b13a1031eb3489de8097012c5d040c5834a2a3205fc2db12b502f62979020816f17bc03584cc816702cc05ad3ef016a2e2405b8b8d0c5229fa05dc3492b7d0056403881d002902de05580b717161d7ca4a40b7815624440038b8f0de229fc311861f171a2e24024c8470092241c01094f920aa1b5c47085d11b5a249c1e986b3049e420a024c7050092205a05ac0ab0a765252055c0ab160d02ce0038b8e815701ac17840a3800e2f3459b93ef014501261cd947108d60122052cb3701470c8c5d740a18bda002a04fc0e725ca3c12043c6a9050a113a042c9910a5a02140358b0e810b14b4190408391c6084203dc323006b01ec01a407f8dd652e203cd4e7069a0b24446940d023a1a0201ac079006a01fc37189fc80ff01fc04f8a00806b020c50287052b0e00d2041c07f1402280c31689cc80ff020c502807900fe00d429784751415020e03c852d010500d64fb89fb0e2e27e475b83f10902021401a89fd010e01f425140878d361204373838713ea195ca6094bd0cc2201c6fc85bd2b0a265443d887d101e20e44dc85b5085a03dc22d87fd0eea216a01ac9f90caa00d4a5e408594020214043809f8c522732043d4ff13f902164fb89f907e21c5c4fd89f50a1220cc403949f208629544fe4083800e26ec501407f800e1c14501407b80f627cc39289e913e101f6403864d297901ee1808079800e280a038c071086a10f47f540719fd210dc7fa406fabfa17b2034d4b50d59018e19d836480bf0a2c698400d83d2003202ac9631135013e9a7946080970154282805500c60bec32786d92b4a012c5c6804f06ae2da448f935b0686164c2b688b5090e57045bb404f80aa018c5d182fb0db2569c027405585f614ec0358b0c809f0bec2e8864f00aa2e0c0258b69171a0be4027906a80ab157c2c482fa809f120c29b404b8dfe1a1c5ca4049a106462c32a93f52aaa0df43024035900e2954821401d8a5a33a200ac4830311004e00986f917d5004eaaf8b132b5a2eea007c55f10cd00364f689fd03c6276a005c9d3161d00264768a70800b14548db4003819a0a14b2540019e2a00240008f730b5e03dc0078f71086a00147398003001a3dbc0058f6d00960db41fe805508b2377c3fe83d10fae1ee47ba400b801a3dbc00080091ee616bc0ca80051ce60f241e58f750016377a006c00100123dcc0ca800f1ee2000c1b780131eda00347ba84c711461f8c3c88ea28027003c7b8836f001200047b985af01ee10d400183fd00aa11646ef87fd0026434c451400d800200247b985af01ee065400183d7010e1e3c0dc40018012)) (q (ReplayFast.packedGroup 6 0x3e7c975863d1ea21b5412590291c8206042aa4037879a3ec46c384db09ca00dc7cf8245048639047a8809500b2272201bc3cd1b0e18f40a282f280630f3428f82e11fb2361c74882dd1dee3c8417182e71f02085c8d3879b1d0e3e7c257951080430f346c3803700620094010833505ba0b9c06d4021879a008426d84e5008a3e7c31e83d3092501160128d87048209141218e411ea245ec0a991c6804300947488ef71e420b8c7c091a702623a1a00bc43500ee10e407580211f9e015c7db80b9085209040388099008a391c1258f5903a23c9c00b8e8f0222150a02bc2e31be1011631b863d013203fc8bd840703463c9c77d91151eb208748678e8f00ae41e40888d9302624b34039837b008a17d40ed8f8a80e309048f98fa7048a090c7238f5900b2507c32881f8804302e412080211ac2088c31f8d530f46091469e816519cd011630596b505da4fda010c63b0c7e10e421a80eb0ada00847a0804505c6088c4aa404586f2026c0388e371c523d0478d8017194e0444170805d25d600e42b481d3030e068c022903e804318ec31f82410116103c0b2802109fa3d14022855f10420ef40a34071818215b47a08071010a10241f98e3f24da1d0c0448e1f0232068c1708584811338cc170921d1c7902167198e29048213f402283af078e38fc6d6926d010a1d0c653877f02b901c605c80c1029a13f41e3809c80a300140008325086a10e421e80b9085215b4038808900a2030c7eb8ff31f76031410b82e31f2103167eb8f2b018a04640888f01219e3a4a062c2e305ba0b9c7c880c50d9e18441bd40c581361b5406d8641007647147d540c3887210f41e68fb5087a0f3421c8fcb1e4a09041718f87042e03240aa8e8b09823914122824b1f4a580c7ab4051887a10e4000856d086a01c40448325018209040618ff3018a193434d87151e4a102c0f683d31fc2010c06b80511d15035e26084b5010a39147ab800710a50316002843d0872030c7f98001020a15b421a8071011210a4120840b2622148c74886b0818710f421c80010ada10d4038808908520f34061840b09fa035c98840c3887a10e4044840b0d56157c27e40719ffa0f3403840899b3e0f346c74005887210f40028ecf03363b72002c001086a15b40028ed3079a3b22002c00108720904002817f010e3afa002c09b000210a412080c31cb60f340028ec1031e0312002c0890d5204140029018831f09040c740c3800202e412085f50c16030c01f819b1d6a065c0408743215a42dc062419b879a00020cbc21b0446021c75640c384820f3472a84c11c36030c7608245018b18fc75e40c38482021a042d18725d500061928435087210bc21e80b900023b5c7688ed91d96031472980850186010c1e48ec6810b0de404d8d071cb6138426c851f0c76573c4858ea92a9e38641238084818b0494217843d1db210e476584351da201dc74f8175018a396c29380e8818b17d43058eb30436395c84c80c4818717d43058eb304365a44062405182aa234a000c439085e00047e88fed00a213ac279842f1b3210d47fb843d1ffe0b749b44051887210bc7f684351fee0de421e8fff1fa20b84b5a8fdd1f1a086c7488efd0f3618fc7d44001848210e4217819700023f1c7f2805105c23a447ed8ef905c618fc7c18fa104361e6a028cfe5085e10e46c482dd0c765772000c197086a10bc05c84e3079201447e68fbf06f2396c02196b50bea000410d80810e8642b485b863f1f3101461e48435085e02e4061842900a217d4305819b1fc63e24021821b2cf602020cdc3c9085210bc21a80510c16180430385f509c63a4417080b9018618fc33d8dad03361b1408e802903563dfc78c8f7d1ec63b94021830923521e043e18e750e8e12bc04092eb04423cd20d5c1db03563bcc773821b00865a449b841ab80ee07cc1bf8dd71e961e6c79d419b89c60b74214842f086a01442b6924f0db61b5c38885c50a61065e21a8439085e10f42148d9b1fa63fbc02882dd032e18344cd41978d961b3c1718610831f09141218e1b02ca3aaa0bfc17f0c7e3ae20bfc241048a090c70b8ea702cb0164045401782aa005a0aecce70a6601141708e1f1c7a0c240ae409d813a38a41228f9d252e49b43a1877f02ca329c08892ea82cb14cc6a99381008a3ba20a6c245007a0fec2048f9d245649b2075cfe71f6603ac72182450c7e3e8a075c2410116016431f8f5304863e8a062d0b7010b18fc75d405189c6396c1e28d912485011674882dd2595005e0ca9431008a0c948864011ac9e0d9c158902700a208bc06280eb27de4fc400883d9010a05344e181270986005c46c414d9cbe39ac740821512865a8c0004085a7de03a2008d09f06ce0ac48138051004608bc06280eb27de4fc41208011010a03a600380928023397c7358e7b002239fc56d82150bc6494c07484030bea000484587591cfa200cb15825b1d0902161b382b1204e014411780c527de4fc400389c3024e236404283d10985021604283da81d74fbc06493f1016e427c1b382b123160314117902700a2270c07583d9029a049c00384c3157505367358e7b0bc6001c56a40eba2920d8c0758e6b1cf6004473f85e30d3a100c7428aab091e1e949c88aca81d70324093800708c62aea062c2b1231608bc9d140b58886144a031c33b02d6018c0c28187127a) (q (ReplayFast.packedGroup 6 0x352c0888d0910aa349a032c0031ac2010c11186d90dae2b6c2fa80651a12052c06440658006358417180651a95031606780d9018a32cc0ab8cb681b31b6436d810d019e056c0ac8cec819f1b5c07440cb84c607ca062c6d90db60432031c0631ace024e03080030db21b6c38781f312d649bc1d4841b02e1018e36c81f300c632fa032c21704da59ec88b40638006355412086d90dae1b6c111926d0e8a1d440038ad515760e1c557884d0162337200fc043008234d2001c01f000500ce0f788ce80371b6436b86db02060d2c64981e703de31c2008c2e319d5003638886db1d2225fa001c007001a1b5c04987110db21b6c001801b03e60a2c00880cf1971004668b87110db6019406c4003801a031436b80930066000c031801106c606a402f40638db21b5c36d809313862b6c06287110d8e0d7c0659623025a03ac031831f0229033e8c4840c81971b6c388806583460504aa8400d8dae00cc36c80650516006c06d80e315b600cc00687110dae1b6c1df94d3088a044c2db40658066036c07186d70126003438886db00ca14043b0867080cb019400d80330e221b6c38780e30196267464240cb801a1c4436c86d70db634f456d8531077e044ca69406580661b5c00687110db21b6c0f9800321620abc4e384650ac62df408985311a7900ce36b800d0db2032c067810102360ac4019800701260a2c68b8cb901b205540328cee8237040406586d7001a1b6408d8093019218ac255411b8dae0c0c68d967302aa017c03295f08233185456d41158db21b5c5e98b3f03ce2a5a001c6d90d861b0436b837f2a320af40018ada82131b6436b8c3481fb037c067846680671b6499682ab03e5003600680330d865362075c6d901d632d465b8cb92992176a075c6d901b233ec68b814b299233b206cc6d90db605540a78ceb021a33f202fc0d91a05003602f82e30db21b5c0038093001a006c0f9828b1a2e33f40a78149197240ec677400d8dae017c00382e30066131436c86c3078254dc27f8451001a07cc473846f0516345c65c8cfd1a76196c69b400d8dae1b6400389c32292003436382ab1e7a0c7c46a405f8066003438886d90d861b5c36d870f2292001c02f801b0562270c46c83c12a6e024c093813f28fa217439f8123040604b4456405f8db21b5c0f9805e801b0034062c70314e9003636086c70dae003414182812b910036075801b2bf652d4adb96810db207cc38886d7060659cc8588d1b03ca031400640eb80661b6436b800b28d2127ca2182410bea131436b86db07820c0cb398cdf1a3635b46b4842d1d1a196c1db8d671a061f7c0a1875119a246e4af840db8d861c3cb0040338066035e36c80d681b332fc0a78d1a81af1b5c56d40338066030e38886db025900ce01986d700361c4436c81f3216259cc181800d03ca030c0828d1b018b053c0ad81b51a0635bc53584df0b89030e361870f2c020ae2019c6d70db2006c0f980330d821b1c003867301260a2c65c8d2b1a620d7c68b82ff02b634f427185fb1a6d00ce00d80c3263e0a0436c86db041e008c0198131018a32e465f800d05c632d42ed8cb6818b001c00d86d90dae0a2c0498d3119de05540a582e319f5030e8c09424802b14442b88014818302a405695bf05920d249678ff102de036205fc1b70bae3fc2048c00f0121021e04383230e6d02f60fa81148173083444540afaa2a1ca2024c8b122921bc402440a5a686029204ec09d17f20c8c5ba409d96ea0c7c0358bc281330c8c04acc4d012a02645f64095812a2fc43148a9a812b027404a8bec813b313404cc53b27bd025604a8bef0c3e2a6a04acb4517521d7c580408986a60b34340406980d21aba043c979165d020ea379042808f020c0234085810633e203bc083132d01ce041864a80e3020c49a405781064c22028c0830ec90116041883a806f020c86a403181064232016c38703ce047c35d86bd0bca21142544021834a069c9bd4017802e00840188815005900c60168031170626941938afd163100c65c1831f178d00b6016948b291100b60188037005900c625f9508805b536c14e8c051705008600b80310042014429d802d008a522a028c01700620084022802d0c4e300a01bd501046208d4a8182c9069a547401b4045808a015c3168a8e808b0cf4a8e8afc804300c400b802d004201440224057863e00b2028c9a915fa370a022c017004255aa01bc47102de02ba018c01700620c9c0164031802e00c4582802c8063005c016806b063e0c9c57c402d80422e143168a7c8043008401693ef169100b61ab94d513d2525a010c32300425604297906f017a0c7c5d680bf045225f2010c70527de0c7c07e8bac802f2e1c604831f00d62f2a002c005048e092c6a640059a5a0914697400184820c94000800500a2021c21a8439048215b400b8021079a18fc0168d511ab600c412181651a6d00b621c856d086a005c01083cd005a0b74171863b05c201dcaee8365006e4dec181403788722ac4554857d153900c66708d51048a356a016c63f1f5a09047cb8dc5048605947a1402180420f347e24021879a3ec4010802d0212046c08e81191dee0b9c6c382410daa18f47cf82451c8203fc8bd91a31fbe3f6490c86b90f0500861e68fb11b0e0b847ec8021006200dc74882dd1dee3c8417182e71f02085c8d3879b1d0e) (ReplayFast.packedGroup 6 0x11d44d140198dae1b6c23a8576801b000c0d08057006e09bc6a14009800a000c54a40058012001400180d70bea0064012800d197a35346a1964d216e42b43a180030db21b6c88f80811a5e00ec01f945d026233c2006c0250032035c2fa8009000a000c36c870f001a07cca2e824104c6008c0e1801f2c9a00c46a4826d2a0e437c85687b10e860a8c1ab802e80631a8c05b402f8db6020401f81312be1007e01280b7000a007a012c009005e088c012402f8006002401840198012000c00c802f006301946a1402f8032088c00c8009004b019465d40198032445400281d124de018402e803b0db207cc12080b7004a007c351809f19c900960018d5f197a336c6ac80f9065d0066001800d1a5e00246a18cbd000a593406b85f503b50036004800d016e001400c801f8d46332200cc009001a02dc00280190d46352200cc0d70012003405b8019008217d4453957c803300143518d3a801b003400c8cb9042e34aa00cc21d037500360018cbd1a5e084c6a140098db21b5c0048ada8017000c36c870f039e032a004c0090dae000c0674009800635542fa80050012002c34f86a31b36182c6c483dd001a0184925400d8446000cb2686d90dae1c3c69d804124f2364466b8ce504ce092c4c3828a8017002411180b68013001466486a30e221b6438780b7043e32e4925813b00c2109c6588cc30806001c08440058006018c002800907be003465e8ccb1972002c10f8018801b001400483df00c6000c0068d611a5e356411085e300331b6436b86db15b62b5455a83c118ed0036002800907be018c00f86d90dae1b6c078822301021d0c856800d00322b6c2fa83c1069611a40038ad511b22abc1c38d352afa351a00cc00d00c6002400f80f1044602043a5882b000a0f7c36c86db01ae17d44c483c1016e1a7c6a08d850bc6122c318400d80c600240028d3d1b02178c0068d9300321a7c6cf863f0552354a00cc6d90dae001c651400d80c6001469e80091b02178c00f80f1044602043a2873907be11048a486c30e1e0f949e4836d19ce0e2c07f83fb08fa003406e8406801b452438880e30b86000c36c86c70a3a3cf41b28394801300140048019001a364a00cccd708120062006c0050012332c0018d6100c634f402083c70062362a004c3c700060024012800d005e00ae0778d18801b018c01e83c701fe1b6436d802b2322009400480a1001a4524026804101ce00c43a4879100b6017c6c688c31a41017e22180b50b9211f202dc6db19a101361e386db1a6e485c018403d804a002403183c7009a00bc02d8d3719aa00f4018405b8082039c3a287510062465467040318db21b5c0628c78805f018c00186d90dae356c69782210082031493c402b804a002403183c701420034002914900061b6436b86db07f611a420d891b009a06340158d5b1a5e088402087af24f2131463d861b006500ae0268223005634dc66a8433007a01c463c87af04e209bc2fa84c71a8234cc8f48d3e8057010407387430e8a1f443a892af19c210cc1b783ea804b00240318003004a0fec204841b1a72357406c8ce2804b002403183c7014200348a480030db21b6c01280ff19ae016c6c38d391aba0ea402080e706d21d0c3a487dd0f224b4c6cb844508fa038c2d4818d233e348a012c00900c6013400180191a723574671821f223e440c8ca40198e221b6436d8373003100261e380a1001a1c4436c86db0012331c1b98cd7081200662bd818a801b1b0c360828f0c1e035a004c009000632f40318cb9043e001406d91490e22003407f917b08fa038c12085a9196e170c2c681ad198100361e38cc500c632e40018cbd0db21b5c65891950ea6434c06290dc80130f1c662836f0866018c65c8003197a0fec20d8cb1255e00bc3a74005a292018c00186c30d821b1c38786c5079a0f4c00f80a1003200ac222828f01ae17d4002826704c203fc0eb80e32c2218fc11c880d0706002401295250062017c0bc8711001a061202fc70f0006099c8a481af015a05a401c403180061c3c0318261014208e48a4826701fe468c09582df00bd002e65c85e3198500161e680a1000a20dc36c86d700d6002a012c6d70d8a001c608879e8013000c6668d8d1ac631e46ca4005879a0284015828f088a452403187110e1e00c49078009000a03fc4bb808b01c600943d9816d1155002600386d70db20022018c02b088a00641e6914900c6000c36c86c10dae001c394800b05160d5c1a28d2f197234dc68b8d2d1a7e039407f826b00ce088c0ca843900620016001800519b633541218cd880570f3436c86c30d821b5c0154019879a1b6436186c10dae0064015c60f15b500662df83cd01420a3c01580d72c22110c38886c5262600642ce40a18db21b0c36086d7023100ae01585bf08860f4c1e686c30d821b1c38780eb2b823cf44a68adf014225dc324925d106d0286001836500c61b0c36b870f014103ae36b800306ca452403186c30e1e038c07f80a184ce0282015d149091e03fc01540e7843a0b1206dc6c30e1e10fc222864281b308744de92ae809b000c07880e719b5007e00f8cc3009a32e2031c09300c50196001821b043232f2031c06300ca000c36c86c30d821b5c56d8615019f0b7c1b28302818b17d456d4065818a018c00186d90db60f346658d611b02019467b94c925d6)))) (q (q (ReplayFast.packedGroup 6 0x1c5f140b5800e2cfa050c00716d5027e0038ace8127001c64c4091800e309a045c00717b502060038bb880ef001c5ec4073800e2efa038c007129501b60038ba480cf001c54b4065800e2a1a031c2c9004900ee0128ff104e657dc139823900750106020800880a31b3c0284019803204f202fd435298e01ac60c405d8cb20102019c05f00ba01245fb87010cb2018c5ee895901da02742e58b47063e2eac0208033012208e451680090ac22fd45ff80950ae21b941c380fd0c8e198438d8879107e0b4c2f2405d80ba2fdc5fd86291539018e5a38327006e2c0a02fc00717f901765a3831f17562d1c193853b1605016e288812714b90006000950480af00041f640518002156a026c0012101011e0008920808b000437940438002403a020c001276900a60008028807f0004a14403d80024a2a01dc001280900de00095aa80670004ad2403180024e82017c001239100ae0008376804f0004816402580021b5200fc0011275005e000871480171574004c0090e0a002cac380088017002c004801727de284200bc01700160094013801f0ae63002013c00b004e0022012c00b00120094013d3ef17e5009600b800b0012007c6008b49004a3cb404a40258a161b9c3c3939b009e049c18f8807026e2504419827d0b6a36d4011c33103661f1c03b401fa7de002200cc397074e1b82005c001064600645bf864f0ba2243400486f129fe0c6c4788377064a058418e800b15d1006e066949e80330c8c0048019170629f4076861f17010066191862914f900460608778801b0004ad3400b84722cd2004c007170a0c7c5e4806b29010016281899e80070c9c18f8a710a762a5a000c0c300220024002800100061c4438786c50d6a1abc23c800b2c320032005c0050e1e000c8d986af0d8e002c0008ccf000a000c38786b508f200248a4820a8013001436080110eee1b1c0088005001211d4000800b0d820a1cb02401180020014004847908861b0c0d68525018d002e00280030e1e1abc002800b0cf64c92005c71100020024221800508ea11e4008828f00061b6436386d70e1e002c18982612292001c05a828b02a2345c6858d2f1a5a34cc1ac8bb480231c8c14881ca801b165c2ec40018046007c00480050d36000c36b86db00220f341e980011ac6360c93682230e961ed400684ff126100360018d6305c2009c6bd400180060f4c1e685010d361b5c36d8931098a13fc09982e1000235646ad8d5706d610e41d890d30056019c171800c8003000421c8223003235d4903917524d9006621c80f1034209bc039400181e2019c6be8d7724da068413787471cee000401b4011800a002436286c1004a13d40088475003e0f7c00186d70db6024c1a5801b044634ba008c019004a0024002846b0046007c03380030db21b6c6ce8d611af2362c078826f034210e4022874307be46441118259010201cc6a5803f099e33440084019804a00240028479003e000c38791490d5e468c00c8d091b3a35846938d8b0446053c01791388033009400280090d8a1b0427a8018805f2a243a14025803e002400280030e1e0f1c3578025005e0a440188d051b0635646c0819f229213240788223138e27640d2810f1a2500c6001870f0d5e0a4436086c509f211ac23a87112292271c0d2855309fa00c46b18d011ac234646868d5d099216b441340318d8a1b0427c822324da1d0c3b880311a12349c89f8d1480631b6c23a86d7069500be36086c5004a13e4004800508ea007c00186d70db600c46ab802f1af100c636086c5004a13e4002800300120f1c23a801f0dae1b6c0188d59005e3602018c0050012007c01280310d821b1427c846b08ea000c36c86d70db600ec6808d61099200cc05c8387000e310a01dc01f0086001400480250062068436087290d8a13e4001870f0d5e11ac23a869b0e221b6436d80f1044609bc73b8071048210d433d80bd1cb634e42a885e305d100c636086c509f21b6c23a80030dae358c6ce802f84460d2a012c005000600241e38023003e1a6c17080251ac6360c6bd822324da1d2c3da8027a01634a2012c0050d36002400f847900061c3c35780250d821ca468e80050d36002400f847900061c3c3578025026606840138043005e3584078822304de36bc0008070805f007c00280030e1e0024357846b08ea346402181a10d3603c4111826f24da01c43a5882b0cf61b6436b86db0a1e0ccc2ba88a90c69009e1e38d1e804b0f1c00180ef004a35646c091490446056c8d191351aea43343a54025800637f46b08223229249b48d1874b219a35e2011c01f0012001434d80030e1e008c6aa8d71004a346c23c8475005e35bc2d68031078e359c35780272292088c3a591a30f6a402c6b240319ade35c436086c51ad213d42638b96805f11e40018d5500ce1a6c38783cd0d5e35a48a482230872468c0238d64804b000c1b340238d821b14012802309f1009600480050032001400486d70db624c46b7401f8012001436086c5003e009466584f90031009600480050dae1b6c498801f004700241e684fe803f33340018cbd0012001436b86db0e1e007c6658931098a138c662806d087211e41e986af1986452490391a30fce330413781a100a203d465b401f800632f400286d70db61c3c00c84c5118232cc088954f25d632c41338cb90496) (q (ReplayFast.packedGroup 6 0x1e4044802903432994095409b80fe026a02bc09305be015c9bf409b8136528a0bcc1791396298a0bcc29b02f1067e22b811a833b549c08c419b864600cc4df809483330554018c0bf0061065e18a806502be17fa0bcc29f016d0246005809081b3196404b405f81e6030402f93cd006501c6041817880bf01c402f400381b2000a0cac07115c901fe03f800281f703ec001406980e201a2044c0890005021e03880868093012400140218042000a09ac135000501e603c8002803b0074001418f80e209920c6c07107450606038849e81c301c4070417f80e229d20bec071146105ee0388a5282f301c4545417780e231320b9c071094905c6038850c82df01c4282416d80e206720b5c07125cd05a6038905e82cf01c40b3416580e21a9a041c0830005058e03890fa82c301c4a46415d80e22ab20adc07128d10566ac0800282af555c001415580e254aa0a9d4bf0005054693b8002829b01c4839414ba0aa000a0a3c6f1000505163778002828714b4001414180e22f9209fc071181904ee0388bb6806701c4019409580e2025209cc07117bd04de0388b42826701c45f0413180e2305a096c0711815048e0388a14823f01c450b411d80e22d3a08dc07116a104660388a76822b01c45a6411180e22d52087c071182903e60388c1c81eb01c415d40f380e22a82078c07115c503b60388b0881d301c44f340e780e22c2a072c07115fd038e0388c0e81bf01c461240dd80e2306a06dc07112e1035e0388c2081ab01c460940cf80e22eca056cdad0219005e01b818b002e02b494d40cb800601c407d849f0305031e0768002813301c404c40c58a4e000a061c2c9062a057c99580ea81831c1400140bb800614443828b60816b01c457295bf27bd02be03881388153027c05940a7a972000a04fd58700050026004811108920ad204bc0710a89024e47a8002811b01c4588408b82be43fc075408180e229ba03acf2d000501ce37286e7013901c69f7800280db0234059406780c20002032c0eb0629017e04a80330a062a8202ec0030a4e05da009c50b0a0e004a02ac9bb0005012e8d28002801f025c02f400d892e183a001c0030ca6024a001d2490005001e06e90708007024c0038065006e000a003c04b000e024c007831f00aa01ca003c093001e019c02e8093001a003c18f80070146022c03880cf01e203144ca89bf100e1984331883301ce194c2d9926908a601d403640718126003c02e869b063e035c007807100ba188c07c80e680db028c22b808080bb01740364091821e108a03bc3e51012043a03aca43021d016e09081128097007c001c003060a038c02d8075098a02442d48077000603342bb8531063e012c329804125220c1c2c98343127e4c447ee407580ea000c04f8003063e01dc37b80c701521ca41a380f3014d02a62cd80c700ee1664053c2ab127d027e18f80c2812315a40018305009a038a03bc003060a039202dc07500b6003405940758122000a02dc31f0007000c02d800301c500ee36780d509a5000e02e807101ca12f4329803b0102492403980b5019a01dc05180e92a8214444038833080a15b403a80e715b6188c001409ba82e02bc097409380b6038a048c30501c501ae37b86e10049012e05980f50095017e04d8110807300e411e87cf0c92112c44a405d801e016e03580ca801f27a4006800e80ab049c074400f801e00ee05f804c801f066401d809f0a76003c01d80930c52017a01dc03b00d6015400780df009a036c191856908ae016c04a403b9322003c0af8055003e0b242b880c125f2208c43e80a70df6175c01d400f801e56fa02ac05500ba08e418b80bb0121015600f805d0a7605ac07582390bae194c02a8ff10c9202a444a896b0ef1017608a805d0121045629d847e80b7016c07441138a66126a004c553001104462ab8008821f0fcc00441098a9e0022081c5410011040629f800881fb152c00440eb82e6002206ac499001102fe2af8008817b124400440bb920202fa008d6530021029606a80fc8143594c05d405592020152041c07f126d01b605280ea809f141c027406580ca012c06f80a480cb1a6c4e180df29fe01b4052804b0106039c311806481071974041962d0141020e02580bd001a19740638101100e03e424e80c30206020a080c49d0166031c41980f90186040c48a40f98cba0b92031c5cf0df6018a07ac4570179037e063823901ea012c00781b125520c5c225863b02d6129c06f80a9266103d629d89c481bf59a42ec40d98de20f6482a40cd897e52ac05240b9804e058a052c0e500ba038a007c1fd001e19643a08010801f0d3401b8239007e0ca429d805d01224fcc073805f0b96078402e86e5014a0c8c05c8095070e179441e800f200a033438e40a58b96036405985e5107a003c8028e150011024603683230121017607a805d0466029406f9343056605f41b240a5a68622ca02ec03d26860acc0529131236a016407c805d02f503e602c841528ba109207ac6590549019e18f8066800f001ca47405f800e017a001c007000503c600395e881d7001c35240e7800e19ca053c007014d03960038b5281c7001c19040db800e282206cc00711b9035e00388d4819f001c47240cd800e301a065c007161d031e0038924818b001c5e240c3800e2de2060c007185902f60038b5c8173) (ReplayFast.packedGroup 6 0x1c0028147001215cc3c386e7065a284c3308003106a2cec4078ad309a100361648196801701d41948b7b00662d8419681b51666003c9c9400980ea009c0098b60800b01d40028007013e02cc0008ba316d2144400680c116ed0016002819d00ea0004003809f000a023400480b30016025400680c100650036408814912c9002e0bc81b50c460d744b287cd107206242da856d064a2b9c57780c5017a530a002c0750002001c04f80b3024a002c5b6811101021444150800508ae412c5af400b813e0024060807501660034229839d001500360838033000a0a8453d400b80ea115c0058b5916ae06d44b94009828e0082003c147014e01d400c82c9001a001c00e8011001202cc29d92cf002a2d9c30d8511031a003a00aca810c462e4a006c01100320024000800d0a762e62006c001010218a400e400780ea000400480110032056400680b3059206d40038081002a29e2003c07500020024008801d00320564059862900520094a388b65000e2e62014c0750166004c05d4025803a0024000801100320564059800d054218a401280750a762d92012c1b5059200942dc845710660014403832920ba0192012d65316be2d6c52d803b00c500660048001028e029c059800d036a015406280230032419c5a0402380ea1352006c009028e00440008111029601d404a80a70166031401987870cc2000c08e8653009a175c9348037001a02fa010c501029500760b78075028e002408d8b6900022e8c00882c9014e02cc0da801590fe00b2008c075001200040a380a7018202cc0088095006603c40888941065200a40ae401195ea01d405981b502ee419c0aa4009813e01d40128011064602540048001002a05bc164802300520ca400e8021005a4ce448c802a805b03ac967402b9c2a017407c40298592019482b80c2804701d404a817d02e60ca401e8804802b01d418f80110646025400480c10066066c3738573128219a433389a1009e064c0114007802a02c4003402580ea0c8c04a80110a2200240a38097064e05b48a482c9004a05a4016801f01c900963278dad28ae17442c1838500560184941802500ee00e40849040802302ac03a8323012a0c7c05180f3005204b40168139016215ac008810d031500a618f853b01450026060832300ea000404a80df01b600cc0a385070102029c06a831f266e04ec40288070592206c419862901ba0234a7f808b02820c5438680bf00760022003c0eb017e061a002c1b50e0e4af2001c0050cd619b42fa87170cc2193435686af00060414060802f013e029400380a11e261a0c3d38029110e00740a681631f2617e42fb8eb11e2e3b8c0a780ef0e6900be0608e5b0c9a029432185dd0789001602080050cc6198401786190c9e1744a2b831d28ea4454057806f167a3a840f840418cc602dc30f80050cc63802017c323000b198c3308005019202dc32686ad08a6046403a809f012a049c02f40058cd6198c3368147014e00bc08d814b01c6047c28080c5028600cc04a9461063e001440280cf065200f640d80c2805f029c02480750182052c04a80330a0200bc01e804100fa4e6a020c61f022900f6024861f02450016002881112ca250407b819102920212017c61f025900a6330864d0d5e1ab42fa871706521c647c9867d025e014432181030079001e33086af0e2e01a40b58281000e221c38c8f92804f1444036402185be024a00ec2e10125005e01a86dd002d006626b8032802f0c9c074400f82be14e4075400b833e04da000c151018a002ca2b807100020f5c005814307a60334007947d0c2e15ec02b839d01ea375a007c09300e200041eb800b0286005c04180cd028e003c04d817f0042375cb0e82db00ae00ac02c83a8801f024c06682df06a2003c6eb856b030246447324017802e03ec066818101ea0004005814328ae00dc05f9191075a062a00bc09300e200041eb800b1bae0b7c02b94a301fa0404038800b00020f5c6eb80570c2e0612007c093019a0b7c6eb801701e9002e0498001028e002c25684b30172006409e80d1001e0b6404d400b805200041e980270d9e0dd400e83190cbe5174089800b005e024200ec0290002009c020861706ea27a400e803b00b60114021812a808b0334065404381260004013802913d20dd400e80410d9e134c021861707a60f5c06681750d7e1a8c0b740418002185cb0a402780c2051c01381f70bce0e4cb28806a805300040a3806702524a0c84384ad02260102000c001010605b2000c9e90002050c038802907ba014c03c8dd7009a024c066817f006e051c05f809b05b2011c0a3947d008a034a03cc09305be46349bf4047812601fc066814701c205fc07d81810136505c0c182d91cca054c09080470269014e000814300520f740269149006e051c38980bf092e014c4b58e1301a5014e4789355026900a6066909f081a063c029918b1b5a325a000c14300e201fc06680290002020c0b68037129a01e4056919a80f3024c041814705be015ca51809b022e210408095508003024c014807f019a000416f805702ae528c0418841030603fc23e8059a02205b2014c0cd01f6056a000c14300e200a4038919b0006051c041807902ae00040c18021013602fc642400180fe03340a380ff00b211f401b800080f3024c17081a08053000c0a386cf0da6))) (q (ReplayFast.packedGroup 4 0x2040cd81648013001c004800515020334040800b1506000c04f8075001200140668081018229ec53c80b30f0e0322005c009000a033404080c114f6056402580b3019203640074009801200440058013000e2e4c0ac8005016603340608b9916e600d40bd8965063a0ca40068b388027004c05440158d360012009c0750022001c5b28005019a03045cc8b730006042a005c00b00ea14040088005029601240a28b6516e6140c01f80b280170044005800715d9004600280750022004c06080c70012027c01a80b3032a0c945778ae700061e1a009c09f006a02cc32c80c1018e00240da8147029614040088073001e027400187ab0331004606380cd0c3e2e7a007c075001206d42808573297a25942da8807065220c48028df90cc2530405a949f001a021a005c3250013002406380048013046400381150c3e0472003c049000b002400280070a7604aa004c005002d001e00280070192002431481228013001403d400782e2001603a8005000e049c04c4005818201d40008007000a027c00480b30652002c0078095004606d4006400f8002001404f80b3000e00240058147001e046c08881190ae61e1c3738661000604742eb860f0756414c1c28dad0c520452007c001000a027c05980070012002c19481b5001a058404f80b30902) (q (ReplayFast.packedGroup 2 0xc9c073400b800a000c063810e800701d400480030016003404a8007028e000409180dd024e005409886590062008482e880700ea025405380c1025a023c019400d86460022005c0090646001c0018009064e03b2001c0750012026430f80090192049c0a38005019a020400180c1014e01d40048005019a) (ReplayFast.packedGroup 1 0x380090646007c00a800500ea0304019800b001a000404a8003001e19640638133027e006c06b400f818e000c0b3400d800600240ac80f9007e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37078 : (runProg 6 (evenMask 217) (s37078,get4 s37078 0) p37078).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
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
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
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
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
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
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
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
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h76 h78 h80 h84 h90 h91 h100 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37078 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3694,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z938 u27 27),(R (R Z4796 u76 76) u90 90),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1931,Z5625,Z1931,Z1931⟩,⟨Z2651,Z6889,Z2651,Z2651⟩⟩,⟨⟨(R Z164 u36 36),Z3939,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u71 Z1161 71),(R (R Z5082 u84 84) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2086 57),Z5817,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2855 117),(R Z7133 u28 28),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4260 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u91 Z1427 91),Z5237,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2242,Z6190,Z2242,Z2242⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7394,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z696 78),Z4571,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u65 Z1704 65),(R Z5392 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2425,Z6614,Z2425,Z2425⟩,⟨Z3443,Z7612,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3738,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u52 Z986 52),(R Z4854 u76 76),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1971,Z5646,Z1971,Z1971⟩,⟨(R u52 Z2671 52),(R Z6932 u80 80),(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4023 u76 76),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1200,(R Z5120 u84 84),Z1200,Z1200⟩,⟨Z2151,Z5856,Z2151,Z2151⟩,⟨Z2888,(R Z7198 u80 80),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z431 65),(R Z4306 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5300,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2271,(R Z6322 u80 80),Z2271,Z2271⟩,⟨Z3255,(R Z7468 u80 80),Z3255,Z3255⟩⟩,⟨⟨(R u7 Z725 7),Z4631,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1753 100),(R Z5415 u90 90),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2450,Z6713,Z2450,Z2450⟩,⟨Z3506,Z7668,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3778,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1076,(R Z4875 u76 76),Z1076,Z1076⟩,⟨(R u71 Z2010 71),Z5758,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u117 Z2764 117),Z7016,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4152 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1233 u84 84),(R Z5160 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2187,Z5994,Z2187,Z2187⟩,⟨(R u121 Z2949 121),Z7244,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u91 Z531 91),Z4403,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1585 91),(R Z5339 u90 90),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2323,Z6398,Z2323,Z2323⟩,⟨Z3341,Z7518,Z3341,Z3341⟩⟩,⟨⟨(R Z784 u14 14),Z4702,(R Z784 u14 14),(R Z784 u14 14)⟩,⟨(R u100 Z1799 100),Z5551,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2501 u128 128),Z6759,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3608,(R Z7744 u28 28),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1124 u94 94),(R Z4903 u76 76),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u100 Z2057 100),Z5791,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2825,(R Z7077 u80 80),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z332 71),Z4199,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1373 91),(R Z5194 u90 90),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2223,Z6074,Z2223,Z2223⟩,⟨(R u57 Z3020 57),(R Z7322 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z620 u14 14),Z4446,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5373 u90 90),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u126 Z2386 126),Z6518,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3386,(R Z7568 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z864,(R (R Z4766 u76 76) u84 84),Z864,Z864⟩,⟨(R (R u100 Z1869 100) u116 116),Z5603,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨Z2560,Z6811,Z2560,Z2560⟩,⟨Z3645,Z7802,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3710,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z943 u27 27),(R Z4819 u76 76),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1951,Z5631,Z1951,Z1951⟩,⟨Z2657,Z6893,Z2657,Z2657⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z3979 u76 76) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1169 71),(R (R Z5087 u84 84) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2112 121),Z5825,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2859,Z7155,Z2859,Z2859⟩⟩,⟨⟨Z387,(R Z4278 u90 90),Z387,Z387⟩,⟨Z1461,Z5241,Z1461,Z1461⟩,⟨Z2248,Z6218,Z2248,Z2248⟩,⟨(R Z3120 u128 128),(R Z7404 u80 80),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4586,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R Z1734 u36 36),(R Z5397 u90 90),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2429,Z6634,Z2429,Z2429⟩,⟨Z3449,Z7618,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3753,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1044,(R Z4861 u76 76),Z1044,Z1044⟩,⟨Z1977,Z5708,Z1977,Z1977⟩,⟨(R u52 Z2679 52),Z6955,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4031 u76 76),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1207,(R Z5126 u84 84),Z1207,Z1207⟩,⟨(R (R Z2161 u46 46) u58 58),Z5866,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2914,Z7210,Z2914,Z2914⟩⟩,⟨⟨(R Z461 u14 14),(R Z4311 u90 90),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1553,Z5306,Z1553,Z1553⟩,⟨(R u100 Z2279 100),(R Z6338 u80 80),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7483 u80 80),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z748 71),Z4644,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1763,Z5511,Z1763,Z1763⟩,⟨Z2454,Z6735,Z2454,Z2454⟩,⟨Z3522,Z7678,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3799,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u30 Z1084 30),(R Z4883 u76 76),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u71 Z2018 71),Z5771,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7031,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4166 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5167 u84 84),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2196,Z6010,Z2196,Z2196⟩,⟨(R u121 Z2955 121),Z7272,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z547,Z4415,Z547,Z547⟩,⟨(R u91 Z1590 91),(R Z5344 u90 90),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2332,Z6430,Z2332,Z2332⟩,⟨Z3355,Z7533,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z823 1),Z4730,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1846 100),Z5564,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z6780 u80 80),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3612,(R Z7751 u28 28),Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3861,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1129,(R Z5065 u84 84),Z1129,Z1129⟩,⟨(R u100 Z2067 100),Z5799,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2834,Z7084,Z2834,Z2834⟩⟩,⟨⟨(R u7 Z336 7),Z4215,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 Z1378 91),(R Z5200 u90 90),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2228,Z6090,Z2228,Z2228⟩,⟨(R u57 Z3032 57),Z7339,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u78 Z626 78),Z4459,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1659,(R Z5379 u90 90),Z1659,Z1659⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6542 u28 28),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3413,Z7584,Z3413,Z3413⟩⟩,⟨⟨Z882,(R Z4774 u76 76),Z882,Z882⟩,⟨Z1893,Z5609,Z1893,Z1893⟩,⟨Z2605,(R Z6844 u28 28),Z2605,Z2605⟩,⟨Z3661,Z7820,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3722,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z971,(R Z4830 u76 76),Z971,Z971⟩,⟨Z1955,Z5636,Z1955,Z1955⟩,⟨(R Z2661 u116 116),Z6897,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3995 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5109 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2121 121),Z5840,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2864 117),Z7167,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4288 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1490,Z5246,Z1490,Z1490⟩,⟨Z2255,Z6258,Z2255,Z2255⟩,⟨(R u126 Z3205 126),(R Z7410 u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4599,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1740 100),(R Z5402 u90 90),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2434,Z6654,Z2434,Z2434⟩,⟨Z3472,Z7629,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3758,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1051,(R Z4866 u76 76),Z1051,Z1051⟩,⟨(R u7 Z1987 7),Z5723,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u52 (R Z2690 u36 36) 52),Z6977,(R u52 (R Z2690 u36 36) 52),(R u52 (R Z2690 u36 36) 52)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4046 u76 76),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1222,(R Z5148 u84 84),Z1222,Z1222⟩,⟨Z2171,Z5954,Z2171,Z2171⟩,⟨(R Z2928 u128 128),Z7220,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4382,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1574 u27 27),(R Z5330 u90 90),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2291 u76 76),(R Z6362 u28 28),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3318,Z7492,Z3318,Z3318⟩⟩,⟨⟨Z765,Z4662,Z765,Z765⟩,⟨(R Z1787 u36 36),Z5515,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2472,Z6743,Z2472,Z2472⟩,⟨Z3547,Z7712,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3822,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1105,(R Z4888 u76 76),Z1105,Z1105⟩,⟨(R u71 Z2023 71),Z5776,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7043 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4179 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1280 121),(R Z5178 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2210,Z6038,Z2210,Z2210⟩,⟨(R u121 Z2962 121),Z7278,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z553,Z4425,Z553,Z553⟩,⟨(R u91 Z1597 91),(R Z5349 u90 90),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2342 u125 125),Z6466,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3373,Z7546,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4755 u76 76) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1853 100),Z5574,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6788 u80 80),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3620,(R Z7759 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3868,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5071 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2071,Z5805,Z2071,Z2071⟩,⟨(R Z2847 u53 53),Z7096,(R Z2847 u53 53),(R Z2847 u53 53)⟩⟩,⟨⟨(R u7 Z340 7),Z4230,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u91 Z1385 91),(R Z5205 u90 90),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2234,Z6126,Z2234,Z2234⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7365,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4468,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u65 Z1689 65),(R Z5383 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2404,(R Z6558 u28 28),Z2404,Z2404⟩,⟨Z3422,(R Z7591 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4785 u76 76) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u117 Z1900 117),Z5614,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2611,Z6870,Z2611,Z2611⟩,⟨Z3671,Z7827,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3732,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u52 Z977 52),(R Z4836 u76 76),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1962,Z5641,Z1962,Z1962⟩,⟨Z2665,Z6912,Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4010 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1191,(R Z5114 u84 84),Z1191,Z1191⟩,⟨(R u121 Z2128 121),Z5850,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2876,(R (R Z7192 u28 28) u80 80),Z2876,Z2876⟩⟩,⟨⟨(R u65 Z424 65),(R Z4295 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5289,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2267 u36 36),(R Z6306 u80 80),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3231,(R Z7418 u80 80),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z719 7),Z4614,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1749 100),(R Z5407 u90 90),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2444,Z6674,Z2444,Z2444⟩,⟨Z3500,(R Z7647 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1058 117),(R Z4870 u76 76),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1995 7),Z5750,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u117 Z2755 117),(R Z6994 u28 28),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4134 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1229 u84 84),(R Z5154 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2180,Z5974,Z2180,Z2180⟩,⟨(R u57 Z2945 57),Z7231,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z514 u27 27),Z4391,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1581,(R Z5334 u90 90),Z1581,Z1581⟩,⟨(R (R Z2318 u46 46) u61 61),Z6378,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3323,Z7500,Z3323,Z3323⟩⟩,⟨⟨(R Z780 u14 14),Z4670,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1791,Z5540,Z1791,Z1791⟩,⟨(R (R Z2480 u46 46) u64 64),Z6750,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3564,Z7727,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1115,(R Z4895 u76 76),Z1115,Z1115⟩,⟨(R Z2052 u36 36),Z5786,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 Z2813 126),(R Z7068 u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4190 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u91 Z1368 91),(R Z5184 u84 84),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2217,Z6054,Z2217,Z2217⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7286,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z561,Z4436,Z561,Z561⟩,⟨Z1614,(R Z5364 u90 90),Z1614,Z1614⟩,⟨(R u126 Z2377 126),Z6502,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3380,Z7553,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4761 u76 76) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1862 100),Z5584,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u121 Z2547 121),Z6795,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3637,Z7776,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z155,Z3882,Z155,Z155⟩,⟨(R u7 Z1146 7),(R (R Z5078 u84 84) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2075 100),Z5810,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R Z2851 u53 53),Z7124,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u7 Z344 7),Z4247,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1390 91),Z5227,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2238,Z6158,Z2238,Z2238⟩,⟨(R u121 Z3058 121),Z7378,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z651,Z4562,Z651,Z651⟩,⟨(R u65 Z1698 65),(R Z5388 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2412,Z6586,Z2412,Z2412⟩,⟨Z3428,(R Z7596 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z4790 u76 76) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1919,Z5620,Z1919,Z1919⟩,⟨(R u52 Z2620 52),Z6885,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3689,Z7834,Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3696,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z940,(R (R Z4797 u76 76) u90 90),Z940,Z940⟩,⟨Z1937,Z5626,Z1937,Z1937⟩,⟨Z2652,Z6890,Z2652,Z2652⟩⟩,⟨⟨(R Z165 u36 36),Z3955,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u71 Z1163 71),(R (R Z5083 u84 84) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2089 57),Z5818,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2856,(R Z7134 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R u71 Z367 71),(R Z4262 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5238,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2243,(R Z6194 u28 28),Z2243,Z2243⟩,⟨Z3107,(R Z7398 u80 80),Z3107,Z3107⟩⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),Z4582,(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨Z1706,(R Z5394 u90 90),Z1706,Z1706⟩,⟨Z2426,Z6618,Z2426,Z2426⟩,⟨Z3445,Z7613,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3739,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u52 Z989 52),(R Z4856 u76 76),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1974,Z5650,Z1974,Z1974⟩,⟨(R u52 Z2673 52),(R Z6934 u80 80),(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨Z270,(R Z4026 u76 76),Z270,Z270⟩,⟨Z1203,(R Z5121 u84 84),Z1203,Z1203⟩,⟨(R (R Z2157 u46 46) u58 58),Z5860,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u52 Z2897 52),(R Z7199 u80 80),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨Z436,(R Z4307 u90 90),Z436,Z436⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5301,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u100 Z2273 100),(R Z6326 u80 80),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3257,(R Z7471 u80 80),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z742 71),Z4638,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1754 100),(R Z5416 u90 90),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2451,Z6731,Z2451,Z2451⟩,⟨Z3517,Z7669,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3780,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1077,(R Z4876 u76 76),Z1077,Z1077⟩,⟨(R u71 Z2012 71),Z5759,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7018,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4154 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1234 u84 84),(R Z5163 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2188,Z5998,Z2188,Z2188⟩,⟨(R u121 Z2951 121),(R Z7253 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u91 Z535 91),Z4410,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1586 91),(R Z5341 u90 90),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2325,Z6406,Z2325,Z2325⟩,⟨Z3351,(R Z7524 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z811,Z4703,Z811,Z811⟩,⟨Z1805,Z5554,Z1805,Z1805⟩,⟨(R (R Z2503 u80 80) u128 128),Z6760,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3609,(R Z7745 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z87,Z3858,Z87,Z87⟩,⟨(R Z1126 u94 94),(R (R Z5057 u84 84) u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2058,Z5794,Z2058,Z2058⟩,⟨Z2830,(R Z7078 u80 80),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z333 71),Z4200,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u91 Z1375 91),(R Z5195 u90 90),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2224,Z6078,Z2224,Z2224⟩,⟨(R u57 Z3021 57),Z7325,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z621 u14 14),Z4450,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5375 u90 90),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u126 Z2388 126),Z6522,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3388,Z7573,Z3388,Z3388⟩⟩,⟨⟨Z875,(R (R Z4767 u76 76) u84 84),Z875,Z875⟩,⟨(R (R u100 Z1870 100) u116 116),Z5606,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R u52 Z2576 52),Z6817,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3647,Z7803,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3713,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z958 91),(R Z4821 u76 76),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1952,Z5632,Z1952,Z1952⟩,⟨Z2658,Z6894,Z2658,Z2658⟩⟩,⟨⟨Z194,(R Z3983 u76 76),Z194,Z194⟩,⟨(R u71 Z1171 71),(R Z5102 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2115 121),Z5827,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2860,Z7157,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z389 1),(R Z4282 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1484,Z5242,Z1484,Z1484⟩,⟨Z2249,Z6238,Z2249,Z2249⟩,⟨(R Z3121 u116 116),(R Z7405 u80 80),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),Z4590,(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨(R Z1735 u36 36),(R Z5398 u90 90),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2430,Z6638,Z2430,Z2430⟩,⟨Z3469,Z7619,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3754,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1046 u53 53),(R Z4862 u76 76),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1981 7),Z5710,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u52 Z2681 52),Z6958,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4038 u76 76),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1210,(R Z5142 u84 84),Z1210,Z1210⟩,⟨(R (R Z2162 u46 46) u58 58),Z5867,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z2920,Z7211,Z2920,Z2920⟩⟩,⟨⟨(R Z462 u14 14),Z4370,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1555,Z5310,Z1555,Z1555⟩,⟨Z2280,Z6350,Z2280,Z2280⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7485 u80 80),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z749 71),Z4646,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1765,Z5512,Z1765,Z1765⟩,⟨Z2459,Z6737,Z2459,Z2459⟩,⟨Z3524,Z7684,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3800,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1088,(R Z4884 u76 76),Z1088,Z1088⟩,⟨(R u71 Z2019 71),Z5772,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7038 u80 80),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4170 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5172 u84 84),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2198,Z6014,Z2198,Z2198⟩,⟨(R u121 Z2956 121),Z7273,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z548,Z4416,Z548,Z548⟩,⟨(R u91 Z1591 91),(R Z5345 u90 90),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2334,Z6434,Z2334,Z2334⟩,⟨Z3357,Z7534,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4751 u76 76) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1848 100),Z5565,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u57 Z2509 57),(R Z6782 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3613,(R Z7753 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3863,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5066 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2068 100),Z5800,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2842,(R Z7085 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z337 7),Z4218,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 Z1379 91),(R Z5201 u90 90),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2230,Z6102,Z2230,Z2230⟩,⟨(R u121 Z3045 121),Z7340,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u78 Z628 78),Z4462,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u1 Z1663 1),(R Z5380 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6546 u28 28),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3415,(R Z7588 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z887,(R Z4777 u76 76),Z887,Z887⟩,⟨(R Z1894 u53 53),Z5610,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R Z2607 u116 116),(R Z6845 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3663,Z7822,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3725,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z973,(R Z4831 u76 76),Z973,Z973⟩,⟨Z1957,Z5637,Z1957,Z1957⟩,⟨(R Z2662 u116 116),Z6898,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3997 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1182,(R Z5110 u84 84),Z1182,Z1182⟩,⟨(R u121 Z2123 121),Z5841,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2865 117),Z7169,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4290 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5270,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2258,Z6262,Z2258,Z2258⟩,⟨(R u126 Z3207 126),(R Z7412 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4602,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1741 100),(R Z5403 u90 90),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2437,Z6658,Z2437,Z2437⟩,⟨Z3475,Z7631,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1053 117),(R Z4867 u76 76),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1990 7),Z5736,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u52 (R Z2691 u36 36) 52),Z6978,(R u52 (R Z2691 u36 36) 52),(R u52 (R Z2691 u36 36) 52)⟩⟩,⟨⟨Z296,(R Z4122 u84 84),Z296,Z296⟩,⟨Z1223,(R Z5150 u84 84),Z1223,Z1223⟩,⟨Z2173,Z5958,Z2173,Z2173⟩,⟨(R (R Z2929 u116 116) u128 128),Z7222,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z493,Z4383,Z493,Z493⟩,⟨(R Z1578 u27 27),(R Z5331 u90 90),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2295,Z6366,Z2295,Z2295⟩,⟨Z3319,Z7495,Z3319,Z3319⟩⟩,⟨⟨Z776,Z4665,Z776,Z776⟩,⟨(R Z1788 u36 36),Z5518,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6744,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3548,Z7714,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1108,(R Z4889 u76 76),Z1108,Z1108⟩,⟨Z2030,Z5777,Z2030,Z2030⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7048,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4182 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1296,(R Z5180 u84 84),Z1296,Z1296⟩,⟨Z2212,(R Z6042 u80 80),Z2212,Z2212⟩,⟨(R u121 Z2963 121),Z7279,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z555,Z4427,Z555,Z555⟩,⟨(R u91 Z1598 91),(R Z5350 u90 90),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2344 u125 125),Z6478,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3375,Z7548,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4758 u76 76) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1855 100),Z5575,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u121 Z2541 121),(R Z6789 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3632,(R Z7762 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3875,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5072 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2072,Z5806,Z2072,Z2072⟩,⟨(R Z2848 u53 53),(R Z7097 u28 28),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u7 Z341 7),Z4231,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u91 Z1386 91),(R Z5206 u90 90),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2235,(R Z6130 u28 28),Z2235,Z2235⟩,⟨(R u121 Z3055 121),Z7372,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4535,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u65 Z1692 65),(R Z5384 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2407,(R Z6566 u28 28),Z2407,Z2407⟩,⟨Z3424,(R Z7592 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z4786 u76 76) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u117 Z1905 117),Z5617,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2612 u116 116),Z6878,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3672,Z7829,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u52 Z980 52),(R Z4850 u76 76),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1963,Z5642,Z1963,Z1963⟩,⟨(R u52 Z2667 52),Z6913,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4014 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1193,(R Z5117 u84 84),Z1193,Z1193⟩,⟨Z2131,Z5852,Z2131,Z2131⟩,⟨Z2878,(R Z7193 u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z427 65),(R Z4302 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1499 u125 125),Z5292,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2268 u36 36),(R (R Z6310 u28 28) u80 80),(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7440 u80 80),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),Z4618,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1750 100),(R Z5409 u90 90),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2446,Z6686,Z2446,Z2446⟩,⟨Z3501,(R Z7648 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z35,Z3763,Z35,Z35⟩,⟨(R u117 Z1064 117),(R Z4871 u76 76),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1996 7),Z5752,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u117 Z2757 117),(R Z6997 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4136 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1230 u84 84),(R Z5155 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2183,Z5978,Z2183,Z2183⟩,⟨(R u57 Z2946 57),Z7233,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z515,Z4394,Z515,Z515⟩,⟨Z1582,(R Z5335 u90 90),Z1582,Z1582⟩,⟨(R (R Z2319 u46 46) u61 61),Z6382,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3326,Z7507,Z3326,Z3326⟩⟩,⟨⟨(R Z781 u14 14),Z4675,(R Z781 u14 14),(R Z781 u14 14)⟩,⟨(R u100 Z1793 100),Z5544,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2481,Z6751,Z2481,Z2481⟩,⟨Z3568,Z7729,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3833,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1118,(R Z4896 u76 76),Z1118,Z1118⟩,⟨(R Z2053 u36 36),Z5788,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u126 Z2815 126),(R Z7069 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4191 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u91 Z1369 91),(R Z5185 u84 84),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2219,Z6058,Z2219,Z2219⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7287,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z564,Z4438,Z564,Z564⟩,⟨(R u30 Z1620 30),(R Z5367 u90 90),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u126 Z2380 126),Z6506,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3382,Z7556,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4762 u76 76) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R u100 Z1865 100) u116 116),Z5586,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R u121 Z2548 121),(R Z6796 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3641,Z7777,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z158,Z3883,Z158,Z158⟩,⟨(R u7 Z1148 7),(R (R Z5079 u84 84) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2076,Z5814,Z2076,Z2076⟩,⟨(R u117 Z2852 117),(R Z7129 u28 28),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u71 Z361 71),Z4251,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1391 91),Z5228,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2239,(R Z6174 u80 80),Z2239,Z2239⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7384,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4566,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1700 65),(R Z5389 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2413,Z6590,Z2413,Z2413⟩,⟨Z3430,Z7598,Z3430,Z3430⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z4792 u76 76) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1924,Z5622,Z1924,Z1924⟩,⟨(R u52 Z2623 52),(R Z6886 u80 80),(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3690,Z7837,Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3707,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z941 u27 27),(R (R Z4798 u76 76) u90 90),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5629,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2655,(R Z6891 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R Z166 u36 36),Z3967,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u71 Z1165 71),(R (R Z5085 u84 84) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2095 57),Z5821,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2857,(R Z7136 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z370 71),(R Z4263 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1447,Z5239,Z1447,Z1447⟩,⟨Z2245,Z6202,Z2245,Z2245⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7400 u80 80),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),Z4583,(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨Z1712,(R Z5395 u90 90),Z1712,Z1712⟩,⟨Z2427,Z6626,Z2427,Z2427⟩,⟨Z3446,Z7615,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3750,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1025,(R Z4857 u76 76),Z1025,Z1025⟩,⟨Z1975,Z5651,Z1975,Z1975⟩,⟨(R u52 Z2675 52),Z6946,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R Z271 u14 14),(R Z4027 u76 76),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1205,(R Z5122 u84 84),Z1205,Z1205⟩,⟨(R (R Z2159 u46 46) u58 58),Z5861,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2907,(R Z7201 u80 80),Z2907,Z2907⟩⟩,⟨⟨Z440,(R Z4308 u90 90),Z440,Z440⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5304,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2274,(R Z6330 u80 80),Z2274,Z2274⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7473 u80 80),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z745 71),Z4640,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1755,(R Z5417 u90 90),Z1755,Z1755⟩,⟨Z2452,(R Z6733 u80 80),Z2452,Z2452⟩,⟨Z3519,Z7672,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3782,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1079,(R Z4880 u76 76),Z1079,Z1079⟩,⟨(R u71 Z2013 71),Z5768,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7021,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4161 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1235,(R Z5164 u84 84),Z1235,Z1235⟩,⟨Z2189,Z6002,Z2189,Z2189⟩,⟨(R u121 Z2952 121),(R Z7254 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u91 Z538 91),Z4411,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1588,(R Z5342 u90 90),Z1588,Z1588⟩,⟨Z2326,(R Z6410 u28 28),Z2326,Z2326⟩,⟨Z3352,(R Z7527 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z814 1),Z4707,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1817,Z5557,Z1817,Z1817⟩,⟨(R (R Z2504 u80 80) u128 128),Z6761,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3610,(R Z7748 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z88,Z3859,Z88,Z88⟩,⟨(R Z1127 u94 94),(R Z5059 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u100 Z2061 100),Z5796,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2832,(R Z7079 u80 80),Z2832,Z2832⟩⟩,⟨⟨Z334,Z4203,Z334,Z334⟩,⟨(R u91 Z1376 91),(R Z5198 u90 90),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2225,Z6082,Z2225,Z2225⟩,⟨(R u57 Z3029 57),Z7327,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z623 u14 14),Z4451,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5376 u90 90),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6534 u28 28),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3390,(R Z7578 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z877,(R (R Z4768 u76 76) u90 90),Z877,Z877⟩,⟨Z1871,Z5607,Z1871,Z1871⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6829 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3649,Z7818,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3716,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z961 91),(R Z4824 u76 76),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1953,Z5633,Z1953,Z1953⟩,⟨Z2659,Z6895,Z2659,Z2659⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z3986 u76 76) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5105 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2117 121),Z5837,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u117 Z2862 117),Z7158,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4284 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1485,Z5244,Z1485,Z1485⟩,⟨Z2252,Z6250,Z2252,Z2252⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7406 u80 80),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z705,Z4593,Z705,Z705⟩,⟨(R Z1736 u36 36),(R Z5400 u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2431,Z6642,Z2431,Z2431⟩,⟨Z3470,Z7623,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1047 u53 53),(R Z4863 u76 76),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u7 Z1984 7),Z5715,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u52 Z2684 52),(R Z6961 u28 28),(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4042 u76 76),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1212,(R Z5143 u84 84),Z1212,Z1212⟩,⟨Z2164,Z5868,Z2164,Z2164⟩,⟨(R (R Z2925 u116 116) u128 128),Z7216,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u78 Z473 78),Z4371,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1557,(R Z5327 u90 90),Z1557,Z1557⟩,⟨(R u100 Z2282 100),Z6354,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R Z3263 u125 125),Z7490,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u71 Z751 71),Z4654,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1779,Z5513,Z1779,Z1779⟩,⟨Z2461,(R Z6738 u28 28),Z2461,Z2461⟩,⟨Z3545,(R Z7690 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3818,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u30 Z1090 30),(R Z4886 u76 76),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u71 Z2021 71),Z5773,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7040,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4171 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5173 u84 84),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2204,Z6018,Z2204,Z2204⟩,⟨(R u121 Z2957 121),Z7275,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z550,Z4418,Z550,Z550⟩,⟨(R u91 Z1592 91),(R Z5346 u90 90),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2336,Z6450,Z2336,Z2336⟩,⟨Z3359,Z7536,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1849 100),Z5570,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u57 Z2522 57),(R (R Z6783 u28 28) u80 80),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3618,(R Z7754 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3864,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5067 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2069 100),Z5802,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2843,Z7086,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z338 7),Z4223,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1381 91),(R Z5202 u90 90),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2232,(R Z6110 u80 80),Z2232,Z2232⟩,⟨(R u121 Z3046 121),(R Z7358 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u78 Z629 78),Z4463,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u1 Z1666 1),(R Z5381 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2401,(R Z6550 u28 28),Z2401,Z2401⟩,⟨Z3417,(R Z7589 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z897,(R Z4778 u76 76),Z897,Z897⟩,⟨(R Z1895 u53 53),Z5611,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R Z2608 u116 116),Z6866,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3665,Z7823,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3727,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u52 Z974 52),(R Z4832 u76 76),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1959,Z5638,Z1959,Z1959⟩,⟨(R Z2663 u116 116),Z6900,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3998 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1184,(R Z5112 u84 84),Z1184,Z1184⟩,⟨(R u121 Z2125 121),Z5842,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2866 117),(R Z7189 u80 80),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4291 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5275,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2261,Z6278,Z2261,Z2261⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R Z7413 u28 28) u80 80),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),Z4603,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1743,(R Z5405 u90 90),Z1743,Z1743⟩,⟨Z2438,Z6662,Z2438,Z2438⟩,⟨Z3491,Z7639,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1054,(R Z4868 u76 76),Z1054,Z1054⟩,⟨(R u7 Z1992 7),Z5741,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u52 (R Z2692 u36 36) 52),Z6979,(R u52 (R Z2692 u36 36) 52),(R u52 (R Z2692 u36 36) 52)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4126 u84 84) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1224,(R Z5151 u84 84),Z1224,Z1224⟩,⟨Z2175,Z5962,Z2175,Z2175⟩,⟨(R (R Z2930 u116 116) u128 128),Z7223,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z497,Z4386,Z497,Z497⟩,⟨(R Z1579 u27 27),(R Z5332 u90 90),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2310,Z6370,Z2310,Z2310⟩,⟨Z3320,Z7496,Z3320,Z3320⟩⟩,⟨⟨Z777,Z4666,Z777,Z777⟩,⟨(R Z1789 u36 36),Z5519,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6745,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3550,Z7717,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3824,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1112,(R Z4891 u76 76),Z1112,Z1112⟩,⟨Z2038,Z5780,Z2038,Z2038⟩,⟨(R u126 Z2809 126),Z7049,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4186 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u30 Z1305 30),(R Z5181 u84 84),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2213,Z6046,Z2213,Z2213⟩,⟨(R (R u121 Z2964 121) u125 125),Z7280,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z557,Z4430,Z557,Z557⟩,⟨Z1603,(R Z5351 u90 90),Z1603,Z1603⟩,⟨(R Z2345 u125 125),(R Z6494 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3376,Z7549,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4759 u76 76) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1857 100),Z5579,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u121 Z2542 121),(R Z6790 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3633,(R Z7763 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3880,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5074 u84 84) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2073 100),Z5808,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R Z2849 u53 53),Z7102,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u7 Z342 7),Z4235,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 Z1388 91),(R Z5207 u90 90),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2236,Z6150,Z2236,Z2236⟩,⟨(R u121 Z3056 121),Z7373,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z641,Z4551,Z641,Z641⟩,⟨(R u65 Z1694 65),(R Z5385 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2409,Z6570,Z2409,Z2409⟩,⟨Z3425,(R Z7593 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4788 u76 76) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1908,Z5618,Z1908,Z1908⟩,⟨Z2613,Z6882,Z2613,Z2613⟩,⟨Z3674,Z7831,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z982,(R Z4852 u76 76),Z982,Z982⟩,⟨Z1966,Z5644,Z1966,Z1966⟩,⟨(R u52 Z2668 52),Z6920,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z247,(R Z4018 u76 76),Z247,Z247⟩,⟨Z1195,(R Z5118 u84 84),Z1195,Z1195⟩,⟨Z2136,Z5854,Z2136,Z2136⟩,⟨(R u52 Z2884 52),(R Z7195 u80 80),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4303 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5296,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2269,(R Z6314 u80 80),Z2269,Z2269⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7449 u28 28) u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),Z4619,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1751 100),(R Z5410 u90 90),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2448,Z6690,Z2448,Z2448⟩,⟨Z3503,Z7663,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3775,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u117 Z1067 117),(R Z4873 u76 76),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1997 7),Z5754,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u117 Z2758 117),Z7005,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4138 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1231 u84 84),(R Z5158 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2185,Z5986,Z2185,Z2185⟩,⟨(R u57 Z2947 57),Z7234,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z518 u27 27),Z4398,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1583,(R Z5337 u90 90),Z1583,Z1583⟩,⟨(R (R Z2320 u46 46) u61 61),Z6386,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3328,Z7508,Z3328,Z3328⟩⟩,⟨⟨(R Z782 u14 14),Z4687,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u100 Z1794 100),Z5548,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2482,Z6753,Z2482,Z2482⟩,⟨Z3569,(R Z7737 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3835,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1121,(R Z4901 u76 76),Z1121,Z1121⟩,⟨(R Z2055 u36 36),Z5789,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u126 Z2816 126),(R Z7071 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4192 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 Z1370 91),(R Z5186 u84 84),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2220,(R Z6062 u28 28),Z2220,Z2220⟩,⟨Z3018,Z7289,Z3018,Z3018⟩⟩,⟨⟨(R Z572 u28 28),Z4439,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5371 u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 Z2382 126),Z6510,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3384,Z7560,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4763 u76 76) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R u100 Z1867 100) u116 116),Z5599,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6807,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3642,Z7787,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z162,Z3885,Z162,Z162⟩,⟨(R u7 Z1149 7),(R (R Z5080 u84 84) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2080,Z5815,Z2080,Z2080⟩,⟨(R u117 Z2853 117),(R Z7130 u28 28),(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4258 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1392 91),Z5233,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2240,Z6178,Z2240,Z2240⟩,⟨(R u121 (R u91 Z3060 91) 121),Z7388,(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩,⟨⟨(R u78 Z685 78),Z4568,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u65 Z1701 65),(R Z5390 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2418,Z6602,Z2418,Z2418⟩,⟨Z3437,Z7600,Z3437,Z3437⟩⟩,⟨⟨Z921,(R (R Z4793 u76 76) u90 90),Z921,Z921⟩,⟨Z1925,Z5623,Z1925,Z1925⟩,⟨Z2625,Z6887,Z2625,Z2625⟩,⟨Z3691,Z7839,Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3708,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z942 u27 27),(R Z4813 u76 76),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5630,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2656,Z6892,Z2656,Z2656⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z3978 u76 76) u84 84),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u71 Z1167 71),(R (R Z5086 u84 84) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2099 57),Z5823,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2858,Z7152,Z2858,Z2858⟩⟩,⟨⟨(R Z386 u80 80),(R Z4274 u90 90),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u30 Z1450 30),Z5240,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2246,Z6214,Z2246,Z2246⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7402 u80 80),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),Z4584,(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨Z1729,(R Z5396 u90 90),Z1729,Z1729⟩,⟨Z2428,Z6630,Z2428,Z2428⟩,⟨Z3447,Z7617,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3752,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1028,(R Z4859 u76 76),Z1028,Z1028⟩,⟨Z1976,Z5652,Z1976,Z1976⟩,⟨(R u52 Z2677 52),Z6950,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u78 Z284 78),(R Z4030 u76 76),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1206,(R Z5124 u84 84),Z1206,Z1206⟩,⟨(R Z2160 u58 58),Z5862,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z2908,Z7208,Z2908,Z2908⟩⟩,⟨⟨Z456,(R Z4310 u90 90),Z456,Z456⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5305,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u100 Z2276 100),(R Z6334 u80 80),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7475 u80 80),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z746 71),Z4643,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1758,Z5510,Z1758,Z1758⟩,⟨Z2453,Z6734,Z2453,Z2453⟩,⟨Z3521,Z7674,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3795,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1082,(R Z4882 u76 76),Z1082,Z1082⟩,⟨(R u71 Z2016 71),Z5769,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7023,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4162 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1242 57),(R Z5166 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2194,Z6006,Z2194,Z2194⟩,⟨(R u121 Z2953 121),Z7267,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z541 u76 76),Z4414,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1589,(R Z5343 u90 90),Z1589,Z1589⟩,⟨Z2330,Z6418,Z2330,Z2330⟩,⟨Z3353,Z7532,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z817 1),Z4722,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1845 100),Z5563,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z6779 u80 80),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3611,(R Z7749 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3860,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5060 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u100 Z2062 100),Z5797,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2833,Z7082,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z335 7),Z4211,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u91 Z1377 91),(R Z5199 u90 90),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2226,Z6086,Z2226,Z2226⟩,⟨(R u57 Z3030 57),Z7338,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z625,Z4458,Z625,Z625⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5377 u90 90),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u126 Z2391 126),(R Z6538 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3412,Z7581,Z3412,Z3412⟩⟩,⟨⟨Z879,(R Z4771 u76 76),Z879,Z879⟩,⟨Z1873,Z5608,Z1873,Z1873⟩,⟨Z2596,Z6832,Z2596,Z2596⟩,⟨Z3651,Z7819,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3719,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z966 u84 84),(R Z4829 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1954,Z5635,Z1954,Z1954⟩,⟨(R Z2660 u116 116),Z6896,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3994 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5107 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2119 121),Z5838,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u117 Z2863 117),Z7159,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4286 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1487,Z5245,Z1487,Z1487⟩,⟨Z2254,(R Z6254 u28 28),Z2254,Z2254⟩,⟨(R u126 Z3204 126),(R Z7408 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4594,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1738 u36 36),(R Z5401 u90 90),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2433,Z6650,Z2433,Z2433⟩,⟨Z3471,Z7627,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3757,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1049 u53 53),(R Z4865 u76 76),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1986 7),Z5718,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u52 (R Z2689 u36 36) 52),Z6976,(R u52 (R Z2689 u36 36) 52),(R u52 (R Z2689 u36 36) 52)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4043 u76 76),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1217,(R Z5146 u84 84),Z1217,Z1217⟩,⟨Z2166,Z5872,Z2166,Z2166⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7217 u28 28),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u78 Z484 78),Z4379,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1563,(R Z5329 u90 90),Z1563,Z1563⟩,⟨(R u100 Z2285 100),Z6358,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3317,(R Z7491 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R Z754 u80 80),Z4655,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1782,Z5514,Z1782,Z1782⟩,⟨Z2463,Z6741,Z2463,Z2463⟩,⟨Z3546,(R Z7693 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3821,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1103,(R Z4887 u76 76),Z1103,Z1103⟩,⟨(R u71 Z2022 71),Z5774,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7042,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4177 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1279 121),(R Z5176 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2207,Z6030,Z2207,Z2207⟩,⟨(R u121 Z2961 121),Z7277,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z551,Z4419,Z551,Z551⟩,⟨Z1595,(R Z5347 u90 90),Z1595,Z1595⟩,⟨Z2339,(R Z6454 u28 28),Z2339,Z2339⟩,⟨Z3372,Z7538,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4754 u76 76) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1851 100),Z5572,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u121 Z2535 121),(R Z6786 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3619,(R Z7755 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3866,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5070 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2070,Z5804,Z2070,Z2070⟩,⟨(R Z2846 u53 53),Z7089,(R Z2846 u53 53),(R Z2846 u53 53)⟩⟩,⟨⟨(R u7 Z339 7),Z4227,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u91 Z1384 91),(R Z5203 u90 90),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2233,Z6114,Z2233,Z2233⟩,⟨(R u121 Z3047 121),(R Z7359 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4466,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u1 Z1672 1),(R Z5382 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2402,(R Z6554 u28 28),Z2402,Z2402⟩,⟨Z3420,(R Z7590 u28 28),Z3420,Z3420⟩⟩,⟨⟨Z909,(R Z4782 u76 76),Z909,Z909⟩,⟨(R Z1897 u53 53),Z5612,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R Z2610 u116 116),Z6868,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3670,Z7826,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3729,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z976,(R Z4835 u76 76),Z976,Z976⟩,⟨Z1960,Z5640,Z1960,Z1960⟩,⟨(R Z2664 u116 116),Z6910,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4006 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1189,(R Z5113 u84 84),Z1189,Z1189⟩,⟨(R u121 Z2126 121),Z5844,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2869,(R Z7191 u80 80),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z422 65),(R Z4294 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5287,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2264 u36 36),(R Z6294 u80 80),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3211,(R Z7416 u80 80),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z716 7),Z4610,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1746,(R Z5406 u90 90),Z1746,Z1746⟩,⟨Z2440,Z6670,Z2440,Z2440⟩,⟨Z3498,(R Z7645 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3761,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1056 117),(R Z4869 u76 76),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1993 7),Z5745,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u117 Z2749 117),Z6988,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4127 u84 84) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1228,(R Z5152 u84 84),Z1228,Z1228⟩,⟨Z2177,(R Z5970 u80 80),Z2177,Z2177⟩,⟨(R u57 Z2940 57),Z7224,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z500,Z4390,Z500,Z500⟩,⟨(R u91 Z1580 91),(R Z5333 u90 90),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6374,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3322,Z7498,Z3322,Z3322⟩⟩,⟨⟨(R Z779 u14 14),Z4667,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R Z1790 u36 36),Z5520,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2479 u64 64),(R Z6749 u80 80),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3551,Z7719,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3825,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,(R Z4892 u76 76),Z1114,Z1114⟩,⟨Z2044,Z5781,Z2044,Z2044⟩,⟨(R u126 Z2812 126),Z7050,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4187 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5182 u84 84),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2216,Z6050,Z2216,Z2216⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7283,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z559,Z4434,Z559,Z559⟩,⟨Z1606,(R Z5363 u90 90),Z1606,Z1606⟩,⟨(R Z2346 u125 125),Z6498,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3378,Z7551,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4760 u76 76) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1859 100),Z5580,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6793,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3635,(R Z7765 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨(R u7 Z1145 7),(R (R Z5075 u84 84) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2074 100),Z5809,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2850,Z7114,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z343 7),Z4243,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u91 Z1389 91),Z5222,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2237,Z6154,Z2237,Z2237⟩,⟨(R u121 (R u91 Z3057 91) 121),Z7377,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨Z644,Z4554,Z644,Z644⟩,⟨(R u65 Z1695 65),(R Z5387 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2411,Z6574,Z2411,Z2411⟩,⟨Z3427,(R Z7594 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z4789 u76 76) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u117 Z1914 117),Z5619,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u52 Z2619 52),Z6884,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3675,Z7833,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3737,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u52 Z983 52),(R Z4853 u76 76),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1969,Z5645,Z1969,Z1969⟩,⟨(R u52 Z2670 52),Z6928,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4022 u76 76),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1197,(R Z5119 u84 84),Z1197,Z1197⟩,⟨Z2145,Z5855,Z2145,Z2145⟩,⟨(R u52 Z2885 52),(R Z7197 u80 80),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4304 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5298,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u100 Z2270 100),(R Z6318 u80 80),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3254,(R (R Z7450 u28 28) u80 80),Z3254,Z3254⟩⟩,⟨⟨(R u7 Z723 7),Z4630,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1752 100),(R Z5411 u90 90),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2449,Z6698,Z2449,Z2449⟩,⟨Z3505,Z7667,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3776,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1070,(R Z4874 u76 76),Z1070,Z1070⟩,⟨(R u71 Z2007 71),Z5755,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u117 Z2761 117),Z7012,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4150 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1232,(R Z5159 u84 84),Z1232,Z1232⟩,⟨Z2186,(R Z5990 u28 28),Z2186,Z2186⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7241,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z519 u27 27),Z4402,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1584 91),(R Z5338 u90 90),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2322,Z6390,Z2322,Z2322⟩,⟨Z3337,(R Z7512 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z783,Z4699,Z783,Z783⟩,⟨(R u100 Z1797 100),Z5549,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2485,(R Z6754 u28 28),Z2485,Z2485⟩,⟨Z3606,(R Z7743 u28 28),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3837,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1123 u94 94),(R Z4902 u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2056 u36 36),Z5790,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u126 Z2818 126),(R (R Z7072 u28 28) u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4198,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1372 91),(R Z5190 u84 84),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2222,Z6070,Z2222,Z2222⟩,⟨(R u57 Z3019 57),(R Z7295 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z599,Z4443,Z599,Z599⟩,⟨Z1637,(R Z5372 u90 90),Z1637,Z1637⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6514,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3385,Z7565,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4765 u76 76) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R u100 Z1868 100) u116 116),Z5601,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6808 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3644,Z7797,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3923,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u71 Z1158 71),(R (R Z5081 u84 84) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,Z5816,Z2083,Z2083⟩,⟨(R u117 Z2854 117),(R Z7132 u28 28),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4259 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1393 91),Z5236,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2241,Z6186,Z2241,Z2241⟩,⟨Z3071,Z7392,Z3071,Z3071⟩⟩,⟨⟨(R u78 Z687 78),Z4570,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u65 Z1703 65),(R Z5391 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2423,Z6610,Z2423,Z2423⟩,⟨Z3441,Z7607,Z3441,Z3441⟩⟩,⟨⟨Z924,(R (R Z4794 u76 76) u90 90),Z924,Z924⟩,⟨Z1928,Z5624,Z1928,Z1928⟩,⟨Z2632,Z6888,Z2632,Z2632⟩,⟨Z3692,Z7845,Z3692,Z3692⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37078 ok37078)
