import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s19531 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 116560447045686) (lf 286739) (lf 286739)) (node (lf 104466155389082) (lf 1071971072872398928) (lf 104466155389082) (lf 104466155389082)) (lf 1630363545428901930) (lf 10200743943)) (node (node (lf 117659959279767) (lf 131955623329876) (lf 117659959279767) (lf 117659959279767)) (lf 182524299550732) (lf 8121147479) (lf 8412670144302153367576)) (node (node (lf 123705863954589) (lf 1144042956669141064) (lf 123705863954589) (lf 123705863954589)) (lf 12618104422856248672326) (lf 3244303) (lf 12482723880)) (node (node (lf 11879702695) (lf 101165136265224) (lf 11879702695) (lf 11879702695)) (lf 53332689952801) (lf 3473749) (lf 954863182198259764))) (node (node (node (lf 9887797112474236461066) (lf 8855419040162426601526) (lf 9887797112474236461066) (lf 9887797112474236461066)) (lf 105015911309471) (lf 69826572574823) (lf 13690830855)) (node (node (lf 120409073885339) (lf 136354072559706) (lf 120409073885339) (lf 120409073885339)) (lf 16040730831) (lf 16577650871) (lf 10469310492)) (node (node (lf 55528894308389) (lf 8634085144969901506636) (lf 55528894308389) (lf 55528894308389)) (lf 16711868569) (lf 3178785) (lf 1053958868151468072)) (node (node (lf 91882494582086001678942224) (lf 101165404733460) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 15504023779) (lf 3342687) (lf 15435874356))) (node (node (node (lf 2214731789) (lf 7822338323837052616762) (lf 2214731789) (lf 2214731789)) (lf 98530627489893313900199942) (lf 9372026984762097385646) (lf 85772107743256)) (node (node (lf 10738704538) (lf 136355146301546) (lf 10738704538) (lf 10738704538)) (lf 101553310987325458780586000) (lf 17114718431) (lf 102265050841116)) (node (node (lf 90068884478223274941366282) (lf 8634085150467459645526) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 12765570287405265141786) (lf 3522869) (lf 8855256905078282829868)) (node (node (lf 1387137825643986964) (lf 127555698081814) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 128108608643271) (lf 3391851) (lf 1035944469373550644))) (node (node (node (lf 46731190542357) (lf 16643981384) (lf 46731190542357) (lf 46731190542357)) (lf 99740291179273090748661770) (lf 1085498367650955440) (lf 100065759117336)) (node (node (lf 10805829783) (lf 1144031961552699464) (lf 10805829783) (lf 10805829783)) (lf 6107603027) (lf 3514795) (lf 8855419025868775440412)) (node (node (lf 26941055082509) (lf 8855491117547673960538) (lf 26941055082509) (lf 26941055082509)) (lf 69825364418639) (lf 3490121) (lf 981879282807144492)) (node (node (lf 9076653869361651826838) (lf 999900283486847014) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 9076870068535266164902) (lf 3375481) (lf 1026943867054456884)))) (node (node (node (node (lf 188423) (lf 125356540198966) (lf 188423) (lf 188423)) (node (lf 483357) (lf 1044957172897398858) (lf 483357) (lf 483357)) (lf 131407411962027) (lf 3489988615)) (node (node (lf 18143619768329) (lf 123159664394326) (lf 18143619768329) (lf 18143619768329)) (lf 5436465227) (lf 8523800631) (lf 8412679151501408124952)) (node (node (lf 725166411895472272) (lf 8412670172889455689804) (lf 725166411895472272) (lf 725166411895472272)) (lf 14967038151) (lf 3195157) (lf 589864)) (node (node (lf 12819226795) (lf 127554489204744) (lf 12819226795) (lf 12819226795)) (lf 15101321425) (lf 3424599) (lf 1026920777309929524))) (node (node (node (lf 385041) (lf 12482838586) (lf 385041) (lf 385041)) (lf 1144019321196298414) (lf 110620845065368920025317422) (lf 14362001419)) (node (node (lf 119859250970779) (lf 128657893703776) (lf 119859250970779) (lf 119859250970779)) (lf 14966972615) (lf 25233924214) (lf 1144000075715117084)) (node (node (lf 88858040197222780681601030) (lf 9150639015030982262860) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 136354475983060) (lf 3326241) (lf 11543150636)) (node (node (lf 97318457409680) (lf 104465953177620) (lf 97318457409680) (lf 97318457409680)) (lf 1876069) (lf 3473761) (lf 17046683700))) (node (node (node (lf 3288473609) (lf 8412679170193105797178) (lf 3288473609) (lf 3288473609)) (lf 15436726471) (lf 202317723713616) (lf 774702701744554008)) (node (node (lf 1302559) (lf 139654620758136) (lf 1302559) (lf 1302559)) (lf 123709085573325) (lf 1148553160883421374) (lf 117658213859356)) (node (node (lf 129205167055019) (lf 8855464093750886432854) (lf 129205167055019) (lf 129205167055019)) (lf 122060489244874) (lf 3178813) (lf 112161729380396)) (node (node (lf 11437512784544503578646) (lf 855785095008075808) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 131407277777063) (lf 3285391) (lf 1144030862041055284))) (node (node (node (lf 10182981046451145187346) (lf 119860458373196) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 129206509478091) (lf 811059) (lf 123155503644696)) (node (node (lf 12819095707) (lf 1080983764853276744) (lf 12819095707) (lf 12819095707)) (lf 14698586323) (lf 3211529) (lf 11543085096)) (node (node (lf 1417386) (lf 8855464099248444571744) (lf 1417386) (lf 1417386)) (lf 123710025195735) (lf 3293515) (lf 8043699245025388494892)) (node (node (lf 136351858475160) (lf 127555698245674) (lf 136351858475160) (lf 136351858475160)) (lf 136905372803303) (lf 3473785) (lf 1080989262411497524)))) (node (node (node (node (lf 9740061028098951421958) (lf 136351656640566) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 1423169371576303644) (lf 130857656139946) (lf 11543085067)) (node (node (lf 12416458905) (lf 131955757547606) (lf 12416458905) (lf 12416458905)) (lf 5302214727) (lf 17114800375) (lf 9371927857734559154200)) (node (node (lf 1008894837821472912) (lf 8634040108973627719756) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 14430036119) (lf 3211543) (lf 15033172008)) (node (node (lf 16040583343) (lf 114361557975048) (lf 16040583343) (lf 16040583343)) (lf 123710025113761) (lf 3440987) (lf 1026922976333217844))) (node (node (node (lf 1433745) (lf 119859250413626) (lf 1433745) (lf 1433745)) (lf 5033746499) (lf 140203773485287) (lf 15301640203)) (node (node (lf 2214830107) (lf 126459138850916) (lf 2214830107) (lf 2214830107)) (lf 1712209) (lf 2039993) (lf 85766739230748)) (node (node (lf 126456052433063) (lf 9150666041026793046100) (lf 126456052433063) (lf 126456052433063)) (lf 1794139) (lf 3244331) (lf 1026915279751774252)) (node (node (lf 131953275027600) (lf 122058139484180) (lf 131953275027600) (lf 131953275027600)) (lf 23891583012) (lf 3391845) (lf 128649974579252))) (node (node (node (lf 5436219409) (lf 14227767368) (lf 5436219409) (lf 5436219409)) (lf 44535120453641) (lf 16175194345) (lf 1026904284635398168)) (node (node (lf 6375612447) (lf 1053954470104891464) (lf 6375612447) (lf 6375612447)) (lf 132505178579089) (lf 2040049) (lf 126454307012636)) (node (node (lf 1417261) (lf 9372062999808240975958) (lf 1417261) (lf 1417261)) (lf 1826911) (lf 3547567) (lf 123156845821996)) (node (node (lf 105015642841239) (lf 108863999754276) (lf 105015642841239) (lf 105015642841239)) (lf 131407143526599) (lf 3408241) (lf 1117010363385823284))) (node (node (node (lf 84023517438318590189256710) (lf 131955086458956) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 128656686547147) (lf 2023603) (lf 139648178307096)) (node (node (lf 1318945) (lf 1053965465221333064) (lf 1318945) (lf 1318945)) (lf 186922681647124) (lf 3326217) (lf 426024)) (node (node (lf 3288719399) (lf 9150639026026098540640) (lf 3288719399) (lf 3288719399)) (lf 140202699612367) (lf 3178833) (lf 8265123224305089069100)) (node (node (lf 4228341803) (lf 127556101013566) (lf 4228341803) (lf 4228341803)) (lf 136355080093924) (lf 3219847) (lf 1080990361923141684)))) (node (node (node (node (lf 221195) (lf 8043744286519220420662) (lf 221195) (lf 221195)) (lf 69823216672799) (lf 62129856929895) (lf 12214255627)) (node (node (lf 85232590831888008332066826) (lf 125358956118106) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 7449862223) (lf 17114783959) (lf 9371972893730832941080)) (node (node (lf 6644129827) (lf 8265123241897275113548) (lf 6644129827) (lf 6644129827)) (lf 16711868629) (lf 3162395) (lf 16643981352)) (node (node (lf 62125695672361) (lf 127557308121096) (lf 62125695672361) (lf 62125695672361)) (lf 1859683) (lf 3211615) (lf 14362001460))) (node (node (node (lf 1695919) (lf 128655343566906) (lf 1695919) (lf 1695919)) (lf 1876181) (lf 140203773452463) (lf 16107044875)) (node (node (lf 2214830101) (lf 139653278580836) (lf 2214830101) (lf 2214830101)) (lf 62128917192781) (lf 1720444884563640414) (lf 1026906483658752028)) (node (node (lf 26940786647049) (lf 8634058128869695373398) (lf 26940786647049) (lf 26940786647049)) (lf 1558297154224275530) (lf 3309873) (lf 819749695013699628)) (node (node (lf 3959873587) (lf 828759098526138390) (lf 3959873587) (lf 3959873587)) (lf 61029808136231) (lf 3359079) (lf 1117004865827602484))) (node (node (node (lf 1543675923) (lf 15301640264) (lf 1543675923) (lf 1543675923)) (lf 58829979623499) (lf 16175145169) (lf 10200973336)) (node (node (lf 4228112407) (lf 1026938369496236104) (lf 4228112407) (lf 4228112407)) (lf 1080987069898670224) (lf 3195139) (lf 139648446742556)) (node (node (lf 3020251173) (lf 9150593986731289870426) (lf 3020251173) (lf 3020251173)) (lf 69825498701911) (lf 3260743) (lf 131952938975276)) (node (node (lf 7010591510958326464662) (lf 855785095410728998) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 9076870068535266394310) (lf 3359091) (lf 1053962166686400564))) (node (node (node (lf 100066162573463) (lf 123159530176596) (lf 100066162573463) (lf 100066162573463)) (lf 1679437) (lf 135255098540210) (lf 1143997876692123672)) (node (node (lf 10625473221738958618640) (lf 1080990361923141704) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1745107) (lf 3260685) (lf 123151745187880)) (node (node (lf 7449468971) (lf 9372026978707803340900) (lf 7449468971) (lf 7449468971)) (lf 9371954918371161194654) (lf 3342673) (lf 9150593961442522431532)) (node (node (lf 105015911211163) (lf 936859785516154954) (lf 105015911211163) (lf 105015911211163)) (lf 61030076801067) (lf 3408255) (lf 1144050653250650164))))) (node (node (node (node (node (lf 548883) (lf 117659958689846) (lf 548883) (lf 548883)) (node (lf 102816283967642) (lf 127558248497246) (lf 102816283967642) (lf 102816283967642)) (lf 1630361895557480490) (lf 10200743947)) (node (node (lf 1253401) (lf 136353669906516) (lf 1253401) (lf 1253401)) (lf 14027432139) (lf 8121147447) (lf 8855392002071987912728)) (node (node (lf 88521223381137) (lf 1117024657037197384) (lf 88521223381137) (lf 88521223381137)) (lf 12618104422856248672278) (lf 3260687) (lf 918836583665713192)) (node (node (lf 12819243183) (lf 101165807435784) (lf 12819243183) (lf 12819243183)) (lf 193520556818512) (lf 3490133) (lf 963870381587218484))) (node (node (node (lf 9887797121270329483274) (lf 9371954895824997842998) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 140200551866551) (lf 69826572574767) (lf 13690830859)) (node (node (lf 120409073901723) (lf 139652607492186) (lf 120409073901723) (lf 120409073901723)) (lf 13893198023) (lf 2039929) (lf 954848888546983964)) (node (node (lf 55528894341157) (lf 9150593979034708475980) (lf 55528894341157) (lf 55528894341157)) (lf 15101239449) (lf 3211553) (lf 1053959967663112232)) (node (node (lf 11216124826914795126800) (lf 101165807435796) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 15772459235) (lf 3375457) (lf 15704342580))) (node (node (node (lf 3288473613) (lf 8043699252721969889338) (lf 3288473613) (lf 3288473613)) (lf 98531217785703672605851654) (lf 9372022478413690945710) (lf 702645109585575960)) (node (node (lf 10738704538) (lf 139653681234026) (lf 10738704538) (lf 10738704538)) (lf 101553901283135817486237712) (lf 17114718399) (lf 10469572636)) (node (node (lf 102816082665643) (lf 8855446079352376918102) (lf 102816082665643) (lf 102816082665643)) (lf 122610245066955) (lf 3359031) (lf 102266124582956)) (node (node (lf 1499191) (lf 828753601236353050) (lf 1499191) (lf 1499191)) (lf 128108608643239) (lf 3441003) (lf 1053958868151468084))) (node (node (node (lf 46732801155093) (lf 17046683720) (lf 46732801155093) (lf 46732801155093)) (lf 99740291233317385855918090) (lf 974947) (lf 102264782405656)) (node (node (lf 12819112095) (lf 1008926169741606984) (lf 12819112095) (lf 12819112095)) (lf 6107619411) (lf 3547567) (lf 9150566931048665137180)) (node (node (lf 3288702989) (lf 9371999951612480929882) (lf 3288702989) (lf 3288702989)) (lf 105784551419033653416149022) (lf 3162443) (lf 1008900880974020652)) (node (node (lf 9076653868811560468630) (lf 127555698212902) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 9076870067985174806694) (lf 3408249) (lf 1035951066443415604)))) (node (node (node (node (lf 319495) (lf 126456051843126) (lf 319495) (lf 319495)) (node (lf 434221) (lf 1071984268622544976) (lf 434221) (lf 434221)) (lf 131407411765419) (lf 327687)) (node (node (lf 18143619751945) (lf 125358687682646) (lf 18143619751945) (lf 18143619751945)) (lf 5436465223) (lf 7986798679) (lf 9371909843336049639448)) (node (node (lf 8264866511433774596240) (lf 8043744298613848326220) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 16577716439) (lf 3227925) (lf 14227767336)) (node (node (lf 16040452267) (lf 101166881308680) (lf 16040452267) (lf 16040452267)) (lf 1843423) (lf 3490135) (lf 1053942375476805684))) (node (node (node (lf 385055) (lf 112162668904506) (lf 385055) (lf 385055)) (lf 1144019321196298398) (lf 110621361578709332299202606) (lf 14630469643)) (node (node (lf 1286173) (lf 131956428636256) (lf 1286173) (lf 1286173)) (lf 16040714439) (lf 3080313) (lf 94568469331996)) (node (node (lf 12215238823) (lf 9150666036628746534988) (lf 12215238823) (lf 12215238823)) (lf 123159665344664) (lf 3162407) (lf 963864884029063212)) (node (node (lf 131953275027628) (lf 108863999754260) (lf 131953275027628) (lf 131953275027628)) (lf 23891583074) (lf 3490145) (lf 112155286896692))) (node (node (node (lf 5435957257) (lf 8265123232001670463546) (lf 5435957257) (lf 5435957257)) (lf 15436792007) (lf 202317723713584) (lf 83566373699608)) (node (node (lf 2214846491) (lf 963882476215304264) (lf 2214846491) (lf 2214846491)) (lf 132505178595533) (lf 2089209) (lf 119857237147676)) (node (node (lf 102266259734699) (lf 9371972927815693402198) (lf 102266259734699) (lf 102266259734699)) (lf 122060489244826) (lf 3162431) (lf 116559775957036)) (node (node (lf 11437512780695877238806) (lf 127555698163744) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 135805324288199) (lf 3309935) (lf 981902372551442484))) (node (node (node (lf 1237015) (lf 123158993305676) (lf 1237015) (lf 1237015)) (lf 129207314784459) (lf 1666396739890462770) (lf 125354526933016)) (node (node (lf 14966579355) (lf 1117012562409111624) (lf 14966579355) (lf 14966579355)) (lf 14698602707) (lf 3227913) (lf 981879282806915112)) (node (node (lf 1441965) (lf 9150612004428334268512) (lf 1441965) (lf 1441965)) (lf 122610245099727) (lf 3391821) (lf 8265060173910305767468)) (node (node (lf 136351858475160) (lf 1044957170749915178) (lf 136351858475160) (lf 136351858475160)) (lf 136905372803301) (lf 3506553) (lf 1117018059967332404)))) (node (node (node (node (lf 9740205143287027277830) (lf 139650191573046) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 1564735) (lf 130857655943338) (lf 425991)) (node (node (lf 101165808427158) (lf 136353804124246) (lf 101165808427158) (lf 101165808427158)) (lf 6375989323) (lf 16712130791) (lf 8412724187497681911832)) (node (node (lf 1008894837687255184) (lf 8855401037858544992332) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 16577650839) (lf 3227927) (lf 15301640232)) (node (node (lf 1450033) (lf 122058139484168) (lf 1450033) (lf 1450033)) (lf 1843409) (lf 3473755) (lf 589876))) (node (node (node (lf 1695889) (lf 123157785346106) (lf 1695889) (lf 1695889)) (lf 15369674957) (lf 131407411994831) (lf 15435874315)) (node (node (lf 15944730714125) (lf 128658162139236) (lf 15944730714125) (lf 15944730714125)) (lf 62127843434569) (lf 16712016057) (lf 963856087936040988)) (node (node (lf 26940786663461) (lf 9372062998708729348180) (lf 26940786663461) (lf 26940786663461)) (lf 52232909905995) (lf 3326251) (lf 1053936877918650412)) (node (node (lf 131953275011216) (lf 15570763796) (lf 131953275011216) (lf 131953275011216)) (lf 15638241507) (lf 3424613) (lf 136347495497780))) (node (node (node (lf 11879587985) (lf 14362001480) (lf 11879587985) (lf 11879587985)) (lf 180325276262470) (lf 132507192074449) (lf 774702702281457688)) (node (node (lf 2080595991) (lf 1117004865827602504) (lf 2080595991) (lf 2080595991)) (lf 1080987069898670284) (lf 2040033) (lf 128653330300956)) (node (node (lf 26941055131685) (lf 8412724223781565628506) (lf 26941055131685) (lf 26941055131685)) (lf 53332690034775) (lf 3162439) (lf 125355869110316)) (node (node (lf 100617327796375) (lf 15570763812) (lf 100617327796375) (lf 100617327796375)) (lf 127008828350631) (lf 3441009) (lf 1144031961552699444))) (node (node (node (lf 84023517546408279781031942) (lf 136353133035596) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1053962173398221003) (lf 1859795) (lf 918817891968155672)) (node (node (lf 53328528793625) (lf 1117015860944044104) (lf 53328528793625) (lf 53328528793625)) (lf 186922681647124) (lf 3178765) (lf 112155286732840)) (node (node (lf 4228259887) (lf 9371999954911015813216) (lf 4228259887) (lf 4228259887)) (lf 140202699579551) (lf 3211601) (lf 8634058105779951190060)) (node (node (lf 11584834533905444192282) (lf 909835988728627270) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 136355549880550) (lf 3416479) (lf 1080992560946430004)))) (node (node (node (node (lf 352267) (lf 8265105215404137693238) (lf 352267) (lf 352267)) (lf 11732412989545260630046) (lf 69826572574827) (lf 12482723851)) (node (node (lf 85232590957989897410068490) (lf 126458467762266) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 14027448523) (lf 17114783927) (lf 9150638986443679940632)) (node (node (lf 55528357404707) (lf 8855419052257054507084) (lf 55528357404707) (lf 55528357404707)) (lf 14430150809) (lf 3195163) (lf 17046683688)) (node (node (lf 62125695672337) (lf 101166210138124) (lf 62125695672337) (lf 62125695672337)) (lf 6913040483) (lf 3244383) (lf 14630469684))) (node (node (node (lf 113261375897744) (lf 131953878499386) (lf 113261375897744) (lf 113261375897744)) (lf 15302557900) (lf 9372026984762366017742) (lf 16643981323)) (node (node (lf 2214830093) (lf 131956831289446) (lf 2214830093) (lf 2214830093)) (lf 62128917192777) (lf 1720444884563640382) (lf 1035913683047710748)) (node (node (lf 1333091880732508168) (lf 9150566962934502342742) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 1558297154224275482) (lf 3391797) (lf 8043600165833586163756)) (node (node (lf 12550856883) (lf 855785094336987158) (lf 12550856883) (lf 12550856883)) (lf 13208400242012121219142) (lf 3424615) (lf 981901273039798324))) (node (node (node (lf 1812111379) (lf 15435874376) (lf 1812111379) (lf 1812111379)) (lf 58829979639883) (lf 16175145137) (lf 83567715975192)) (node (node (lf 6375596055) (lf 1053959967663112264) (lf 6375596055) (lf 6375596055)) (lf 1080987069898653840) (lf 3318163) (lf 954848888547246108)) (node (node (lf 24741897609229) (lf 9371954915616207143002) (lf 24741897609229) (lf 24741897609229)) (lf 53332690001951) (lf 3342663) (lf 136350985551916)) (node (node (lf 9076653869361651925158) (lf 891813892429758502) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 9076870068535266394278) (lf 3391859) (lf 1080983764853276724))) (node (node (node (lf 117658348617879) (lf 125358553464916) (lf 117658348617879) (lf 117658348617879)) (lf 44535388921869) (lf 2023543) (lf 8265060162915189489688)) (node (node (lf 87046200935750735069642768) (lf 1144040757645852744) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1761367) (lf 3326221) (lf 131948911951912)) (node (node (lf 4228243495) (lf 9372063010803357253738) (lf 4228243495) (lf 4228243495)) (lf 9371954918371161129118) (lf 3375445) (lf 9150638997438796218412)) (node (node (lf 102816351084699) (lf 127556906319946) (lf 102816351084699) (lf 102816351084699)) (lf 61030076604459) (lf 3441023) (lf 102266795671606))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 119858981978166) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 483381) (lf 130857454469230) (lf 483381) (lf 483381)) (lf 13355938164155175485482) (lf 85764591550471)) (node (node (lf 18143619768341) (lf 139652204838996) (lf 18143619768341) (lf 18143619768341)) (lf 13960323274) (lf 8523800679) (lf 8043744270026546003992)) (node (node (lf 123705863938201) (lf 1144046255204073544) (lf 123705863938201) (lf 123705863938201)) (lf 14430134471) (lf 3293455) (lf 1008908577555300392)) (node (node (lf 16040468655) (lf 12348325896) (lf 16040468655) (lf 16040468655)) (lf 193520556818464) (lf 3539285) (lf 981884780365135924))) (node (node (node (lf 9887797121271134789642) (lf 9371972910223507357750) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 140200551866543) (lf 69826438324327) (lf 14227767303)) (node (node (lf 102265185861787) (lf 125359358771296) (lf 102265185861787) (lf 102265185861787)) (lf 14966972619) (lf 25233924214) (lf 1035913683047612444)) (node (node (lf 1368103) (lf 9371954907919625748556) (lf 1368103) (lf 1368103)) (lf 16711852185) (lf 3244321) (lf 1026943867054456872)) (node (node (lf 132503030849709) (lf 101166210138132) (lf 132503030849709) (lf 132503030849709)) (lf 15772475619) (lf 3408225) (lf 16107044916))) (node (node (node (lf 5435957261) (lf 8265096210403906191418) (lf 5435957261) (lf 5435957261)) (lf 98531217821735768159698950) (lf 1974385) (lf 8412417942723020161048)) (node (node (lf 1286298) (lf 136355548954736) (lf 1286298) (lf 1286298)) (lf 101553901350691461298487312) (lf 140204310388959) (lf 112160655638556)) (node (node (lf 129204361732267) (lf 9150593984532266614870) (lf 129204361732267) (lf 129204361732267)) (lf 122610245001371) (lf 3522871) (lf 8412553061706957799468)) (node (node (lf 34638307581975) (lf 828759098794573850) (lf 34638307581975) (lf 34638307581975)) (lf 135805726957799) (lf 3457387) (lf 1080980466318344244))) (node (node (node (lf 46732801187861) (lf 116561923440716) (lf 46732801187861) (lf 46732801187861)) (lf 99740291233317385788735498) (lf 974931) (lf 10201137176)) (node (node (lf 14966595743) (lf 1026940568519524424) (lf 14966595743) (lf 14966595743)) (lf 6107586579) (lf 3383707) (lf 8855464061865049227292)) (node (node (lf 11812577450) (lf 9372026973210245202010) (lf 11812577450) (lf 11812577450)) (lf 105785658228184424664121374) (lf 3195211) (lf 1116987273641525292)) (node (node (lf 136901614297241) (lf 1071957877524906022) (lf 136901614297241) (lf 136901614297241)) (lf 132506789404901) (lf 3424633) (lf 1053965465221333044)))) (node (node (node (node (lf 581639) (lf 128655075131446) (lf 581639) (lf 581639)) (lf 434205) (lf 129207851638955) (lf 327691)) (node (node (lf 10805780631) (lf 126458199326806) (lf 10805780631) (lf 10805780631)) (lf 6376005711) (lf 7986798647) (lf 8265123213309972791320)) (node (node (lf 1008894837821505688) (lf 8265105227498765598796) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 14967038103) (lf 3277077) (lf 14362001448)) (node (node (lf 12819226791) (lf 104465953177608) (lf 12819226791) (lf 12819226791)) (lf 15101321377) (lf 3359067) (lf 1080963973643681844))) (node (node (node (lf 81605370723245044590002182) (lf 116560715481146) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 1144019321196232862) (lf 110621361574202983892762670) (lf 15033171979)) (node (node (lf 18143888236565) (lf 136354475212896) (lf 18143888236565) (lf 18143888236565)) (lf 16040845519) (lf 2040041) (lf 819740897712701468)) (node (node (lf 15436464295) (lf 9372062994310682837068) (lf 15436464295) (lf 15436464295)) (lf 136354475983000) (lf 3309863) (lf 981879282806980652)) (node (node (lf 1080961229026328720) (lf 111063023042580) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 195719848542244) (lf 3514795) (lf 116553870278708))) (node (node (node (lf 3288604689) (lf 9371972912422530613306) (lf 3288604689) (lf 3288604689)) (lf 126458200178887) (lf 1657386792661942320) (lf 10200875032)) (node (node (lf 2214846487) (lf 981896874993221704) (lf 2214846487) (lf 2214846487)) (lf 132506252353741) (lf 2089201) (lf 123155772080156)) (node (node (lf 128654538801323) (lf 9150639020528540401750) (lf 128654538801323) (lf 128654538801323)) (lf 122060489179290) (lf 3309887) (lf 117659287601196)) (node (node (lf 105015777091763) (lf 101166210138148) (lf 105015777091763) (lf 105015777091763)) (lf 135805324288167) (lf 3342703) (lf 1008923970718318644))) (node (node (node (lf 47832447000599) (lf 125358016593996) (lf 47832447000599) (lf 47832447000599)) (lf 129207314800843) (lf 2023651) (lf 128653061865496)) (node (node (lf 12819095703) (lf 1144034160575987784) (lf 12819095703) (lf 12819095703)) (lf 1744981) (lf 3260681) (lf 1008900880973791272)) (node (node (lf 1433647) (lf 9371972933313251541088) (lf 1433647) (lf 1433647)) (lf 140202699612375) (lf 3457357) (lf 9150503889449974857772)) (node (node (lf 16644513944) (lf 891813893100847152) (lf 16644513944) (lf 16644513944)) (lf 1117024664621465828) (lf 3539321) (lf 1144039658134208564)))) (node (node (node (node (lf 9740205152083120300038) (lf 9371864823832450269238) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 69823216705591) (lf 129207784521898) (lf 425995)) (node (node (lf 1269787) (lf 139652339056726) (lf 1269787) (lf 1269787)) (lf 7449731147) (lf 16712130743) (lf 8855446045267516456984)) (node (node (lf 2617548835) (lf 9150548943038434689100) (lf 2617548835) (lf 2617548835)) (lf 9076798001593970114710) (lf 3277079) (lf 15704342568)) (node (node (lf 26941189365801) (lf 15570763784) (lf 26941189365801) (lf 26941189365801)) (lf 15101206689) (lf 3490139) (lf 13690830900))) (node (node (node (lf 1433759) (lf 125356808634426) (lf 1433759) (lf 1433759)) (lf 1745101) (lf 131407411994799) (lf 15704342535)) (node (node (lf 1946378261) (lf 131956697071716) (lf 1946378261) (lf 1946378261)) (lf 53331750395977) (lf 2089087) (lf 981870486713958428)) (node (node (lf 22542605918217) (lf 8265123247394833252438) (lf 22542605918217) (lf 22542605918217)) (lf 52232909905947) (lf 3178801) (lf 1144008871808237612)) (node (node (lf 1466419) (lf 828750302432985110) (lf 1466419) (lf 1466419)) (lf 15571132642) (lf 3457381) (lf 954875276826345524))) (node (node (node (lf 14027071633) (lf 14630469704) (lf 14027071633) (lf 14027071633)) (lf 180325276262408) (lf 16175194321) (lf 94568200896536)) (node (node (lf 4228112411) (lf 981902372551442504) (lf 4228112411) (lf 4228112411)) (lf 1008921229322190992) (lf 1974497) (lf 131951865233436)) (node (node (lf 3288703019) (lf 8634085152666482901082) (lf 3288703019) (lf 3288703019)) (lf 69825498701915) (lf 3211591) (lf 126455380754476)) (node (node (lf 105015642742935) (lf 828755801064947750) (lf 105015642742935) (lf 105015642742935)) (lf 131407143297191) (lf 3457393) (lf 1008926169741606964))) (node (node (node (lf 118209782161559) (lf 117661971955796) (lf 118209782161559) (lf 118209782161559)) (lf 128657491853515) (lf 1859763) (lf 1008889885857742872)) (node (node (lf 53328528777241) (lf 1080989262411497544) (lf 53328528777241) (lf 53328528777241)) (lf 186922681647124) (lf 3195149) (lf 116553870114856)) (node (node (lf 7449485359) (lf 9150666047623862812768) (lf 7449485359) (lf 7449485359)) (lf 9371954918371161194702) (lf 3244369) (lf 9150566939844758159404)) (node (node (lf 105015911276715) (lf 999907981276201030) (lf 105015911276715) (lf 105015911276715)) (lf 136355549880548) (lf 3359103) (lf 1117021358502264884)))) (node (node (node (node (lf 614411) (lf 9150548930943806783542) (lf 614411) (lf 614411)) (lf 11732696719070832476190) (lf 62129856929871) (lf 589831)) (node (node (lf 102815008792731) (lf 128657491050586) (lf 102815008792731) (lf 102815008792731)) (lf 14027448519) (lf 16577781975) (lf 774704900767809564)) (node (node (lf 29140078370853) (lf 9371927886321861476428) (lf 29140078370853) (lf 29140078370853)) (lf 16711950551) (lf 3244315) (lf 119852807815208)) (node (node (lf 62125695639569) (lf 15570763788) (lf 62125695639569) (lf 62125695639569)) (lf 7181475939) (lf 3277151) (lf 15033172020))) (node (node (node (lf 1187857) (lf 136351925076026) (lf 1187857) (lf 1187857)) (lf 1630279) (lf 9372026984762366017710) (lf 17046683659)) (node (node (lf 1946329101) (lf 136354877866086) (lf 1946329101) (lf 1946329101)) (lf 53331750363153) (lf 1720444884563509310) (lf 1080949679992504348)) (node (node (lf 1400875) (lf 9371927891819419615318) (lf 1400875) (lf 1400875)) (lf 1558297154224209946) (lf 3473717) (lf 8264961094718503436332)) (node (node (lf 12483739827) (lf 891813891356016662) (lf 12483739827) (lf 12483739827)) (lf 13208400242012121219110) (lf 3457383) (lf 1008922871206674484))) (node (node (node (lf 1812127763) (lf 15704342600) (lf 1812127763) (lf 1812127763)) (lf 58829979607107) (lf 132506789224625) (lf 1026904284635496472)) (node (node (lf 6375858207) (lf 1080981565829988424) (lf 6375858207) (lf 6375858207)) (lf 1728595) (lf 3449251) (lf 8412670146501176623132)) (node (node (lf 3020251149) (lf 9371972930014716657754) (lf 3020251149) (lf 3020251149)) (lf 69825498701855) (lf 3408201) (lf 139649520484396)) (node (node (lf 9076653869361651925142) (lf 909828290939273254) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 8781695141208057757862) (lf 3424627) (lf 1117012562409111604))) (node (node (node (lf 117659959230615) (lf 126458065109076) (lf 117659959230615) (lf 117659959230615)) (lf 182524299550794) (lf 8523817079) (lf 8855355973274968883224)) (node (node (lf 10625756950164884652048) (lf 1080992560946430024) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 52232641470487) (lf 3162383) (lf 139646432870440)) (node (node (lf 7449600047) (lf 12348194824) (lf 7449600047) (lf 7449600047)) (lf 9371954918370892693662) (lf 3391829) (lf 9371999926323713490988)) (node (node (lf 104466155454634) (lf 1071967774337515594) (lf 104466155454634) (lf 104466155454634)) (lf 1630363545429098570) (lf 3473791) (lf 12214403126))))) (node (node (node (node (node (lf 73735) (lf 123157516910646) (lf 73735) (lf 73735)) (node (lf 483373) (lf 8191291228506517274698) (lf 483373) (lf 483373)) (lf 131407411962059) (lf 10469212171)) (node (node (lf 13745439023113) (lf 119861129461846) (lf 13745439023113) (lf 13745439023113)) (lf 1695823) (lf 8523800663) (lf 8265105198911463276568)) (node (node (lf 123705863938193) (lf 1144050653250650184) (lf 123705863938193) (lf 123705863938193)) (lf 14430134423) (lf 3326223) (lf 1080966172666970152)) (node (node (lf 11745452199) (lf 101166210138120) (lf 11745452199) (lf 11745452199)) (lf 193520556703776) (lf 3359063) (lf 1008906378532012084))) (node (node (node (lf 253969) (lf 9372062982216054931510) (lf 253969) (lf 253969)) (lf 860289795624386718) (lf 61030076833839) (lf 14227767307)) (node (node (lf 119857371906203) (lf 126458870415456) (lf 119857371906203) (lf 119857371906203)) (lf 16040714443) (lf 25233924214) (lf 1053928081825529884)) (node (node (lf 56628540153895) (lf 9371972922318135263308) (lf 56628540153895) (lf 56628540153895)) (lf 16711950489) (lf 3277089) (lf 819749693805723692)) (node (node (lf 132503030833297) (lf 101166881308692) (lf 132503030833297) (lf 132503030833297)) (lf 128658297356515) (lf 3440993) (lf 16643981364))) (node (node (node (lf 2214731785) (lf 8265105217603160948794) (lf 2214731785) (lf 2214731785)) (lf 14362984647) (lf 62129856716849) (lf 8855139800492854706200)) (node (node (lf 1310877) (lf 139654083887216) (lf 1310877) (lf 1310877)) (lf 101553901350691461298454544) (lf 140203773386943) (lf 116558702215196)) (node (node (lf 129205167038635) (lf 8634103164865969160278) (lf 129205167038635) (lf 129205167038635)) (lf 120410684874907) (lf 3391803) (lf 11543314476)) (node (node (lf 11437512784544503578662) (lf 828753601639006240) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 131407277777095) (lf 3506539) (lf 1117009263874179124))) (node (node (node (lf 10182836931263069331474) (lf 117661435084876) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 120410416455883) (lf 811091) (lf 119856968712216)) (node (node (lf 10671579287) (lf 1053962166686400584) (lf 10671579287) (lf 10671579287)) (lf 14430150867) (lf 3178761) (lf 9371972895929856196636)) (node (node (lf 11812577450) (lf 9372063002007264231514) (lf 11812577450) (lf 11812577450)) (lf 105785658223678075989245982) (lf 3244363) (lf 1144008871808401452)) (node (node (lf 16644513974) (lf 999900283755282474) (lf 16644513974) (lf 16644513974)) (lf 136904835916005) (lf 3449251) (lf 1117015860944044084)))) (node (node (node (node (lf 40134926082057) (lf 131953610063926) (lf 40134926082057) (lf 40134926082057)) (lf 368669) (lf 130857656139978) (lf 116553870016519)) (node (node (lf 12416393367) (lf 128657222615126) (lf 12416393367) (lf 12416393367)) (lf 7449747535) (lf 7986667575) (lf 9150566928849641881624)) (node (node (lf 1008894837821505680) (lf 8412679180088710447180) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 16577650887) (lf 3162391) (lf 14630469672)) (node (node (lf 16040452263) (lf 108863999754248) (lf 16040452263) (lf 16040452263)) (lf 15101321425) (lf 3391835) (lf 12482723892))) (node (node (node (lf 1302673) (lf 117660227125306) (lf 1302673) (lf 1302673)) (lf 1144019320927797406) (lf 132507192090855) (lf 15301640199)) (node (node (lf 18143888236557) (lf 139653010145376) (lf 18143888236557) (lf 18143888236557)) (lf 8781650092566125297862) (lf 16712016057) (lf 10469408796)) (node (node (lf 15436529831) (lf 8634103163766457532500) (lf 15436529831) (lf 15436529831)) (lf 136354475966616) (lf 3457321) (lf 1008900880973856812)) (node (node (lf 1080961229026328720) (lf 114361557975060) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 195719848542244) (lf 3375461) (lf 119852807815220))) (node (node (node (lf 5436088337) (lf 13690830920) (lf 5436088337) (lf 5436088337)) (lf 126458200178887) (lf 202317723467824) (lf 954846689523728408)) (node (node (lf 4228128799) (lf 1026932871938015304) (lf 4228128799) (lf 4228128799)) (lf 123709085556881) (lf 2089185) (lf 125354795368476)) (node (node (lf 128655344124075) (lf 9371999949413457674326) (lf 128655344124075) (lf 128655344124075)) (lf 120410617757850) (lf 3350935) (lf 119858310889516)) (node (node (lf 105015642841255) (lf 101166881308708) (lf 105015642841255) (lf 105015642841255)) (lf 128108608413863) (lf 3375473) (lf 1026938369496236084))) (node (node (node (lf 84022336846697872777953286) (lf 128656551526476) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 119860593524939) (lf 2023635) (lf 131951596797976)) (node (node (lf 14966841503) (lf 1026943867054456904) (lf 14966841503) (lf 14966841503)) (lf 22817710162) (lf 3293449) (lf 1144008871808172072)) (node (node (lf 3288719403) (lf 8855491120846208843872) (lf 3288719403) (lf 3288719403)) (lf 122610245099679) (lf 3490125) (lf 9371864818334892130348)) (node (node (lf 1531963) (lf 127555698294832) (lf 1531963) (lf 1531963)) (lf 131957033582820) (lf 3187075) (lf 1053968763756265524)))) (node (node (node (node (lf 106507) (lf 8855392018564662329398) (lf 106507) (lf 106507)) (lf 69823216672815) (lf 1957999) (lf 12214255623)) (node (node (lf 85231410240267290920763402) (lf 123159932829786) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 6375989319) (lf 17114783975) (lf 9371954879332323426328)) (node (node (lf 2885984291) (lf 9371909871923351961676) (lf 2885984291) (lf 2885984291)) (lf 15101255893) (lf 3326231) (lf 16107044904)) (node (node (lf 62125695688745) (lf 130854232637448) (lf 62125695688745) (lf 62125695688745)) (lf 1843361) (lf 3162463) (lf 14227767348))) (node (node (node (lf 1695903) (lf 126456320278586) (lf 1695903) (lf 1695903)) (lf 1876173) (lf 140203773452495) (lf 15704342539)) (node (node (lf 18143888187405) (lf 136354743648356) (lf 18143888187405) (lf 18143888187405)) (lf 62127843418185) (lf 69826438225983) (lf 1008892084880834588)) (node (node (lf 26940786663433) (lf 8412697199984778100822) (lf 26940786663433) (lf 26940786663433)) (lf 52232909840411) (lf 3244337) (lf 100067101294636)) (node (node (lf 3691421747) (lf 828753600967917590) (lf 3691421747) (lf 3691421747)) (lf 1892455) (lf 3506533) (lf 981896874993221684))) (node (node (node (lf 14027202705) (lf 15033172040) (lf 14027202705) (lf 14027202705)) (lf 1663051) (lf 16175194289) (lf 8412490000317058220056)) (node (node (lf 6375596059) (lf 1008923970718318664) (lf 6375596059) (lf 6375596059)) (lf 1080978823360118928) (lf 139654621692128) (lf 136349911810076)) (node (node (lf 26941055131661) (lf 8855446081551400173658) (lf 26941055131661) (lf 26941055131661)) (lf 53332690001999) (lf 3227975) (lf 128654404042796)) (node (node (lf 135802505322647) (lf 828759099599880230) (lf 135802505322647) (lf 135802505322647)) (lf 135805189808295) (lf 3482023) (lf 1026940568519524404))) (node (node (node (lf 118209782210711) (lf 119860995244116) (lf 118209782210711) (lf 118209782210711)) (lf 128657491869899) (lf 1728691) (lf 1080947480969412632)) (node (node (lf 53328528744465) (lf 1053968763756265544) (lf 53328528744465) (lf 53328528744465)) (lf 22817710100) (lf 3244301) (lf 119852807651368)) (node (node (lf 4228243499) (lf 9372063005305799114848) (lf 4228243499) (lf 4228243499)) (lf 8265145767599913156766) (lf 3260753) (lf 8412724198492798189612)) (node (node (lf 105015911276699) (lf 127556637884486) (lf 105015911276699) (lf 105015911276699)) (lf 1925227) (lf 3383707) (lf 1144042956669141044)))) (node (node (node (node (lf 9887652997286160605194) (lf 9371909859828724056118) (lf 9887652997286160605194) (lf 9887652997286160605194)) (lf 105015911309487) (lf 62129856929839) (lf 589835)) (node (node (lf 120407194837147) (lf 131956025983066) (lf 120407194837147) (lf 120407194837147)) (lf 14966989007) (lf 16577781943) (lf 85765396955164)) (node (node (lf 55528357437477) (lf 8412724216084984234060) (lf 55528357437477) (lf 55528357437477)) (lf 15101255833) (lf 3277083) (lf 1008918473160097832)) (node (node (lf 11215841098488869093392) (lf 101165136265236) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 7181492323) (lf 3318163) (lf 15301640244))) (node (node (node (lf 1140957193) (lf 139650460008506) (lf 1140957193) (lf 1140957193)) (lf 56630687899719) (lf 9372026984762365821102) (lf 117653516124167)) (node (node (lf 10738704538) (lf 131957099724906) (lf 10738704538) (lf 10738704538)) (lf 62128917192721) (lf 1720444884026638398) (lf 100066027552796)) (node (node (lf 58827831877675) (lf 8412724221582542372950) (lf 58827831877675) (lf 58827831877675)) (lf 1558295504352788506) (lf 3506485) (lf 8633895976193365557292)) (node (node (lf 3557072917) (lf 936849887629803542) (lf 3557072917) (lf 3557072917)) (lf 131407277777123) (lf 3359083) (lf 1026937269984591924))) (node (node (node (lf 29139004497941) (lf 16107044936) (lf 29139004497941) (lf 29139004497941)) (lf 99739700883462732043010058) (lf 16174948529) (lf 1080947480969248792)) (node (node (lf 10805829787) (lf 1117010363385823304) (lf 10805829787) (lf 10805829787)) (lf 5839167571) (lf 3482023) (lf 8855392004271011168284)) (node (node (lf 3288703013) (lf 8855473103149164445786) (lf 3288703013) (lf 3288703013)) (lf 69825364451415) (lf 3457353) (lf 918828887084433452)) (node (node (lf 9076626847213796245654) (lf 936849888703545382) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 9076843046387410583718) (lf 3252619) (lf 1144034160575987764))) (node (node (node (lf 963870386419859607) (lf 128657088397396) (lf 963870386419859607) (lf 963870386419859607)) (lf 182524098199564) (lf 8121147495) (lf 9150503878454858579992)) (node (node (lf 88521357631641) (lf 1117021358502264904) (lf 88521357631641) (lf 88521357631641)) (lf 52232641372183) (lf 3211535) (lf 12214255656)) (node (node (lf 11879702699) (lf 15569420296) (lf 11879702699) (lf 11879702699)) (lf 1843297) (lf 3424597) (lf 12214255668)) (node (node (lf 104466155454618) (lf 127557308973136) (lf 104466155454618) (lf 104466155454618)) (lf 1630363545429098538) (lf 3506559) (lf 112162400469046))))))
set_option maxRecDepth 524288 in
private def p19531 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17fa592ca9105e215fc2fd4b2385d60d2a590c41b09752c7e0c4822e963b0eac58dc56b0b852c661aa8384962f15f42d883ab08ce0bba1a0c35f06812c5616f857d05dd2c4e05080c49623105c25c4b0f80ea2c362508314961712840ee4b0986b20e12583c57f05ed2c162bf82ee96070d445354b01828e080a57fc41b08012bf61d1840e95f709ac1a44af98afa0d6457bc5a507052bd6050834a95e70d5419e4af18bd612a2577c18904592bb62f184a895570ba41a44107834a2aaa080c107020200ea575c14708212ba61d183b495cf051c0fe4ae58ada164a571c01d00362b52570c40315bf129456ec5e50b852b6e5508ad98b222b5e2f284a895ab0e742014ad385c20cfa568c4990991148e07c8523003d155627a8554959f143c2794acd816e007a565c3a5081d2b265578012958f0dac562c2eb06912b0e07380a494fb03840884a578306295a4fec03514f9019e105806693e70a3c14589fd13e60f1c1244ac1851a13f255fc31114452ace0c181a8954b2a8c0104a838a1e2a0a547c18503512a1626a81b094f705e45434a31845a08bc0dd82028bef03bc2fb452389ea148a2f3c2ad0bcd075e0eb81d108f117de0c88a308a17142c27b45f3951e03ea2f3c4c70bcd17be27e8a828bcf064422045df83de025a2eec4eb0029176615582488baf035c27e44c38322130c11741e18b560e0a0ecc1d908e207822e6c017156514b6146852c8b97005c55245c9819a2a122e2c0cd14f5005600380148023001c0084013800e004a04bc019012d04a600581288047005c0114025802e00920a0c01b0281026600c80988137006404d4243801a090a00fc017003d098600e8260848300341204245801a0912038c00900e101be004806e84bf007412f4263803a098a010c017004116ee15c827c84cb007413245b38bce17722d6c5e70b7516262f385888ad7179c2d945638be615aa285c5df0a1513f62f784fc8aa317bc2b145418aa215022d5c5ad0b5516562d685948b1716b42c545838b5a160a2b7c5ad0add15862d685608b7f175c2e245bd8bae16f22b6c5d70ad9157e2eb855e8b6b175c2da446b8bee11aa2dcc5f70b7d16862fb85b88a9f153c2e6459f8a9e16822bcc54f0af116762cf85ca8a9317242ce45278b92149a235c5d908d508462a48210945f032c5174a2d80aa28b2517c01900b602b404b4391872228ba55ec39505b12aee1bd837d15730bac1a7454d8b3e153228cc5ef0a312ade00b804302c2007a55ac1211441140e070803a805b140c0164ab39516008a286c5c90a192ac622382c2955f154c273493992c625541ac89388be315542b2c5f10ac92ab60bf803a9557069c01d4539805a14e40384aa9806606c2280c02d0a0213ac00a45078a0e00b2542c007011201c227ec4fd0059176e2f985db08d514de275853694f70224023813702e20002296c381058d00060038a850b3e14b4094800114f52a1600384ef00211366289851c800b00140168a8509b12a9e01c82d88ab7153c2ad4a8b951600b227fc4ff00592a96003803f003e004c551c4eb09ed2a86171835306752a7e1a9896c953b060c1164a9b85c20bba54cc2051071151e2f98546952f15e42a784fa952b11f41aa85448a5f175c2974a7185c229c2270c4e10b052a4e2fc858f8be6163a2f2c5e70bc91416282802c8afb17cc2be4a91890e0d6425e45f58bee17d45354a8f8a4a13ae2ef84ea80e70024016853900e52a3602a8395022113d62f884f48a6b14d40d04a8b89fa17bc2794a89808605840d04a878a0200b22abc5df0aad286e14d803a8a27177c28945398a26177c28044db89b614e2287c5ef0a1d14ae008802d1436139a28fc5c90a3d067e295819e8a3717c428d45538bde154a542c5f109fd2a0e29080fa9503013453fc0f9005a286c2904a7d805e06a253dc06f0022143c2f784e68a1317c42844a79809a29d253bc5f90b8317cc2e04a75833e14d60168535143717bc27e45d58bfa112c26fc4df0ba9137626e85e5095508ae23e8a1a845308ac01a822894e700dc116454585762902271c4e30a8929c61788a6f8b0612a4270c4e10bd5139627285f494db11fc2524a6b88fa12f229dc5f30a75139627285e1095129a6245823f0601299e01c837c94cb11f42544a63891212f22a1c5f70a8529861c1857d0be6169252fc0f10181297617082f08bbb1774235457f8bce15fa52dc57b0b1b17dc2c64a598b1a17dc2f04a5780a606a252ac46b0b22179c2ee4a53860215ec2c3c5f70b0d29460a68200949f062c0a64a4d891e292e0368302949306240a54a47830e0532522c4b90892290e2fa85f70b9d290625282db870617942f385a685a70b4c01982da947f0b7c1774a3d854609da2a5c4d309aa0fd2295c52b0bde14d20d1c1730346087429a85ef0a9528ee124849d048d14562e485149473092451bc3c1079611e251ac2a3048d28ce152827694630ab401d4a2f853e165e0728376822717bc2cb410d822600bc0864a2d87220a7c16c4a2b80a606c2514c1850881289e151826e86f30394084437586f200dc1ba4a2585060a6c1374a23853a091a510c4a7075a287e2f185b18be616c250ec259067d286e25384bb0bc228662fb85f4942f12042544a15890612a2509c35314230b8c19c4a0d856a2832507c2b70576248a506c23f04a5) (ReplayFast.packedGroup 6 0x11f456c4c4f841a1b3a626c6d304ed312e10686be98930d542fa4c3f873a2ad22d1c58d0b451b4e61f86d2988f29bc17b4c458312053a621c797188308144164c3f9626305e0a7817f02d50eee11f83ba8da7305c3694405873e10942024c3b88362f9a606c58906011b4e36986c10da6303247bc5830bd629923e8c8f711f91b4e1a5847705ba2c8c0ff82130fa21b4c26a84cf09a6305410686d90dae1b54594c41b04551b4e09e8b291876083436982570d9a084c36c86d50d922a4453b8afe9877132c111820d0dae1b4c36486bf090206dc11b84a90d9e178c1ce85da9653084c26684d1041a1b5c36686d90d92139623e84e515211f461a5847703fe084c591813d04ae30ec61f8b2909a61e8c3d487a515fe106c2df85fd097611f424387d0965330fc1098b28987f095c26587a3046e30fa607c39d181e285261fc79f0f4e1e641ce848115c130ee1a5847703fe084c59184d5099a2ca660e87a9164b1e743578799164a02e45944c179876305a61ec5e514c930ee26784d504ae30ec10686d90da61b5411b8b890d9d30ee26984cf027a095c11b8c12987310845ad4c3781be00ea60bcc17186b1e74619c20d0d9930c623e8425073e2b7c2024c2f95ba29b2616cb1b075930ae58b8c298bc612aa613c47d1441309624c8328982f305c60d4c2382fe06c2610caed183f15f42e082ef08ce100a60dc6c11819306607a866a982f307411b826704ae305c0b58193034e306c09e8c190f460e743cf4c1d8f2e08343634c1b841a1b5436186cf171f2c5c15d8b8e98331e8c20185c10ba21e4c3d282bb089d2c1658285c2982f050c051803a8d83083410286c0982b08343694c138f4e1e8c3cf87a9182329941ce8c0f95ba100a606c6af04121e3a5e8c04717a1177602585dc979312145e44ba980962ea25cfc017173d29f60298a7c80d3016c03441b3883606ca04dc0d701352d660c18b5896c303945b044d980ba13621a0c2e3068114b6027852c950b03ac5424c0b807e008a204c409149d30260c3814a980f0534602c03904e1300e050834c980302845ffc34b08ee080a5fec2a917f70c241234bf985720e0a50bc20b0c2113865d584e1142d2fde0508bea97eb06ec0ed4bf382420eb25f8cad914252fbe0c0813097db11d41ef4b45889e2d1425549fb840a19624f4c9fb140a0fec4f448fb91ee23ec20c890091ef108420d88f697d70ba41a545cd808a0a3c2e64be788fa2f9a2ecc3c70bb12cfe01f8b3f00212a16152834506f510f60298a85022110ee21d803908792fa60a38164800b006402e80d300092e6e23f839b1736129a5f3c4e509712f9625881ec97c72d1c25245238082148a5f0c4ab17bf0b845e24bdd81b60bfc0384bdb88b228b2037c0db00dd2f661c982d495e3146429080f88b170c042c58af097af02dc020802097ab12840f14069816601a25e9cb45089117160e285c497a302242f98010979f05840114bcd8bd212aa5e5c3630b3e145a094c3970659045608a8128979310841dd43e187c2094a4d0c33713412f1e2388314978b138417745f58bea29925e1c1610a692f060508ba4977f129423585e087c315842f543dd87c211b41ee4bbd89c228fa5ddc47d09712ee61cc83aa976f09ac2074bb58462097a285c50b00d115561cd83aa8a6f155401041a18a6e06824dac0851301267e4da80890116267a4dac9a3010e26d25d9c4b903c307842ff4bb1826e04d44e74baf87420f7a5d6c13513a12eae0318b2a975313b45d3c25100252e960dd81fe8bbb0b042ee8574974710cc1d283d89743016c0598098973f05d40218a8681370cdc04d4b9d8012036c28246dd84ce2b1a35cc2a7080e09c2340c5bf0b25191635c86810c8a018c36e468180be019434046b98cba1ae403087be9737178c5ccc5b107552e5e1738585894211e22a0c2f70b0216142da8541075e11a40e04b95873a0eaa5c9c07509422cee175834916660c52232c0e3167506ce1aa81b308ce119429fc3fd14ee12e20d9c35503662e1a29ec121038214f429f85b50b060eb423382f09723119c1d74b8f8ba2113a5c6c27d0ade16da5c5c26905092e2620d8b1d873a2c741fe4b8786aa0ce25c2c41917070e7c1fe4b818326112a5bfc9d513ba0fec4f24b7d8ad6174a5bdc2b708912de60de847896ef286425d4b758b060bba5b9c42b0b3a14125b8c21504552dbe12c8338827f04fc2004b6d84b2100a5b5c2e9069d0efe1df847889c7120c5b541c989c607225b5c1c90bdb12a4271c4e30bd92da62f58a1496cf0d5419d4b658b6617ea5b1c187025917c61488231048a17c41324b61871a0df25afc01d052613f25aec0e903f202925adc48509752d660298b5781c600ea5aac05316a7039401d4b51855609322fac5f50bc12d3e1ce8a20969b287c2534b4b85d62bd25a4c39d075d2d1e2258b4589be17a2564cac904812d0e549833a8a9f09ec01045338a9e14ca5a0c4f3003d2cfe551801e967b012c14485389677062401d4539801214e226cc0d3012e13640384153893e11e208bc16f022e054c0a04b3986222cde0738080966b0c24154824c96670a8c1244b3181d207e40c48226965f0ffc109813d03f906ce2ca85ff0b2616fc20d83fd08c612e20d5c1b3006206aa596c39b07592cae16f82f0964b0b7c5924b2986b22a441c28b278b56)) (q (ReplayFast.packedGroup 6 0x1e7262acb1318d62c4c62a86b298af08343d34c559626315410687a9189a1e7a62ac6cf0db231361ce83ab143e299261ec48111292c960dd81fd04262c94618c49f062a01d4197427f899a134413f4ae19626307213fc27f162631aa13fc27f186204f458982571842083436b86d1073e11fc5704c3184fe04f412b87a90f4e30c43d08c2187420f941da4b2d82422cb205ec5630afa02f213fc4cd04fe04f4589825718d608343678ad50b8615ac5a481210d4109fe268827e983f0ad413e427f84ae2c4c09e8c1f183902f617b80bd04fd307e3d38c6b0f5211f46104c19854609c260ac47703fd2f1e60a80e901da2f1c1014c1583fa080423880e7062902d605a826717fe028c08381669823126423c4c0f86be0ce25c2c1210e112c1e60c86ce960b00dc11748f786b224da3f7c7ef0f2520ee2e1856b17291fbe10288288da70aec1c34403806e01e205ac6d3016a100c3f780a901891fce102883a8fdf00d40a747e9831203a411647b18b1e2bda3c0c20510651b96102883c8dc3081441f4405840a20c2201c0b50da604f412b87ef0fd21e04201840511021b94442440588061e043f4813d04ae101435a823710f6303c40044038f021fa409e8257046e1b843d8840308c63052370c6e115aa22623c0c7e904ae1e043f98881110621dc44284d3036621e23f9c7810996220a3c0c2370fd21e0409e82570fe623dc3d88b8515fe2b5445a48f7913e2264451839d15fe170c2b58bf30e1d1fce09e8257099622843d88403073a22da3f4c87f113a0b843f987e8820b041406347e991ee227443f82570fd222a426988c08fd30b843f488c291ef132c46047ef8da602d409e8257046e13343f788f7160a304460f887b027a0e7420185c70b2a2c1c26a8878960f2c1c5794c1f88fa095c60a4a7180c629c2608c88504ae1ec45c2c403073a22e2582c4d11192220c12b87b115aa134412b8b0509aa25aa582c2e10fd123de11b88f7114611f409e8257113229661ce8ae091ef134445047ef8da602d4266889d10fe135417087ef0fe72f1425547ef85c2134412b897112f61fa61aa8b870b1e16943dfc3850f1303c4063478585c223da3c0c237027a095c3f787810f0a1e243f487b10f7e1f145c487c88fd3100c1ce87ed15fe1fa23d8c25717091e263eb87db17121f7a3c2c2570fb21f0c3fb87850fea11f460a47858fb21f0c17087f70fe6095c26987e5170e164c26f87b08f0304f412b84cb1822101435a87850f121efc3e38c0f0f011e2660f82e1160a29643c44c1f987a1faa3c2c7d70fba303c3c240ff81fe00ea608c4cb0fb21f0c3fa82e1080a1ad452c878a8fdf04f426687ef0f2e135412b8c1105c2307c62a87e1187b0e742018b858b8e16545c24c1f8fda2c161ce8b050805304626882570fae1f7460887de8fdf1fbc3e14c158952178c2c78b8595a62c1e04a80c495b3118c25248f791ee0bba52ccbc514291ad611186b494ab316c1aa85ff8b2a17fc25c47ef84ae135462b40b5816a306a35ac49b09910bce24b83e2816b1b4c09e8257183e0bcc05a86b48d771eec3f787c28d6b22ec35986b5160e305235bcad918b51ad635987a30dca1ea2359c95f0f4d136663f8401987a17ea05ac257099e31ac05a820d1866307436b86cb05c2100426c84c915a211ec24d84970d921afc3688a13036e0e7c52a44d985c207bc10982230d7e06dc24184e30952178c2be858f05e22b4c50984d8880304f412b84170dc21002356c05505b102d663587a7183a133c0a18a3d027a095c3d280b50d6a1adc35d849909361acc3568a1314b2285235dca3d027a095c20284c904461ab450a85e30b822e142018c4d0d7502d63cd80b5170a100420187a1082e31361cc849707c61324111812a89b3018c26c4b078dca318a4afc20d0dad22ee63287a48fdf31ec3e446e595fe11f456f46e189ba170a202c2a704ed0bce60f86d3147a04f412b84cb189a0a9c26986e515261fbc62f82f3183a2a4c6198c690dc2316c2c985bf080a22ea370c6e112be01942028b070b850bce1798c7c98bf318c3d447ef947a2a4c26984cb04ae30543f74c5d842602540ff4a9387ce0e8463646e589a6132c09e825718d631bc6198c1d18c631a462e820d0dc91fc60da81fe8fc717042bfc5d108910bce3f887e30d6e1f5420280b585c2170c2e3857f0b2a0cfc05a82f28fe3317c3f88aff036617043d785d1057611223f8c7db18ee1fc23f7c7e50fe61fdc3e187d90fde0d5462d8a9318ff121421084b898fb1eec63dc7c503661ef263cc39d17e531de62d8681080931761ce8403041a171c62e86e098eb2cb4225813307791ec63d88c73832605aa3d8c44f05761ec2638c057036131be3ce87a90f4a06cc3cd4c6d89260f62635cc150f4531a60d98c67841a1b2a632c20d0da9318e10686d891f3106c21288f898c3049c0e54c5f883610943f84c1f8da6307c6264c5d8b2a316e1708b8698b31e6c3cb879d0f4e1ea4628c2e118a22e1a60fc2a7006e133426a8c1f02d5296e1708a5b15a5315e3ec87e50fee31561708b8714b7296c1774c1f89a228f409e8257014e08dc62a845b182a315c60e82131866307c10685f90d961b5c36c835514d5315e09e825703fe11c423a83d9183a083460f86d70da2178c5364c5589a2304e09e8c1298a70194031864098a3) (ReplayFast.packedGroup 6 0x1d940c4878b88ee1e1e1a7877b854a09c23bcc7470a8a1d623b2c0a117920d3239dc09514bd1ce60c7812a8d7704f463044dd846e1aec11c84dd0e721cec3dc87b30f8e1f7439e87f48e771aec11b823909ba1ce43b2879b0f2a1e4c170873b153609642c18b690f151db617082b50e762a6c12c857d0fb22bda3b2c6bb04721e5a39cc7870fce1ef42d187d48d77137411b80ab196e1aec10587390eea1dec3b687650e7b0b843bc473b856a1cf239cc20b0e721da439d876109060ad425485e30bd6158c2be85ab05020bdc1c1838700c6148e06885228e73082c3a485a30e711cfe2be8a9a8e730b8439c873f0ef30ad412c873d85de09f42b685808d77082c3bc873d0ee2168e2418a6f1535137611b8a5b047213746418c07012a133452783510b461e743cd82e1195216941c187ab0f49168e3da87ad0f761f0c65587bc89bb296c11b85a30f3a13743dc87f90f661f743fa8259056a316c572827c89bb1e6c26e85910f521e8c3ca825918b5168e11c87b50f921eb43dd87c30f7a09641aa82b50d761f0465e85a294b7296c6364a4f949e1ad203ac07517a932f604a83e5195932ee1708a1c94b708dc65d8c83012a32dc10586cd0e921d3c12c8a5a995b32b41da41538742054a65dc237196e1adc1058c690d9a1d243a78cb984b231425b3c2e116cd32de11c8718996b0db45a54cb38e321e5a658c199168d32be0db8483038d32b623a81888fef0a941be47ab85720aec3d547d98fee0d543ec4c9984b20ad464c47b195420d4c3d84cab84b20ad42d14c0d873e10641ff47df890612043c145a38706168c19e47d3981a169a3e5c7cb0fbe0d4c3e947cb86b20d543e542db86aa0b6c5324bd3856e2f4a654c58f0f461e5450e879a994f320c0f1809d00f532960198376967b007459e4ca3890612044014ca1807200cc0d64403947a09cc2018314993f0ae412c8c9890371204241881a83c706ec111849b148e078a204c1bb0d6a088c24d81fd081211e216dc2b505b5327620d8bba993709640d94c9986a61ec45094c9785720ad44744bb3890e2eca47ec2b9056a23f264ac39f084a2cbc5ad4c93883611220f0c35903c22eea648c2b5140d322623e841b1911323e23e8355148132361ac888695af2b5c2e94b47968e2992645c42108910f7e1ef83db05570aac1234a51806a03bc5284c8997a612a2643c35f0971303e1718c0e990b0254641c1bb044607fa603c1bb044607f25e4cc01046e301a52cc23f17910c0618085898b121642035ca5900d609d263bc079062901ae0358bf718d602f626880bc91ef0d5447b46ed824604843764c6386be0d544a24a47948e07f20c4c18904052e661ce8b98817b02f452c8274989f0ad41c14c2f84161d1a510cc7d14411bae09186ea95bf06ec5cb49e786be24fa4afc47503f91b6608f86fc817b01ac5fb86b3017a257c0358bf704ae308426686d1185e1b624afc20d017a095c26687a908fa30843d08adf13cd1c9624e84788d57047439240bd92be01ac5fb86ab12be01ac5fb80bc94b308d4035495f80d62fdc52c895f14b201ac5fb84cd18c611f4627839d041a2ad43504a598f4e13343d4847d04ae1e7c0b4813d14b131761aa85910bf62bcc05acc5d14d501ae05a887f09a201aa3e0c7bb0f921ef464187c080d7133405a806b18ee135443b888510f20d5412b8c2114ee21f2641c35514ed31de05a8c77110a31344414b4d969a2e5263bc0b510f529de4f38a7718ed02d626680b496eb2e545ba85b699031aac05e4c7d8246048437440bd817a1aba355c20d0d5531ee09583e2816b134426a80b48ee71dcc10587d88efb1fdc105877c816b01ac05a8257113a22a44618c51118102d626884d5016931de2128485097102d605a806b046e09d2617cc2f13cd31be0db8bbe98cb082c3b840b5816a01ac6324c6d84161d6a634c20b0ea1319612b87d718b21fac105875118a21d6a3f5c20b0e9d1f5e3d486b784161d7205ac06b18da1f5c12b86b7115a22dc4508c5b0b2215ac05a8b488d6f1adc44b82e118ca229235bc47d0d6e313444c47d798da01ac12b87d70fd631a43ee47d78fae1f8463487d48faf313423e86b70fad31b6464806b17c2228a634c2e118cb0bbc2c085bf15aa04f40b44c61836a080a62bc1210ddd31561ac84b880d713340354c318b42178225dc39b08fe2882035c4bb046e01aa609c1bb180b127c0ef427f868e11e2035c27f00d61344592c75b04161e9a321c0630c8509fe592827f00d61aac0508c01069611dc0c4c1ff031205325e3c20b0ea52c9613f825709461abc6098c0095c331a43d444bb80d612ec600827f0d5e1aae10586aa93cf0e7c21283fc8e33082c3a546cd84161d5a25dc06b180d09fe035820d017b083c394406b89a201ac57040b582421c62035c4cd00d62c4c05a84d50d9902d626a8c6500d72c4c635827f016a2c4c1bf8c55180a2c9460c80bd0db21b5c35786a108fa12a42f08a190a8612ec35f81e7036e279c3648bc7045e07f42388315184201ac63086d093cf286423e82df06b211ac5dd83f913cd2c9623b8347040512ee36b847d0376080c0fe834704262a4425d86c9084a30c436840bd84fe02d460c8b1318ae083412b87a90f2a2c943bf8a15017a178a592c40108fa06ec10181fd068e084c59284bb18d310943d04c65841a))) (q (q (ReplayFast.packedGroup 6 0xe741fe436984b22452199c35f06650cd60c1822e86670b8c52542cf88320eea164c369169509ce031854084b716c42bf4225890e122440e41e3859e0b2401d41af8d022872002ca4f0dd6001436680050f4505561398402800b078c3e580050376118c58986ef063607a40aa820b0e6e0e742418ab50dd105560aa87290f5211f441d41558e521e6c0dd877f073a06ec0da8483142a178c2e085db0b460e741a8833506660ff456a841702aa2b4411281f7099a06bc4e241e383c600140dd87cb1626096c3ef839d036a1d643cc82e3177d096e36c872c83c72c4c3e5839d000a06ec3f5820b0e5506ce20d82bb1489046e1af80b4800b1bac00286cd0235001608d87cb000a0e7423e8a208313082c37440058fae0014399831b05ce046c20487cb08c630440f1818903d2027410580790e6e082c1ce84630366120c12d84a90bc617041f684cd0ef10fb624c82e7073a0cc41a88333062a0ff456a8a3d082e04f426689e907820fb2399c11b08121f2c1ce820b0e561f5c64180950f761d32395c74d05c6096c39b440185c202d62f185e10b1e286405a833a82371e8c08d86ef063610243e584630e560d5439984a1080229ac10981ed0f051cce3bf8a150bca317412c82350f291cae08d86ef0f961cac0f187d68b471dfc24185a28e571dfc393c48316991bbe3e58c4d0009046e08d87ca8db31cac3938353142a1eec2f580950b56297c1c245a3899a1e942a28792875b1cec1d6458d82e6014453a41e38636078a204c58d08121faa2c6c79b081302840c443038902120c40c41e383c6329c173830d081100163e580050efa168c2c683028b47082c36c83028af71bf410586ee85e306dc24485b2800b00140d9875303660014105879e82b32a5c1604005800a32d465987cb02b2168c24c82f109321d5c3a78a1f05c215ea178c72d0e660b84178857b0e4d0bc61ce8483142a178c2ed81b503fe07f404a813d05e1168e11185a3143f1d5c3a78737073a0b8412d45a38e5a168c393415999661f2c0028a1f02b11f1e20b87c682b3082c65a875905c212643d181590af7320c6038095027a0bc461441598f4632d43ac82e109321dfc241839d094a2d3c2f181590bb615ec1784a1f84161f2c111877f09061e8c41dcb4f023e1bc23f8c2590b751f1e1a88ad08e7716d45e6449b90762b6a181c7c709550bc62c785c106762b6c15fc351082e132212ec051088e05d429a425b890631ba002c0050dd5023e39d8384800b1fc465987cb099a0014111849b194e078c047878282371ca43d187990de2120408f8b4e800b0014105874d0eae120417881bf169d001639486130f461e943ef87990f360b7c1a98bf1169e129412d825d02b2046c0af85e30bd217842c785c109be161c19d8adb089e0c0c20f82bf00091fc665987cb0142320c3f8820b0e9a1d5c39b848105be0e7463747f18f461e6416f8b748f97118c59247c7943e2d22178c4a90bc615f459582f105c2221a0d7c1af00a6030a2e7cb770b9d1ece016854906c51e0e0dd8a4717e91cd663287d4897b121c171835f168612f2375cc690f39118e2318c6908c61e7235dc1210dd515862b085b68b1b315c39a457b812a1fc2231c1b30ff213443d586bb06422bdc35d8b1308c619543a787570e520e7418c874b00c61ecc52e87370af606ec2c687c70311118e5318b130d762bdc3ac83550f960e7420d87b304161dfc0dd84630f051ece170835509121ecc2fc858f0bb62d9c0da80950311298e10587a28f970c646594783873a112c0aa815f185a2b6a35dc6bb012a13445898af70f061eae53787a48f072be43d5874d0e9e1e0c3ab47ab95f21d6410587990f461e0e2438aa1083617fa3acc20b0f351aee52787ab09962c4c57b86bb09a21e0c10981ff036a2be410587370e9a1d643a787570912298a3c1c4cb16262bdc35d84d114de1b3457c839d083612fc2fc85fb0b822b6c09e8203036a082c39b874d0e9e122417185b28d771eac3e584d10d76084c0ff81b50f061e6c3d1877f0f4a1e64531c39d0f660b8c5b246bb8f96134435d87a28f07121c24487828d770e743cd877f0f4a1e642448a6308360b8c2fc85c10bb61aec56d468586aa0d643424af986aa323257bc4cb0fad2b96212875495b70e741ff464b823e192a537c20b0eb129865be844e94b70e7c2468419024e0ef21bbc2a506ed2946569868107f9293e0d987f8949b02845b547f9978e1e7a3dccc2f0f251e2e3f5879a8ecb1b343d144dd856e09f20d9c23709ba06cc26580a10eca29443dc878a8feb0aec5a247bb89022b6a0d9c7bb03651f9e15683768fbb066438545898b12284a3ecc1990e1d1db622585d10eda173a139c2a504e51f2620d8b468f8f02545b3476d8b82286464a41b3846e1db40d987948edb06cc11c876c8f872be451f476d8f3a1e6c3cb876d0f251f0615a8a6115351eee26584dc8d6f0ae415a885e8367137426581b287d70b8c1a98a4c83670fac0d980a1195906ce63484dd04161adc366874f046e1d2412c81b309a21d621f5cc6909ba0fac1f3820b0d6e1b343ac87470eaa106c15d8485148a0d441aa87650e9d1e2e3c58203163e07fa3dcc0a10f5706ec0c445a18b42173a25cc75103321c42231c5d10b9e170450c84b9097e118c59744dd89ba08dc3d547b38836122425c47ab8142) (ReplayFast.packedGroup 6 0x14c2814c6585060b5a0e7c49f039e0f4c23c4c63803605dc54345338306038c21e43c5809600520a0c179028214cc21443bf878a0efa228c74308a10c3e187830508f1209650a88248e87082c102874293f727ec3314c61853213f262dc003048131664e989e3026a26525f7cbef030e1bba62bc20301d207f2616c64d0e2203d43504c298de231f43894c15864e0c841ba472585ce1c92601c2b9070d26a604389a897db11c45f64bff815e03ea1ecc497074a0f625f8c41b19612ab60b48aad02d52e262408b4c8fc30a1412b8b888eef0394546472f9546302a038c05901b601c22cbc3450b2d1bb637c87e1023e1cba355c6ed0d561dda557caaf159114de0228ac904f614da5eac4f500412f3e06c88388d17014c0b546858d0a1a2c34b4bcd874a10420e2c9e3138207144f84bc9874a10c420849f3832627ca5e3c30914690b7e11e82de95db2c5c576418d88f206341f143d988620f620c6c18d039e04aa530ca6107612efe1358c02888703ac22140fd870203f25d8c3551775294e240835314810b7e51f82df14a52dbe1718b6e84ff09fc10146ef874a1bba5d5c421090a29125c9c42f15952e0e01f801496fb062c0a74b77853a093256bcad7089d017602e807096eb017404c4b71854a0d141374b6b8662029a5b4c3c308f12d9609c8010848708c4148824284bb0a3c0b0825c968b0e841f383b4830f061c0954b4381c20302127c2a3049d28a60c28aa914512cfe14c828f07052cbe14c842c8397002400581ca963f09ac1a7418f831e04c2587c57d1755068602481a100292bde1a9838495cb0a941374ae18836096c5a4458d851a03742c643e187c2129253ac051051a29d24f9c5bf13e51f8e3f183fc95a30db456243b9877227da17ac5b10afa0ec40df82f4829305240a180048a03001c280451b80b602b402380990a36004a566c18700752b26148823104812a5e02d80cb01312a3e1d18410950b0e945754a6f8142305252fc257081d292e2058270941b11d423681de93fb06ec57349f395b617ee09e81648b5b0e6c2fc85fb0bfa16c42d684df18e927a6575814712bd20a622b816a810b021441449b580862f3a4cfc04115990a2614489f29053033441c45c981122ea412885150b92000c56448198b620ec221fc031006610fa405c41118120f8a05fc0bf166e024a3efc47508da077228dc51b09d11f061a4834f158e03ac01d40758472308403a47bd81be02a203ac075103104fe631880b12b101d609f80750f7a0ed41d1875c8f7b116c0b5407589aa0ca409f808302a202ac0b4816b16c6116c1da8475018a07e403a81e713c6274c4ca899d026a2cfa3c1c7bd15361f523aec16902d606940a74757933e260c4da897c827f135409f475595361d3a377c42f082104fe11c813e8d1b038c4f48110827f04fc592444381de07fa09fc7d71842110c00287df0d1a1f0411b868d088604fa346c237088600144144451840e1e3a1bec29f06f904fe3bd813f0d1a0ca2221cae90886114457e84530509114622187d704d6095c3ab8c5888871e0c377826f0746114422184108e030814417444387ca12ac22180c7018a037c54280a1029600c40888b630bd2157c3808b93141a082c3aa87508e03079c3ac8701040e1ba2377c25704da1f5c377875784161d5a221cc21088515061ee85411469110e52f800508861d723e0cac50651110e52f8443000a292c4fe80c700a6044422d8a6f06a21f02537c0911406281425b89f0929b117c142458585d616123e5c03912991a36175868c827f00143e5813e8d1b0d2460c868c94c705fc0c2841094bf0e8c22d83b4905320a43eb4a4f81ce01ea525c9e91565110e2218a8e929b00cc0d4483f81ce01e21b4c93b06d2253241cc05900e11fae0c6812c8f970bac19447578e961d44628874e827f1fac1a8834904ae04fc3ab82070f9504fe53285e30b8204fc41b8b83107104fe53285e30b822dc4406813f0e6d1d763ae8207107d291e01d809f86de027c1a548298dde08144168829106620c441c873d1055072623e81c914c928363ce87930f321e5450687a0946320ec37f4a21840e20f23acc759130a2ec44e64a1f9536225a4f4c031005e08b24e2c1510fad1d562f4855f0e8e1d543a48a0d0e990c4e189830708f11d5e5728756888700c401984428f07114457e47598eb21e0a466c29f05a920ee10a8700903b0ad41c3481989aa0cba405c35912751f7e1a887de8fd72f9c2fa87eb042a1f2a3f5c80d084a202a3efc6e50f832f9c3e082050f9720e421288368f832b843d14759827204cc4c3472b856a095236cc99513de04de09b89e28b8b272c4ca89c113e227bc2e289e28d231b6437846878d0e22b2346c32f161e0ca2343c7590e551a16342868d06be1a1a345c69106a61a2a3c1c9d71762262a372c6e50f4d1df6416821510011de603b8b0c8eb322841aa88ac8dc31b843d4422588fa089239dc033006e0442399c091018d03fe08180fe8e5b038c116472b90e6228444187c110c11bbe3ce87930f361e543cb83550f811b661028700898f0e8c0a384110db202845ff82010322131c0778a308db308dc1d186cd828e104420a8681854e09ba2d1c2bb192e23322bfc41b148906b60bf81ac8a8312741ed446381420d3a204c161167d100e0f681d887db00c4017822e8777)) (q (ReplayFast.packedGroup 6 0xbc01b82d88b47279c4b6458b94da2b74606456f80d62aaa2b0ca050772278a1fdc3f90c8e019432f43e580ae0b621edc47108ea0f6a1f0c26b15950da612383e286070fcc574422d8572113a0c8c19104590c060a28412802300fc00842db90fa109443f423d841a1b120bbc17b02ee27520a6c7cf040a2122049c31b146a0aac23a840f012504fe241847d103d024e0a6809306360c941918083046a04fa0e6c225091e209a09fca35048e0aa45558a23047a0c0409f81cd07f60b6c4708917056a09643bc823912950b6e433835504b2281c15a8852839b08f41fd88db129e0b6c488413f827e0b8c1a981cd125223fc4bd8c4f090e1f4a09fc36912a2237c48a813f192107361a981cd125a326448341cd890e07344394301946a091c1548aab047a0c044b889450d7a1a5c491848703990c0611e830112e625041af847d05c6162a180c889047a12041718301124a0d7c2c54301890208f40e6835f115d0736171830116dd0536049831b146a092c1558325064608f42668235159608e40a681cd11e6235c4778b8911e107360e68971124625ac4ba8259073a283c36f41cd839a0c0c4b4893f056e12041f0430386060adc4a18b8912dd0736486891f171224820a6c14d039a0f941fdc48105c60d4c2c543e587ca244c488890f05762e542b0825287cb0ad41818949128e096412985bb0ac61572181c2530aba157c2d885e9135d073644983530606313c15a81cc860724ac15d8383039b16a4129414d829a23fc46f8903193e234a0a6c14d11a2236c47e8a52829b053446788f5193e23620a6c39d169a0eac24085b711ba232c2b787f081270c6c12382a9055611c40a684c9046a024a0a6c1cd0636091c51a82a91556092c1558325029a23b446a88eb09020c0c5c988e7184223945a7871d02421eba181caab0b4623a461d88e6829b073418d8247146a0aa4555803904960aac192832306061b8c49a895915962aac4aa83fb029a30ec4ab414d92aa0f940a68be687f72e244a9414d88ea11c41ed8a0907f627ac0a7814d037632b2371c31b146a091c1548aab06460c940e6824b06061b8c11a8aab14ca17ac2d58c4f10d11b8e55588a0860724f44b3895b09020c0c2a2896486072e4c4b18b89184225720e6c31b048e28d41548aab05560c941918471047a08d40e684c90b460c0c47186e30e6a247415a895a8e6b238c39a823917851cd61ac82b512151b8e1f0848108fa24f22d1c475081d0c0e09f896683e70aec15b8918839b0c6c1558a3508ea103c18d8a35048e0aa411a8aab064a0c8c049823912722f0c5e5893d1276313449b4093863628d412382a9155600dc0198039047a1334192831b06460c0c0f981cd03a2031408780928607089c0fa81f702d2031439a83030dc6083c3ba43038b460c0c1f0885497970d644ae8b8912cd2f0e4a986bd126a2e244aa404181960102423c055108d20ce24288328a37032c28d4bb5890e31525c6c291176911460a884509703038463a4b7d81c22df25b9c03f00252a5e0568a9696a7039c05447c185d61f02144c28705110cce2438332817b0fdc05e48e391aa23b41ac88e295ef2f2c41c4ad9946a288c14242fd868a0bf2020c04117fd0176069805c9543055c00f4a4785363192521c043178528f61a28a32937f037425b8b728b4f313c2d285a70b6217944d7cad9075525de0fd81668b53157c2d440b1954202c457b413b824e04ea48dc4210b5a31fa423c2a116ad20ce1cf842507791fde3e0826d148d1f962188aca84b7106c12d8b948b9f173c224411180a604420eec1dd0fd6077a1fec9c7136e02244c341af84b206bc1fe4707840a1c1a25fc4bf14862e022e4c28b0b91146e045851a8213014c084418f8792063a066c0cd17a11f5620d8ada8f9b03d440e469792ee0c9434b4779873a1b7e5c683aa8b47168c64b891a8d7b04fc4bb4547947a31b43774541828e05a229ac2b90891138e2178a8486e70dcc3bc43f987f2018403186bc87f31b7c02f87c486ef0a945a94361937e26bc043899085fb03ac1bb41f3837602a20e3c46f08ee07720dcc01702de055c29a4141899a01d2092c1bb0fed046666684710232331c532811b08de11c424e8119092e1fdc44b411b85c6046a08cc49d02321f344234119906633246638215023217d41af82050fa904666648cc7042a17d4667835117d602542378349198e0d8466487e5042a06e423d83b714ca138c11585e30bc20bf420b85470bb6150c10381f3038e04641fc8141024a1114249846d07ea15023f2c215037211ec53284e3045617d42f182fd082e0d442a385db17d6025410281f3027a0fe454787e4999f12742498328999b127444447cd840a1f32665c2570509332624f880695eb01d426b47f795ea118c22187f6998f125c4574cc5828e1052661c26b0829330623a846d03b532fe14680dd09f92d5e0c88b568cc7198433882150cc52b060278ac0997b10ec22082a7082932de1348aca9963031c5ae4597871a165a656c18702d132ae2ce842a995309441e24abd80aa114c1508abc96fb023403d4b5f81a22d7a2cbc2a50b2d2da62058b7c879b0f345b4409b83de026a653c1ff029d0f5e1e983d708f13236147817d150d31d60468a8c98df0bec5114c6d874a102c1ed4b6580922d92634c04b0a0103b607680808a07) (q (ReplayFast.packedGroup 6 0x300c15c8bf90a6a12d407980f7089e0a640cb85050a9a167410e87750859180609d84a3083a13860a088b2883b04ec24184a50f461c542f182078242206209dc13b040e19821d6c7370efd085e625877e84231a0c255420782761dfc10388090956178c2be82391002018c17b42078dfe1dfc0dfc39d02420eb209dc1bf02761eba0dfc13b037e08e425181eb120e081c10687970f260184007897c840f1b1c49a86ae8277081c09d819d8caa082c32c413b840e04ec0ce84cf0fe619c20cec2070c061804326813b0156120c25285eb0b5617a426f86690422113c2248197033a107410ac3871482034453f42118576199209dc207027619ba103c7cf0f9a04ec10387ab04221fc43e687cf040e1bc4108c48304161d2c2708a710e861d34164874e840f1f3c2678207122205440558483094a178450c85e909be185437886130f522ca420d87c9193a085410b8449033a32fc1084911840e04ec3d2420782761f3c3e68207122224d62418063188d244626788850fe731cc3e4420789062204488820705921fca3e7c7cd0f9d24a6063883382d621240b4482b996a135a3f8c72917e2133c3d4438b87162fda3e6c239037d1cae1fa89c08c8b305c0b445ed8f2219144d141bf8276120c25285e30b62128c0f581bf0bda08641fa800f132917b63358c790cb106fe24184a50bc616c45ca871282771cac09d81be8a5f28cc035413b89aa04ec64041a398a6307209dc4a3065e306c24184a5120e30840a884450bd616ac0f7823302761abc3ce86590f261f343ca413b890612942f585ab0bd216f4297820d047a1b4461988e50c82049c4198c4f103a003c2f680d101ee068c09d47af8c82083432c472b894605040df46b1890612942f185b1172a0d020dfc727037e21ec11a886d0e4e120c25284d5114a19ac38985e90abe2164007872a8d072e642f1411f98fa30a408f87288c8713543f8458d88361f245948c9d0b1a11221fdc86504b221da1fcc3fb07f21a0a29dc2bb0f5d081e3378a71113d07063a48207105506fe24184a50bc614ec335879f036e018c0df81c080cb019432186b080ff01fc59b8b429223244444049258f32083436442cf8f321e8416787a48f232c1c452471d8f22320210cc4a304311206028871c839b12040e6491b890a246a2e4c03f154103f602780fc8a57011c2e441f583ea3112076c1d101d906e6003852a8087010c0dc47f785d61fda245c0d1158103f606880fc859f122c167492390fe19b4587888e8e6f082c39b49218d5e196407a879c86d311bc1b4481f882e207a48fc017148506260c486f08d9f1b3c41a491d94ba2c645178b668fe71fcc3d24919906a245e102879e8e63001439846cf84121b3a489c41b176924463d284e11121078620d81e08da31e8410686d086830d0436748f782560f6a2d1c8f70b4520de10288368147028c488834d08ee110a488c0a3069d2436035834c8d3b1ba434e820b0d3d1e4600287428e8b027c1758c768e631d143c882070e611d0e3a184510e51242e14c89be8bdb17b465747db95361f6a0dfc1bf188d241e378820d0d411ba610786e88e8b0814105874483032d8c0c048ff81fe031a1efc3a107bd23f60dd8c948e0f1c1c37d4181830204b21bdc0ef06f506060c0816491eb1c043cc419185f211e2074c0e903211bde3bd806a85a30b44165803a8b47168c4a9409f85d6027a35dc6bb0ded23c6174847891df2c542fc48d185de30720efc091011a077a426c21f044200ea3f8c4a306591f3e251832e8ec30c445f644398fda08144264437887210dc01d4341841a1e7a17ac35517ee1d8210cc8e505ea216447687fd090623a43f78a6511a2178c2c7885f0c3e187442a879304161d1c47782130432085c3e7834110b91f3e1058a650bd2137c2f185b1083630ec63c87f10f9d0d060a388d50402095c26b809506820c5c42942f590b223b43fe87ef05ea2346050848314ca178c2e0885f0f26082c3a388ef042623441008257027a051c56a885c91df29942f08a19045630e4590841710b62a1442e42f594ca178c42a88510f260b8417a48ed91d2218a21ac433086a00ea475c43317460a8c56548e191c22b2a3dec7bd018923a626587b90fde216443084ab0bc616c45ca854110b91eb652780c48db720fc062436988e60da2321c0650c85196e36d820d0f59019603280610cb5239e0508c8291cb1b0c471c20d0f25238651a83e291bf119c1d548dd84ae2e4a405c3a51015236e26f89f30895236612c8b1c91af2c7c57d826b03f2104c2fb82d1050923560a3895f198923465378462919f11dc23145e78bce07e458f42ad855a2aea2f3c26b1986104c1d285e691972bec5df847304d6330c5ae834c915f10c454247bd8f7a031a3aec16b034a069c06380c5186e0b2c1428269054a01ac3ae484980a6308a40fcbd309490b3e1cf82ce8fe329d42244027804e004a3e9c0d101f5173e20b85ce8f9f120c5f147af88321122179c43105e5130e0a38b01040211d40dd80ef09862baa3bcc47903f6052a159c41d056611223bac127195d1bb613d8c0a8d571aac3764735933a02dc4e5434386862b9209fc481027d1c761478447058d1b8e638803907c91b7e66282a715d51af60c98be8847b08f43ca46979352263232fc2a71495175e00c85d68c8f03a40fb80a48b6f) (ReplayFast.packedGroup 6 0x19ce3cd8a9b196519c63018b130e8519b61d182f30cda16ec3b4876f152a1d7a336c1190ec61dac40f83e28c3b08142f1857d0c3a16ec4218a9b108118764258a9b108910c61d18ae9031e135c1f9861d08611886310804c8cc31f6c3e246218c42128c301862383ce2ba40c786230eb205a431ac849018d188e0f38ae9031e06ac3ac46218946050430145bb8bd2137c2f185630b75187e3da8a9b0f6d18760de844e8c2f13341f940118e5e0042301c04d0b7b32042a08c1a8b7716ec29a82570b7918061e38a2715f916f620b8afc8adf036c57b4543951e2bf40a5803904dd148e0178ca489c31a3c12c867e892f0e9447044318746125c21888e085671264568836d0565132620c82590fc5130661689ca869b09ac58f834d08e613045db42098dae082441e41e383c60a12227c2eb18210ace60c874485330a64159422f83fa315c117441f94421d6a20ec0391609103e39d8b6087f700c40198440870f1df4442418b882a062c20742cf941e0b3a1adca9f12b90d5e1368ac6811326544e5808913810c7e34b89ba861f0f041874315874a1c92167c90311a60ae447942c9885e202a159c6770ce60ae433a429985321a5415b867a831f061c0c78a8e842f085c4c3413f810e26f205cc13f01710a6615a82bb0cf9085e4ed825113bd085665e84108317062c0a5415b939a266c0ad89d4827f23ec09f41e1932a27fc12889f6827f23e4482413b856a24aa05cc7d1120102c661884a6809b0134406813b017202c209dc13b01620134267813f094e178c2be8801147e200a09dc13b064602c6058804d0efe2004102820d0ff61afc5898be1100902c60f08233016107860268807042e01340f087ff0efe200410287fb1626201439e87fc83c302c40268217009a04ec04184a301560c6c0a084ab0bd217ac30b8619100e1ffc401880f09be16ac0f040b1809a04ec4048c2b10020c6c6518b4c809b02c40268764816302c40268c6a816302c410a80b9863e04ea058c04d016222fc09d8215063621fc4548483094a17a426f8083015618d431b85eb0b560a044378bc505c202e444e4281857214d46018bf9089e2cfc0ba80d115010856026888f042a22a409d8323099e21fc4618bbd14c9085602680b1117e120c25285eb0b56031c42e80f10da5078660182b917f214d4068844f06ae05d454040b189060134251813b01620c6c43f8aed09c102c6026888f09aa01344548483094a17ac2d584cd018e230c0788b08809b013411b80b08173027c36e80b9006223fa05cc6dd155902c6358813b0162120c05c81e116262d345f0889883c3120c5a6891881730c6c05c887a8397319c3cd404d809a04ec18f80b081731e5c61f870a809b1c7424184a50bd616ac2f1857d0ac601340a880b10276020c11e88e5186a072c60e80b905ed072e18d813a8173313c15a881d050202e4291404d890612942f1857d0ac60134058813b0946072c0f0821515360866202879a842b0bac0a084d709320db45688c19062a023406341e1894602c402682150906129409d85e30ac6072c2be8a1f090612942f18563039615f40f08a9b10d1078624184a50bd616ac2f484df0bc6158c05581510106128c0a0841d0d6e078210accb515e9072e18d88790f2e2194102882d16260fec60f8850809b120c09d81cb009a0d045768c1c809b020c24184a50bd616ac2f484df01561c9c45286310c5e21ec4368919042a22d429a8c0305722b5c59f804c842b2c4c44c8cb9099a22e20f0c81d189e148c14041cb82760c6c05841bf89460502082c13d0b1502c608280b1053106361718854816302c4191813a81630414241813b010612942f185eb0afa16ac05881bf031a072c357879d0f321e4c3cb87a516560aec05c8386831b120c25285e909be16f40e5879d0f321e4c3d282cf057615141d0844914a607841a884170f361ea455582e9092e28d40c684c88397120c25285e10a8606dc0e584a50bd616ac2f484df11ca083461986c90c0e0b2436a41bf820a02c410c81bf090608520dfc483094a17842a181b7039612942f585ab0bd2137c640820d1866082c1a086c90c0e1b540df88db05761514159841f15ae0e1c1ad8a78816302c414cc483094a178c2be82990f3228fc3cb4299890612942f1820d183a2c5436440b18d62120c25282990f3a1e643c986af0bd616ac2f1858f041202c43c7879b0ade0d4462782330f290a6624184a50bd616ac472820d18661b04364829904661b1214cc2b5189e294c1a8856f0d9508565a6879e820b0a64082813a809b107c026821485330a642518328885b0ba43c38bea85330a6411c872711490a6609d84a305322bd409d8299090612942f585ab0e4e222c45c83590f7d0a6614c84cd0466120c25285eb0b5617a426f80ab01061074216862310ce188443882c985660aec2a28449089e0e1c1ad82c8885b1e2440e441d8c3a187c42f884f0d6e300c29a8bf9089e034459f82c9883e2a0214cc483094a17ac2d588e90e4e133445a82bb0f120e1a10ec79904161d3209dc13b101a04ec336821d027631aa10ec6010276107445987a3090612942f184a31532081410e887f124629c444e82c91055087638a8483094a17ac2d585e10b0e150c2f484df046621bc10e84cf062e0e2c461888f0666227210ec8bf0c6e18d425188a909ae))))) (q (q (q (ReplayFast.packedGroup 6 0x24147803d002e2e742aa859d13b210a41fb81f513aa1d64021464997fa190e10b816380ae275c4c3864302c62d944e6416380aa271c4cd805713ae269427484f502c6267a321c98700aa168c4e3463583f22752311c759037118064e385ef930e168e04589a48aff1f84158825a892f02840a3849689870d34002405f8d461bd402f864e81eb03d4337449d818e20cc0a0c4d10281125e2618c00890f1a2c063447b8286059a10acae7028e11d410a446f89120d542bf4469890e106c6434463808e17ba032c0650cb510be2468485104d100e1ac8bb28763006c53d41c1821a268a0dec601009906462348bf280df01640374133801a00741488a86822b05c40998114823f047c614879f023a1d4a07ac6d501ea22aa05fc0bf029312ac2f185b107622e543d181210e2902fe0a483a5017e127c0dd8190829302fc5c986ef094605240a287bd02d6031c062826d034e30da0a4c49f085e1bbc60481491016292418d8311080502fe37781870946002c0f38b93017e09bc3de81470f96118a05fcb93085e0e94377818708de06f423d84a50bd616ac24e84a303ce2c4c13687ef0c86135405f811901e203fc40e8145038106f61f18479144e2c4c0de446f88de0b9c24b435b86b6168c4a5438f84d62efc1c782848c430e7450e85910ad60eaa30fc3c716a118760fb80a8852f143c2a982ff052e316c5ee435b8b460d6a30bc6170ca9175601a85d48c2f066433745d5805e06c22bdc14502d1151e01c8aa881bf031c06f80c48223044401a8a2a8a171cec3564461800e00344c744418542110222ac9db052e278221acaef153a059a208cb630fd607f206fc0df02210e16168828486f708cc066432f86b20b3e1c18b2718fd0b362108a44859704b40ec4123824619240908652859317545ad41c780ee03940e38b0c824b0ba409242ad85762b8209dc2cf12ea04ec48142698376088c57341238246192a117c47d187905265c98a350591047e1d4811e804b10d4208400b809a0094005814917d2069422b84cd045e11d45754149801600940a4845f02d5052602680250016128c0b5845b17de0a14135826903ce1fbc0f082491476151a005c603009a009400582cd094613343a182ad05620cbc22f8455029207ac4ca89ef094607ac1d489d30d5604e42bd8c8f0d75052616682ad059628940a4432f804a116400541498826052447f400b804a135400584a3046a0cba005c3a90946079c301804d004a13343a182ad095617ac2d582790156142c1f889ff13a61aac1bd89f1018e04bc5c5899d11fe03c44f18017008a00840b68385001632fc279437b93fe10741f6837b1566280c230838116ae272a285c6ef1726031c0a4826901fd118e3ac8188804b180c494802483d320dc3d0402589460ea401281e907ea06ac231434d869a0ab2012c60304f202ac25183a90106079c30b81510c3a0bb418d80c5166e0fd44e0899d1366016428580248c3b12ac2f18617009a2c5c2a08c428c2f0ea40d584a303ce0fd4231c9ef13a606240af81210e510ab62318473055900464ca801113390d36050834c8be30144024899088c709ac23142ad84d62edc5df80a101460ab2180c14713d22b9c100845712ed03ae13582eb15722bec075828508aa0c04168422f828e08ba2f3c417150910c65d88431170d0bce1358cc511aa11cc17940ad94ba2d9c0568b188b7b1674597449b9032178a11ec0cd068208f424d8925183632045c4854118d5126e60d8c810b7a179c61a854118d617c462f8223180e04f424d88e48be33134635449b8b4e1f1c24d45e7983632042a084cf18d6313462f45bd809a320460d8be9028e064c5cd86d117922f342718c5f082e2d1c45d45bb873629620e6c2fb039915560be890a85e7235c2f388ca824b239c09242ef841a1aa2129c555189e0ad45ca835506b209f42f8825282a71b9c10687ec819b08e406682ef0c8a0bcc61083a102a6298c0d88053018e033460d415382d60bba066c2f305de033461081bb02a605a40b5884905ba031c25585e30afa2342177c23905dd162e267871c85df0bcc06684ab0bc615f417782dd02a606ec3a142f385e6162c30b85bb0b7a03343228c070c6a05aa30bc4cd0b79162e2dd858b0e3916ee2dd85bd8946162c57a82f28b170bcc1cb80c685df0bbc65944dd96f61374218c41714bd0bce60d82f30b1616f40668c6b08621b42300c105180d16f617985bb8946185c574458b899a0bca218cc07027a162c45d42f3819a16f425585e30bc2170450c8c6b18be306c47e86d0839300e453940cd8472013406686030946072421882f3098e05042dd84ab0c3a187a2ddc81717c22082179c4310946180c0a085bb15d2128c0c783f30746180417945bb819a07242518603028218842dd80cd039210c4251860302822ba40c7862108fa299425183f30c3e1804105866c8c431e3410587408863072430184a31626050421845bb904620542dd84aa8393033430184a309aa188c37f40cd809a180c0e484c7019a188424184a3094e05043398707040a19c230fc5e30afa1e0c30f85bb0cc119ce37d86f30b761be2338c7050b761c0a0e4c621031103363388603099e1884055804d098e1bc40db822906fe128c0f3871b107626340e48397019a2722338c2390ce2120c25285e30afa19cc10587550e31) (ReplayFast.packedGroup 6 0x21c4db8b7d01da0bec4ed8117159203f2004c0af002a11dc198834b1336005400480ab0c8e276401780a503f6275405789e101ba058c4ef828d007a00ac4eb8053138e261c00383fb18c500ae00a8009015600bc05281fb13aa006c32389d902ee02bc4f080dd0326261c0b189df015e278414680430eb231a2004c16313be02bc4f0828d008600f44cd80d3138e014c4c389d70012045c4ed802b01da26dc09b8b750226270a09bc007002e147428f84eb09f200b45c18195003d044e02989d7130e010c081816f0b9503b61888b7c805702bc08b89db13c2005406b80db01ba270c4db89d903a22ce2004c0d3138e014c4cd80af13c203b4015800907fa276c07ec1f513b903b601e816313be010c05789e1051a266c06989c7130e014c4eb80fd002a0d8c17d8113136e03b44ec817302b903f62cd85990a9213ac27a85771706007c0cc82c681a7058c4ef80af13c20a3400a803d005e0e0406880fd13b2034c4db811306c6166c28980851349044e05789e100660bec17f824713b503f605789e102c6277c4cd80fd015e2784068816313be0e0400b828d008600f42908529022615e41b2852d058212d425b844504f6279421f89dd081605dc00484fd001a276a069c0d101da074417d807906c6020c2cf852901f502be06989c717fa02bc4ed40d381a600bc4c38137010601ec0fbc16f136d04de019803116aa275c4cd89870086058c4ef813704f209ec4ee8b71138602ec2e580b3134904de0218b7309d213d44da89cc8207005423a847108ee00c40a881570205034e0b189df01a60a2c5fe89da82071de44ea40d385f600540b189df005e04dc184830d13b626dc0d0898701a62ea44e38515071a01744e1864703ee1874081836d0d1906864c3816f810e26920aec987002e010c01e815c826f27640198031026e271c5aa89d702e6266c4c38017008600f418689b701b205763ac8500826f261c0b189df01a70c2412689da802b266c0b189df0342276c00a8033006202bc4e38b5501a6275c4e68137154626d2069c033002a00c40d089db015e271c5aa816313be05bc13c80151336058c4ef827b13ba2dc44e1877b068600cc01881a113b602bc4e38b5513ae0a2c00680430aea057415c80d316c2133442f40d386160c3423c89b7080e034c5cf89e482bb09e44cd816313be005413d89dd068606844ed828b008600f401882c70902278c22289e50d7205741df8479098a32f2057c99b130e058c4ef828b008600f407883fb049a180427b85250aea02bc160804104f209ec065c9c316e22772057c16313be00f41bf8523089e09ec4ee8345138602bc06580f8849b0bec186852b136d068600a803317f500560198015022e276c4f181a10c3e09341b48a3683430c1451c411782c6277c4f08381138e266c4c3805313ae010c12f89dd04e20ae408b89e502ea0c3c3ac81a0861f02ec4eb427182c6277c1c089c71336014c4eb80bb02c6277c1c089c71336261c0298c0b02de13da12fc16313be0e044e3805313ae266c4c3828d008608c413d80bb0dda13dc27985570aa22b241a9825e817705844e6401593c200544ed899b0176271c02981f507fa27720fac98700a607d40b189df051a010c187811780a6275c0b189df006609e40ae89d504e20fdc08b816f0a61045e08b89cc817702ec4c3415d84f2197a05dc1f502c6277c1468043007a0fec27b8575058209e413d89dd0cbe27540ae80bb003d07d60b189df051a010c01e89e503ea275c02989c7130e108c4ee827b0a060b02211c9e503ea275c4c38053138e0034021816313be122c211852d0a070fec2ba442383ea275c02989c701a2261c0b189df051a010c01e803308460fec2ba859b05820d9413c833104dd0fee02184eb07f5122e4c389c7002e058c4ef80430916139c1fd41f582c6277c0218193090215d40b7c4eb026f261c3ac8ca8802b266c4f0813703ea27740b189df051a010c0b784f709f613ac2bc801513ae014c4e3898707f7168c5b9416f93c204dc4c381f513ba00ac0b189df051a010c01e816f13ae014c4e389a5011602dc2f98b7282df010c0ba816f002a27944ea85750cbe13ac13c8b83032a302a0fac16313be0a341fd857309ea07d44eb80531336271c13d844f97ae26921fdc04302c6277c01e82c1078f09ec4cd41f582ea177209bc00913350056021816313be00f41608279144e010c0b189df007a0b1c240844513ca278c1e386b9049e113c1fd400982c6277c4f0828d008600f40198017002a26dc00480db09fa141c2b8859f058209e413d89dd144e0cc41b182fb048d00560b189df13c20a34021803d006600c40fa89c70a06261c4eb80070c7e175c4e18137002a13c42bc84810bbb27942ec89e2826f261c4eb804302c6277c09b864916e613c42bc84810bb9192604186438622293a31fc04302c6277c01e84e70ae2005424081370bbb17644f243fd930e058c4ef828d008609ec187c7590bb907d60fa82fb0066091a0fac9e101a2005c0b189df051a010c01e830f09fa1ecc2b88331058209e413d81f4861f010c188863e8087010c4f141f5944e2772021c6430bb2190c0b189df007a00cc32489e10492091c1db830f05f60c444db80db0086275c029899b138e0ff41c089a5016e2a0c04240439336058c4ef89e5088e05d40c989e101b6)) (q (ReplayFast.packedGroup 6 0x39c4f18abf00ca276c198823116a601c40dc846302660d4c2ab8245076e12b40214071801205b401d82a113ca05f40bc863513b10196038898713c602944e18047000e01a400189dd00ce0a4c06880f1003a005455f89db00ca08fc05b846309fe14141bf83590aca16745c6827905a61114229842b13c9019605289c301e202dc00189dd0462261c4f18047000e01a4033829301a2007400a8463026613fc283837f0aae15942cf8245171a09941b38279084a019416940b781ce00240b6803b054227940be817913b232c44ea40a5930e011c4d280690006277403380d1002a0cdc5788a968127288c4ed407180d2024c4e1807101ce261c00189dd00ce0a4c06880150012001c023801309ce13b42a9855116be149c0b680fb00760a8414e89e513b608c4564824306a6109c132407180ce269400a89b7130e011c00984e70a1e0a5c038409380ce000c4ee89a5066e146c4c34071810a31bc4ed4069934a02dc4cd406793c22ff4033821713c20a7c1c48009003e0b62033c9e1134a00540048987008e004c27484f5008a0a7c1c482d504f2032a022c99b134a02dc00b4023866209da006c9a500b2008a001c9a5002a266c0018a3513b600344ef8017008a02dc05989c71386261c10b801309ce2df44db82970b2e2782032c45313c90176557801280b7261c4e68015088a117422989d70eb227940ba8b6509de136c544899a802f016c00b8065130e269402e8059136e016c00a85cb042e02ec2a3824680cb05440048017035a056a02ec05b13be011400a898700ba277413d854f014a13dc10b851317fa278401082470a8e005a02ec98713be01144d28015000628d44ed8217174e019c2e5405b888a277c02289a5002a261c02e8b73014a139c278827904f614642bc89dd000628d44ed828b058e0dfc03289e105fa2b944e18331152e016c4e34065802a14b414b8023138d01764ef8445008a085c0328bfd13c6277414489e10a9e09ec27b84fb0a2615e4162837f0042092c1e583c107d20106194832d05f2024c23c4021934a005417d831100e226da00bc987139a00544eb87590811000e17d89a5002a000c0328bc7062227844db80db107214542768b73130d000e00189df001b0a0c0694003930e011406489db0516269417d80151752004c286851f09ce13a4278855309ea15e4120800300ba26dc18689e1002e271c00689c301ae02cc0348ba10042172c04b82ed066209e40a881ef04ea08ec3408542802f269405b83810081003617d89db0192011400a801309e215e414584e70aa60904001805d136e039c18689e1060e003400b8009011a20fc07e82a700762d5c0b68cbf13b103f64ed828b002a011400984e7001a005c4f289e301fa27640be8cbe81fb0054022801309e215e4275853303ae275c1d98481173e23a41ae867880bb00545d4851505162694004852b00ba2f3c5ee89c7138627644f0837716e217dc0c1827913ca2ac44eb40c98562085a032cbc713c201941518b33146a00240648a27066203f44ef8a4705aa308418b823a81fb0bec4d28015051a0c444db856f057a0ad404c899a819328d417d82a304f20a0c4ef899b008a0a3404c80bb136d026600b89a5002a002402c80db0a7220e40b68511186e13d45eb89c680cb2f1c51a82fb134a00544e1809904f20a0c4ef80bb133601144db80b300ca008204cca351646289a02dc9a50166016c27384e90a3213d404c89a50166002406b80d513c22764152846516b20322033c4e90a12019a069c29b00122f62065cbd71335010601f801516e6010427689e10a4e1f4a064c9d50b92275a05dc311042d02be4f2817513ad02965b9803f15490106027801516e613a427684f50a4e00842a7804104f2032a032cacf00b9010e1f9845d0eb100f600a83750d0a278200fc45913c500562f789c7010600544ef8395021a17bc4e3801513be0e54041850b0156266c4c3803f000e005c00a89df0bde271c04189e3157a11744f289d702ea02ec00f84f3151a1ddc0648c6113c100ae1cb89c6802b00540d089b6802b00ac2f789c70106005409484d314f900562f789c701c2020c03c899b005600f405582fb008a005c15885ef138e020c4c3800706220c344ed821713c2115429b89dd002a14cc4ec80dd02ee13f40ad8b40802b02ac4cd84a10bde271c041817f018a005453e81f9099e1cb200ac9d917ea037400a403d8bde271c0708083021100ae15885ef138e06844db802b01da085a015c02b0156266c4c389d7139a1d6455b8aa3078900ce4c3800713ae005c2ec89e5139a1d6412e402b930e275c158802b088e27944f185d9042e07dc2f789c701060024070810b134a019418b8b7c80571d642f789c70012020c1bc89e1051a278c4c3800713ae266c158802b042e17644f281750066247c4e6403381ae036c4e18643136d00ae02283c509e215e4163837f0219008e5be89b6802b005c0a58b6902a2279400f817d151500264cd89a502c6277c05789e1002a271c1c0828d008600f405b800902b20082004c00902c6277c019827904f609bc4ee4015815e278401880531336275c4d280150a3a008c0a88157020627544e180d7029602cc02d85de8047005427b80331336261c004816313be00f4376802313ba09e41374015934a266c4c380af13c2010c2ab84eb16e6) (ReplayFast.packedGroup 6 0x178c2f485eb0b62158c2af85ab04a61f5a072c3a911d2133425585e900de1eaa048c0a500161d2402685410fde180c026800b01b6128c06587bd0af605ac0638487065a03fc048826d155603841b88b35119a135c22d81e081c3036c301804d094602fc3f284d681bf11cc17486cd0f79036e005804d01b630ac432880110a2120c15a8b9b095221f42f185e90ac601bc13e88dd1101036e615887881af08143cb40d1840a1e62052c0d1014a2712068c45101a22c4c06380f114ca17ac2d5820b0f3a2c643cd40a58416029425585eb0b5617a426f84b5041e054438e86150c260fdc06b8795099a1e9429a828117f208b46018175167e03cc07b815f0a0a12ec2de40d782a208d400940d388920afc1c140d182a23202043c9a71372021c4c540cb804e015c053c31b062e037c0b5403f819600fc05380d08197029c60d40c9899a24a2053c541007f132c013804d004e1acc18d803f046a0aca01fc6b3099a0c6c2678499004e0b9c0f580a70e76142c064813b02aa00fc36d8360819309dc14240a7818e1aca02bc6030d65009e18d816b05ce009c07080d3062e08e418c80c902d205fc5cb814f00ae011426b8c83147a1ad411a86b880af05fc0a780a701960f5c0f680570362117c0f0866501ae2c2c03b830d055e2b3206bc1d50a661d5a02bc1a700ae135c0f088e881970f7418880da814f0f4441484d706e610dc6418ad1090e029a013c02702ca08e418c80ca804f03840698b9707860c64064823501ca009c06280d681cb12840f681da81c308e406980c9074e2e5a06dcbe51419035e11e86b2807f2b4401f89f881a706ec32280c9846a03240dd80d1047a0c6410440d18f7a121c2bd87f681930c6c5cb831506320c5c1d185410af605a420680c9090e1f043de40c9821a0fc406440cb88b60fd2064c1ed16c6316426040bb86262c2a05bc49d183502ce11281cd12a102c60188aa6815f048413940ab82722742052c20b0f3900ae050802a8147083432040618cb20484326405f80be0184031869e81370aec1974099841a1bc2022c0450ded024e07181c6811b0e3c1a64085886632da038c7810f3901be26f856d0b6a0eac1cc84dc80d721344fe4069801e2622033c1a508f501961ca850a80bb185c326405b88422d1a025c41b0805011e2c483ea808b001c2974043884216ec2d084488083168452d403f89c21a6a01ec0750d65001e26a800709863202006c1230019001e01e8267007e0d1413584d102d6115c0d2810708b603bc221836f174a080447b81e7030e01341278007000500fe179806b007b028c142894d08f60b42019c0a108361f541dd813d04ae00ae467820280530dac5a5402189460c0a00fc1270005005e23f80b10779005608f87f9164a126c25540138956178c58b8cb2801b195c32e811d0ca1001e00388bc801311fc217400787722812001c01700120bec12382ab049600a44e3800d01da005c15489e1130e0bec51189df0096279414383b70006277400e8015136e036c003801f13ae05d4311400781b6261c02589e5000e000c4ee801d002a27545bf83b102f213ac5ce84ff002616742b28b2f08520d7c15b8262803f005c15489e1136e036c4c3804b13ca00dc01c80070006277400e89a5002a007c27384eb0a1e1464646806f13b2070c59882270136270a00fc017055227844db80db130e012c1db80070052271c00189dd003a0054009801f13b205f42aa8445056e32840a885cd1335007e01b803914ae28ac266843518261072004c9a5130e005c00189dd002a00244f185d913ca007c4ef802b17fa0c444f089b70042016406d8511167a13d40b6817513ae06a40a886ed133500ae015801f13be005c4f18029138e092c12383cb07820aa44f0804109960fa401e832b011a26dc4cd80db0a8e00ca01ec003064a2aac01e402b805200aa00fc9e3002e002414e801f00b60b5a00fc01704f2007c55f89b6803f005c4cd829d000627744f185d913ca0a5400f804513c1007e4c3803f134a005406d80991072270c28880b317a9005e00b8029138e2e0400f4017808602ac00b899a8087010c4ed800313ba005402389df130e085c025805c808f00a44e383950052271c00f80e100120234085404385f600a44e38b7d003d009e0fc8c44803f26dc4ed800313ba269400a89870086007c0138ac8803f010c4d28987003e26dc02c800313ba276c11882910052271c00e8015042e278c55e89e5008a278406d8bdd0a22145c2b2855b04c209142138539007e266a022c02917b6271a021c987003e26dc00189dd13b60a4401489c705f60bfc4f080e5071a011410b823f145a0e441be89e3088a0cc425a8abd00862e344f28cab0ad1011601489c7071a039400189dd13b608c41488015008e277c025801309ce13c42a985510af2090c5c68261008a0b0a023c9db0052271c00189dd002a0e441988b8d1336159c2758b72808b106419887e713c9009e2ac855b0a2a13c40138838803f01144ef82790052271c1ca801f05a5011600183c713b900a601480448087117422980ae8053019c06889a5002a01a402189b700ca02142898525008e00a407c404780ce010c4db8065134a016400189dd0526034400e80150a72011c4c3406585f60bfc049404380d2000c4ee80670526034400e8015130e001c02380a51386))) (q (q (ReplayFast.packedGroup 6 0x134c05c410b8b86041617082f081af217442a88571936213a05cc0eb05a6217c06b80d301b603f41db80eb017210ec50084af1415040e42f81030f7212742bf885881fb03f4081c0db10c503f6075885f08421ee407e87ef0d7a0b2207ec0eb0f72036c1db82130fde08544f4818517d103ae26880d281b7132c06940d7909e0ae442b40d38f72034c2a087ee81a7218406984ab0bc616c45ca885c81a71e4c42c8c2f093a239205bc4d50121027e11b823c80b703ec02d834100b630ac60e405b80b6027c05b80d3094608dc00a40d380b6027c05b84a3019a005205bc5410099027e04f849d0e85027e267805b01b6246202dc05b094601bc13480fb002901be05b806e80b7016c24e858a80b7133c266806f11ce088c25585eb0b5617a426f85e311d2034c02d88810afa16c454d8b9512c1016e02d8b17013e21e2069c4cf099a01bc47488e7044612ac2f585ab0bd2137c2f1805b008622d404fc2bb01a501be6218c2b1231016e26784911849010e4a9873f10f100f62668237019a134401e401d99660074075887a803b1e5c00b88830956178c2d88cb3040a20b45ca801c802f132c2698885188632cc04f879711021c2c4288879002e21ec09082ad003b150443f4017802e2d1443e40179966027c440801d083221fc00b811910f500766218cb3008606ec02d8883092a0074442809f002e21ec440806f16b617e42e080fd10fe035c3b640fd8746042a06bc193013e22042fd8c0c80df010c0dd821315ce21fc06b817300dd035e04f8881008606ec00e876d110901be02181c303de027c440801d110a06ec1098ae710fe0e7c0fe813d07fe16fc2fe8c7f01ba086c2a685c10ba21894224805180a20a3407e405b803a221402181c3013e220431284ab045617a410984df188607bc0dd805b0e962b9c0fe810510fd016e26c80dd00b6322c0b9819b051a040c10d401d8996220c23f84cb1106027c4408be30226010c3cb809f110208144168269037a21fa00bc0430386027c440839b0f2e01bc44184ab08fe12ec55a820b0bd2137c00e801708961124028811502e2067a00ec01d110a1e5c04f88810086082c3a5841910fe09a4620406f823e007604f888107520edc25a80d700de007438540d7813e2204242842116b616b4385406f813e2204210806f01ae1122037c09f11021084037844b01af17442d88797165a1c2a037c28d01ba010c0e1862502e6014407e854d01ae086a021c06f1106134c04f888100de220c400810710fa123442888790576310c0218875023a0d44166811e8087214404f888110f20aec08b887b00de220c083887d0086047a08ecc1d10a2027c4408879057601bc441810710fa2d2c43b811d023f132c442411d86aa2eaa08bccb301d7127460e406f80de03ac43d406f90a2027c037888082271f743a54107813e2204089887b10a2041c441806f9002120c0058865094e17a4037804c8227041c0758882820f32cc5a2887b09a621e42658885020e21fc400848910a2027c44082bb022e044c11d4117968a21ec269887909962214083887f10021224428809f11020aec43b8355148a105c5428c4282270bcc1f083870b9d041e400848910a2027c44082bb073a06cc20d846f0fc60d441ac887704ae2b1443a40eb809a1e5c102882d022e32ca04fc4cd1966135443c8885023a0d6443a835510ee0d4426888830226027c075804d10f612840668007164605045618b3a81d7044c44282db10fe134444184d510fa024453685e30bc2170450c8adb045607c447e882c813f03ac11e816b013e0d5c083411d89a2220c442811317ce17d420b82db042627a462141199886045e2638c1c822713343cb811310fe310c2718718822722143cb811710f60e742688113184e220a08bc4d101f6220a089c1210e15042e0a386df198a08dc13f826e816f02dc3a1410989460052081c54d01f9006600c858c81ff00642aa402d803200b207ec0190a0901ce00c807281f708dc06640f9848e00dc03d4041808214ea07bc4b501e103ce0078255040e1572078c4cb114503b6267809081c31f643a74069824e070c0978068803b21ec442891b10f9006e58d8c788033185450b80f701f603cc31c80ed003a006c07c85e30bc2170450c80190c7a2bfc31b80e113fa084c1158c3901e1006607c85e30b82163c07d8019003a038413488e70c6e18ac5718ad30c6208e431340fb8c2a285c07686190906013400c801d0c06129c2f1858f01c2125c3158ad3067e189c17180a70c5103ce26a80fd01e618c407d861481e703cc3038615093a183408e861081fb03f431b80ff0c6203b407981bf0c0d03fe5a48b1b15c503f631680f30c0e03b407e8631012202943088615040a186c0dd84cd092e2b9c31e862b0426312207ec61501e6181c102861b098e285a07dc1210c1903e625580ed81da03de30380f3841a1852078c5e70c6503b6076863a81df018c43c40ed81da285c30a40ed89a224a2072c73b018d038630d82050c29032e223871680bf017c3264091809a02440728b9b0a821fbc06582b50956178c2b1827d04ae03840f440cb9736229c251804d01ca036c301800b0196037c2a0881b094e178c2d883ab073204645bc40e5814a1d4404880a501b60eb424180e50b4e1d1a072c3510c06013407280ed0fde0bd43b340ed894e) (ReplayFast.packedGroup 6 0x8f425180130e6607b2009c013173615040f480fd013608f40528013004e128c24f80bf11d6091c1ec84d70726007a052c3a909460fd405f83f0813708d407e40918692005a009c0130e860ea400584ab0bc616c404d809117722b7a04dcc810e860e2c00b84cf013502460488c810e8608740528125002d029637580910e86026c64287ba81371f5c532809b0e86024437584ab03760d542f180b50b62237a04dc74307520c5c10e811b0376002a047c04501d502360a38cc50826059c1d28a2880ff0ae464180950f62005c473834080c708d443d403389a20b4a015c06909a224943cc8205105e00ac4458063111e224403f88670e1a31e42d785b9011e225420d803311b2005a031c21d00d2134c44480d1105e051c3cc802b1116224410e807f10ce1c340b2806303261744116402b843a00ac49284c711e900ae49288f500fe219c448808d11120ae4447806900362d14446839f0a76106426485d10fc6005c2e0825707fe04f4015407f843a01fc445849d124901fe3868799011e2254034820504160834031882f0e9a1b242e884d309a22224448857f00fe223c57c814717d2246c0c9888d0896105c5e6408f899601a2046c4d300d301a444940638b62018c596888c80ff001c04688910afe223a034c0fb1116128c3cc889300fe223c25585e30b6201a45a4407f84161d342a0870080c701fc4448121040a20bc2c785b11692082c447874d028e0e944578415112a2fcc12b8467041a2e1c03186c880ff01fc269889280ff0484102882f0b622d24105888f0e9a138c0a388af150a2244117841717c6064c0b2406982421c3202bc08f0675014e0268053002e002c1bd8603093a2f84659405380160e8c0668603093a0234135818a80170104048860300a6133c005838b0dc2128c00d80410c06014c048800b0646133c1c5822903d6152c4f889950cc6003c518400b8082002c11d4053802e014c02d801d1536160c2f58a65142a204a029c04101220c8c020801701220c5c301804d094607ac029807f072e15043ab89fa80a7024418b8ca3094a17842c380ed033a024418b821d075a0ccc3eb40418082202402980571116029c3fc40579012120c00d8057114a12a42f085870bc6163c029804d00d2005c589891880d30d4c1718a1314d2151412b88b1172622d202bc7f90082202402984a3014e0c8c26a888b00fe07ac335806d0e550106251805b009a21ec02b87f91232125c0208bdf002d018e24b801680832994412401f83c2006a00bc0b7113602bc00b880500c6010444e8069031e007c3874041816e226c0818897014a134444f8017100a006c020870e80d302dc44d809b0cce005c402801b00d21c3a04dc0a501e60294190801b014a134444f8887016e026c44d40b7815e2d1405240af815e029400d80b7113e0aec07940af814a041c44c879b0e1e029407b88a304b622742228121040a02e45304017802e018e25880a4802f029407980170cce1c3c3cd80a500c6034c44c80af0229034e3cd81cb041612743a740638e1e006c00b8667001e0294078837f096a2be41ba8992802f02942698897002e226c2688063113d026e04d80f080c7006c05283210996034c4434017814a035c44c83e7002e134c26581e5112e228c1908c1515f2280a00bc0a50226005c06b889900361c3c1f3879b0cce003c031897e8227029406b889909a2227c00d870f07ce08cc269832505a607cc333800f1331035e0528107014a035c079c4d3112d035e00d80a50576044c44380d7002e0c94387879b003603cc33341138e1e029408981158632005a089c01b014a03dc451879b02420ab444e8445171e081405cc19301722fa4418410789a2227a081c4d3014903864778a90816f1344052c0a51146133407040a5814a12d407081cb00ea2262052c8a1014a02dc07040a581c200f405240eb80ce06ec4a6838502ce02741108ca6814b22640528211114102960e580eb114212d407084d500ea1d3c052889881d703ac45080e10396029c44e888709aa225c27282130f3627f420240eb81d6228444c80fd98560072075c4b501c201d40e540e181c2072c24e879b113e03ac4518855017222843fa820b099e1dc2075c0eb113e22843b980b90f9103ae075889903961e2c263821881d70ea4070c0151252072a06dc2b70035035e3e180f081a7026c45140b981c2227a029c1c30c05011e029810e8037034c269885701fa23b400d8855008e03ac42f80fd10b2006c08180d6808f034c26883550f7202e40238417150a1fba023c0470fde217c0a389fd02ce084c25f401b81a6132c069801b168a02e200dc8e310b21c243c988630d861ee43f78497022e006c42e404791ca02e40698047168a2162023c7ef0172044c08387fd0f2606dc06d88630912215c06984d110be011c42e8005073a106c053885306b2244c29f85f904ae176c526818c808f02e408981070f261ff442b80d3074a2c4c42a8c2f014e33144298257064a011c33241138f261ff442b80db10c602e43f780fd10b230bc0db8489022a044c2e1811710aa0b8423585af170a0eba08bc0d309a2125c42f803310b904562448c2f022615ac1788b851721044e1cc839d10ba125c5428cc510aa105c12b8a54820715fc42e40fd81722d1406940b990b6239407580fd0172040c42e40b981a6)) (q (ReplayFast.packedGroup 6 0x15404e8095001213540298091035e2944017825703c5009e170801c8043031402a8067001203140fd8055012a13540108591004e0094046825715a60072013c5d30b2228740178167032600fc048833f007a1132010c49d004e06ec0028541004a0e7400c82f10041005e1ff8b6d0131002604d849d000a00ec012800900aa006426b802904022e940ff813d028611dc238847500de005c12b8c1906a229dc56a80630b7e008463d85fd09122c4201dc00900aa051c100802909ad002600480410076051c1008029007d00ee04d8009003212740028025008600a401d804504b200ba022c027040204f45d2839d15aa0084085801c808700fc020c44509ad002626b8095008a00bc0148019093a00140208009004a0e7402185910b2616fc5b6813d03fa009c01d81bb00a60414010400986aa00a427188d513d227f40318257082e00242ff8af2808709645798c0f1976010c05388788027005404280128137011426b4091807e106c00c406785c2014a022c4d100520c040228067070a0274062405180a2024204cc02d0836005204bc3ed083a0b62047c07f13fd021617086208037095400d407f84a2006a007c00f003501d615d801a80e308fc00d40178696005a037c34f002d01a6135801680ab028400b405185d6005a023c75d125100f61588cca80771354037402982d200a40fc80c3009900a6071803d0052133419a402981c600f40d281a700b600ec111843d0426135402380290376051c37786df082211b40ef4029804a01bc03a80eb0032010400e80e100d200a4028403d80b601345f484d500aa00f4038806f047501d61bb80bc80e31504022828480ab01c403380e309aa01540878071007a211c1688a1b047601bc0a3841280e3038c2668aef02cd01be11a805b014e00bc020802b004a006c64c8017014210b2002c005116d01ae00280b280c7001445e405b800a1b9202bc005083d014e002888280a30014343404f800a2c92026c0050d65010e002894480830014456403f800a2312018c005122900be0028872805b00144954027800a1e9a012c005118100860028810803300144644015800a24b2009c0051265002e0028930800f07e43f44005805a001424e8018800b002c48c8005004a133400984a3000e008400a4025800a150408480190026001425183a300ea0fcc1da4019813e009a009c0fb0016010400981bb0031004e016801309aa03ec49480268033002c07d89188027001400983a5093e11e416e84ab01f60064012805b006200bc021803f00e1010e662814704fd00fe00980fb001600fc1ac814c807f016c07d800b087100be002801901f612ac1d2849f08f20b74009802500b6002c018802f068e2c0448c402f8bd616ac2f08a19001600ba018c5eb0b56178450c85e30b1e002c00b835b0672095c017cb931596105c5dd896d124e2fe44bc4025874a127c23c800b11e2037c36686ce8033001400980fb046a0e9424f847905ba12ac2f585ab0bc6163c005805b0032009400b835b00ae010a012c08504d62e4c14283e502d5006600583a5093e11e416e84ab00320bcc36740198016016c0a9801706b602d400c4013800a004c0168025010a0e942c280170e4a127c23c82dd095603ec01f8031005e01ac3de8018806300140168025007e0e942c280170e4a127c23c82dd095603ec01881470152031400cc05b0bc228642f1858f00160062018c00500b6128c37784d6804b0e940188035028a009201fc005002603ec042800b068204040634013802600b607d8108802700141d285850e4a004a00cc153086201c2009c005074a1b34037400581f6009c009800b117211f400c804d0956178450c85e909be070c0058005116618bc45a87c919262c8464e819701ba01442a6821b0016245a00cc4d5009a004c0168019007e013c25581bb0bc228640318053002e2f04050821316062432031c00b1171014e2f2800b06aa046c62e840100a6029c4878259128d014e49782591211013e047804c805b002c3984013805a004c267803f80162292016c23900b5004e02d837b00b6004c026800b099a1e7c0168205106900b645a803f11160bb403f806310d9009e00583408033002c48c401386fe1c72002c0050311001e1348052800b001411c8012800b004c002805b0dfa127404d4005813200641ac80050d22004c2a0803d0e2e001c00d82bb19121c84391802700a500663488013000a150453285e1143200f438b8007193a08e439040078026033404c8a650bc228642f484df000a0544348802d041a18240278017000e0bcc38b80190f45013e53285eb0b56178c2c7857d015900b60098005093a026453285eb0b56178450c85e30b1e15f434881ef0c0a025c00b835518a224745b38c8f17622c6453582950a3e03540be804f0059025e0098005093a181453285e1143217a426f81510d22001c179871700321a9a002c69101320dfc0528005002e130c34e40058f0a02641aa80a50dd2004c34881ef06fe299464785f517ce178c2f5828f082e05f42c785ab1632013c067800504ae0ce419e82e5012e147c01682350c1d00161198afd000a1a8a052c0cd0025026e02d82ee81330264350800b0e261c4426a8717031205442678691098e12ac2f08a190bd2137c305871b00321c52009c71300170ea400581490136) (q (ReplayFast.packedGroup 6 0x72005c003002e0034086800b001e260c3c8892102422612005c32b00321c5c11a802680070044001800100ae01540058baf06220082005c00300aa0e84008800103aa074c0058030802f196400680a2802300fc006810d0006004400b801f13961e4403089d2803f04340444017803208cc044806e802301a4012400b806e003400c85b70086007c0058246801b008c00b8003003200bc006802b0002015c008803700ee00cc66080f907c500ce195800103a6091c00f82f907990046000801103a600c41e183d3003d00c600080bb00f50046000805719820f8c188807a801b008c00b8003003200c4088801100d20032008c0030032005c011802f006201940218111000207641db81c3006a0f3c2308033010e0c7c00885f102e6265c4c0828f088e016406c80ff00e6264c17d840e806b01940888043008227bc0658a0480631d5c01f864d00021f7c00c83b5001a1b8c0188047035500360b5800c805f00bc06280030002008c01c80e703b20f2401a4039807e008c00b80030072000402b81d903b61d8403d4039800600d61ea801e8047008c017c019002e00ae03280c68047005c0008003007e007c01181cf0056301460983db0d1a03a4060402b86221eb2011c017007e007c18280e5048d005e0038000802704342f6400b8032017c00440038092006400b80130006000402b80230622077412481bb0015008e021807f13a201ac09a804b0355005e009801901621b8c09687588027000c0098311009a092439d87570c99004e001802300fe010c015802f0116004c000801705061d5c1868077018e01444d689b116d62682017c013007e272a015c003009a1932011c03f13ed004e026800101262a32005c0010072072416540038002000c003c03f000d000e00c824b0016000c1d483ef003d002e00183a916ee0194058844107de1b8c09689b30e6a1b642b080c70d49000e19582391162002c34486990d2601c41ac864d0006092c4fa400380262cd4096898f175a000a005c8b911621c4c01588a5001e01c41ac8993166a263a000c0190002002c026805b004616dc03c40238002002c18880848017008c0318001010216dc02185d5005e1d64005402f800204ac01a8080804701f40004009800a01340114001805e000400c8015007a1c44034805300120b4c02188ab01b621aa029c053115500260268ad9007e32b4004405383561aac25c89ce807b00540178711002a00bc02e866880630064021805d053100be00a802f0dfe0064047880e805f0054017801d000a014c0158031012201b400789808063014c00c80150c9a00c438b402f800200540178083007a193401f80190e2e01d402185b7009a00ac014871b06fa0d64501403d80320244026802b091e00fc01e807500861b8c046403d805200ac00c88c706b200f4010873905be019a01ec03d1169024600c866f011f01d402186e3007e02364ca89ef0272274a041c0190106017438b40838106006400a803180ea010c2858756805f0054378802f0062196402ec00f009300fc4ca4031809a00ac1ac8048805f00643d280310cb2013403a802b00860b4c017804880631bc400c87a500ea003c018404980521ea2000c0150032000402e871080030054014805d0e2e01d40218097016204c401f80150dc6000c4f889c10b8a26544f781c502f6036403280490106000202ec12f00b9021601f801e80bb00fc62c400d801a01744e7406f80a60b4c14c804280bf01d461a4045821a017c61689a2807b04844e94025821a00943ab8044804b043401e8c2d0f22007417b85810b6a1d5c012865880d702ac4f64027804e0b4c021400b8e2e01d438840078016001a034cb45000d019e549800680c70c9c003405b863a001a02bc495000d01561f3800680a70c94003404f8962001a026c321000d012e0c080028087010c003404583461962021c4ad13fd01060078994807f12b4003402f86b21e9403a802f08060e0c02587a1082e16943d18acb0b1e095c50880688077001c007803b096625f201ec00709a60702011c3f9004500ee007897e806725f403f89aa8037006c58b855c80630e0c2d4801a805f01d4167402d81de1e72014c4cb000d009e03a80db0e3d00960c8853c8047043407a89a28043001c24983e707bd00264fb86d90dc6002200cc4d1000d005e0198006802b134c0034013806a299a003c0070099004603f813f1355002e0f284d30106134400589f700120b4c13c86e313de274c4ce899502720584008400b89a20c8419284d3146a002c1258285168a08ea005cad905a500260478994800b0c640268319014e015c18c8004800f016c002c04f019200940628015000e0274002833502cd00161fb80c5002a00240038055013a135410f8017062e004c002800b05c200a2009c4d502ce078c2a38022800b002400b8317093a00141ce80c500aa0254009841b005e09645288052802f00ac00a8213018a015404a84bd003100560048021062e031402a801505c600aa00ac00900420c5c0628055012a1274002801503fa06d40dd806b046a005c012c5410049005e1ce85b30b222874017401580120c5c0628055012a135424e8005027a051c012839d046a005c2e385bf0b2a17f450e8031002a11a40164021818a01540108ae703fa00940a1802700531274002839d018a) (ReplayFast.packedGroup 1 0x278029002a00040038003002e003400c800b000a002402280130076003c01680750036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19531 : (runProg 6 (evenMask 217) (s19531,get4 s19531 0) p19531).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h52 h64 h66 h84 h90 h96 h98 h100 h108 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u98 (R u66 (R u65 Z65 65) 66) 98)
  have u70 := (R u98 (R u66 (R u65 Z68 65) 66) 98)
  have u74 := (R u98 (R u66 (R u65 Z70 65) 66) 98)
  have u82 := (R u98 (R u66 (R u65 Z71 65) 66) 98)
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u34 := (R u98 Z1712 98)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have good : Claims4 f s19531 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5433 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z7762 u28 28),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R (R Z2743 u54 54) u61 61),(R (R Z3997 u32 32) u96 96)⟩,⟨⟨(R (R Z545 u67 67) u73 73),(R (R Z5614 u32 32) u96 96),(R (R Z545 u67 67) u73 73),(R (R Z545 u67 67) u73 73)⟩,(R (R (R Z1950 u34 34) u46 46) u54 54),(R u57 Z3021 57),Z4862⟩,⟨⟨Z788,(R Z5704 u100 100),Z788,Z788⟩,(R Z2210 u44 44),Z3385,(R (R (R Z5102 u32 32) u84 84) u96 96)⟩,⟨⟨(R u71 Z1161 71),(R (R Z6754 u28 28) u68 68),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2463,Z3712,(R Z5317 u90 90)⟩⟩,⟨⟨⟨(R Z269 u2 2),Z5485,(R Z269 u2 2),(R Z269 u2 2)⟩,Z1591,Z2830,(R (R Z4425 u32 32) u96 96)⟩,⟨⟨Z635,(R (R Z5630 u32 32) u96 96),Z635,Z635⟩,(R u71 Z2013 71),(R u121 Z3060 121),(R (R (R Z4908 u32 32) u84 84) u96 96)⟩,⟨⟨Z879,Z5734,Z879,Z879⟩,(R u108 Z2278 108),Z3469,(R Z5153 u84 84)⟩,⟨⟨Z1205,(R (R Z7058 u28 28) u74 74),Z1205,Z1205⟩,(R u121 Z2535 121),Z3757,(R (R (R Z5347 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5532,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1787,Z2876,(R (R Z4738 u32 32) u96 96)⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R (R Z5648 u32 32) u96 96),(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,Z2052,(R u128 Z3245 128),(R (R Z4966 u32 32) u96 96)⟩,⟨⟨Z1046,Z5798,Z1046,Z1046⟩,(R Z2321 u61 61),Z3570,Z5219⟩,⟨⟨(R (R Z1312 u28 28) u58 58),(R (R Z7255 u28 28) u52 52),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2642,Z3803,(R Z5377 u90 90)⟩⟩,⟨⟨⟨Z453,(R (R (R Z5596 u32 32) u96 96) u100 100),Z453,Z453⟩,Z1894,(R Z2927 u118 118),(R (R Z4800 u32 32) u96 96)⟩,⟨⟨(R u71 Z736 71),(R Z5679 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u57 Z2089 57),Z3337,Z5033⟩,⟨⟨Z1088,Z5832,Z1088,Z1088⟩,Z2418,Z3658,(R Z5250 u100 100)⟩,⟨⟨Z1392,(R Z7594 u28 28),Z1392,Z1392⟩,Z2664,Z3858,(R Z5397 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5437 u32 32) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z7840 u52 52),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,Z2758,(R (R Z4125 u84 84) u90 90)⟩,⟨⟨Z551,(R (R Z5618 u32 32) u96 96),Z551,Z551⟩,(R u7 Z1981 7),(R u57 Z3031 57),Z4870⟩,⟨⟨(R Z805 u96 96),Z5711,(R Z805 u96 96),(R Z805 u96 96)⟩,(R u108 Z2220 108),Z3413,(R (R (R (R Z5115 u32 32) u84 84) u96 96) u100 100)⟩,⟨⟨(R u71 Z1169 71),(R (R Z6816 u52 52) u68 68),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u108 Z2485 108),Z3719,(R Z5321 u90 90)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R (R Z5509 u32 32) u96 96) u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1601 u96 96),Z2848,(R (R Z4435 u32 32) u96 96)⟩,⟨⟨(R (R Z651 u69 69) u73 73),(R (R Z5634 u32 32) u96 96),(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,(R u71 Z2021 71),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z4920 u84 84)⟩,⟨⟨Z938,Z5748,Z938,Z938⟩,(R u108 (R Z2289 u100 100) 108),Z3475,(R (R (R Z5195 u32 32) u90 90) u96 96)⟩,⟨⟨(R (R Z1229 u84 84) u96 96),(R (R Z7128 u28 28) u74 74),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,Z2560,Z3761,(R (R (R Z5351 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5553,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R (R Z1814 u67 67) u97 97) u100 100),(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4751 u84 84)⟩,⟨⟨Z705,(R (R Z5652 u32 32) u96 96),Z705,Z705⟩,Z2058,(R Z3263 u125 125),(R (R Z4982 u32 32) u96 96)⟩,⟨⟨Z1064,Z5804,Z1064,Z1064⟩,(R (R Z2342 u110 110) u125 125),Z3598,(R (R Z5236 u32 32) u96 96)⟩,⟨⟨(R Z1364 u28 28),(R Z7444 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2646,Z3823,(R Z5381 u90 90)⟩⟩,⟨⟨⟨(R Z462 u2 2),(R (R Z5600 u32 32) u96 96),(R Z462 u2 2),(R Z462 u2 2)⟩,Z1900,(R u57 Z2946 57),(R (R Z4831 u32 32) u96 96)⟩,⟨⟨(R u71 Z745 71),(R Z5684 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u121 Z2115 121),Z3352,(R (R (R Z5060 u32 32) u84 84) u96 96)⟩,⟨⟨(R (R (R (R Z1127 u70 70) u82 82) u94 94) u118 118),Z5840,(R (R (R (R Z1127 u70 70) u82 82) u94 94) u118 118),(R (R (R (R Z1127 u70 70) u82 82) u94 94) u118 118)⟩,Z2428,Z3668,Z5260⟩,⟨⟨(R (R Z1443 u90 90) u96 96),(R (R Z7650 u28 28) u52 52),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,Z2697,Z3862,(R Z5405 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R Z162 u2 2),(R (R Z5441 u32 32) u96 96),(R Z162 u2 2),(R Z162 u2 2)⟩,(R (R u30 Z1521 30) u32 32),(R (R Z2767 u118 118) u125 125),(R (R Z4203 u32 32) u96 96)⟩,⟨⟨(R u108 Z591 108),(R (R Z5622 u32 32) u96 96),(R u108 Z591 108),(R u108 Z591 108)⟩,(R u7 Z1990 7),(R u121 Z3045 121),Z4882⟩,⟨⟨(R Z809 u96 96),Z5721,(R Z809 u96 96),(R Z809 u96 96)⟩,(R u108 Z2224 108),Z3424,(R (R (R Z5120 u32 32) u84 84) u96 96)⟩,⟨⟨(R u71 Z1175 71),(R (R Z6843 u28 28) u68 68),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2489,Z3737,(R Z5334 u90 90)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5513 u32 32) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u1 Z1672 1),Z2862,(R (R Z4447 u32 32) u96 96)⟩,⟨⟨(R u30 Z655 30),(R (R Z5638 u32 32) u96 96),(R u30 Z655 30),(R u30 Z655 30)⟩,Z2030,(R u128 (R u108 Z3116 108) 128),(R (R Z4940 u90 90) u100 100)⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5786,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,Z2295,Z3521,(R Z5202 u90 90)⟩,⟨⟨(R (R Z1233 u84 84) u96 96),(R (R Z7134 u28 28) u74 74),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),Z3776,(R (R Z5359 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R (R (R Z5588 u32 32) u96 96) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1825,(R u128 Z2909 128),(R Z4762 u84 84)⟩,⟨⟨(R u7 Z714 7),(R Z5659 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,Z2072,(R u128 (R u126 Z3301 126) 128),(R (R Z4986 u32 32) u96 96)⟩,⟨⟨Z1076,Z5816,Z1076,Z1076⟩,Z2401,Z3620,(R (R Z5240 u32 32) u96 96)⟩,⟨⟨Z1379,(R (R Z7524 u28 28) u82 82),Z1379,Z1379⟩,Z2651,Z3827,(R Z5388 u90 90)⟩⟩,⟨⟨⟨Z515,(R (R Z5605 u32 32) u96 96),Z515,Z515⟩,(R (R Z1920 u69 69) u97 97),(R u121 Z2957 121),(R (R Z4837 u32 32) u96 96)⟩,⟨⟨Z758,(R Z5689 u100 100),Z758,Z758⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3359,(R (R (R (R Z5075 u32 32) u84 84) u90 90) u96 96)⟩,⟨⟨(R u7 Z1135 7),Z5848,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2441,Z3689,Z5285⟩,⟨⟨(R u30 Z1449 30),(R (R Z7739 u28 28) u52 52),(R u30 Z1449 30),(R u30 Z1449 30)⟩,(R (R Z2716 u84 84) u100 100),Z3868,(R Z5409 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5473,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1572,Z2826,(R (R Z4319 u32 32) u96 96)⟩,⟨⟨Z621,(R (R Z5626 u32 32) u96 96),Z621,Z621⟩,(R u7 Z1997 7),(R u121 Z3056 121),Z4893⟩,⟨⟨(R u1 Z830 1),Z5725,(R u1 Z830 1),(R u1 Z830 1)⟩,(R u108 Z2271 108),Z3441,(R (R (R Z5125 u32 32) u84 84) u96 96)⟩,⟨⟨Z1195,(R (R Z6876 u52 52) u68 68),Z1195,Z1195⟩,Z2507,Z3752,(R (R (R Z5343 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5517 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u98 (R u66 Z1758 66) 98),Z2869,(R (R Z4459 u32 32) u96 96)⟩,⟨⟨(R u30 Z664 30),(R (R Z5642 u32 32) u96 96),(R u30 Z664 30),(R u30 Z664 30)⟩,Z2044,(R (R Z3232 u61 61) u64 64),(R Z4946 u90 90)⟩,⟨⟨Z982,Z5792,Z982,Z982⟩,(R (R Z2316 u46 46) u61 61),Z3550,(R Z5210 u100 100)⟩,⟨⟨(R u57 Z1248 57),(R Z7238 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2632,Z3784,(R Z5371 u90 90)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R (R (R Z5592 u32 32) u96 96) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1879,(R u128 Z2921 128),(R (R (R Z4786 u32 32) u90 90) u96 96)⟩,⟨⟨(R u7 Z722 7),(R Z5674 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z2081 u100 100),Z3319,(R (R Z4990 u32 32) u96 96)⟩,⟨⟨(R u30 Z1081 30),Z5821,(R u30 Z1081 30),(R u30 Z1081 30)⟩,Z2407,Z3647,(R (R Z5244 u32 32) u96 96)⟩,⟨⟨Z1388,(R Z7588 u28 28),Z1388,Z1388⟩,Z2660,Z3833,(R Z5393 u90 90)⟩⟩,⟨⟨⟨(R (R Z540 u67 67) u73 73),(R (R Z5610 u32 32) u96 96),(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,Z1924,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4848 u100 100)⟩,⟨⟨(R Z779 u32 32),(R Z5699 u100 100),(R Z779 u32 32),(R Z779 u32 32)⟩,(R u108 (R u98 Z2164 98) 108),Z3376,(R (R Z5081 u84 84) u90 90)⟩,⟨⟨(R u7 Z1145 7),Z5861,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2450,Z3696,Z5296⟩,⟨⟨Z1487,(R Z7754 u28 28),Z1487,Z1487⟩,Z2732,Z3882,(R Z5417 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5434 u32 32) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z7766 u28 28) u52 52),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R (R Z2744 u54 54) u61 61),(R (R Z3999 u32 32) u96 96)⟩,⟨⟨Z546,(R (R Z5615 u32 32) u96 96),Z546,Z546⟩,(R u98 Z1951 98),(R u57 Z3022 57),Z4865⟩,⟨⟨Z795,(R Z5705 u100 100),Z795,Z795⟩,(R Z2212 u44 44),Z3386,(R Z5104 u84 84)⟩,⟨⟨(R u71 Z1163 71),(R (R Z6783 u28 28) u68 68),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3713,(R Z5318 u90 90)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z5493,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1592,Z2834,(R (R Z4427 u32 32) u96 96)⟩,⟨⟨Z641,(R (R Z5631 u32 32) u96 96),Z641,Z641⟩,(R u71 Z2016 71),Z3071,(R Z4911 u84 84)⟩,⟨⟨Z882,Z5736,Z882,Z882⟩,(R u108 Z2281 108),Z3470,(R Z5161 u84 84)⟩,⟨⟨(R Z1206 u32 32),(R (R Z7072 u28 28) u74 74),(R Z1206 u32 32),(R Z1206 u32 32)⟩,(R u121 Z2538 121),Z3758,(R (R (R Z5348 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5534,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1788,Z2877,(R Z4739 u100 100)⟩,⟨⟨(R (R (R Z702 u70 70) u94 94) u110 110),(R (R Z5649 u32 32) u96 96),(R (R (R Z702 u70 70) u94 94) u110 110),(R (R (R Z702 u70 70) u94 94) u110 110)⟩,Z2053,(R u128 Z3246 128),(R (R (R Z4979 u32 32) u96 96) u100 100)⟩,⟨⟨Z1051,Z5799,Z1051,Z1051⟩,Z2332,Z3572,(R (R Z5222 u32 32) u96 96)⟩,⟨⟨Z1341,(R Z7322 u28 28),Z1341,Z1341⟩,Z2643,Z3805,(R Z5378 u90 90)⟩⟩,⟨⟨⟨Z456,(R (R (R Z5597 u32 32) u96 96) u100 100),Z456,Z456⟩,Z1895,(R u57 Z2939 57),(R (R Z4813 u32 32) u96 96)⟩,⟨⟨(R u71 Z739 71),(R Z5680 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u57 Z2095 57),Z3339,Z5034⟩,⟨⟨(R u30 Z1090 30),Z5834,(R u30 Z1090 30),(R u30 Z1090 30)⟩,Z2423,Z3661,(R Z5251 u100 100)⟩,⟨⟨Z1393,(R (R Z7595 u28 28) u52 52),Z1393,Z1393⟩,Z2665,Z3859,(R Z5398 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5438 u32 32) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z7848 u52 52),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,Z2761,(R (R (R Z4137 u32 32) u84 84) u96 96)⟩,⟨⟨Z557,(R (R Z5619 u32 32) u96 96),Z557,Z557⟩,(R u7 Z1984 7),(R u57 Z3032 57),Z4875⟩,⟨⟨Z806,Z5717,Z806,Z806⟩,(R u108 Z2221 108),Z3415,(R (R (R Z5117 u32 32) u84 84) u96 96)⟩,⟨⟨(R u71 Z1171 71),(R (R Z6829 u28 28) u68 68),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u128 (R u108 Z2486 108) 128),Z3722,(R Z5323 u90 90)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z5510 u32 32) u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1602 u96 96),Z2850,(R (R Z4439 u32 32) u96 96)⟩,⟨⟨Z652,(R (R Z5635 u32 32) u96 96),Z652,Z652⟩,(R u71 Z2022 71),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z4924 u32 32) u96 96)⟩,⟨⟨(R (R (R Z964 u67 67) u81 81) u84 84),Z5750,(R (R (R Z964 u67 67) u81 81) u84 84),(R (R (R Z964 u67 67) u81 81) u84 84)⟩,(R u108 (R Z2290 u100 100) 108),Z3498,(R Z5199 u90 90)⟩,⟨⟨(R (R Z1230 u84 84) u96 96),(R (R Z7130 u28 28) u74 74),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),Z3762,(R (R Z5352 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z5559,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R (R Z1815 u67 67) u97 97) u100 100),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z4752 u84 84) u90 90)⟩,⟨⟨(R u7 Z707 7),(R Z5654 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,Z2059,(R u128 (R u126 Z3291 126) 128),(R (R Z4983 u32 32) u96 96)⟩,⟨⟨(R (R Z1070 u69 69) u81 81),Z5806,(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,(R (R Z2344 u110 110) u125 125),Z3606,(R (R Z5237 u32 32) u96 96)⟩,⟨⟨(R Z1365 u28 28),(R (R Z7451 u28 28) u52 52),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2647,Z3824,(R Z5382 u90 90)⟩⟩,⟨⟨⟨Z493,(R (R Z5601 u32 32) u96 96),Z493,Z493⟩,Z1905,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4832 u32 32) u96 96)⟩,⟨⟨(R u71 Z746 71),(R Z5685 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u121 Z2121 121),Z3353,(R Z5065 u84 84)⟩,⟨⟨(R (R (R (R Z1128 u70 70) u82 82) u94 94) u118 118),Z5841,(R (R (R (R Z1128 u70 70) u82 82) u94 94) u118 118),(R (R (R (R Z1128 u70 70) u82 82) u94 94) u118 118)⟩,Z2438,Z3672,Z5261⟩,⟨⟨(R (R Z1445 u84 84) u96 96),(R Z7685 u52 52),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,Z2703,Z3863,(R Z5406 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R Z163 u2 2),(R (R Z5442 u32 32) u96 96),(R Z163 u2 2),(R Z163 u2 2)⟩,Z1553,(R (R Z2769 u118 118) u125 125),(R (R (R Z4261 u32 32) u90 90) u96 96)⟩,⟨⟨(R (R Z593 u68 68) u74 74),(R (R Z5623 u32 32) u96 96),(R (R Z593 u68 68) u74 74),(R (R Z593 u68 68) u74 74)⟩,(R u7 Z1992 7),(R u121 Z3046 121),Z4883⟩,⟨⟨(R Z810 u96 96),Z5722,(R Z810 u96 96),(R Z810 u96 96)⟩,(R u108 Z2225 108),Z3425,(R (R (R Z5121 u32 32) u84 84) u96 96)⟩,⟨⟨Z1182,(R (R Z6845 u28 28) u68 68),Z1182,Z1182⟩,(R u128 (R u108 Z2497 108) 128),Z3738,(R (R (R (R Z5340 u32 32) u90 90) u96 96) u100 100)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5514 u32 32) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u98 Z1755 98),Z2863,(R (R Z4451 u32 32) u96 96)⟩,⟨⟨Z657,(R (R Z5639 u32 32) u96 96),Z657,Z657⟩,Z2036,(R u108 Z3117 108),(R Z4943 u90 90)⟩,⟨⟨Z971,Z5788,Z971,Z971⟩,Z2306,Z3525,(R Z5204 u90 90)⟩,⟨⟨(R (R Z1234 u84 84) u96 96),(R (R (R Z7135 u28 28) u52 52) u74 74),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,(R u98 Z2589 98),Z3778,(R (R Z5361 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u71 Z368 71),(R (R (R Z5589 u32 32) u96 96) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R (R Z1839 u34 34) u44 44) u52 52),Z2910,(R Z4768 u90 90)⟩,⟨⟨(R u7 Z716 7),(R Z5661 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z2077 u100 100),(R u128 (R u126 Z3302 126) 128),(R (R Z4987 u32 32) u96 96)⟩,⟨⟨Z1077,Z5817,Z1077,Z1077⟩,Z2402,Z3642,(R (R Z5241 u32 32) u96 96)⟩,⟨⟨Z1381,(R (R (R Z7529 u28 28) u52 52) u82 82),Z1381,Z1381⟩,Z2655,Z3828,(R Z5389 u90 90)⟩⟩,⟨⟨⟨Z519,(R (R Z5606 u32 32) u96 96),Z519,Z519⟩,(R Z1921 u69 69),(R u121 Z2961 121),(R Z4838 u100 100)⟩,⟨⟨Z765,(R Z5691 u100 100),Z765,Z765⟩,(R (R (R Z2160 u34 34) u44 44) u58 58),Z3372,(R (R Z5077 u84 84) u90 90)⟩,⟨⟨(R u7 Z1137 7),Z5849,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2446,Z3690,Z5288⟩,⟨⟨(R Z1473 u61 61),(R Z7748 u28 28),(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R (R Z2717 u84 84) u100 100),Z3875,(R Z5412 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5474,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R Z1574 u32 32),Z2827,(R (R Z4371 u32 32) u96 96)⟩,⟨⟨Z625,(R (R Z5627 u32 32) u96 96),Z625,Z625⟩,(R u71 Z2007 71),(R u121 Z3057 121),Z4899⟩,⟨⟨Z871,Z5729,Z871,Z871⟩,(R u108 Z2272 108),Z3443,(R (R (R Z5126 u32 32) u84 84) u96 96)⟩,⟨⟨Z1198,(R (R Z6961 u28 28) u70 70),Z1198,Z1198⟩,(R u57 Z2509 57),Z3753,(R (R (R Z5344 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5518 u32 32) u96 96),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R (R u98 (R Z1759 u97 97) 98) u100 100),Z2872,(R (R Z4463 u32 32) u96 96)⟩,⟨⟨(R u30 Z666 30),(R (R Z5644 u32 32) u96 96),(R u30 Z666 30),(R u30 Z666 30)⟩,Z2047,(R (R Z3233 u61 61) u64 64),(R Z4947 u90 90)⟩,⟨⟨(R (R Z995 u28 28) u52 52),Z5794,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,(R (R Z2318 u46 46) u61 61),Z3564,Z5214⟩,⟨⟨(R u121 Z1274 121),(R Z7248 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2634 u52 52),Z3787,(R Z5374 u90 90)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R (R (R Z5593 u32 32) u96 96) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1885,(R u128 Z2922 128),(R (R Z4787 u90 90) u100 100)⟩,⟨⟨(R u7 Z723 7),(R Z5676 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z2082 u100 100),Z3326,(R Z4992 u100 100)⟩,⟨⟨Z1082,Z5822,Z1082,Z1082⟩,Z2408,Z3651,(R (R Z5245 u32 32) u96 96)⟩,⟨⟨Z1389,(R Z7590 u28 28),Z1389,Z1389⟩,Z2661,Z3835,(R Z5394 u90 90)⟩⟩,⟨⟨⟨(R (R Z541 u67 67) u73 73),(R (R Z5611 u32 32) u96 96),(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,Z1928,Z3018,Z4852⟩,⟨⟨Z780,(R Z5701 u100 100),Z780,Z780⟩,Z2189,Z3380,(R (R Z5085 u84 84) u90 90)⟩,⟨⟨(R u7 Z1146 7),Z5871,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2451,Z3707,Z5308⟩,⟨⟨Z1490,(R (R Z7757 u28 28) u52 52),Z1490,Z1490⟩,Z2735,Z3883,(R (R Z5418 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z5435 u32 32) u96 96),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z7768 u28 28) u52 52),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,(R Z2745 u61 61),(R Z4049 u84 84)⟩,⟨⟨Z547,(R (R Z5616 u32 32) u96 96),Z547,Z547⟩,(R (R (R Z1974 u70 70) u110 110) u118 118),(R u57 Z3029 57),Z4868⟩,⟨⟨Z797,(R Z5706 u100 100),Z797,Z797⟩,(R u108 Z2217 108),Z3388,(R Z5108 u84 84)⟩,⟨⟨(R u71 Z1165 71),(R (R (R Z6796 u28 28) u68 68) u82 82),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3715,(R Z5319 u90 90)⟩⟩,⟨⟨⟨(R Z272 u2 2),Z5498,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1594,Z2836,(R (R Z4429 u32 32) u96 96)⟩,⟨⟨(R (R Z646 u69 69) u73 73),(R (R Z5632 u32 32) u96 96),(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,(R u71 Z2018 71),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z4916 u84 84)⟩,⟨⟨Z917,Z5737,Z917,Z917⟩,(R u108 Z2284 108),Z3471,(R Z5172 u84 84)⟩,⟨⟨Z1212,(R (R Z7097 u28 28) u74 74),Z1212,Z1212⟩,(R u121 Z2544 121),Z3759,(R (R (R Z5349 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5544,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1791,Z2878,Z4745⟩,⟨⟨(R (R (R (R Z703 u70 70) u74 74) u94 94) u110 110),(R (R Z5650 u32 32) u96 96),(R (R (R (R Z703 u70 70) u74 74) u94 94) u110 110),(R (R (R (R Z703 u70 70) u74 74) u94 94) u110 110)⟩,Z2054,Z3254,(R (R Z4980 u32 32) u96 96)⟩,⟨⟨Z1053,Z5800,Z1053,Z1053⟩,Z2336,Z3579,Z5229⟩,⟨⟨Z1358,(R Z7343 u28 28),Z1358,Z1358⟩,Z2644,Z3806,(R Z5379 u90 90)⟩⟩,⟨⟨⟨Z459,(R (R Z5598 u32 32) u96 96),Z459,Z459⟩,Z1897,(R u57 Z2940 57),(R (R (R Z4826 u32 32) u96 96) u100 100)⟩,⟨⟨(R u71 Z740 71),(R Z5681 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u57 Z2102 57),Z3341,Z5044⟩,⟨⟨(R (R (R Z1124 u82 82) u94 94) u118 118),Z5836,(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,Z2425,Z3663,(R Z5256 u100 100)⟩,⟨⟨Z1430,(R Z7596 u28 28),Z1430,Z1430⟩,Z2693,Z3860,(R Z5399 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5439 u32 32) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u62 (R u30 Z1519 30) 62),Z2764,(R (R (R Z4139 u32 32) u84 84) u96 96)⟩,⟨⟨(R u108 Z579 108),(R (R Z5620 u32 32) u96 96),(R u108 Z579 108),(R u108 Z579 108)⟩,(R u7 Z1986 7),(R u57 Z3033 57),Z4876⟩,⟨⟨(R Z807 u96 96),Z5718,(R Z807 u96 96),(R Z807 u96 96)⟩,(R u108 Z2222 108),Z3417,(R (R (R Z5118 u32 32) u84 84) u96 96)⟩,⟨⟨(R u71 Z1172 71),(R (R Z6839 u28 28) u68 68),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u108 Z2487 108),Z3733,(R Z5324 u90 90)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z5511 u32 32) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,(R Z1603 u96 96),Z2851,(R (R Z4443 u32 32) u96 96)⟩,⟨⟨Z653,(R (R Z5636 u32 32) u96 96),Z653,Z653⟩,(R u71 Z2023 71),(R u128 (R u108 Z3114 108) 128),(R Z4937 u90 90)⟩,⟨⟨(R (R (R Z966 u67 67) u81 81) u84 84),Z5752,(R (R (R Z966 u67 67) u81 81) u84 84),(R (R (R Z966 u67 67) u81 81) u84 84)⟩,(R u108 (R Z2293 u100 100) 108),Z3505,(R Z5200 u90 90)⟩,⟨⟨(R Z1231 u84 84),(R (R Z7131 u28 28) u74 74),(R Z1231 u84 84),(R Z1231 u84 84)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3763,(R (R Z5353 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z5576,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1816 u67 67) u100 100),(R (R Z2902 u54 54) u64 64),(R (R (R Z4755 u32 32) u84 84) u96 96)⟩,⟨⟨(R u7 Z710 7),(R Z5655 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,Z2070,(R u128 (R u126 Z3292 126) 128),(R (R Z4984 u32 32) u96 96)⟩,⟨⟨(R (R Z1072 u69 69) u81 81),Z5812,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,(R (R Z2345 u110 110) u125 125),Z3611,(R (R Z5238 u32 32) u96 96)⟩,⟨⟨Z1368,(R (R Z7491 u28 28) u82 82),Z1368,Z1368⟩,Z2648,Z3825,(R Z5383 u90 90)⟩⟩,⟨⟨⟨Z503,(R (R Z5602 u32 32) u96 96),Z503,Z503⟩,Z1911,(R u121 Z2955 121),(R (R Z4834 u32 32) u96 96)⟩,⟨⟨(R u71 Z748 71),(R Z5686 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,Z2136,Z3355,(R Z5066 u84 84)⟩,⟨⟨Z1129,Z5842,Z1129,Z1129⟩,Z2439,Z3675,Z5266⟩,⟨⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z7690 u28 28),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,(R Z2713 u100 100),Z3864,(R Z5407 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R Z164 u2 2),Z5463,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1566,(R (R Z2770 u118 118) u125 125),(R (R (R Z4263 u32 32) u90 90) u96 96)⟩,⟨⟨Z599,(R (R Z5624 u32 32) u96 96),Z599,Z599⟩,(R u7 Z1993 7),(R u121 Z3048 121),Z4886⟩,⟨⟨(R u1 Z814 1),Z5723,(R u1 Z814 1),(R u1 Z814 1)⟩,Z2241,Z3427,(R (R (R Z5123 u32 32) u84 84) u96 96)⟩,⟨⟨Z1183,(R (R (R Z6846 u28 28) u52 52) u68 68),Z1183,Z1183⟩,(R u108 Z2498 108),Z3739,(R (R (R Z5341 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5515 u32 32) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u98 (R u66 Z1756 66) 98),Z2864,(R (R Z4453 u32 32) u96 96)⟩,⟨⟨(R u30 Z658 30),(R (R Z5640 u32 32) u96 96),(R u30 Z658 30),(R u30 Z658 30)⟩,Z2041,Z3211,(R Z4944 u90 90)⟩,⟨⟨Z973,Z5789,Z973,Z973⟩,Z2308,Z3545,(R Z5207 u90 90)⟩,⟨⟨Z1235,(R Z7192 u28 28),Z1235,Z1235⟩,(R (R (R Z2608 u82 82) u118 118) u122 122),Z3780,(R Z5363 u90 90)⟩⟩,⟨⟨⟨(R u71 Z369 71),(R (R (R Z5590 u32 32) u96 96) u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R (R Z1844 u34 34) u44 44) u52 52),(R u128 Z2912 128),(R (R Z4771 u32 32) u96 96)⟩,⟨⟨(R u7 Z719 7),(R Z5672 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z2078 u100 100),(R u128 (R u126 Z3304 126) 128),(R (R Z4988 u32 32) u96 96)⟩,⟨⟨(R u30 Z1078 30),Z5819,(R u30 Z1078 30),(R u30 Z1078 30)⟩,Z2404,Z3644,(R (R Z5242 u32 32) u96 96)⟩,⟨⟨Z1384,(R Z7568 u28 28),Z1384,Z1384⟩,Z2658,Z3829,(R Z5390 u90 90)⟩⟩,⟨⟨⟨Z529,(R (R Z5608 u32 32) u96 96),Z529,Z529⟩,(R (R Z1922 u69 69) u97 97),(R u121 Z2962 121),(R Z4842 u100 100)⟩,⟨⟨Z771,(R Z5695 u100 100),Z771,Z771⟩,(R (R (R Z2161 u34 34) u46 46) u58 58),Z3373,(R (R Z5078 u84 84) u90 90)⟩,⟨⟨(R u7 Z1139 7),Z5850,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2448,Z3691,Z5290⟩,⟨⟨Z1484,(R Z7751 u28 28),Z1484,Z1484⟩,(R (R Z2718 u84 84) u100 100),Z3880,(R Z5413 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5479,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R Z1577 u32 32),Z2828,(R (R (R Z4421 u32 32) u96 96) u100 100)⟩,⟨⟨Z628,(R (R Z5628 u32 32) u96 96),Z628,Z628⟩,(R u71 Z2010 71),(R u121 Z3058 121),(R Z4904 u84 84)⟩,⟨⟨Z875,Z5731,Z875,Z875⟩,(R u108 Z2274 108),Z3445,(R (R Z5130 u84 84) u100 100)⟩,⟨⟨Z1201,(R (R (R Z6999 u28 28) u52 52) u70 70),Z1201,Z1201⟩,(R u57 Z2512 57),Z3754,(R (R (R Z5345 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨Z334,(R (R Z5519 u32 32) u96 96),Z334,Z334⟩,Z1765,Z2873,(R (R Z4467 u32 32) u96 96)⟩,⟨⟨(R u30 Z669 30),(R (R Z5645 u32 32) u96 96),(R u30 Z669 30),(R u30 Z669 30)⟩,Z2048,(R (R Z3234 u61 61) u64 64),(R Z4949 u90 90)⟩,⟨⟨Z1023,Z5795,Z1023,Z1023⟩,(R (R Z2319 u46 46) u61 61),Z3568,Z5215⟩,⟨⟨(R (R (R Z1282 u73 73) u81 81) u90 90),(R Z7250 u28 28),(R (R (R Z1282 u73 73) u81 81) u90 90),(R (R (R Z1282 u73 73) u81 81) u90 90)⟩,(R Z2635 u52 52),Z3789,(R Z5375 u90 90)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R (R (R Z5594 u32 32) u96 96) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1888,Z2923,(R Z4793 u90 90)⟩,⟨⟨(R u7 Z725 7),(R Z5677 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,Z2083,Z3333,Z5015⟩,⟨⟨(R u30 Z1084 30),Z5827,(R u30 Z1084 30),(R u30 Z1084 30)⟩,Z2411,Z3653,(R (R Z5246 u32 32) u96 96)⟩,⟨⟨Z1390,(R Z7591 u28 28),Z1390,Z1390⟩,Z2662,Z3837,(R Z5395 u90 90)⟩⟩,⟨⟨⟨(R (R Z543 u67 67) u73 73),(R (R Z5612 u32 32) u96 96),(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,(R (R (R Z1945 u34 34) u46 46) u54 54),(R u57 Z3019 57),Z4856⟩,⟨⟨(R Z782 u32 32),(R Z5702 u100 100),(R Z782 u32 32),(R Z782 u32 32)⟩,Z2202,Z3382,(R (R Z5087 u84 84) u90 90)⟩,⟨⟨(R u7 Z1149 7),(R (R (R Z6738 u28 28) u68 68) u74 74),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2452,Z3708,Z5309⟩,⟨⟨(R (R Z1495 u94 94) u125 125),(R Z7758 u28 28),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R (R Z2740 u54 54) u61 61),Z3884,(R (R (R Z5431 u32 32) u96 96) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5436 u32 32) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z7834,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,Z2757,(R (R Z4071 u32 32) u96 96)⟩,⟨⟨Z548,(R (R Z5617 u32 32) u96 96),Z548,Z548⟩,Z1977,(R u57 Z3030 57),Z4869⟩,⟨⟨Z799,(R Z5707 u100 100),Z799,Z799⟩,(R u108 Z2219 108),Z3390,(R Z5112 u84 84)⟩,⟨⟨(R u71 Z1167 71),(R (R Z6808 u28 28) u68 68),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3716,(R Z5320 u90 90)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5508,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1600 u96 96),Z2838,(R (R Z4431 u32 32) u96 96)⟩,⟨⟨(R (R Z647 u69 69) u73 73),(R (R Z5633 u32 32) u96 96),(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R u71 Z2019 71),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4917 u84 84)⟩,⟨⟨Z926,Z5742,Z926,Z926⟩,(R u108 Z2287 108),Z3472,(R Z5193 u90 90)⟩,⟨⟨Z1224,(R (R Z7118 u28 28) u74 74),Z1224,Z1224⟩,(R (R Z2556 u81 81) u97 97),Z3760,(R (R (R Z5350 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5552,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R (R Z1813 u67 67) u97 97) u100 100),Z2888,Z4748⟩,⟨⟨(R (R (R (R Z704 u70 70) u74 74) u94 94) u110 110),(R (R Z5651 u32 32) u96 96),(R (R (R (R Z704 u70 70) u74 74) u94 94) u110 110),(R (R (R (R Z704 u70 70) u74 74) u94 94) u110 110)⟩,Z2055,Z3257,(R (R Z4981 u32 32) u96 96)⟩,⟨⟨Z1058,Z5803,Z1058,Z1058⟩,Z2339,Z3591,(R (R (R Z5235 u32 32) u96 96) u100 100)⟩,⟨⟨(R Z1363 u28 28),(R Z7413 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2645,Z3808,(R Z5380 u90 90)⟩⟩,⟨⟨⟨(R Z461 u2 2),(R (R Z5599 u32 32) u96 96),(R Z461 u2 2),(R Z461 u2 2)⟩,Z1899,(R u57 Z2945 57),(R (R Z4830 u32 32) u96 96)⟩,⟨⟨(R u71 Z742 71),(R Z5683 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u121 Z2112 121),Z3351,Z5046⟩,⟨⟨(R (R (R Z1126 u70 70) u94 94) u118 118),Z5837,(R (R (R Z1126 u70 70) u94 94) u118 118),(R (R (R Z1126 u70 70) u94 94) u118 118)⟩,Z2427,Z3665,(R Z5257 u100 100)⟩,⟨⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z7649 u28 28),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,Z2694,Z3861,(R Z5401 u90 90)⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R Z5440 u32 32) u96 96),Z161,Z161⟩,(R u62 (R u30 Z1520 30) 62),(R (R Z2766 u118 118) u125 125),(R Z4149 u84 84)⟩,⟨⟨(R u108 Z582 108),(R (R Z5621 u32 32) u96 96),(R u108 Z582 108),(R u108 Z582 108)⟩,(R u7 Z1987 7),(R u57 Z3034 57),Z4881⟩,⟨⟨(R Z808 u96 96),Z5719,(R Z808 u96 96),(R Z808 u96 96)⟩,(R u108 Z2223 108),Z3422,(R (R (R Z5119 u32 32) u84 84) u96 96)⟩,⟨⟨(R u71 Z1174 71),(R (R Z6841 u28 28) u68 68),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u128 Z2488 128),Z3735,(R (R (R Z5327 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5512 u32 32) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1604 u96 96),Z2852,(R (R Z4445 u32 32) u96 96)⟩,⟨⟨Z654,(R (R Z5637 u32 32) u96 96),Z654,Z654⟩,Z2024,(R u128 Z3115 128),(R (R (R Z4939 u32 32) u90 90) u96 96)⟩,⟨⟨(R (R (R Z967 u67 67) u81 81) u84 84),Z5775,(R (R (R Z967 u67 67) u81 81) u84 84),(R (R (R Z967 u67 67) u81 81) u84 84)⟩,(R u108 (R Z2294 u100 100) 108),Z3512,(R Z5201 u90 90)⟩,⟨⟨(R Z1232 u96 96),(R (R Z7132 u28 28) u74 74),(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R (R (R Z2585 u34 34) u54 54) u58 58),Z3775,(R (R Z5355 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R (R (R Z5587 u32 32) u96 96) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1817 u67 67) u97 97),(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4758 u84 84)⟩,⟨⟨(R u7 Z713 7),(R Z5657 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,Z2071,(R u128 (R u126 Z3293 126) 128),(R (R Z4985 u32 32) u96 96)⟩,⟨⟨(R (R Z1075 u69 69) u81 81),Z5813,(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,(R (R Z2346 u110 110) u125 125),Z3613,(R (R Z5239 u32 32) u96 96)⟩,⟨⟨Z1378,(R (R Z7512 u28 28) u82 82),Z1378,Z1378⟩,Z2649,Z3826,(R Z5384 u90 90)⟩⟩,⟨⟨⟨Z514,(R (R Z5604 u32 32) u96 96),Z514,Z514⟩,(R (R Z1919 u69 69) u97 97),(R u121 Z2956 121),(R (R Z4835 u32 32) u96 96)⟩,⟨⟨(R u71 Z751 71),(R Z5687 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),Z3357,(R Z5072 u84 84)⟩,⟨⟨(R u7 Z1132 7),Z5847,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2440,Z3677,Z5267⟩,⟨⟨Z1447,(R (R Z7695 u28 28) u52 52),Z1447,Z1447⟩,(R (R Z2715 u84 84) u100 100),Z3866,(R Z5408 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5470,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1571,Z2825,(R (R Z4317 u32 32) u96 96)⟩,⟨⟨Z620,(R (R Z5625 u32 32) u96 96),Z620,Z620⟩,(R u7 Z1995 7),(R u121 Z3055 121),Z4888⟩,⟨⟨(R u1 Z817 1),Z5724,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u108 Z2269 108),Z3430,(R (R (R Z5124 u32 32) u84 84) u96 96)⟩,⟨⟨Z1189,(R (R Z6847 u28 28) u68 68),Z1189,Z1189⟩,(R u128 (R u108 Z2499 108) 128),Z3750,(R (R (R Z5342 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5516 u32 32) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u98 (R u66 Z1757 66) 98),Z2868,(R (R Z4455 u32 32) u96 96)⟩,⟨⟨Z663,(R (R Z5641 u32 32) u96 96),Z663,Z663⟩,Z2042,Z3231,(R Z4945 u90 90)⟩,⟨⟨Z976,Z5790,Z976,Z976⟩,Z2310,Z3547,(R (R Z5209 u32 32) u96 96)⟩,⟨⟨(R u57 Z1239 57),(R Z7217 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2613,Z3782,(R Z5365 u90 90)⟩⟩,⟨⟨⟨(R u71 Z370 71),(R (R (R Z5591 u32 32) u96 96) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1871,(R u128 Z2913 128),Z4778⟩,⟨⟨(R u7 Z720 7),(R Z5673 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z2079 u100 100),(R u128 (R Z3315 u96 96) 128),(R (R Z4989 u32 32) u96 96)⟩,⟨⟨Z1079,Z5820,Z1079,Z1079⟩,Z2406,Z3645,(R (R Z5243 u32 32) u96 96)⟩,⟨⟨Z1386,(R Z7578 u28 28),Z1386,Z1386⟩,Z2659,Z3830,(R Z5391 u90 90)⟩⟩,⟨⟨⟨Z538,(R (R Z5609 u32 32) u96 96),Z538,Z538⟩,(R (R Z1923 u69 69) u97 97),(R u121 Z2963 121),(R Z4846 u100 100)⟩,⟨⟨Z776,(R Z5698 u100 100),Z776,Z776⟩,(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),Z3375,(R (R Z5080 u84 84) u90 90)⟩,⟨⟨(R u7 Z1143 7),Z5852,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2449,Z3692,Z5292⟩,⟨⟨Z1485,(R (R Z7752 u28 28) u52 52),Z1485,Z1485⟩,Z2719,Z3881,(R Z5414 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R Z268 u2 2),Z5480,(R Z268 u2 2),(R Z268 u2 2)⟩,Z1590,Z2829,(R (R (R Z4423 u32 32) u96 96) u100 100)⟩,⟨⟨Z629,(R (R Z5629 u32 32) u96 96),Z629,Z629⟩,(R u71 Z2012 71),(R u121 Z3059 121),(R (R Z4905 u84 84) u90 90)⟩,⟨⟨Z877,Z5732,Z877,Z877⟩,(R u108 Z2275 108),Z3446,(R Z5141 u84 84)⟩,⟨⟨(R Z1203 u32 32),(R (R Z7043 u28 28) u74 74),(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R u57 Z2518 57),Z3756,(R (R (R Z5346 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5520 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1773,Z2875,(R Z4477 u100 100)⟩,⟨⟨(R (R (R Z699 u70 70) u74 74) u94 94),(R (R Z5647 u32 32) u96 96),(R (R (R Z699 u70 70) u74 74) u94 94),(R (R (R Z699 u70 70) u74 74) u94 94)⟩,Z2050,(R (R Z3235 u61 61) u64 64),(R (R Z4953 u32 32) u96 96)⟩,⟨⟨Z1032,Z5796,Z1032,Z1032⟩,(R (R Z2320 u46 46) u61 61),Z3569,Z5218⟩,⟨⟨(R u30 Z1305 30),(R Z7252 u28 28),(R u30 Z1305 30),(R u30 Z1305 30)⟩,Z2640,Z3801,(R Z5376 u90 90)⟩⟩,⟨⟨⟨Z452,(R (R (R Z5595 u32 32) u96 96) u100 100),Z452,Z452⟩,Z1893,(R u128 Z2924 128),(R Z4796 u90 90)⟩,⟨⟨(R u71 Z733 71),(R Z5678 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u57 Z2086 57),Z3335,Z5018⟩,⟨⟨(R u30 Z1087 30),Z5829,(R u30 Z1087 30),(R u30 Z1087 30)⟩,Z2413,Z3656,(R Z5247 u100 100)⟩,⟨⟨Z1391,(R Z7592 u28 28),Z1391,Z1391⟩,Z2663,Z3854,(R Z5396 u90 90)⟩⟩,⟨⟨⟨(R Z544 u67 67),(R (R Z5613 u32 32) u96 96),(R Z544 u67 67),(R Z544 u67 67)⟩,(R (R (R Z1949 u34 34) u46 46) u54 54),(R u57 Z3020 57),Z4857⟩,⟨⟨Z785,(R Z5703 u100 100),Z785,Z785⟩,Z2207,Z3384,(R (R (R Z5089 u32 32) u84 84) u96 96)⟩,⟨⟨(R u71 Z1158 71),(R (R (R Z6746 u52 52) u68 68) u74 74),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2454,Z3710,(R (R (R Z5314 u32 32) u90 90) u96 96)⟩,⟨⟨(R (R Z1496 u94 94) u125 125),(R (R Z7761 u28 28) u52 52),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R (R Z2741 u54 54) u61 61),Z3885,(R (R Z5432 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19531 ok19531)
