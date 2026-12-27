import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s34911 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3285391) (lf 286725) (lf 286725)) (node (lf 130304007577741) (lf 9150593966940080570422) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302214727) (lf 1130522265537675312) (lf 5302214727) (lf 5302214727)) (node (lf 135805726941383) (lf 8560262135479863541828) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1433759) (lf 8486367050803601473564) (lf 1433759) (lf 1433759)) (node (lf 105015777091751) (lf 126457259802696) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232775720983) (lf 7969786148149640167432) (lf 52232775720983) (lf 52232775720983)) (lf 16040911023)) (node (node (lf 120407194820755) (lf 126456051843126) (lf 120407194820755) (lf 120407194820755)) (node (lf 1153027620231053472) (lf 8634112174264247173210) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 51133398212635) (lf 882806692101259286) (lf 51133398212635) (lf 51133398212635)) (lf 1121531562716496056)) (node (node (lf 1335331) (lf 7379562415175108132908) (lf 1335331) (lf 1335331)) (node (lf 40136939708425) (lf 1130531059885998102) (lf 40136939708425) (lf 40136939708425)) (node (lf 141302345490649) (lf 909828290939273254) (lf 141302345490649) (lf 141302345490649)) (lf 3227943))) (node (node (node (lf 4630585349) (lf 3375485) (lf 4630585349) (lf 4630585349)) (node (lf 7449468967) (lf 8486421113790339317824) (lf 7449468967) (lf 7449468967)) (node (lf 15101190349) (lf 1130531062570352702) (lf 15101190349) (lf 15101190349)) (lf 136904835916005)) (node (node (lf 11879456905) (lf 8486421093999130017820) (lf 11879456905) (lf 11879456905)) (node (lf 9076653868811560468630) (lf 8265123241897275113548) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 7453376393276635529224) (lf 118211661586583) (lf 118211661586583)) (lf 1908913)) (node (node (lf 10805813389) (lf 125357748158536) (lf 10805813389) (lf 10805813389)) (node (lf 15235375299) (lf 137999850315814) (lf 15235375299) (lf 15235375299)) (node (lf 6510321755) (lf 8191093047033168429088) (lf 6510321755) (lf 6510321755)) (lf 17249018049)) (node (node (lf 11611185315) (lf 8043699245025388494892) (lf 11611185315) (lf 11611185315)) (node (lf 119310502125705) (lf 1130493677161185312) (lf 119310502125705) (lf 119310502125705)) (node (lf 15772459235) (lf 7231979454286396899370) (lf 15772459235) (lf 15772459235)) (lf 3522875))) (node (node (node (lf 4899020805) (lf 125354795368476) (lf 4899020805) (lf 4899020805)) (node (lf 11215908654132681342992) (lf 8486511185782886891584) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5839167571) (lf 1130531064717836382) (lf 5839167571) (lf 5839167571)) (lf 131407411765419)) (node (node (lf 14161240211) (lf 119857237147676) (lf 14161240211) (lf 14161240211)) (node (lf 4362575917) (lf 8265105231896812109908) (lf 4362575917) (lf 4362575917)) (node (lf 66526963769431) (lf 8560009903114404757516) (lf 66526963769431) (lf 66526963769431)) (lf 1859795)) (node (node (lf 10805829787) (lf 125358553464916) (lf 10805829787) (lf 10805829787)) (node (lf 125908377215173) (lf 1130512367248523272) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101304989) (lf 7305793446681575456800) (lf 15101304989) (lf 15101304989)) (lf 3227913)) (node (node (lf 127005875298467) (lf 9150611975841031946284) (lf 127005875298467) (lf 127005875298467)) (node (lf 12175328519692063703115) (lf 1130500274499485732) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 107598678076773038304034852) (lf 891817192172601406) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3457353))) (node (node (node (lf 95118293049477) (lf 7084369465202851627036) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282388643) (lf 8486457146985404858440) (lf 12282388643) (lf 12282388643)) (node (lf 12544308438262711230546) (lf 828750301493461000) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 15906726093)) (node (node (lf 117659959222418) (lf 116559775957036) (lf 117659959222418) (lf 117659959222418)) (node (lf 35738356260897) (lf 136353669906516) (lf 35738356260897) (lf 35738356260897)) (node (lf 119311441764553) (lf 7969876222341210996748) (lf 119311441764553) (lf 119311441764553)) (lf 16577781943)) (node (node (lf 6510092321) (lf 125359358771296) (lf 6510092321) (lf 6510092321)) (node (lf 12027736550504854511682) (lf 1130514566540247052) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 122610245099679) (lf 8560054952304818077732) (lf 122610245099679) (lf 122610245099679)) (lf 3490073)) (node (node (lf 1053937981860438178) (lf 8265060179407863906358) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 12249124504285601153092) (lf 1130531060959739942) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 61029808365607) (lf 999917876880851032) (lf 61029808365607) (lf 61029808365607)) (lf 3490139)))) (node (node (node (node (lf 548899) (lf 3391859) (lf 548899) (lf 548899)) (node (lf 1062946280693907596) (lf 126456051843126) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449731143) (lf 138001461477438) (lf 7449731143) (lf 7449731143)) (node (lf 9076870068535266394310) (lf 8560199086184591867974) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1187857) (lf 7527172387765978988572) (lf 1187857) (lf 1187857)) (node (lf 135802102669479) (lf 7896161338824648720460) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232641372183) (lf 891813890416492552) (lf 52232641372183) (lf 52232641372183)) (lf 16040960177)) (node (node (lf 119857237680274) (lf 112163071557696) (lf 119857237680274) (lf 119857237680274)) (node (lf 5033730115) (lf 125359358771296) (lf 5033730115) (lf 5033730115)) (node (lf 12765570287955625000986) (lf 7969849206241004863510) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 893021)) (node (node (lf 11208532131) (lf 8412580083304722071596) (lf 11208532131) (lf 11208532131)) (node (lf 57730333745221) (lf 1130494776270176282) (lf 57730333745221) (lf 57730333745221)) (node (lf 15101305049) (lf 1071957877524906022) (lf 15101305049) (lf 15101305049)) (lf 3195179))) (node (node (node (lf 9463472261) (lf 3473789) (lf 9463472261) (lf 9463472261)) (node (lf 12819243183) (lf 8412670166292385923136) (lf 12819243183) (lf 12819243183)) (node (lf 1843407) (lf 1130522266879852612) (lf 1843407) (lf 1843407)) (lf 136904835915977)) (node (node (lf 1450129) (lf 8043735265026314502172) (lf 1450129) (lf 1450129)) (node (lf 16711688377) (lf 9150566957436944203852) (lf 16711688377) (lf 16711688377)) (node (lf 9076798002144061571270) (lf 8191327221019652587528) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 974947)) (node (node (lf 990879889489084556) (lf 1638472) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 55530505183301) (lf 138003608412254) (lf 55530505183301) (lf 55530505183301)) (node (lf 6510321749) (lf 7969741125347505913888) (lf 6510321749) (lf 6510321749)) (lf 3187075)) (node (node (lf 15369347237) (lf 112161729380396) (lf 15369347237) (lf 15369347237)) (node (lf 119310502109321) (lf 138001058627616) (lf 119310502109321) (lf 119310502109321)) (node (lf 15504007363) (lf 8560262121186212380714) (lf 15504007363) (lf 15504007363)) (lf 3408193))) (node (node (node (lf 109960827576452) (lf 1277980) (lf 109960827576452) (lf 109960827576452)) (node (lf 11879702701) (lf 126456722931776) (lf 11879702701) (lf 11879702701)) (node (lf 14698586323) (lf 6051162634893771505672) (lf 14698586323) (lf 14698586323)) (lf 9224444023324234301610)) (node (node (lf 1286277) (lf 9150593952646429409308) (lf 1286277) (lf 1286277)) (node (lf 4362592311) (lf 8265123246295321624660) (lf 4362592311) (lf 4362592311)) (node (lf 8120901719) (lf 828753600296828940) (lf 8120901719) (lf 8120901719)) (lf 991349)) (node (node (lf 10671579287) (lf 123159664394326) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182341) (lf 1130531058946473992) (lf 125908377182341) (lf 125908377182341)) (node (lf 8265136760400524181660) (lf 7453376406470775062560) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3244301)) (node (node (lf 126456052375714) (lf 128654404042796) (lf 126456052375714) (lf 126456052375714)) (node (lf 129207314784459) (lf 1130514568150859812) (lf 129207314784459) (lf 129207314784459)) (node (lf 125909316706469) (lf 1071961177267748926) (lf 125909316706469) (lf 125909316706469)) (lf 3457357))) (node (node (node (lf 918820095555379332) (lf 8264961085922410414108) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1466533) (lf 8265105225299742343240) (lf 1466533) (lf 1466533)) (node (lf 119311307530437) (lf 7453205256490795139080) (lf 119311307530437) (lf 119311307530437)) (lf 1941677)) (node (node (lf 5972877321) (lf 125355869110316) (lf 5972877321) (lf 5972877321)) (node (lf 1441187619047702560) (lf 8486511197877514797142) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 136903762043081) (lf 8560262104693537964044) (lf 136903762043081) (lf 136903762043081)) (lf 13872496543863466164312)) (node (node (lf 123705863954589) (lf 1835104) (lf 123705863954589) (lf 123705863954589)) (node (lf 127008023060679) (lf 1130491477466808342) (lf 127008023060679) (lf 127008023060679)) (node (lf 1008928926708908190) (lf 855785095276511268) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3391773)) (node (node (lf 1417261) (lf 8265096208204882935862) (lf 1417261) (lf 1417261)) (node (lf 14832738507) (lf 1130507971483648042) (lf 14832738507) (lf 14832738507)) (node (lf 131407277777123) (lf 1071984267011932264) (lf 131407277777123) (lf 131407277777123)) (lf 3408225)))) (node (node (node (node (lf 1597573) (lf 3408249) (lf 1597573) (lf 1597573)) (node (lf 3288719403) (lf 7896107289032050409536) (lf 3288719403) (lf 3288719403)) (node (lf 1827023) (lf 138004280049768) (lf 1827023) (lf 1827023)) (node (lf 9076870068535266164902) (lf 8560289158177139441734) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2214731785) (lf 8486403079600620503068) (lf 2214731785) (lf 2214731785)) (node (lf 100617327796375) (lf 8486457149184428113996) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748167) (lf 7305766411889671651336) (lf 119311441748167) (lf 119311441748167)) (lf 2105583)) (node (node (lf 51129505521691) (lf 123158187999296) (lf 51129505521691) (lf 51129505521691)) (node (lf 13356277955) (lf 8634112179761805312100) (lf 13356277955) (lf 13356277955)) (node (lf 121510733439131) (lf 7305631313796454940698) (lf 121510733439131) (lf 121510733439131)) (lf 2056429)) (node (node (lf 11476983971) (lf 7527172396562072010796) (lf 11476983971) (lf 11476983971)) (node (lf 12101532535098123534404) (lf 1130507970409906202) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 15101272225) (lf 8560181054193896308774) (lf 15101272225) (lf 15101272225)) (lf 3244337))) (node (node (node (lf 1155205) (lf 94568469331996) (lf 1155205) (lf 1155205)) (node (lf 16040452267) (lf 8265105220901695832128) (lf 16040452267) (lf 16040452267)) (node (lf 15101173905) (lf 1130525565549002822) (lf 15101173905) (lf 15101173905)) (lf 16712016073)) (node (node (lf 1237139) (lf 8634031075386093895708) (lf 1237139) (lf 1237139)) (node (lf 4228276251) (lf 123158993305676) (lf 4228276251) (lf 4228276251)) (node (lf 9076798002144061472918) (lf 6051207673089068548108) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 13651122103079349665842)) (node (node (lf 4228128799) (lf 123158993305676) (lf 4228128799) (lf 4228128799)) (node (lf 97926681079912863791333380) (lf 1130491476527284232) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6241820701) (lf 855785095008075808) (lf 6241820701) (lf 6241820701)) (lf 3252619)) (node (node (lf 1368103) (lf 116559775957036) (lf 1368103) (lf 1368103)) (node (lf 15638012041) (lf 1130512368859136032) (lf 15638012041) (lf 15638012041)) (node (lf 8634112179769926238370) (lf 7969876242132420296752) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3178821))) (node (node (node (lf 1155085) (lf 7822194192156302082076) (lf 1155085) (lf 1155085)) (node (lf 11879686289) (lf 8043699260418551283784) (lf 11879686289) (lf 11879686289)) (node (lf 14430134467) (lf 7305541231908302716936) (lf 14430134467) (lf 14430134467)) (lf 7315742821)) (node (node (lf 116558702723204) (lf 126454307012636) (lf 116558702723204) (lf 116558702723204)) (node (lf 106115691372703) (lf 9150593983432754987092) (lf 106115691372703) (lf 106115691372703)) (node (lf 66526426865737) (lf 7969786150348663422988) (lf 66526426865737) (lf 66526426865737)) (lf 8121147495)) (node (node (lf 14966579351) (lf 136353804124246) (lf 14966579351) (lf 14966579351)) (node (lf 8412670170696942895236) (lf 1130491476795719692) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 105784551419033653416149022) (lf 8560199065293870940192) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244303)) (node (node (lf 7181017131) (lf 7896071254737473241142) (lf 7181017131) (lf 7181017131)) (node (lf 1053962173398221003) (lf 1130500274633703462) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1062977070778040484) (lf 1071964475802632260) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3424597))) (node (node (node (lf 253969) (lf 100066027552796) (lf 253969) (lf 253969)) (node (lf 34638307680295) (lf 9150566955237920948296) (lf 34638307680295) (lf 34638307680295)) (node (lf 14295916741) (lf 6272631650169745866760) (lf 14295916741) (lf 14295916741)) (lf 1957999)) (node (node (lf 1946378259) (lf 1409068) (lf 1946378259) (lf 1946378259)) (node (lf 141300197744825) (lf 126458199326806) (lf 141300197744825) (lf 141300197744825)) (node (lf 136904298930377) (lf 6272631657866327261206) (lf 136904298930377) (lf 136904298930377)) (lf 136905775456441)) (node (node (lf 123708011454621) (lf 128658296356966) (lf 123708011454621) (lf 123708011454621)) (node (lf 963883583378350274) (lf 1130500273559961622) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 53332690051105) (lf 8560181053094384680996) (lf 53332690051105) (lf 53332690051105)) (lf 3211553)) (node (node (lf 24741897609229) (lf 8265105215404137693238) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 1130522265135022122) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407277777095) (lf 7969885257028256448574) (lf 131407277777095) (lf 131407277777095)) (lf 3539297)))) (node (node (node (node (lf 106663500726404) (lf 3506553) (lf 106663500726404) (lf 106663500726404)) (node (lf 3154468903) (lf 7822338327135587500096) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 1130514569895690302) (lf 16040714443) (lf 16040714443)) (node (lf 57731273498697) (lf 8781623067663315697738) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10805715085) (lf 7896125283639350624284) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651925158) (lf 8265105227498765598796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415303) (lf 7453367386077380771848) (lf 135804250415303) (lf 135804250415303)) (lf 15906709681)) (node (node (lf 10478164998020239958028) (lf 112163608428616) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 13624729795) (lf 128658296356966) (lf 13624729795) (lf 13624729795)) (node (lf 9224371956933029609626) (lf 1044936278955327514) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1941725)) (node (node (lf 15235113123) (lf 9150485875051465343020) (lf 15235113123) (lf 15235113123)) (node (lf 14564270279) (lf 1130522264061280282) (lf 14564270279) (lf 14564270279)) (node (lf 6913040483) (lf 855785095679164458) (lf 6913040483) (lf 6913040483)) (lf 3359035))) (node (node (node (lf 1613957) (lf 112160655638556) (lf 1613957) (lf 1613957)) (node (lf 8781505959783715651750) (lf 8634058116775067467840) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1646737) (lf 1130525565817438282) (lf 1646737) (lf 1646737)) (lf 61030076801099)) (node (node (lf 10403111059) (lf 117658213859356) (lf 10403111059) (lf 10403111059)) (node (lf 1414163271698956314) (lf 126457528238156) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 48934106603593) (lf 828750301761896460) (lf 48934106603593) (lf 48934106603593)) (lf 2023603)) (node (node (lf 6375596059) (lf 1671244) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311491) (lf 1130500272620437512) (lf 125907840311491) (lf 125907840311491)) (node (lf 14832853197) (lf 972878685319921696) (lf 14832853197) (lf 14832853197)) (lf 3449251)) (node (node (lf 1324114369164140578) (lf 119858310889516) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 50032947060803) (lf 1130531060557086752) (lf 50032947060803) (lf 50032947060803)) (node (lf 57731139018789) (lf 8191327243009885143088) (lf 57731139018789) (lf 57731139018789)) (lf 3227975))) (node (node (node (lf 9887797112474236461060) (lf 8412490002516081475612) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 450611) (lf 112163608428616) (lf 450611) (lf 450611)) (node (lf 8043744303020015894674) (lf 7010438362724686807048) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 7315693613)) (node (node (lf 118209782145171) (lf 100067101294636) (lf 118209782145171) (lf 118209782145171)) (node (lf 864796144030826654) (lf 125358553464916) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510288969) (lf 891813890684928012) (lf 6510288969) (lf 6510288969)) (lf 16712130791)) (node (node (lf 4362346525) (lf 126458467762266) (lf 4362346525) (lf 4362346525)) (node (lf 56630687899719) (lf 1130500272888872972) (lf 56630687899719) (lf 56630687899719)) (node (lf 123710025195735) (lf 8781695102167609573408) (lf 123710025195735) (lf 123710025195735)) (lf 3211543)) (node (node (lf 129204361732267) (lf 8265042165009354391606) (lf 129204361732267) (lf 129204361732267)) (node (lf 42336231399437) (lf 1130512369261789222) (lf 42336231399437) (lf 42336231399437)) (node (lf 1892455) (lf 1071965575314260038) (lf 1892455) (lf 1892455)) (lf 3490135))) (node (node (node (lf 1216014783430770704) (lf 7896071240443822080028) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 11437512784544503578662) (lf 123158724870216) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832804037) (lf 7969741112153366380552) (lf 14832804037) (lf 14832804037)) (lf 16040943847)) (node (node (lf 6107127827) (lf 116560447045686) (lf 6107127827) (lf 6107127827)) (node (lf 141300197695665) (lf 9150593986731289870426) (lf 141300197695665) (lf 141300197695665)) (node (lf 1117012018962530504) (lf 6494019608349008805910) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 136904835801273)) (node (node (lf 1008911880453079196) (lf 1917034) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1035945575865442498) (lf 1130512368188047382) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1585320401323098144) (lf 828759099599880230) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3178789)) (node (node (lf 97318390292645) (lf 8486484158687564480566) (lf 97318390292645) (lf 97318390292645)) (node (lf 14832738445) (lf 138001058758704) (lf 14832738445) (lf 14832738445)) (node (lf 128108608413863) (lf 7969885260326791331908) (lf 128108608413863) (lf 128108608413863)) (lf 3506533))))) (node (node (node (node (node (lf 548869) (lf 3309935) (lf 548869) (lf 548869)) (node (lf 130303739076749) (lf 123157516910646) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989323) (lf 1130525564072607792) (lf 6375989323) (lf 6375989323)) (node (lf 135805726941351) (lf 8560289157077627813956) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1695903) (lf 8633941003393546321948) (lf 1695903) (lf 1695903)) (node (lf 105015777091735) (lf 9150639012831959007304) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232641470535) (lf 8560081958509419560968) (lf 52232641470535) (lf 52232641470535)) (lf 1076488969238724782)) (node (node (lf 86871888846994) (lf 128655075131446) (lf 86871888846994) (lf 86871888846994)) (node (lf 1153027619828400288) (lf 126458467762266) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 52232909840411) (lf 972878684648833046) (lf 52232909840411) (lf 52232909840411)) (lf 1153058409375531192)) (node (node (lf 2617548835) (lf 7527136367765052981292) (lf 2617548835) (lf 2617548835)) (node (lf 57730333745223) (lf 1130534358420930582) (lf 57730333745223) (lf 57730333745223)) (node (lf 123710025179297) (lf 972878685722574886) (lf 123710025179297) (lf 123710025179297)) (lf 3260711))) (node (node (node (lf 2483134469) (lf 3391869) (lf 2483134469) (lf 2483134469)) (node (lf 7449600047) (lf 9150503900445091135552) (lf 7449600047) (lf 7449600047)) (node (lf 1695949) (lf 1130534361105285182) (lf 1695949) (lf 1695949)) (lf 128108608659657)) (node (node (lf 1187977) (lf 8633995046589074866204) (lf 1187977) (lf 1187977)) (node (lf 12953526455) (lf 8412697194487219961932) (lf 12953526455) (lf 12953526455)) (node (lf 122609976533143) (lf 7969885227341442498568) (lf 122609976533143) (lf 122609976533143)) (lf 2105521)) (node (node (lf 14832378013) (lf 126457259802696) (lf 14832378013) (lf 14832378013)) (node (lf 8338874188302428700867) (lf 138000118751274) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6241869909) (lf 8560027928508030550048) (lf 6241869909) (lf 6241869909)) (lf 2105569)) (node (node (lf 125905692565667) (lf 8412634126500250615852) (lf 125905692565667) (lf 125905692565667)) (node (lf 128106595147913) (lf 1130494776672829472) (lf 128106595147913) (lf 128106595147913)) (node (lf 15369789635) (lf 7969876238833885413418) (lf 15369789635) (lf 15369789635)) (lf 3244351))) (node (node (node (lf 4899086345) (lf 126454307012636) (lf 4899086345) (lf 4899086345)) (node (lf 1369129474381430800) (lf 9150593972437638709312) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 6107603027) (lf 1130534363252768862) (lf 6107603027) (lf 6107603027)) (lf 129207851638955)) (node (node (lf 1286291) (lf 8412724189696705167388) (lf 1286291) (lf 1286291)) (node (lf 4362575901) (lf 8412679184486756958292) (lf 4362575901) (lf 4362575901)) (node (lf 6510288983) (lf 7010501415318493364236) (lf 6510288983) (lf 6510288983)) (lf 1859763)) (node (node (lf 10805829783) (lf 126458065109076) (lf 10805829783) (lf 10805829783)) (node (lf 125907571875973) (lf 1130514566271811592) (lf 125907571875973) (lf 125907571875973)) (node (lf 14832804045) (lf 7969876233336327274528) (lf 14832804045) (lf 14832804045)) (lf 3326217)) (node (node (lf 127005875364007) (lf 125355869110316) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175328519692063694914) (lf 138001058660388) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 128108474425541) (lf 972881985465417790) (lf 128108474425541) (lf 128108474425541)) (lf 3162443))) (node (node (node (lf 112711552835717) (lf 7527091322972686172188) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282388627) (lf 8634031099575349706824) (lf 12282388627) (lf 12282388627)) (node (lf 12544308438262509879364) (lf 7010483398720960593928) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 15906726061)) (node (node (lf 117659959279767) (lf 117659287601196) (lf 117659959279767) (lf 117659959279767)) (node (lf 35738356162593) (lf 8634058128869695373398) (lf 35738356162593) (lf 35738356162593)) (node (lf 136903762043093) (lf 7969885229540465754124) (lf 136903762043093) (lf 136903762043093)) (lf 16577650871)) (node (node (lf 53330676293649) (lf 126458870415456) (lf 53330676293649) (lf 53330676293649)) (node (lf 118210990497987) (lf 1130525561656688652) (lf 118210990497987) (lf 118210990497987)) (node (lf 1008928926708973774) (lf 7010555471708161441828) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3162395)) (node (node (lf 128654538801323) (lf 8412634131997808754742) (lf 128654538801323) (lf 128654538801323)) (node (lf 100344827939107644646129676) (lf 1130534359494672422) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 65428391780391) (lf 1044953873154637912) (lf 65428391780391) (lf 65428391780391)) (lf 3277151)))) (node (node (node (node (lf 1161964990027153412) (lf 3506547) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1062944631225090188) (lf 128655075131446) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449862223) (lf 138001998348358) (lf 7449862223) (lf 7449862223)) (node (lf 9076870068535266394278) (lf 8191327255104513048646) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1140957193) (lf 7822320292945868685340) (lf 1140957193) (lf 1140957193)) (node (lf 135802102669463) (lf 8043735291414593568844) (lf 135802102669463) (lf 135802102669463)) (node (lf 65427317907479) (lf 972878683709308936) (lf 65427317907479) (lf 65427317907479)) (lf 17248936169)) (node (node (lf 119857371898002) (lf 116561118134336) (lf 119857371898002) (lf 119857371898002)) (node (lf 5033746499) (lf 126458870415456) (lf 5033746499) (lf 5033746499)) (node (lf 12765561280206010400794) (lf 7969876227838769135638) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 761917)) (node (node (lf 11476967587) (lf 8633941012189639344172) (lf 11476967587) (lf 11476967587)) (node (lf 48933166948361) (lf 1130496975293464602) (lf 48933166948361) (lf 48933166948361)) (node (lf 123709890961569) (lf 7969876236634862157862) (lf 123709890961569) (lf 123709890961569)) (lf 3457325))) (node (node (node (lf 1122437) (lf 3506557) (lf 1122437) (lf 1122437)) (node (lf 16040468655) (lf 8486457142587358347328) (lf 16040468655) (lf 16040468655)) (node (lf 15101173961) (lf 1130525565414785092) (lf 15101173961) (lf 15101173961)) (lf 16712016101)) (node (node (lf 1204243) (lf 8265096193911231774748) (lf 1204243) (lf 1204243)) (node (lf 136352328261814) (lf 119860458373196) (lf 136352328261814) (lf 136352328261814)) (node (lf 8191327264458147414166) (lf 8560262102494514708488) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 974931)) (node (node (lf 1302559) (lf 116561923440716) (lf 1302559) (lf 1302559)) (node (lf 55531042054213) (lf 1130480481410842632) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510321741) (lf 8560036935707285307424) (lf 6510321741) (lf 6510321741)) (lf 3195139)) (node (node (lf 125905692565637) (lf 8412670155297269645356) (lf 125905692565637) (lf 125905692565637)) (node (lf 128106595131529) (lf 855771897982861344) (lf 128106595131529) (lf 128106595131529)) (node (lf 15504007331) (lf 855785096081817648) (lf 15504007331) (lf 15504007331)) (lf 3440961))) (node (node (node (lf 109960827576452) (lf 7084324429206577840156) (lf 109960827576452) (lf 109960827576452)) (node (lf 12953460911) (lf 128655746220096) (lf 12953460911) (lf 12953460911)) (node (lf 14295916739) (lf 6272523563778688778248) (lf 14295916739) (lf 14295916739)) (lf 9224435015574619766954)) (node (node (lf 14295474309) (lf 123155772080156) (lf 14295474309) (lf 14295474309)) (node (lf 4362592287) (lf 9150566961834990714964) (lf 4362592287) (lf 4362592287)) (node (lf 53332287332425) (lf 7969759128750899150860) (lf 53332287332425) (lf 53332287332425)) (lf 958565)) (node (node (lf 12819095707) (lf 125358687682646) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172896167502018) (lf 1130534357481406472) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1826911) (lf 7969885240535582031904) (lf 1826911) (lf 1826911)) (lf 3293453)) (node (node (lf 126456052433063) (lf 136350985551916) (lf 126456052433063) (lf 126456052433063)) (node (lf 129207314768067) (lf 1130525563267301412) (lf 129207314768067) (lf 129207314768067)) (node (lf 128108474179749) (lf 891820490707484740) (lf 128108474179749) (lf 128108474179749)) (lf 3490125))) (node (node (node (lf 918828891648401540) (lf 8412535038512355262492) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1515685) (lf 9150548940839411433544) (lf 1515685) (lf 1515685)) (node (lf 14564368595) (lf 7969714090555602108424) (lf 14564368595) (lf 14564368595)) (lf 15906676941)) (node (node (lf 5972959241) (lf 126455380754476) (lf 5972959241) (lf 5972959241)) (node (lf 1441187618913386528) (lf 8634085150467459645526) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 123709622493385) (lf 828750302432985110) (lf 123709622493385) (lf 123709622493385)) (lf 1693419988264583272)) (node (node (lf 123708011454623) (lf 126459138850916) (lf 123708011454623) (lf 123708011454623)) (node (lf 118211393151171) (lf 1130493676490096662) (lf 118211393151171) (lf 118211393151171)) (node (lf 1008928926440472734) (lf 7231979450987862016036) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3440925)) (node (node (lf 26941055131685) (lf 8412670160794827784246) (lf 26941055131685) (lf 26941055131685)) (node (lf 15906480331) (lf 1130511270018580522) (lf 15906480331) (lf 15906480331)) (node (lf 128108608643271) (lf 7305793463174249873470) (lf 128108608643271) (lf 128108608643271)) (lf 3440993)))) (node (node (node (node (lf 1335443) (lf 3424633) (lf 1335443) (lf 1335443)) (node (lf 3288719399) (lf 8265042170506912530496) (lf 3288719399) (lf 3288719399)) (node (lf 1958095) (lf 138004682702958) (lf 1958095) (lf 1958095)) (node (lf 9076870067985174806694) (lf 8781695123058330501190) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288473609) (lf 9150485866255372320796) (lf 3288473609) (lf 3288473609)) (node (lf 105015642742935) (lf 8634031101774372962380) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441748119) (lf 7969849198544423469064) (lf 119311441748119) (lf 119311441748119)) (lf 17248936113)) (node (node (lf 10478164982626875817996) (lf 125357211287616) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 13624713411) (lf 126459138850916) (lf 13624713411) (lf 13624713411)) (node (lf 122610245066955) (lf 7969714100451206758426) (lf 122610245066955) (lf 122610245066955)) (lf 2056413)) (node (node (lf 12013854883) (lf 7822320301741961707564) (lf 12013854883) (lf 12013854883)) (node (lf 13490512069) (lf 1130511268944838682) (lf 13490512069) (lf 13490512069)) (node (lf 17248821409) (lf 8560262118987189125158) (lf 17248821409) (lf 17248821409)) (lf 3309873))) (node (node (node (lf 11074117765) (lf 100066027552796) (lf 11074117765) (lf 11074117765)) (node (lf 12819226791) (lf 8412679173491640680512) (lf 12819226791) (lf 12819226791)) (node (lf 1679505) (lf 1130531063107223622) (lf 1679505) (lf 1679505)) (lf 1117020816129425608)) (node (node (lf 1269907) (lf 9150539909450900865052) (lf 1269907) (lf 1269907)) (node (lf 4228210715) (lf 8634103159368411021388) (lf 4228210715) (lf 4228210715)) (node (lf 9076798001593970114710) (lf 6272568601973985820684) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2056439)) (node (node (lf 6375612447) (lf 125358016593996) (lf 6375612447) (lf 6375612447)) (node (lf 117111478853827) (lf 1130493675550572552) (lf 117111478853827) (lf 117111478853827)) (node (lf 6241755165) (lf 882806692772347936) (lf 6241755165) (lf 6241755165)) (lf 3293443)) (node (node (lf 56628540137507) (lf 117659287601196) (lf 56628540137507) (lf 56628540137507)) (node (lf 128107668906121) (lf 1130514567882424352) (lf 128107668906121) (lf 128107668906121)) (node (lf 1876069) (lf 8560172052492199690288) (lf 1876069) (lf 1876069)) (lf 3227973))) (node (node (node (lf 42333143965709) (lf 7895981168451274506268) (lf 42333143965709) (lf 42333143965709)) (node (lf 12953460881) (lf 8265060189303468556360) (lf 12953460881) (lf 12953460881)) (node (lf 14430134419) (lf 7969624018563054534664) (lf 14430134419) (lf 14430134419)) (lf 7315742797)) (node (node (lf 1237015) (lf 9150638988642703196188) (lf 1237015) (lf 1237015)) (node (lf 105565935550638) (lf 123159530176596) (lf 105565935550638) (lf 105565935550638)) (node (lf 5973385289) (lf 8560081960708442816524) (lf 5973385289) (lf 5973385289)) (lf 8121147479)) (node (node (lf 14966841503) (lf 1753174) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172895966150788) (lf 1130493675819008012) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 12913153249393756454942) (lf 8560262115688654241824) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3260687)) (node (node (lf 3154468899) (lf 8265006136212335362102) (lf 3154468899) (lf 3154468899)) (node (lf 1053962173263995074) (lf 138001058676774) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1044961022799544484) (lf 972886383511928902) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3473749))) (node (node (node (lf 647185) (lf 7379562406379015110684) (lf 647185) (lf 647185)) (node (lf 30239992635415) (lf 119860189937736) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510599237829) (lf 6493992579054663139336) (lf 121510599237829) (lf 121510599237829)) (lf 61030076833871)) (node (node (lf 50029725442067) (lf 105565330604086) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115691323553) (lf 9150639020528540401750) (lf 106115691323553) (lf 106115691323553)) (node (lf 9150593986187843240136) (lf 6493992586751244533782) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 136905775325369)) (node (node (lf 123708011454609) (lf 136354877866086) (lf 123708011454609) (lf 123708011454609)) (node (lf 1035941177416278210) (lf 138001058545686) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 53332690018337) (lf 8191327236412815376420) (lf 53332690018337) (lf 53332690018337)) (lf 3244321)) (node (node (lf 26941055082509) (lf 8412679167994082541622) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832738501) (lf 1130525563669954602) (lf 14832738501) (lf 14832738501)) (node (lf 131407277777063) (lf 8560181067388035842110) (lf 131407277777063) (lf 131407277777063)) (lf 3391845)))) (node (node (node (node (lf 1089541) (lf 3539321) (lf 1089541) (lf 1089541)) (node (lf 4228243499) (lf 7896125303430559924288) (lf 4228243499) (lf 4228243499)) (node (lf 14966972615) (lf 1130522266477199422) (lf 14966972615) (lf 14966972615)) (node (lf 66527500755017) (lf 8560289168072744091736) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11879456909) (lf 8043699236229295472668) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925142) (lf 8412679180088710447180) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441649815) (lf 7969876220142187741192) (lf 119311441649815) (lf 119311441649815)) (lf 1941681)) (node (node (lf 10805813403) (lf 116561655005256) (lf 10805813403) (lf 10805813403)) (node (lf 14161600707) (lf 136354877866086) (lf 14161600707) (lf 14161600707)) (node (lf 9224362949183415074970) (lf 7969885237237047148570) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 140754267504860)) (node (node (lf 8338730055520019054755) (lf 109962706092076) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638012103) (lf 1130525562596212762) (lf 15638012103) (lf 15638012103)) (node (lf 7181475939) (lf 972878685991010346) (lf 7181475939) (lf 7181475939)) (lf 3391803))) (node (node (node (lf 13221798021) (lf 116558702215196) (lf 13221798021) (lf 13221798021)) (node (lf 1450033) (lf 9150566950839874437184) (lf 1450033) (lf 1450033)) (node (lf 1843345) (lf 1130531063375659082) (lf 1843345) (lf 1843345)) (lf 61030076604459)) (node (node (lf 12013723795) (lf 8265123215508996046876) (lf 12013723795) (lf 12013723795)) (node (lf 532541) (lf 9150639015030982262860) (lf 532541) (lf 532541)) (node (lf 66526426882133) (lf 7305631306099873546252) (lf 66526426882133) (lf 66526426882133)) (lf 2056419)) (node (node (lf 4228112407) (lf 117661971955796) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182403) (lf 138001058430984) (lf 125908377182403) (lf 125908377182403)) (node (lf 14832853149) (lf 999900283084193824) (lf 14832853149) (lf 14832853149)) (lf 3514795)) (node (node (lf 1324114369164197927) (lf 8412724198492798189612) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 58829979623499) (lf 1130534359092019232) (lf 58829979623499) (lf 58829979623499)) (node (lf 107598678076773038304280644) (lf 8560262124484747264048) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3260743))) (node (node (node (lf 9887797121270329483268) (lf 8633850931400998748188) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1499315) (lf 7896161336625625464904) (lf 1499315) (lf 1499315)) (node (lf 1744981) (lf 7969669054559328321544) (lf 1744981) (lf 1744981)) (lf 7315497005)) (node (node (lf 118209782210711) (lf 105564659515436) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015575691422) (lf 126458065109076) (lf 105015575691422) (lf 105015575691422)) (node (lf 8120967257) (lf 972878683977744396) (lf 8120967257) (lf 8120967257)) (lf 16712130775)) (node (node (lf 6509830173) (lf 128657491050586) (lf 6509830173) (lf 6509830173)) (node (lf 12027664488512367419458) (lf 138001058463756) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 123710025195727) (lf 828753601907441700) (lf 123710025195727) (lf 123710025195727)) (lf 3227927)) (node (node (lf 129204227498147) (lf 8486403093894271664182) (lf 129204227498147) (lf 129204227498147)) (node (lf 51132458688525) (lf 1130514568285077542) (lf 51132458688525) (lf 51132458688525)) (node (lf 61029942616135) (lf 972888582535184458) (lf 61029942616135) (lf 61029942616135)) (lf 3359067))) (node (node (node (lf 1302673) (lf 8043645193033766928412) (lf 1302673) (lf 1302673)) (node (lf 11437512784544503578646) (lf 9150611991234194735176) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 990910679573217476) (lf 6494019600652427411464) (lf 990910679573217476) (lf 990910679573217476)) (lf 16040943823)) (node (node (lf 10404368998033204142098) (lf 119858981978166) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 141300197630113) (lf 123159932829786) (lf 141300197630113) (lf 141300197630113)) (node (lf 1117015867454570696) (lf 7969786155846221561878) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 1153058410315186392)) (node (node (lf 8265006124671624773776) (lf 2031736) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1646665) (lf 1130514567211335702) (lf 1646665) (lf 1646665)) (node (lf 15101321437) (lf 855785095410728998) (lf 15101321437) (lf 15101321437)) (lf 3195173)) (node (node (lf 97318390292621) (lf 119858981978166) (lf 97318390292621) (lf 97318390292621)) (node (lf 15906480269) (lf 1130507971886301232) (lf 15906480269) (lf 15906480269)) (node (lf 131407143526599) (lf 8560181070686570725444) (lf 131407143526599) (lf 131407143526599)) (lf 3457383))))) (node (node (node (node (node (lf 286739) (lf 3482023) (lf 286739) (lf 286739)) (node (lf 792728653582860428) (lf 125356540198966) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731147) (lf 1130531061630828592) (lf 7449731147) (lf 7449731147)) (node (lf 131407143297191) (lf 8781695121958818873412) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695919) (lf 9150449837458353291292) (lf 1695919) (lf 1695919)) (node (lf 135802505339063) (lf 128656283091016) (lf 135802505339063) (lf 135802505339063)) (node (lf 52232641470487) (lf 855785093397463048) (lf 52232641470487) (lf 52232641470487)) (lf 16040960233)) (node (node (lf 981871590655615122) (lf 136351656640566) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1597507) (lf 128657491050586) (lf 1597507) (lf 1597507)) (node (lf 50033349713947) (lf 999900282413105174) (lf 50033349713947) (lf 50033349713947)) (lf 2056427)) (node (node (lf 2885984291) (lf 7822284272944942678060) (lf 2885984291) (lf 2885984291)) (node (lf 48933166964745) (lf 1130491477735243802) (lf 48933166964745) (lf 48933166964745)) (node (lf 17248821471) (lf 999900283486847014) (lf 17248821471) (lf 17248821471)) (lf 3309863))) (node (node (node (lf 4630618117) (lf 3416479) (lf 4630618117) (lf 4630618117)) (node (lf 11879702699) (lf 112163071557696) (lf 11879702699) (lf 11879702699)) (node (lf 15101190345) (lf 1130512371275055172) (lf 15101190345) (lf 15101190345)) (lf 16712016103)) (node (node (lf 11879587985) (lf 9150503880653881835548) (lf 11879587985) (lf 11879587985)) (node (lf 16711622839) (lf 8486484170782192386124) (lf 16711622839) (lf 16711622839)) (node (lf 135804653068439) (lf 8560181037701221892104) (lf 135804653068439) (lf 135804653068439)) (lf 1153052362330144944)) (node (node (lf 121506840682637) (lf 128656283091016) (lf 121506840682637) (lf 121506840682637)) (node (lf 1613893) (lf 138000521404464) (lf 1613893) (lf 1613893)) (node (lf 6241869901) (lf 828753601639006240) (lf 6241869901) (lf 6241869901)) (lf 2105537)) (node (node (lf 15369281699) (lf 8633995055385167888428) (lf 15369281699) (lf 15369281699)) (node (lf 14564270277) (lf 1130496975696117792) (lf 14564270277) (lf 14564270277)) (node (lf 15369789603) (lf 8560172049193664806954) (lf 15369789603) (lf 15369789603)) (lf 3277119))) (node (node (node (lf 1188989885118226436) (lf 128653330300956) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1369129474381414416) (lf 123158187999296) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 6107619411) (lf 1130534363923857512) (lf 6107619411) (lf 6107619411)) (lf 9224444023324234498250)) (node (node (lf 14295474323) (lf 8486511165991677591580) (lf 14295474323) (lf 14295474323)) (node (lf 4094009373) (lf 9150548947436481200212) (lf 4094009373) (lf 4094009373)) (node (lf 66526426882121) (lf 7969732107153134878732) (lf 66526426882121) (lf 66526426882121)) (lf 1728691)) (node (node (lf 12819112095) (lf 136353669906516) (lf 12819112095) (lf 12819112095)) (node (lf 125908377247941) (lf 1130522262853320712) (lf 125908377247941) (lf 125908377247941)) (node (lf 14832803997) (lf 8191237162221244547104) (lf 14832803997) (lf 14832803997)) (lf 3178765)) (node (node (lf 100067236438178) (lf 126455380754476) (lf 100067236438178) (lf 100067236438178)) (node (lf 120410282221763) (lf 1130507971080994852) (lf 120410282221763) (lf 120410282221763)) (node (lf 128108474425509) (lf 999903583229689918) (lf 128108474425509) (lf 128108474425509)) (lf 3195211))) (node (node (node (lf 112711552966797) (lf 7896026204447548293148) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416606373) (lf 9150539933640156676168) (lf 12416606373) (lf 12416606373)) (node (lf 12544308438262711230532) (lf 7231844327605877866504) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 1941733)) (node (node (lf 2214780937) (lf 119858310889516) (lf 2214780937) (lf 2214780937)) (node (lf 11806208975238779502624) (lf 9150566962934502342742) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 123709622509769) (lf 8560181039900245147660) (lf 123709622509769) (lf 123709622509769)) (lf 1117028512710705334)) (node (node (lf 87046201075363972919820304) (lf 128657893703776) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 127007083520195) (lf 1130534357749841932) (lf 127007083520195) (lf 127007083520195)) (node (lf 8265145767599913156766) (lf 7969786163542802956324) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3195163)) (node (node (lf 128654404575394) (lf 112162400469046) (lf 128654404575394) (lf 128654404575394)) (node (lf 12249124504285601103884) (lf 1130500274902138922) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 61029808136231) (lf 1044957171689521246) (lf 61029808136231) (lf 61029808136231)) (lf 3293535)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 1062946280693858444) (lf 136351656640566) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1695947) (lf 138003206307928) (lf 1695947) (lf 1695947)) (node (lf 8781695141208057757862) (lf 8560262136579375169606) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 2214731789) (lf 8043681221830785957916) (lf 2214731789) (lf 2214731789)) (node (lf 105015642841255) (lf 8265096220299510841420) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038939215151174) (lf 1044936277747367944) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1958121)) (node (node (lf 1286173) (lf 117660629778496) (lf 1286173) (lf 1286173)) (node (lf 5570650179) (lf 128657893703776) (lf 5570650179) (lf 5570650179)) (node (lf 122610379350219) (lf 7969885235038023893014) (lf 122610379350219) (lf 122610379350219)) (lf 1711431637323710524)) (node (node (lf 12013838499) (lf 9150449846254446313516) (lf 12013838499) (lf 12013838499)) (node (lf 57729259970569) (lf 1130500273828397082) (lf 57729259970569) (lf 57729259970569)) (node (lf 15101304993) (lf 8560172046994641551398) (lf 15101304993) (lf 15101304993)) (lf 3178801))) (node (node (node (lf 11074084997) (lf 3539325) (lf 11074084997) (lf 11074084997)) (node (lf 11745452199) (lf 9150539929242110165056) (lf 11745452199) (lf 11745452199)) (node (lf 1679561) (lf 1130534361507938372) (lf 1679561) (lf 1679561)) (lf 15638241481)) (node (node (lf 1812127763) (lf 8412670146501176623132) (lf 1812127763) (lf 1812127763)) (node (lf 4228358171) (lf 8412724216084984234060) (lf 4228358171) (lf 4228358171)) (node (lf 9076798002144061571222) (lf 8560289124092278980616) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 811091)) (node (node (lf 2214846491) (lf 117661435084876) (lf 2214846491) (lf 2214846491)) (node (lf 55531042086981) (lf 1130485978969063432) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510321693) (lf 828759099197227040) (lf 6510321693) (lf 6510321693)) (lf 3219847)) (node (node (lf 15369281669) (lf 8634031084182186917932) (lf 15369281669) (lf 15369281669)) (node (lf 15638143177) (lf 1130507970812559392) (lf 15638143177) (lf 15638143177)) (node (lf 15772442819) (lf 972878686393663536) (lf 15772442819) (lf 15772442819)) (lf 3522881))) (node (node (node (lf 13422895236) (lf 7379472334386467536924) (lf 13422895236) (lf 13422895236)) (node (lf 106114751766673) (lf 136352327729216) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916691) (lf 6493884492663606050824) (lf 14295916691) (lf 14295916691)) (lf 9224444022773874507946)) (node (node (lf 1745053) (lf 9150611967044938924060) (lf 1745053) (lf 1745053)) (node (lf 11732417495893667069982) (lf 8412724220483030745172) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 66526963769429) (lf 8560054939110678544396) (lf 66526963769429) (lf 66526963769429)) (lf 958549)) (node (node (lf 14966579355) (lf 126458199326806) (lf 14966579355) (lf 14966579355)) (node (lf 7822338331541218279556) (lf 1130485979237498892) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 53332690034775) (lf 8560181050895361425440) (lf 53332690034775) (lf 53332690034775)) (lf 3162383)) (node (node (lf 1035927981531652258) (lf 7379562420672666271798) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 981897982156300482) (lf 1130534359360454692) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 130307497435301) (lf 972885284000301124) (lf 130307497435301) (lf 130307497435301)) (lf 3375445))) (node (node (node (lf 918828892453732493) (lf 8486322014807327686684) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12349489316) (lf 117661166649416) (lf 12349489316) (lf 12349489316)) (node (lf 121510330785989) (lf 8191075019440519381000) (lf 121510330785989) (lf 121510330785989)) (lf 15906676909)) (node (node (lf 153937533730838) (lf 128654404042796) (lf 153937533730838) (lf 153937533730838)) (node (lf 106115691389105) (lf 9150593984532266614870) (lf 106115691389105) (lf 106115691389105)) (node (lf 136904298930389) (lf 7010483406417541988374) (lf 136904298930389) (lf 136904298930389)) (lf 1693419988264583256)) (node (node (lf 106113677893777) (lf 136354743648356) (lf 106113677893777) (lf 106113677893777)) (node (lf 127008023044291) (lf 1130494776001740822) (lf 127008023044291) (lf 127008023044291)) (node (lf 1004422578034032798) (lf 7969876235535350530084) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3522845)) (node (node (lf 26941055131661) (lf 116560447045686) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980237) (lf 1130512369530224682) (lf 13758980237) (lf 13758980237)) (node (lf 128108608643239) (lf 7969876249829001691198) (lf 128108608643239) (lf 128108608643239)) (lf 3490145)))) (node (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (node (lf 4228259887) (lf 9150485886046581620800) (lf 4228259887) (lf 4228259887)) (node (lf 13893198023) (lf 1130511271360757822) (lf 13893198023) (lf 13893198023)) (node (lf 1908841) (lf 8191327257303536304202) (lf 1908841) (lf 1908841))) (node (node (lf 3288604689) (lf 109961632350236) (lf 3288604689) (lf 3288604689)) (node (lf 135802505322647) (lf 9150539935839179931724) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610110881991) (lf 8560145008904202862600) (lf 122610110881991) (lf 122610110881991)) (lf 1958065)) (node (node (lf 10478164998020239958042) (lf 126456722931776) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 14161584323) (lf 9150639028225121796196) (lf 14161584323) (lf 14161584323)) (node (lf 9224371956933029675210) (lf 828753601236353050) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2105581)) (node (node (lf 15235080355) (lf 8486403088396713525292) (lf 15235080355) (lf 15235080355)) (node (lf 119310502125765) (lf 1130512368456482842) (lf 119310502125765) (lf 119310502125765)) (node (lf 9445746397716005191840) (lf 7969786166841337839658) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3359031))) (node (node (node (lf 13221601413) (lf 105563585773596) (lf 13221601413) (lf 13221601413)) (node (lf 16040452263) (lf 117660629778496) (lf 16040452263) (lf 16040452263)) (node (lf 1843401) (lf 1130534361642156102) (lf 1843401) (lf 1843401)) (lf 1925227)) (node (node (lf 1466515) (lf 116558702215196) (lf 1466515) (lf 1466515)) (node (lf 1414164371881738282) (lf 9150611993433217990732) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1777753) (lf 6493929530858903093260) (lf 1777753) (lf 1777753)) (lf 2023651)) (node (node (lf 2080595991) (lf 126457528238156) (lf 2080595991) (lf 2080595991)) (node (lf 125907571876035) (lf 1130494775062216712) (lf 125907571876035) (lf 125907571876035)) (node (lf 15101305051) (lf 891813892027105312) (lf 15101305051) (lf 15101305051)) (lf 3318163)) (node (node (lf 1324087980348203042) (lf 8634058105779951190060) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 8560262138234951729288) (lf 1130522264463933472) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 59930162520133) (lf 7969885249331675054128) (lf 59930162520133) (lf 59930162520133)) (lf 3162439))) (node (node (node (lf 42334217805837) (lf 8043555121041219354652) (lf 42334217805837) (lf 42334217805837)) (node (lf 864788446912544912) (lf 8633995070778330677320) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698569923) (lf 6493929528659879837704) (lf 14698569923) (lf 14698569923)) (lf 7315742765)) (node (node (lf 5838921751) (lf 128653330300956) (lf 5838921751) (lf 5838921751)) (node (lf 105565935550622) (lf 8634103163766457532500) (lf 105565935550622) (lf 105565935550622)) (node (lf 8120901717) (lf 855785093665898508) (lf 8120901717) (lf 8120901717)) (lf 8121147447)) (node (node (lf 8191210140627843104918) (lf 123159932829786) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412670172896167501956) (lf 1130494775330652172) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 12913153249393488019486) (lf 8781623044573571514400) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3293455)) (node (node (lf 10994736874783114616866) (lf 105565330604086) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 1053962173398212802) (lf 1130507971215212582) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1062975421309026468) (lf 999907981276201030) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3490133))) (node (node (node (lf 385055) (lf 7527136358968959959068) (lf 385055) (lf 385055)) (node (lf 34638307581975) (lf 8486511190180933402696) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832836821) (lf 7969732104954111623176) (lf 14832836821) (lf 14832836821)) (lf 1648378493627121710)) (node (node (lf 6107144219) (lf 109963377180726) (lf 6107144219) (lf 6107144219)) (node (lf 141300197744801) (lf 128657222615126) (lf 141300197744801) (lf 141300197744801)) (node (lf 1008925627905638600) (lf 7969732112650693017622) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 141303956185273)) (node (node (lf 864779649745649808) (lf 1884262) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1035945575462789314) (lf 1130507970141470742) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1585320401457348696) (lf 8560262117887677497380) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3277089)) (node (node (lf 59926672416805) (lf 8486466144289054965814) (lf 59926672416805) (lf 59926672416805)) (node (lf 15906480325) (lf 1130531061228175402) (lf 15906480325) (lf 15906480325)) (node (lf 135805324288199) (lf 8560262132181328658494) (lf 135805324288199) (lf 135805324288199)) (lf 3424613)))) (node (node (node (node (lf 872488965) (lf 3187075) (lf 872488965) (lf 872488965)) (node (lf 7449468971) (lf 8265060184905422045248) (lf 7449468971) (lf 7449468971)) (node (lf 16040714439) (lf 999903578733396030) (lf 16040714439) (lf 16040714439)) (node (lf 66527500738633) (lf 8781695132953935151192) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1187981) (lf 8265060165114212745244) (lf 1187981) (lf 1187981)) (node (lf 9076626847213796245654) (lf 9150548943038434689100) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415255) (lf 8560172030501967134728) (lf 135804250415255) (lf 135804250415255)) (lf 2105577)) (node (node (lf 88521223397517) (lf 119860189937736) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235342531) (lf 136355146301546) (lf 15235342531) (lf 15235342531)) (node (lf 9224371956382669815962) (lf 8560262112390119358490) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105593)) (node (node (lf 1351717) (lf 7822338316140471222316) (lf 1351717) (lf 1351717)) (node (lf 13490512009) (lf 1130531060154433562) (lf 13490512009) (lf 13490512009)) (node (lf 7181492323) (lf 999900283755282474) (lf 7181492323) (lf 7181492323)) (lf 3440955))) (node (node (node (lf 1122313) (lf 119857237147676) (lf 1122313) (lf 1122313)) (node (lf 11215908654132681342992) (lf 119859653066816) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1008919579920498832) (lf 1130534361910591562) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 13355929156955920744490)) (node (node (lf 14161207443) (lf 8634058096983858167836) (lf 14161207443) (lf 14161207443)) (node (lf 499757) (lf 128656551526476) (lf 499757) (lf 499757)) (node (lf 5973401685) (lf 7453205258689818394636) (lf 5973401685) (lf 5973401685)) (lf 2056403)) (node (node (lf 6375596055) (lf 119860995244116) (lf 6375596055) (lf 6375596055)) (node (lf 117111747322053) (lf 1130507969201946632) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101305045) (lf 1044936279357980704) (lf 15101305045) (lf 15101305045)) (lf 3547567)) (node (node (lf 10847144912193109418018) (lf 123156845821996) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 58829979639883) (lf 1130494776941264932) (lf 58829979639883) (lf 58829979639883)) (node (lf 107598678076773038304280612) (lf 8781623053369664536624) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3293511))) (node (node (node (lf 9887797121271134814221) (lf 9150359765465805717532) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 1466531) (lf 8043735289215570313288) (lf 1466531) (lf 1466531)) (node (lf 51132995625029) (lf 8559964864919107715080) (lf 51132995625029) (lf 51132995625029)) (lf 1941739)) (node (node (lf 100066162565266) (lf 109962706092076) (lf 100066162565266) (lf 100066162565266)) (node (lf 1581121) (lf 9150639019429028773972) (lf 1581121) (lf 1581121)) (node (lf 8120901705) (lf 1044936278015803404) (lf 8120901705) (lf 8120901705)) (lf 16712130743)) (node (node (lf 53330676293661) (lf 136354072559706) (lf 53330676293661) (lf 53330676293661)) (node (lf 12027736546106405347394) (lf 1130507969470382092) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 123710025162959) (lf 7010528450110397169700) (lf 123710025162959) (lf 123710025162959)) (lf 3277079)) (node (node (lf 129204361715875) (lf 109963377180726) (lf 129204361715875) (lf 129204361715875)) (node (lf 59928551710733) (lf 1130522264866586662) (lf 59928551710733) (lf 59928551710733)) (node (lf 61029942616103) (lf 999910180299456586) (lf 61029942616103) (lf 61029942616103)) (lf 3391835))) (node (node (node (lf 1433745) (lf 8265006121918684200988) (lf 1433745) (lf 1433745)) (node (lf 101717107957927) (lf 125357748158536) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 7231889363602151653384) (lf 1761367) (lf 1761367)) (lf 16040943791)) (node (node (lf 120407194837147) (lf 123157516910646) (lf 120407194837147) (lf 120407194837147)) (node (lf 1153027620231119024) (lf 9150612001129799385178) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1117015867454554312) (lf 8560081966206000955414) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 1153058410315186360)) (node (node (lf 1008911880453079184) (lf 8043600165833586163756) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 48933166964805) (lf 1130522263792844822) (lf 48933166964805) (lf 48933166964805)) (node (lf 123710025212065) (lf 882806693175001126) (lf 123710025212065) (lf 123710025212065)) (lf 3162407)) (node (node (lf 95119232770189) (lf 8412724203990356328502) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854107422429315212) (lf 1130512369932877872) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407143526567) (lf 8560199085085080240196) (lf 131407143526567) (lf 131407143526567)) (lf 3391851))))) (node (node (node (node (node (lf 548883) (lf 3359091) (lf 548883) (lf 548883)) (node (lf 1062946280693907620) (lf 8634112154473037873206) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6375989319) (lf 1130534360165761072) (lf 6375989319) (lf 6375989319)) (node (lf 135805189808295) (lf 7969903275824812474438) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 113261375897744) (lf 105563585773596) (lf 113261375897744) (lf 113261375897744)) (node (lf 101717107859607) (lf 136352864600136) (lf 101717107859607) (lf 101717107859607)) (node (lf 65427317907527) (lf 882806691161735176) (lf 65427317907527) (lf 65427317907527)) (lf 1958125)) (node (node (lf 119857371906203) (lf 1490998) (lf 119857371906203) (lf 119857371906203)) (node (lf 4765294659) (lf 136354072559706) (lf 4765294659) (lf 4765294659)) (node (lf 12765570287955625001034) (lf 1044936278686892054) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 2056411)) (node (node (lf 2886000675) (lf 8265006130714777223212) (lf 2886000675) (lf 2886000675)) (node (lf 57729259986953) (lf 1130493676758532122) (lf 57729259986953) (lf 57729259986953)) (node (lf 15101321377) (lf 1044936279760633894) (lf 15101321377) (lf 15101321377)) (lf 3326247))) (node (node (node (lf 4630814725) (lf 3441021) (lf 4630814725) (lf 4630814725)) (node (lf 11879702695) (lf 8265096213702441074752) (lf 11879702695) (lf 11879702695)) (node (lf 1695945) (lf 1130514570298343492) (lf 1695945) (lf 1695945)) (lf 15638257865)) (node (node (lf 1319057) (lf 112160655638556) (lf 1319057) (lf 1319057)) (node (lf 136902151184567) (lf 8634058123372137234508) (lf 136902151184567) (lf 136902151184567)) (node (lf 135804116066455) (lf 8560199052099731406856) (lf 135804116066455) (lf 135804116066455)) (lf 974965)) (node (node (lf 14832345229) (lf 136352864600136) (lf 14832345229) (lf 14832345229)) (node (lf 46734412161093) (lf 138001460928574) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241869853) (lf 7453232291282698944544) (lf 6241869853) (lf 6241869853)) (lf 17248821441)) (node (node (lf 11611185285) (lf 9150503889449974857772) (lf 11611185285) (lf 11611185285)) (node (lf 13490495625) (lf 1130500274231050272) (lf 13490495625) (lf 13490495625)) (node (lf 15772475619) (lf 8560181056392919564330) (lf 15772475619) (lf 15772475619)) (lf 3350935))) (node (node (node (lf 9664798852) (lf 136349911810076) (lf 9664798852) (lf 9664798852)) (node (lf 106114751783085) (lf 125357211287616) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430150867) (lf 5903588682303826657288) (lf 14430150867) (lf 14430150867)) (lf 9224444023324234498218)) (node (node (lf 1745043) (lf 8634085118581622439964) (lf 1745043) (lf 1745043)) (node (lf 1564735) (lf 117661971955796) (lf 1564735) (lf 1564735)) (node (lf 5973401673) (lf 8560027917512914272268) (lf 5973401673) (lf 5973401673)) (lf 1126035161941164210)) (node (node (lf 14966595743) (lf 1736788) (lf 14966595743) (lf 14966595743)) (node (lf 125907840311429) (lf 1130525561388253192) (lf 125907840311429) (lf 125907840311429)) (node (lf 14832738461) (lf 8560172043696106668064) (lf 14832738461) (lf 14832738461)) (lf 3195149)) (node (node (lf 126455515504802) (lf 9150638997438796218412) (lf 126455515504802) (lf 126455515504802)) (node (lf 129206375243971) (lf 1130512369127571492) (lf 129206375243971) (lf 129206375243971)) (node (lf 130307497681093) (lf 1044939579503476798) (lf 130307497681093) (lf 130307497681093)) (lf 3391821))) (node (node (node (lf 774704907479523460) (lf 8043600157037493141532) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1515699) (lf 116561655005256) (lf 1515699) (lf 1515699)) (node (lf 121510599237843) (lf 7305631303900850290696) (lf 121510599237843) (lf 121510599237843)) (lf 1941709)) (node (node (lf 5972959255) (lf 123156845821996) (lf 5972959255) (lf 5972959255)) (node (lf 1441187619047702576) (lf 119861129461846) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 136904298930391) (lf 8191327223218675843084) (lf 136904298930391) (lf 136904298930391)) (lf 2039929)) (node (node (lf 106113677910173) (lf 136354475212896) (lf 106113677910173) (lf 106113677910173)) (node (lf 118211393167559) (lf 1130488178931875862) (lf 118211393167559) (lf 118211393167559)) (node (lf 1008928926708973726) (lf 8560081973902582349860) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3293467)) (node (node (lf 128654538793122) (lf 7896161326730020814902) (lf 128654538793122) (lf 128654538793122)) (node (lf 13758980293) (lf 138001058709546) (lf 13758980293) (lf 13758980293)) (node (lf 108203214782563847118798918) (lf 1071978769453793374) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3318163)))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 1335429) (lf 1335429)) (node (lf 1433647) (lf 7822320312737077985344) (lf 1433647) (lf 1433647)) (node (lf 1695943) (lf 138003608961118) (lf 1695943) (lf 1695943)) (node (lf 9076843046387410583718) (lf 8781623065464292442182) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 3288473613) (lf 8265042150715703230492) (lf 3288473613) (lf 3288473613)) (node (lf 105015642841239) (lf 8412670172889455689804) (lf 105015642841239) (lf 105015642841239)) (node (lf 103367511405016791359471638) (lf 7231979435594699227144) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 16040927409)) (node (node (lf 18143888236557) (lf 119859653066816) (lf 18143888236557) (lf 18143888236557)) (node (lf 6644392003) (lf 136354475212896) (lf 6644392003) (lf 6644392003)) (node (lf 121510733439179) (lf 8560262110191096102934) (lf 121510733439179) (lf 121510733439179)) (lf 2105595)) (node (node (lf 15235063971) (lf 105564659515436) (lf 15235063971) (lf 15235063971)) (node (lf 57730333745161) (lf 138001058578458) (lf 57730333745161) (lf 57730333745161)) (node (lf 17248821465) (lf 7969885243834116915238) (lf 17248821465) (lf 17248821465)) (lf 3211569))) (node (node (node (lf 13221568645) (lf 3383707) (lf 13221568645) (lf 13221568645)) (node (lf 12819226795) (lf 116561118134336) (lf 12819226795) (lf 12819226795)) (node (lf 1843405) (lf 1130514570432561222) (lf 1843405) (lf 1843405)) (lf 136904835899593)) (node (node (lf 5570256915) (lf 8486457122796149047324) (lf 5570256915) (lf 5570256915)) (node (lf 4093992987) (lf 8634085144969901506636) (lf 4093992987) (lf 4093992987)) (node (lf 9076770979996205891734) (lf 8781695088973470040072) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 679987)) (node (node (lf 2214846487) (lf 119860458373196) (lf 2214846487) (lf 2214846487)) (node (lf 97926090784102505085681668) (lf 1130488177992351752) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6241820749) (lf 7969786161343779700768) (lf 6241820749) (lf 6241820749)) (lf 3227907)) (node (node (lf 1026915284114751620) (lf 9150539918246993887276) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564270217) (lf 1130511269347491872) (lf 14564270217) (lf 14564270217)) (node (lf 15772442787) (lf 7969849220534656024624) (lf 15772442787) (lf 15772442787)) (lf 3547567))) (node (node (node (lf 13422952585) (lf 7527046286976412385308) (lf 13422952585) (lf 13422952585)) (node (lf 12953460909) (lf 7822338331533634011208) (lf 12953460909) (lf 12953460909)) (node (lf 14698602707) (lf 828739306377019400) (lf 14698602707) (lf 14698602707)) (lf 1941613)) (node (node (lf 1745029) (lf 125354795368476) (lf 1745029) (lf 1745029)) (node (lf 106115691372719) (lf 8486511196778003169364) (lf 106115691372719) (lf 106115691372719)) (node (lf 6510288981) (lf 7010555458514021908492) (lf 6510288981) (lf 6510288981)) (lf 2023543)) (node (node (lf 12819095703) (lf 128657222615126) (lf 12819095703) (lf 12819095703)) (node (lf 8412634141899923931268) (lf 1130488178260787212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 53332690034767) (lf 7969903254934091546656) (lf 53332690034767) (lf 53332690034767)) (lf 3211535)) (node (node (lf 1400875) (lf 7822284278442500816950) (lf 1400875) (lf 1400875)) (node (lf 1053955576194228418) (lf 1130496976098770982) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1062977070778040516) (lf 1044942878038360132) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3391829))) (node (node (node (lf 918828892453707908) (lf 8633895967397272535068) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1499191) (lf 8634058121173113978952) (lf 1499191) (lf 1499191)) (node (lf 14832804051) (lf 8560009900915381501960) (lf 14832804051) (lf 14832804051)) (lf 15906480301)) (node (node (lf 1269787) (lf 136350985551916) (lf 1269787) (lf 1269787)) (node (lf 106115691389089) (lf 123159664394326) (lf 106115691389089) (lf 106115691389089)) (node (lf 136903762026697) (lf 8560009908611962896406) (lf 136903762026697) (lf 136903762026697)) (lf 1693419988130267224)) (node (node (lf 123705863938193) (lf 1867876) (lf 123705863938193) (lf 123705863938193)) (node (lf 127008023109831) (lf 1130496975025029142) (lf 127008023109831) (lf 127008023109831)) (node (lf 1843297) (lf 8560172045895129923620) (lf 1843297) (lf 1843297)) (lf 3178785)) (node (node (lf 59926672416811) (lf 8043744286519220420662) (lf 59926672416811) (lf 59926672416811)) (node (lf 121509793849541) (lf 1130514568553513002) (lf 121509793849541) (lf 121509793849541)) (node (lf 135805726957799) (lf 8560172060188781084734) (lf 135805726957799) (lf 135805726957799)) (lf 3514795)))) (node (node (node (node (lf 1597603) (lf 3473785) (lf 1597603) (lf 1597603)) (node (lf 7449485359) (lf 109964048269376) (lf 7449485359) (lf 7449485359)) (node (lf 14966972619) (lf 1130512370872401982) (lf 14966972619) (lf 14966972619)) (node (lf 66527500755045) (lf 8560262138778398425162) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9731940489) (lf 7822338307344378200092) (lf 9731940489) (lf 9731940489)) (node (lf 7010591510958326464662) (lf 116561923440716) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610110881943) (lf 7305793433487435923464) (lf 122610110881943) (lf 122610110881943)) (lf 1941737)) (node (node (lf 85837127663781805736280076) (lf 1572928) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15235326147) (lf 128658162139236) (lf 15235326147) (lf 15235326147)) (node (lf 9224371956933029675162) (lf 7453250302382673575962) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2105565)) (node (node (lf 12013887651) (lf 8633977040986658373676) (lf 12013887651) (lf 12013887651)) (node (lf 110514274869385) (lf 1130514567479771162) (lf 110514274869385) (lf 110514274869385)) (node (lf 1859683) (lf 8560081977201117233194) (lf 1859683) (lf 1859683)) (lf 3522871))) (node (node (node (lf 1351813) (lf 109961632350236) (lf 1351813) (lf 1351813)) (node (lf 16040583343) (lf 8265123235300205346880) (lf 16040583343) (lf 16040583343)) (node (lf 15101141137) (lf 1130522267282505802) (lf 15101141137) (lf 15101141137)) (lf 61030211084363)) (node (node (lf 1728659) (lf 9150548916650155622428) (lf 1728659) (lf 1728659)) (node (lf 1414164371881738266) (lf 125358016593996) (lf 1414164371881738266) (lf 1414164371881738266)) (node (lf 53332287348821) (lf 7969669056758351577100) (lf 53332287348821) (lf 53332287348821)) (lf 2023635)) (node (node (lf 4228112411) (lf 136353133035596) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289283) (lf 1130496974085505032) (lf 117111747289283) (lf 117111747289283)) (node (lf 14832853205) (lf 909828290536620064) (lf 14832853205) (lf 14832853205)) (lf 3350935)) (node (node (lf 1324114368627269666) (lf 9150566939844758159404) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 1663051) (lf 1130525562998865952) (lf 1663051) (lf 1663051)) (node (lf 59930430971973) (lf 8560181059691454447664) (lf 59930430971973) (lf 59930430971973)) (lf 3211591))) (node (node (node (lf 9887652997286160605188) (lf 8264916049926136627228) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1466419) (lf 9150503904843137646664) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 828744803935240200) (lf 14698569875) (lf 14698569875)) (lf 7315693645)) (node (node (lf 10256777044239291965458) (lf 136349911810076) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 105565935485086) (lf 9150611997831264501844) (lf 105565935485086) (lf 105565935485086)) (node (lf 66526963769417) (lf 882806691430170636) (lf 66526963769417) (lf 66526963769417)) (lf 7986667575)) (node (node (lf 1318945) (lf 125358956118106) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 1130496974353940492) (lf 1630279) (lf 1630279)) (node (lf 12913148743045081579550) (lf 8560289137286418513952) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3326223)) (node (node (lf 96218878664867) (lf 7896107283534492270646) (lf 96218878664867) (lf 96218878664867)) (node (lf 1679437) (lf 1130511269750145062) (lf 1679437) (lf 1679437)) (node (lf 1062977070777794724) (lf 1044943977549987910) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3359063))) (node (node (node (lf 647199) (lf 7822284264148849655836) (lf 647199) (lf 647199)) (node (lf 65424633159703) (lf 9150593976835685220424) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564368581) (lf 828753600028393480) (lf 14564368581) (lf 14564368581)) (lf 1648378493358686254)) (node (node (lf 6107160603) (lf 112162400469046) (lf 6107160603) (lf 6107160603)) (node (lf 106115288670369) (lf 136353804124246) (lf 106115288670369) (lf 106115288670369)) (node (lf 1117015867454570708) (lf 828753600967917590) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 141303956054201)) (node (node (lf 1008894837821505680) (lf 136355146301546) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1035945575865450695) (lf 1130511268676403222) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 12986944728738600517664) (lf 828755801064947750) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3293473)) (node (node (lf 90673421238057828838834188) (lf 117659958689846) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758931085) (lf 1130534359763107882) (lf 13758931085) (lf 13758931085)) (node (lf 135805324288167) (lf 8781623061066245931070) (lf 135805324288167) (lf 135805324288167)) (lf 3457381)))) (node (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (node (lf 4228243495) (lf 8412634137495366893632) (lf 4228243495) (lf 4228243495)) (node (lf 16040845519) (lf 1130525565012131902) (lf 16040845519) (lf 16040845519)) (lf 15638257893)) (node (node (lf 10805715081) (lf 8412634117704157593628) (lf 10805715081) (lf 10805715081)) (node (lf 9076653869361651826838) (lf 117661435084876) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976631495) (lf 8781532959386884407304) (lf 122609976631495) (lf 122609976631495)) (lf 17248886961)) (node (node (lf 10537361549) (lf 123158724870216) (lf 10537361549) (lf 10537361549)) (node (lf 14161633475) (lf 137998776573974) (lf 14161633475) (lf 14161633475)) (node (lf 1810525) (lf 7969732118148251156512) (lf 1810525) (lf 1810525)) (lf 17249018081)) (node (node (lf 1315075282931302404) (lf 7896125292435443646508) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 128107668906183) (lf 1130534358689366042) (lf 128107668906183) (lf 128107668906183)) (node (lf 15504023779) (lf 1044936280029069354) (lf 15504023779) (lf 15504023779)) (lf 3506491))) (node (node (node (lf 1140924421) (lf 123155772080156) (lf 1140924421) (lf 1140924421)) (node (lf 1369121227842879504) (lf 8412724209487914467392) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1728595) (lf 1130534362850115672) (lf 1728595) (lf 1728595)) (lf 131407411962027)) (node (node (lf 12013756563) (lf 9150566931048665137180) (lf 12013756563) (lf 12013756563)) (node (lf 499741) (lf 136353133035596) (lf 499741) (lf 499741)) (node (lf 53332287348809) (lf 7969714092754625363980) (lf 53332287348809) (lf 53332287348809)) (lf 2056371)) (node (node (lf 6375858207) (lf 123159530176596) (lf 6375858207) (lf 6375858207)) (node (lf 125907840344261) (lf 1130511267736879112) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101305037) (lf 7969849211738563002400) (lf 15101305037) (lf 15101305037)) (lf 3178761)) (node (node (lf 100617059360931) (lf 8634103141776224976940) (lf 100617059360931) (lf 100617059360931)) (node (lf 12175256455500821782594) (lf 1130496975964553252) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 107598678076771388835266596) (lf 882809992917844030) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3342663))) (node (node (node (lf 95118293082253) (lf 94568469331996) (lf 95118293082253) (lf 95118293082253)) (node (lf 1466515) (lf 8265096218100487585864) (lf 1466515) (lf 1466515)) (node (lf 102762974726248130400632900) (lf 5903651732698609958920) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 15906726117)) (node (node (lf 117658348609682) (lf 112161729380396) (lf 117658348609682) (lf 117658348609682)) (node (lf 35738356260913) (lf 128657088397396) (lf 35738356260913) (lf 35738356260913)) (node (lf 123709622509781) (lf 7231979437793722482700) (lf 123709622509781) (lf 123709622509781)) (lf 16577781975)) (node (node (lf 4362346513) (lf 1785946) (lf 4362346513) (lf 4362346513)) (node (lf 12027736550504854519879) (lf 1130512367516958732) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 123710025162911) (lf 7969759141945038684196) (lf 123710025162911) (lf 123710025162911)) (lf 3293463)) (node (node (lf 95669055742114) (lf 7896125297933001785398) (lf 95669055742114) (lf 95669055742114)) (node (lf 51132458639373) (lf 1130525563401519142) (lf 51132458639373) (lf 51132458639373)) (node (lf 57731273252903) (lf 1044946176573243466) (lf 57731273252903) (lf 57731273252903)) (lf 3440987))) (node (node (node (lf 1695889) (lf 8412580074508629049372) (lf 1695889) (lf 1695889)) (node (lf 101717107957911) (lf 8634112164368642523208) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232775721031) (lf 8560054936911655288840) (lf 52232775721031) (lf 52232775721031)) (lf 16040911055)) (node (node (lf 120407060603027) (lf 125356540198966) (lf 120407060603027) (lf 120407060603027)) (node (lf 1153027620231119008) (lf 125358956118106) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1794139) (lf 855785094336987158) (lf 1794139) (lf 1794139)) (lf 1153058410315055288)) (node (node (lf 1008911880453062800) (lf 100067101294636) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 57729259987013) (lf 1130525562327777302) (lf 57729259987013) (lf 57729259987013)) (node (lf 15101321433) (lf 891813892429758502) (lf 15101321433) (lf 15101321433)) (lf 3211559)) (node (node (lf 97318390243469) (lf 8486511180285328752694) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 1130514568956166192) (lf 1695823) (lf 1695823)) (node (lf 127008828350631) (lf 8191327254005001420868) (lf 127008828350631) (lf 127008828350631)) (lf 3457387))))))
set_option maxRecDepth 524288 in
private def p34911 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c2c5b88b6f16d22dfc5b582171e793c2e7858f3b1e7f08745ff8bc9176630e479ec1eb012a102c7754f3b8e0a3c9631d89789e172e945f28b8b17e62fbc04a8217015a102c7924c138e0a3cea16ac7110e0a3c2c16a8ef10466304c1038f3b8322079a609cef11e62304a79cc393069d3cde2ec83609e630bb4783c28105a53bc616a8bcd17c6060c78581e90e223c1c038807502563bc45dd8f21180e081c11782db05ae3cb613782dd1e693c1e16a8bcd17c6060c7988f2d1e163cdc603822903f62fdc10c8f391e0e0b6c13781b50f0220343a8808707fe01e2783cf0b1e6207ec5fb821902a6310c77280790ea21cc43c08eef04de3c1a79ccf311e6e301c7908bbb1e5a02447808b4a9e0f3c1c1694f3785aa2f345f181831e1607a4388823b040e08bc79b8ec7012a2eec78c8c129e6f08bc79683ff1dca021c0a98c429d8f084c03c8eeb0ea20b7439882d30f0209bc0da42d59e623c2c0f481fd03fe2fdc603821105aa04ac0a9814518862eec772809500f21d4439887811d8e2f8c7758eef05ba09bc1694f0d9e1a1df277bc7071dd63b9477b4ec78466062476381c49e1308cc14e42d59e620b545dd8f2d1e123c5609081749e130b54784411d823a3c7a16ac2d51e6e2d2a16acf1501ca0b5279bcf3100663cb40234f35847a3a2c0da4f319e163cbc7908bbb0e223cc41058f35029e2e0c0728f369e6b3c2c79782291e693cde5a58e95806e3a5279acf0705ad3c962818f249e67207c3b24f3196ca3c2c7978f2117760234778822903d21c1c38281f903ce2f34009801700463c5c5cf810f00ae1d1439487631e620b5c0418153029e0f546218b83187a02b428180fa9e633c2c7838f2f8e221c14104820d045e3ca2796cf0b0e221c1403d807d05ae093404e82091e570834794c18b03cd3c9e40e87b49e4b03ec3b2872d1e471d3c03c4f21828a08a417982d69e173c2c6094ed58e1e3b5278fc707020d3c7638782d305b608a41814f1b80f6095278cc14505de0b5a78bc14b1d953c560728b831e2702c406e4f118eba3c3e40087829e1b207439f4f0b9e1e3c3415188f11e0a2fdc16b807b04aa3c2a787c8f11e0a2fdc1148f0a9e1b23c47828bf705a60bb4785cc0703d609ac5e64f0997760bbc6094f0785da304a782c7051df13c0e1f683d09e0300a402347fd904a1ff277fc28301b93bf63c280790e6a1d5277dc7071dd93be611781e29def395c6214ef585060bbc1694ef38e0e046c08343a987520132778c12b0e0e04b40978b9f1dda2e0a777c18703690b5616a8b829ddb02e40854eeb847a3ba603c878d103a1d32773c03100cd3b963838705080e100c771cc351d1e30f2770c07b1dbf01f416d4edd84663b6e0c481c49db308cc76bc189038d3b5603e80a11da70c0c16b4ed186223b22767c02f1ca13b3604b804a9d971c1c0854ec98d7a1acc1b98375083612b2763c28118250b561418c1285a70b5404082d29d8b1c1411b86831d87020c16b433d867a1e5e2a1847a8e7b1cf43cb4ec189c61bfa75fc193032a1b1a376c4610faa1bb439dc73b10313aa6368861b0dd1045607a81148f333aa43cc473990261ce43d582e69d7b1b7415286fe9d771b7439082a70dfd3a9e38e8ea69d73063400c4eb7831600cc0d74795905e1e5275ac0850ad53ace3e788250fd13ac636486ec9d5f14e438d4ead81aa09ea3b5c76b0fa320543e847618e761d82755c037035d1e7e3f087ef0f3d1f6e41787da9d5320bc4074ea78c4a1bea752c6310df51f363e687d7905e1f5a750cea10d8d3a8e129824b010d3a8600980150b613a7e0cc823103c13a7611781de8fd7204c40a87ea9d37173c38c847a9d33003400a834c9d2f33840f98db09d2b02840234e918e2e14f474843b387660132749c7170a7e3a460bc8177028a0bf2730c3191cc13a3e20a831907a93a3638f87029d171df440e878c9d1301ec03f85689d0f01fc04181769d0b0dcc36f83708f771eec400875c9d070dcc2f5c5eb0bea1b1a740c70d0fea2054413418d831a063c36344ab8dbe12ac20a83729cff10541b84e7d882e0f5273dc6f909f939e60538e77875e012273ac09f028605d2739c41f010d39c605b84589cdf1ad436084ac9cdb1c843814e6b8db21c02734c09f008d399e27f8e571cb905fe05880d082f305fc03d81789ccb0ec40254e638142012a1d5c3ab0095398620a83cc896312c435b84aa9cbf164c2c6871a8b0b16142bd871a9cbb2d0c2818b468afb051c0ba81770e4e15f438d4e5b895a12ac36f8e589c9f0c4c7274e59881e0e4c2b3c31106e5158e2b380830ac5395e0a385871cab10442b44e53881e0e741b94e5181460e9c0244e4f87ce393620683cc9c97103c1ce83709c93114422986c51c8a09b2723c70d05ce208c41287a89c8b06b40d280189c871b5426d86ec9c831af471fc5470e35141e29283bb0ca6141c38687db1c7b20bc4104e3b8322077a71cc6c90dd616f471bc8110fe720943f9478b8e1a1e2c40288289c6b19bc719c53f0e3538c636286b70292052c14d4e2f8a4a0eec2854e2d8a421422715c6c90da613243764e298d821adc30786091c4f08d40e24e258d921b54376444d8896113400c42b584b20b2415d82b49c47064411681cc9c4314842a684450a0d387e70f89d709ae27c270fc4c1098a2762374c6c90dd1) (ReplayFast.packedGroup 6 0xa40168f2f1e0a23c47cccfc11f322d5a7e7c073008e01ec03e8ee105460b5a1d9c02d07653f3620683d49f97028c7c44f55881210141ff8fa51ef62d841ce8ecd80523b32039c07305aa3c947d88f551f9610142048fb69f970b547928fb100e63d5404a87290e5a2cda7aac0950e0a3d5411781e303ce3cbc00b87290e0e1c141ff840508160f5461c809d02a6021a7aacf55080a10247e38fc981ca2dea7e3c7070e0a3a3c7e1c0e516f13ee6383870517de3a3c5f64f55812a1cb4763c0e516dd1cb638281871d8e07444bc40739e4a0b544da87070e0a1aec3598fbd00e63d1c3968bb31d1e184c5d88e678bca25d2396c4051e762e94394c22f0e0a078c0f381e903023b1a039cfbd1f62085c3838705028a3c64177807d010a08bc169817504de0434039872d1e5e019408e83d10e523f0c0498b37165e399c4adc63b12b51ca65a180931f8501ce3838073080a102c2048f591f6e3ee439487450e62395c61c47318e0e1c141e88fa507ae007402c472d85de0b4c1378f19045e085c38387050e5a3a3c7d580790ea21cc43c08eef037617945f6472d85de0b4c1378f19045e085c3968b4317de024c03c8f551ddd3e8e40687808e5b043417782d304de3c641178085028a3ec410b8fc7023a1cb431d8fc30e0e1c140498b2f1cce256a396cb6f1e9e3e8c3964fc7821a051410b8fc500f21d4439887811f8e2dbc7a7811b0e593f1e10b8eee9f8b024c0478b2a9f8701e43a887310f023bbc5b78f4f0e5a2fba7e0c1f303da2efa7dfc09f1e7d3ef60158fbb8146011a3a0c80d0e813ee610b87050e9a1df403c8f6b0ce625e27dbc7070e0a2d0c7478b409e4b3c947d8c14f05063c4a7d4c097008d3c964da8b6d05aa3ed410b87051e4a2f3c11781e31f2e07a45d18095025e3ba2792c9b516da3ea416a8fb5042e3ec45d18095025e01e43a687290f1a3c9413782d305ba090a792c12f1f6a3d5c0728b350056011c03d807f1e493ed63838705080a10247d9cbdb1d1e2f627d8c9b51f520b5410b8707028a3c64177807d010a0b4c1378fb31e4a3ec47ab840b1cae2f7a7d8c1351de62e227abc0791eae035a792c7070e0a3ec45ec8e8f1e4a2f6a7d9c093011e2cd47808b549f5302ac0568fa89f631c1c23e84890ada2f7a7d7c5dd0bca30ca7d6c0a70b2205f27d5c093011e3d945954fa99e2e2e227d3c08305b53e9638387051d1e0f441f68b5e9e8f02540498b308e5b1c1c7a38b8b00f21d3c3a8872d0e621d943ad80fb01ae140c23e856d17e53e8e7828089012a024c0478ba5166e2d5c0a282ef00520124035842b02f93e860a58f9f81663b2a7cec12f026a2e127a0c7891e8208fa7cdc48115c53e660f58b5294171c145054f978d7e1acc0a28f19053a0b6a7cacbdb0bca30ba7a8cf5100b53e4e40f87469dd33ba411f4f9184de3bba7c7c7070e0a2e245cb85e51d1e2e5271ec6b10e1a38f44034f8d96be3d745b14e679cce2cc27c5c03300cd3e261ce8f7c9f0f0e740244f559eaa1e027c2c17106053d7620d8f5c9f0704b4087807900b23e063a6881d0e893dfe01480669efb00ac0244f65881a3d927bdc405081230ba39bc7bf00f21cdc3ab47358efa1e1439487350e7e1ef47a54f798e623dde3a880789eeb01e43a687510e521cc439f87b91e973d2c0224f73901a1ee27b8c1fd03c53dbe3c287e70f793db60c081e69deb2edc77a8c0e9ed7061c0db4f6997fa3d9e2f2830b06c13d9638387051e053d8e185848906c13d763838f5c9ec3004c0f34f5f823a2e9a7aec4a30ad93d6e3838705080a10245ff8e8f17f93d2631d830b0a060f0a609c1ed011e3d225adce8f186126d66098f2f1e0a0b544da8b5b17cd3d66383840b1cae2fca7a7c0ab015a3c5c5c54b5b85aa304c4da82330e1e2d6c18182d305ae0a4c03d8b731e7e3d3a5fccb951d1e2e5a5adcbf905aa304c4da8233028a0b6c13782931eb22d6a732c02d1cc93d665b98f59026a02b4047821d014e021c1ff80790ea21cc43ad80d70822103c607848918153d667798b8e9ea31d1c7a0c81f0f1d2fe616a8c13136a2fe279fc02b008d3c2e2068086936b3cbc78282330e261c1c38282811e320b4c16d81c505ba020c09581530296005c0c0818902520f544da8ba7171a2d645e08be518062ffc087850303e221524dacf0b1e7e26d40f581ed16a53c2e38981290e0e2d5c5df8b8b174a2fbc5f981f3021e140c42a4c1384663c2c0c48f411e1608cc7698c13029e05147a88033008d3d5e3ad8f55901a1d427a8cb731e9f2cec0728ba8982708cc7698f0b031200cc60982d50e1e0b5c16d8087060609bc149811d038e3d3c5c78bf90d761acc7a88f53881e18227a8c21707fe17e40238b73015a3d44049807918161d44398875b01ae12242088c0e9ea31c1c38286bd0d662d0459b840d0822399c5a184b3168e18ec2448ae28f271cd43c94f4f96e604d45c74f4d826a04e45bf4f4b80060d727a4c2171dd53d1e5c5813516dd3cf60908ee69e173c2c11986bf1e7a07127a2c48901ad3d0e1198f41850207124dac21d0e0e1c14202863b136a07543c4872d0e9e01e404a8b850a062eda785c2d50d7e3c2c79ec28104d93b4e387807b01323b4a785c0131e2e005c00787110466304c10387070e0a0b4c77082db05ba019c041812b02a6053c0a2810d07aa)) (q (ReplayFast.packedGroup 6 0xc340db87850fce1ef43998c190806140c172473381061c1c3828e8f07aa305c182830f8912101c1b0430d8106020435987050d7a17643418c230bba17946108c1707360ddc256859102f2033473d42e5964e04ac3aa87330ece01e407d8093021a0b0c83d82e500161ea4186830f1013209440486b08ebf3fbc056812b0e0e1c145d081b50f0a1f9c3af80d70912305c7478c190a0627ea5d0c213044242045fd475da10a039406980811f2e0b4c137803f042608848358ba6807f02b43ae8bb30a06100c069812b010600f482b87850fce1d54399875f0ece01e406b80fb1e8e00fc5be847d091204345d88ba10732060c1b8830500151d76095808301021c1c3828e8f07aa2ec400b848903ce035c5d2875d04323c3c777508d983e3e5c5db5051a10a034c35f86b3058e09d4828478384ea087c069803d028e2df40a380ad02561c1c2bf856308fa035c3ae88010f06415a845cb9b028e2e12842c0e501a6406404180810e0e1afc359870517122e8c7cb814705422f545ef9085209e140c5ed83d5002e079c844c2b3179d413e164904ea10b03945d1814717be3ecc04080d31f2e2f5480c8b890256020c3838705210a2f3c0f381e3002e07a41ea8bdb0a06421c1278bd10126085477550878e0e28f2842c0e5174602040698f9717aa40641598b88a0ff1d043c8507b80f6006c00e802116ba41cc60a4fef81021c140c081871fdd41ce1fb8068a07f007481f505d8bb21a0a81fc10f00ad40660a0903f20ba41cc0a0814b01060204383870f0e221c1480d907b2032100c20584071dca3ee434190590c0a30cc5d88c17185e1a541e88fa51eca0f9c180820917fa10b461282e303da0e344c050659eca2fba80cd01b20ba050480c9064a0db1a545f25019a0ba05040a5812b0e0e41b40728ba9175a41fc10d801d016601e4084874d021a20743a2805703e24062836c141007a02447a3808b20da2e9a841c21b04222fea840c695184541fe7ed8b50a0db3fe40a0809116a23d948368bb2a0fb09ac17f507ba0ba05040a6907981ca2eda83bc08301021c1420084051862310c83ac6050d0541ce0728ba2a0e31a545e84fb38e0e1c147d9506f84462fda836c63b20d71a545dd506985c6090a79bc08301021c1c3828c191d1e0f5460b8017060a122479b81cca0cf03945d9506581ca2e92831c0811db541860728bbaa0bf0e041ae505d9df605345bf904102962dd481f8b6d20362dbc10d814116d2024409580790eaa1f9c4018751101a1ee43a6881d0e7e3fe404180810e0e1c147a58b830c762dec1ea80170cee416e2ec81c69e97020c04087050d06181482c85d916f22e041c38f4aa0b3020c04087050be61a0a7b6c0810e0a3bbc0da8f6d16dd415e04087051dde06d482acf6d1749414e2058ee4a07f40fc77d814b0d7e1acc0d890518542241a827c70713f541365d98e8f1761412e03c82cd0ea6412640087a4a07f40fc7fc814102963bec5b48b750122087c824903d1df605045b4814b16ea0b8c0a68b7f208204ac77581e91fc207445b750499df605345bf904102962dd410f814116d202447fc812b01061c1c38280790e9a20743a28fdb169a00740598109021a016402b83d703d20f447f08b7b208f2dbc31d90458d2a2e0a821c1fb1699410638387050806101c5bd8e8f16f140fe0a0814b04ea03945d6503d97f609d45b8503b84523f8a779c1411de540e60a18f1297831c145e08f2917c93ffe1418ffea06f2fc45f99033816240ca81ac7bf173d3d0e0c58f42a067054424b80de8f7f0acc5fb47b3901a1eca3abc75706be1e9e3d387be83f71c140fd81e29f033e0403c4f1f82563c7c7ce503197ca0acc5fd4f438e0a07e40f24bb583123d0a5becbb516f92e86048808b174e2e8480a8b50a05f1d043a4502d8a4211142a68508a04f0294813502b829640a611482d6a04f050476580131df61afc3598f210542089c0e38f53010d409680280789ea719fc35d86b31ea5408e113825500f63e7a810c7110e0a407e106820b203b08940f3501b8e0a40423cdc8250f3540661358ba095d71c4c359870f0e0a1af45755017813607fc12a5015813607fc7c550139e422e323d5c8130f5540460c8822d03cd403e1c08b92a01b1f9c399500b844e0712804c6eb200f1c344088825104540164008752976b2ed45b480eb16592ed607480e716612df65be8bb501ca2d12801c07b1e7d1bb6364844309aa148c376473b8e761f52800c2271db51fae3f585769fff0bb41694aeb8ae612042a584ad0b2a2baa792cf2517a11f7641287dc9ffb05842bc4ffb8166042a7fcc70512f1204e40a88129fef3c847974ff59df62e3a3e7c8250f9d3fce0508f3e9fe30f5460c4fef83ce2fa27f6c2dd14153fae3828eef036a3db45c54fe985da2e3a505c70514160b245254fe782e20c027f2cc19080a308a7f0c7051fc13f8e0a582da9fc307940f1801301023b2a08ec14102393f7e30b8e389fbb3cf41814efb82923bea7edc7070166047c0844f3d81323cf27eccb8b0c762e5a76ac07b013e3b527ddc02d1f75397672e8b2e9faf1c1c72b4fd58826021a7e9c21104262f3a7a7c41f0ad13d165f98bed1e9e04f47a24fd181ca2cda7d9c40708063eca7e7c14f05060b6a7e0c07b1dcd3bfe0a78efe9f3b3e745b3812d16d101ce11d80731f9e) (ReplayFast.packedGroup 6 0x3db45e84f0f85c628f25e0cf0f0e1e053c0a1830101021c1c382818103063fbc0f38bc1174a2fbc7b6c2e31f153c3e205812b00f21d4c40087e30ea220343c0870f029e050c18087b5036a17941378fc71eda3c3c5d98503209d3f1e2ec840b0256020c04087051832305c5f4850303ce005c1bc847d0aad3db678782e31eda413a787c40b0e0e28f47878f6d8a062ffa590c03f029e050c205901902562c8222dc03f029e050c241840b203204ac22d8b2197122e445c28b8d05c63c3a241c40b061a406409580830e0e1c142418ff917122c845c58fd900f218ec74783d50ea23e3c5ca8305062620345c987b920bd2c8680c812b0106020438281e703f6005c0c08b4f003a01e43da874d0bb2179440e8b9504ef1cfc13b448388160c3401f81430256020438280790ea21d4c40688010f721e043f1845b0f46120c5d18bb3174a140c0f385570026415c23e826f01c1120e205830d025601e43a8880d0f72116c3d1875310021f8c3a6881d0e8a020438284831642140c5f781e303f607a481f8b60964300fc0a1812b01061aec35985570aa611f42b98b2117da2fc41cc83770d42182a590d01901021c4c38381fb0252056c460448388160c3409580790ea220343dc845b0f461d4c40087e30e9e207c3e2803f029e1c1c35d86b306ae184c7b68b2117aa2f6c281830b0786155c2a98b030b3a18dc15882ad090e120c2b88e3c9edb102c09580790ea220343c080810e0a17945d78ef783ce06040db4baf8e0e2fbc2818b028f47020c04087070e0a0edc1ea8017060a0c4c0f38beb179e19cc7dc445b88160c3409580790ea220343c087b90e9a20743a2803f0286053c04187070e0a116c74783d107aa0f5c18283131eca1e8c77b8baf16be043c3984ef797ae2d54010810f00b12ebe2f28f6a8f472e8c5d88baf0ce7179482f445b8e0e1c14159832f18310e7e1598bac861b00fc0a1814f20320204048809301162e145d687a3174d00fe139803f025602043828b6d16fe3bdc820830d16de079c00b845b170608841cf87b50126022c8218b70873f020c35986bd0bb217942ee8b7917020de41b9839f0959116e01f827316fe020c382808116da410477b812b0d06176433987b50426116a3dacefd036d0c3601f827316fe41045b68ef70256020c040870504320c345c186830bb206dc3c287e70eaa01e4339c09308b71a545b8430d807e2db410c827316fe410480c8b670e0e1c141868b7b065f140c4ad430d8256020c38387051d1e0f441ea8b7907ae00540088305062617945bb802107020d743da87b9103a20343d88751065e01e422d809101162da45a6812101a109ce01f815116da054c5ba814716d21afc35982a104e60b8c7f6904f16e2411477b821f012204ac18687850fce1d5403c83bd08123f1c5bd430d843e0b240da4273807e05445b68ef720322d9c0a98b75043e051c5b480910d7e1acc150812b01060204383870504e606dc2ec86730d062dc45c185e516f23a3c5bd840500f21d3440e8745061919ce77b8b6901222dd4095870f04760c045058b27170619cc7874ef781021c140c0818703ce2dba139c03f02a2054c5ba901916ce2db40a38b69012209cc10f877d103a1e3477b824320793bde0a8803f20322d9c0a98b750f0a1f9c3a5830d861a1cce1598b6e861b40640a88b67028e2da404880810e0a078c0fd81e9207e2d32139c21f0256020c04087070e0a3db43c2877d0fce20743aa878d00f20acc5b781e703c6005c0f483d5047a2dec5b88405208900fe35f86b301a603948428273061a0b1c150803f0e651e8e5a881fb0f070acc5d2475f82561d7a399c2750f46087c16380d3203204ac3c181550e66060c3af81b497431c1c38284050812413201fc0e5210a09cc18682750f46087c0498a39007e1e0c5d08c428f0709d43c187a29743087c5d08bc385662fca5d0c12b01060204383870503ce078c00b81e907aa3bac2028c38807f087c13a809314721e8c80c812b010200fc5d0840b20952e863828ef7206a07a40f14a398106020438286830bb21d763ae81ba8f47087c80c812b01023fac3afc781101a1e8c166473381020acc5e0873305ee2752399cbe71e862f0a186d019061a2e440728bad210a3fbc06986bf0d660a8404082e5211a09cc3af8c0917421ccc6118a39207a024c5934a3981061c1404086830e0e1aec359868f20a2183a399d01917223fbc069812b01021c1c382822108163c3c81e9055036e1e143f387550f7a01e4399808b18322d7428181fb147218ec5f450558e0e1c142f28c1720a33a3c60c8f8b8a06243a787c221012639ee03c8c138e9a20743c6824297433fbc095807b01021c140b382f7207a024c1098b271846102c77581e903c62fa460981eb16ba3e2c5e24b278426020c04087050d0617640db875d9d16090a186c08101a60394172908d04e6421480c8f97170a1d74186821304322e9c5d2824f1e090c36095808301021c145d482ed174e024c1868bbb0d0617641218791101a1e040db8f6b20a91ea60f38ba4861b2e9c20587290e5a2e92139c0e501a64064040905105ca09cc5c88f9717090b960a38153175909ce04080d301ca414484682dd210a1afc359875d05421d7c13982130442420481e427786e60dec0224273975a1d7c604827704e63fbc05682dd01a6))) (q (q (ReplayFast.packedGroup 6 0x1c1c28188c09fa304ac0a1814716de2fcc24485030aad3f1e10d906e9f6731045c08005203604ac04180810e0e1c141e883d507ce3ecc5fb8beb04463d6403c4fb398824064002812b0102086c03c8f5905662e4a7acc751101a1ee418280170702416c1ae4c419702001480d901908122e7c5fb82d517730acc6114b818d2a00fa3abc2e5183e05145db448b9e62303a241cf3116e500fe01f848317f605140a78ba701ca2dc2241c005203600fc5f2901905662e32197c70520e900fe002812b010602043838705007e0cbc34190590bb2181424182150916050c0a3875700f21d4440687b917723cdc6208b811ec6122461d8361060a0f5279bc3871ee92ee680c800520362ee23abc005203640643ab8bb9972a0acc5f64757800a406c80c84071786422a245c483000a00fc80c901b1eb1120e19780050106020438286830c0a176482c803f203604ac1728483174a2eb45dc8bb1176e08440a78387080e2da403c84890ead120e01f82e5065e001404180810e0a1a0c30285d920b2406c0958143028a2dd413b8c21182e307c1c38489080e1cdc1af432f807e4064002901b0e0e1c144da8277065e001480d803f20323cdc241848b1eb31e0c5c24483880a120a245c005203626d413b812b00f21d4c40087a509160b34137874d103a1e343889063040e08f479e8f989e6f4064002901b2069122e002901b136a09dc01f90191e6e40d480c8005007e26d480d82771e6e0b7c09580830e0e1c147fc848b0c76120c03c8751101a1ee41598b8521162e5c0a18e8f07aa2d9c5ca830506261224807835a89071c1c3828ba10816120a245c12b174a2e2c5918f590286051c03c8b6f17e61d3c3a88753015a207c40688010eca1d6c3f184851f72122416480d6890b02b428186390c6e03ec2a98557056214b424584851c79120e204814709053dee7478c389e6f406c3838705065f0b945d68b9118462fa460f814316ea02b41978c1382562d6c03c8751101a1ee4383870518323cdc747826f182e12247ab47a3800a406c5f480830e0e1c1400f818500160754182863b1fe100fe0ab8005203604ac040870f0e2200fc60989b50d4a0c0413b87a303d2081c10481891eca071c2fc8bf91dd60b8c5e04bf99ef630d42008c3c8f47001480d80e501d63e2c7d987a317f13ece81b8b6e9f17307c0a88b749cf7043c1718886982700fc6098e7b0f4707ac3d14ee58e9a01e23d1c0051dca05445e587a3181d3d2e7b28c189dcb03945b5826b16e539ee002803f203630ce01e8bf302a23f445b74c138e22001404180810e0a1a0c302803f203604ac47882091eca304c5f98bed17de054c20082771dd1304e3888005203623c41048f650106020438286830c0a00fc80c812b042230cc0a98bc118260b8c5ca8b9708023baa619c0050106020438286830c0a04ac6188c3908023ba2609c03f05662f025fcc2e311b52f0660f815101ca2dd201fc157000a406c80c808301021c4c38387110e0a00fc2058403080e17c47728fb90d0641643028c2f18660f447b28e4f1f4a10b40948209184a043c0f6838d109900fe2a581572032001480d812b010200fc4da815504ee01e43a6881d0f1a406c1399069031207141438c08807f152c0ab9019000a406c095803f02aa09dc03c82730e9a20743c6906918121e8e143906284ef420c10a8be884e701e4774874d103a1e348348be903d62f1201fc005025600fc78382dd04e6084473d4273800a053c80d8ec6807f00140a7901b007e08445f3403f800a04ac03c874d0ea22074406873f0f7203947a54005825609cc01f814f02861e8c0028ba317aa2f7c7d9809100f21d3440e878d04ee41a45e842778d2a09da002c0810e0a09dc01f814304e62f040028bb701221a5460182e3164e06040c381e717e500163d1808301021c1413b86830bb200fc0a19019025600145c280910be21ea40f381810f691ea65c581870f6917c638387050806101c5fc40058f46020c040870504ee1a0c2ec803f028604ac38380050be21ea43da8403080e41323d4c0930d2a2e9a2f8c0810e0a06040c387a8800b2f043d1808301021c1413b86830bb204ac38386bb0d6602442f886150c1e0d5c7478c13030200140c381e71f72100c28180790e9e1d4c40f88010eca1f8c07d8f6d82b6154a609c7b5036e100c3be881d0d2a1e348348bfe8be302445e087a304ee04ac34a85f11eda301603c82e3182517c604180810e0a1a0c20184070be20b8c5938181030e079c7dc45f1980a17c45fe4f6d84ee1a543468c0497831e8c04180810e0a09dc34185d9007e050c0a7827302562eb47f78c1f01221ed45adc7070e0a100c2038c191d1e305a3d1c277007e053c3d1821f04261a545fd47a384ee00fc0a78bd5042a41c213bc03f029e09dc186c30d0442088c5ea430d97c6087c6114277861a00fc0a782730256020438282771846310c77280790e9a20743bc87a317ee079c0f18181031607a45e68b21803e067a3d1d01905662e7a22dcf6516c909de186803f029e09cc80c845b17be307c5cd82771785120e5ad8c3884ef04ac04180810e0e1c140f380170302062c1ea8bcb1872007c20287b500f217642f2874d1862207413b445b861a00fc0a1814f02561c1c387840b09060c0422d8b2100f21d4440687b90f462f045d18bd517b6) (ReplayFast.packedGroup 6 0x104c3d141d3800a1c1c38285030c6e074c243823705b60b5c137829305ba104c57186831d1e1a542ec8bdb17fe024c109875c83a718dc28180f901ea03dc00287070e0a0d5c2038a6f08262b8c1e08c19011600741e883d507ae0c1402c87490e8e203440f872f0e9e002c0e9807895c7104c35d86b30e0a08dc34682db0d060a4c3074a6f800a1c1c382841301e22fbc5f483d1046e256e21980868c6f140c00287110e0a0acc31b84830462078c0f3818b0c7230bc20787a3810e1a543abc09d041918e6382823103ce005c383841907a918de159850301ea03dc00287070e0a0d5c2038637014e104c0788bef073e0f44045801d010e0f5c02c820f1f0118de20383570a061c1c382841301e22fbc5d2839f07a2024400e83d71f060b9610a906c81e3104c35d86b30e0a406c11880af8d061a34307403f8ea21d040224005a03200fc049808b000a2e345a78f650d2a40fa002c0af028a051c31c80050566307a002c6390102020c002803f012603c4172863701163e940578147028a050c38386b30e0a1af41598b751846306431d8757095a3e6c60d4757815e05140408083000a00fc04980f105ca18e41598c2301163e9460c863b16ba305c80d90310c6e01ec383870507321644537843d07ee1a8460a838d184118e6041800501e218dc05781470286406c3838bed16de2fcc31c8ae709022fc41cc8a7306e20ddc18885f917d60e345fa4639800a00fc078901b015e051c0a18bed0c6e1c1c35986bd095a0e640218a7285cb0cbc34a8bfc81e302bc0a38145028600fc045800520360b9431b863905661af4359835709661c1c3828c1f16ea308c5ae84891eca03c457146398d7a1acc1ab84b30e0e18e231bc0af028e051401f808b000a406c1cf82b3078112167b28b628783307c5ae85031e950e7e5f98b570a064192172c0af028a00fc049800520361a5481840af807e024c0488005174e02bc7988ba8815f00fc048800520360e7c5d2403f800a406404180810e0e1c14057803f172a3a3c197903e807f02bc01f8005203604ac04180810f460f040a18145028e31043ab80790e9e1d4c40f88010eca1f8c609832f090a03ec31b82e4890b1c143838c131d1e12145dc82b312b63062242c7070e0a2c8c5f48fb916de2fcc5fb8b05057e121231bc0fb015a2e021e0c63717820f025c0c2b316e918de61983c1800a406c1e08b810102020c0578c4105aa087401f8f3117cd0f065c08005007e02bc3ab87a3203604ac03c83c11e62053c31b43c18ea620043f1874f103e1f143b2812b010601ec3838705078203ec0038f6d0566305c6118e8f201e30627b6c75310021f8c3a7881f0f8a2fb47dc8ba517e60efc1eb85530ade15cc5f8839908790f06095807b0e0e1c140868f4917720acc60b8bad1d1e043c60c8b5d0c7600c41e083d700d13d265d28f6d17e51e8e057800520361e8c0a28147090e0acc2414ee396fe140c5bd4ec7970610145bd4c419882086c10e8c17065e308a620d01b17d22fb41978fc68f471e8c6198bc182a6152c1598bc1175930ce002901b1fde2e92609cbed0566305a5dfc80d0e5d2dce7e38c128f471e8c5b9907916fd2dce3d187070e0a140c5b98e8f1f922eca5b9c0af1f862ec23d1c005015e406c241814f0566121a3abc7070e0a1a548298c3120ee3dea2b8c7070e0a3b8a243c7070e0a305c60f8e8f0a063062241cfb90a062fca057d019000a406c0958b81188202bc5cf8b8b090e087403c40f18c763062057c0af01e10b960568b6e815f2dcc0578b8106ae001480d87070d661c1435e8157028a051c3ab8be9184615c45ba84b30912306431d850315c503c60788b73015e31045c09019000a406c09582e5090601e461983570e0e1acc35e84b302aa1e8c16a448396e602bc01f800502561d3c40f876501f602b42418b7485cb2dcc0578c411702001480d812b05ca01e45df8c3382a6304e5f4821d18452efe002901b2032055416a821d16ef3b1c5d242e5815e2ddc2a5815317820b925bbcb73007e001480c81551e622ea40728b731882001404180810e0e1c145bf850316f60f547ac831316ed2dce0578c411702001480d812b01a6053c7c58be91846087403c874f103e1f142b88f49183115c6002901b188204ac0578b8118462fa410e807901060204383870507aa3d641898c1481e302bc5c08357000a406c38386b30e0a1af407a80f10ae2055c0a18145028e1d5c5ba84b317d2308c244821d15c618ec60947a3843a18e65b78bf309122b9a2b8c571029e00fc0028f310c6f2ea40728b728ae304340578c41170200fc002901b02562fa46118bad043a043c03c8b5d0e9e40547e0881f178a07a439587890f45121e6208b81000a406404180810e0e1c1481f83d51eb20c4c5c942b188ee13f2156c3d707a102be002901b188204ac5c08fc700f21d4c40087e30e9e207c3e287651f6640fc8218bf716462fbc1858fd1174a30cc5df8fef17e6140c1e1855301f6155c31c86370ae20ac415680af090e38f25dfc74d103a1cfc01f80052036043480a8bbf0062007c7f88beb208b0e04022504397023ecc159903ea0831a84304503f800a406c80c90379ff23f645cf500f8c760f0a7f8c07b20e53fbe002901b1fdd30ce002901b174a40645c5871316ae04a40878feb18653fbe0a88ec69fd7)) (q (ReplayFast.packedGroup 6 0x8765fb901b17c60b1c1868137000a1c1c03c874d0ea22074406873f0f72087461a8f5d08362e0c138c56d015a09d423e8f56843b0014383830b043a0e1461f84110afe15a210ec0050e0e1c141ad804508fa007400f856d16ca2f340428f7083eb04dc20f8271203608d41978bed03ea08743dc880d0ea20b9403c42718e0e001420f856d0d2a0ee413881f51eba12541568bf101d22dba0fac1f501e22fb20fac357080207d21dcc215043e2f42138c0050d2a107c09b870500f21d4440687b90f0208741dc8bed04e20f06118905c87731c1c20f856d08fa04dc7ae82ad179e074c5b742ad84621d5a138c70517b22fb41188ef6843b1c1c002841f0ada11f42b48705043a0c2c1b0835b0bb20e143418231048715fc5f8421d86ae07d60788bee83a702b413a8f5680bb1c1c38281d300ba07d47478c3104860ab41598c1f043a3d340968ef4843b310c138821d0812061c16fc5e50f690ab604584848487074c02e8c430e0a1c1c0fa8e8f186210245f9901b17be08842f282df0486307c09b82ac85bf01745f981f501263c641128c02855b0ab438287071d1e3dd461842ad8e0a1c1c7478c310702393c61541f580ba07d4048809301162edc6018b631e42307c5e181fb844a07ea0fac1d300ba310c61c840503ea307c1218f3b17e509c65ef848b1369090e0028705203608bc7828bdf03ce0b6c16b81e90442060413782dd036a1e143be87e7103a1d543c68079047a04b46018f21176d07d602e81f520362f0a0fac05d178601745ef81d31886101409b822300f2140428282ad1806088c03c8751101a1e043a6881d0f1a2ca438282431dd20b7c0f481e50302062c3da81b51796178c2f0827103ea38f2156c74f103e1cac3a6881d0e8a0174382822503f6078c0f38b6303d2060400e80f99866015c1dc80f381e6002a02ec1d3000a03e402e848705660ab404583c104661ec44da42ad80ba074c07c848705661e8c10e905302721c1c38280790e9a20743a2872d136a2fec15683c08e5b03e42438005044e1ec2156c1ed081a0ab46194673803e0112243c05d01f22d6c159848701160f041148730890f074c07c805d16b60acc3d187070e0a02141ea8313060a083c7479053027201e43a8880d0f72121c114872d177217945f3448783a61e8c2438bd50ce630525f0cbd90bb61a845f04be79e4a2f4a396cc1717b21cb45fe4b5b81f20014591c40d0eb91ec6206839f8152021a02ec1d3000a01741cf901b17d208cc16d89b505263c845bb439f83a601743d180f920a604e43838705073e1ec4042820f045e08941ea848717aa2fec18985e501262c8c60a47b1873e03e4383870518751e8e16a8c22873f0174382870701f23a3c0e9905302722fdc5e78be904421e8c78c8f79073d1e8e0e98bf7179e088407c87070e0a02141ea831316b50e7e3ad800505b609bc7a28b6f1f9e2f9a02ec0f903a6414c09c87070e221c147778085041e0f441ea83d7002e0044182831300ba406c113848317d62f94010838101260e7c03c80510e9a082440e87450f62016c1988f990b6606ba02ec0f90e0e1c14777808507aa005c10787a3044a079402e87319eca2f0202ec1e903a61c1438380f91d1e0f541899053027201e43a6881d0e7e3cdc7b280790e9a20743a287050e0e0f441eb80f500ba1cc45aa85e50ced3cde61a8c2d004241123d1c7a301160e7a777c0f903a6414c09c87070e0a3c64777901b09063f1c03c8e4f081a2fac7ac83d49e3300140448f0a9ddf1c1438380f90f4630ee0f380171f9930ce00e805a8f47074c8298139058e0c3403c874d103a1d14382870701f203d41cf840d003a0ab402c40f98a06074c8298139186603e45f78c3b183208cc11487a31e3130ee28180f91d15309e23e80e281f3074c82981391866083c281822517fe024c03c874f103e1cac3a6881d0e7e406c5ed8c3d010a03e433b85d90bba3e5472c8c3b184e0e6c010837706e6011423e83050716002c61b81b309363d5c771467780f21d543f388030ced1e8e04880930f462eca745c2b317dd30ce0e98503187a30cc5f7821d20a604e474580790122024c5d98bff1e420acc60c4e8b83a6140c61e8c3317de08740028751101a1e041598c1905b609bc7778bdb1d1626d2619c5031866024c0458bff03f62d8278ccbdb0e5a2ffa745c2931e42419c7714c419f220b6a619c1d30a0630f48298139000a1c1480d81e717b6004c0c0822100f21d444068781036a09bc06e82db1dc609d460c4c1388321d72607c09308023cda5fac2431d163bba5dcc4071ef22ee25e0c09301162d625dcc7b90f020d741c08f6b17ad2d6e2818139073e3ee45f5808b003a101c5ad4b818126101c2ef8f3696b70e0401fc03f00f12c8e1c08f748f473c845ff475d8e0e1c143d147578e221c140f181e7010e062c3ab472f86b618de23e80de83a7074c31b875d046e1cbc60f475d96fe1cbc60f80e5176e3c64607463781ea03dc31b875d041e08ac11b823107822fa45ad8bfb011600740f68a6f9f02015a3aec413000a1c1c382875d0f47256c1e8475d88261c1434185d90d1a1a5431b850303a603dc7718c1917fe30ec04980e517663e5c80d832f17de30bc10884071e6d1d1e0f588f083a7074c3978c1f046e3f3c607472f800a1c4438282b317e608c40f181e70316) (q (ReplayFast.packedGroup 6 0x2d7c614810b0026079c615cb5b0c761ec42078c2e9853103c5ca42df810a00143d8800317fa1a5418680050e0e3fec1ff808500063fe43828b9f17123f640fd81e7169e060404582de984f18ec5b74c2398462dea612cbf70bca2f3a611c2751411306e10f8bce98270d6c605cf270e7d300600180050e0e1c145c88be91ec2042a5fec13b027e2dfc77d8b9a96032f543d187070d761acc3828613182e17945804bf5a09e421a5f5c2e3210d2f9e7ad8c0697bf0ffc1564bdd846e0b6c13782d705ba2fd25ebc09d00d92f2e0f281e91dd102be09b812d015e2b8a5e3c2b317c92ee60f18be88a030c342808ef096d7021438281e703c606040f48f3496c73f4c10c8bd096bf104c2078c3496b7103c5f64b5380f21d5c3a74b218616403a571c1370272307a439c27513f5213605487308ebb043c7f540f38e0e1aec359835701e51d5e40f87c48e630894043467380f21d3440e873f008a00043da457184a2021a001c00309171c1c4af421d979e07ec5aa40f38c2601762f28b028007001402e80f3000602240488093015e15c411481f58822021a001c0030e0e017400281f50ad215b401e821d1cae15fc2458f5d16f9122e35986bd095e3ec4605439f8f4608dc00282d70e0e15a401e870f1cae15fc1818fcf16f90876001805d0e0e00140fa856d01e6305c7ae849516ea03a460d400380ba1c1c00281f50ad203cc1cf8003043a26d459480eb015d08761ab870700ba00142b4856d01e61acc38286bd046a1a0c39885d90be63f5c609857f10e612bc5718bfb210630846078c1880070e7c0fa80f300ba000c3d184090916140433940af8e0e2c82001c3570e0e017400281f50ad203cc057800308021d5c1c2821d165208dc3ae475783ea0d5c1cf80af0006100402e8707000a15a407980ef0e261c443828757046e08c45fd8c1917d23d9472b83d116ba08240948bad0856043c0f6884c8eaf0d5c3ab40af8d761acc382820f015d000e1ab805d0e0e00140fa856901e61aec359870500060e145948237015d2ca62bf8c1a80070d5c02e8707000a07d42b6847d165201e43a68751103a203439f87b906b6000c0224b2981e60174383812d0eae08dc590ce5717591d5e35d86b30e0a02ba1cfc1f50eae0e7a439c0ef025a3e745d6877985260b6a3abc0050bc302a42f04731a0361c1c2b4856d0d661af45f4857f05b60a4c257472d84521ec21cfc0f306ae07d407c87a3081200141cf805d091619ce3dc880d0ea203dc03c448b88120d5c38380050ada11f42b4848b060a0c2c2f18f95043a0d7a2f1c7070e0a0f521cfc20f073d122e2048707000a15b423e856906b60d841c285e50915140610b822117a103ce02e80f30122024c0458571056614022f0c227010d15c63838e57174d14063838e57174a07ec5a840f98d761acc38280f8890b08d4609445b885e0f42197c385070230a2079c2b301e509c611a832e848730d47ae8b8283a704dc0e9421d870a15fc61b41f58822017207cc22b0d061a3c30740f3826e0174383870501e60edc747841707a20f541eb8017062603e40fa863903ce079411281e9043a15c45fe8c2500423e947a88500843b1c143838e8f081230b422d8f37004240bc02d41f58e0e1c1420b83d5062600142b483d1076e0b1c07787130e1e3ee45f5840907022fdc7b28c131cae10ac5ab812904562e94180810f17ca0b8c43940f98e0e001420b856d08fa1c141ea8313060a005c74782c701f2406c31c81e7061a089403c874d0ea22074406873f0f723cdc0fa85e117b107d61ad8361070217945eb40f98e0e001420b870507aa0c141db8fb901f21ee4406875100f2083c6098fc681e70174002870703ea08740798bf9080a3d747638e5720cd03ce10e8223026e0174002870700f21d4440687b901e6406c5f7824317da3d7420d8b6f0ada12540748bf08487406c185841101f30014383856d0ad211f41ad8385048503ce10e8223026e017413880f301f2017409b8485000a1c1c5ec8f5d08362db42b6849501d22f72242c22300f21d3440e878d000a1c1c3828485010a15b42f08f5d092a178c33981e503d208fa339c751101a1e043a6881d0e7e005c0c0818b036e06d42ec82751d922dac1bd86728bc730040748b708bc31d4440687810e9a20743c68223000a1c145fe850103d207940098181036a09bc13a80dd16f114061118707047a0b8c72b8bb0890b001438281e303ce07a40c0818b090a106c3ab44858e9a20743bc8b21178d03e6111813700f21d4440687810f7200141ab80f917b63e540db81bb001209bc13a8361184e2dea07cc0790ea220343dc80050e0e0c2c07c8485010a15b42b4847d06b60e14245c57f17b912163a6881d0ef21c140f181e703d206040c58b21177903e618580790ea220343dc80050e0e1212079c07900ba001438282251e8607ec0f181e703d20604079848701f230ba243c41b073d03e63a7881f0e561d3440e8745178e2d7c00f80f881e701e43a7881f0e561d3440e8745090e007c16f8bdb16aa0c2c07944878e9e207c395874d103a1d145e48b5306160074079c0f300ad09c6111813700f21d4440687b9000a1c1c5f78bcf090e2fb47ae841b04e22dba243c0050e0e0c2c242c5e506c211f4172c4110ad9087602e81f5000a1c1c61e821d17f23d745c18e5720c1) (ReplayFast.packedGroup 6 0x1c1c59a8b4b1682397402e432f977e1d2207bc00f008d016e7c0805a800f001c1979037026e04d45718c1917d21e8c5ba8f5d0c7603dc580432f890a2e4409d8bfd065e2d9a242c137026a2b8c5ba832f9eba0cba241c0031f122cf2003c003000e0e867f98b3c800f1a5400382b3206d001e34a90370d7e1acc00382a1000a000c3838b3717d22fbc5e78b6f17ee028413a840504320d5c16f841b0ada11f40e98e57073a2e940468b570052012a16fc707090627ea10cc6bb0d662fb43098c251411001e0038695206e3fcc107c00305662cf2003c7070d2a001c72b8003166e02845c58bf31f1201d203bcbef17ee101438387510ea6203440087b90fc6083c03b8bf2841f000c59b8bef17ee10145c5850300ea154c2ab84c317e20e847be40f397e6103c03ac6bb0d662fb43098c25175d001e5f7869517ee10140018b3701422e2c0028ba500ea001c03c808d1e022d5a003cbf7080a1c1c3a8880d0f72001c03bcf5d0ada2fb423e830b184a0d82003c75310021f8c3a7881f0eca2fdc2028003166e02845e78bf30a063d2407d80f3000e3db203ac6bb0d662d6c208840f184a2fcc3098bae80e300a47d44005800a086c10c8bd4800b306c5f4400380ee3e8403b867300ee00143838705090a000c77d810b002a0f5404284171f2e17ca001c48505be083c038807500ee000c00287070e0a2e245c68729171608bc16b82db03ce0b74137801716d60f52394c2df00062e345c487050e0e121474783b700ee3fe435d86b30e520b543098f8f03a223ac7b28f2e8e53083c038807500ee00145ee4485909a12122f9cefb041e17cc072813d176d17ce5b4813316fd121616f820f00e201d403b8003000a1c145c48b8d090a3c1411781e703d20b5c16d81811e591216001820f00e201d403b800516be2f745c5432f883e03e2107c84d000a083c03b832f090a17ca197c077000a0cbc396891c8be7213410782df0e0a1c1c747807700062e245ca8b8d042617cc16a84090bca1ca43d4420f80ee3e8403b820f0ce70014242c23305b60a040018b8e841f01dc35f86b3041e0cbc77d891d073f40ac81d82ed05390cbe049809100ee000c8098b84841f01dc00287070d7e1acc382832f041e0b5c16d839f1df6042c7cb829d00260bb40f38b6316ed0e7e03b8005041e0b5c0018b8904263fa45c6432f909a0b7c03b82c700062e345cb8b89065e0ffc2018405073e2e6a197c00300ee001403c87290ea22d7c5c5880d046e1e0462042df80ee000c00286bf0d6608a416b82db05da3fd414e4077800601dc4268b90855b0ffc2008271182d01de16f8003000a1c1c38282ad1d1e0cbc80d8277090a01dc38287071d1e000c00286730f7a2e52339c7050e0e001433987bd000600143838b8d16ce2e7c049840900f21d4440687b9081a178c182831317260e041ad847d091215b45cd46738006001477d8b8d173e024c20480790ea220343dc840d0bc60054182831317260e04397432f8e0a1c1c1568e8f00060014339807780e201dc5fe84170ada178c5e0847d060a0c4c77d849717262e54197802118260112339c7050e0e0ab47478003000a300416f82ad0e0a1c1c00286730f7b042c00a8fcc8ce70ee42f983b700062e7c5c68b891f1e1024049840d0bc60c4c5c983810ce517ce38287071d1e000c00284190c72178c00a83131d962e4c5c68b9517122e2c01083810126011439f881d0efa3dac2ef87bc855b0ab461382df055a17cc186884d000600145cf8b5f171a2e5c5ca8b89080a2f2c09d8bfd1eba2d9a5e5c09300061c1403c874d0ea21d4c40e880d10021cfc3c087e318522d9c13a81b503022f2a614c0930162000c0028f5d1736037406f826f08fa126c0da85551732000426c80448be70ab42f98c27a03621345af4c0f984e2e0a2f9c2ad109a0d5c35986bb0c26000c5cf8e6717110ab600180050e0e104c2f982ad04e230067fd8b94855b0b7c20985f3109a0ab22f8c27501ad0ab61dc8003000a1c1c5ca82ad0ada128c24a8b6701d22e62156c003000a0ab45c58ff9171a024c5fe8b9b0be2074477445f3800a1c1c7fd85f29783000c00287070d661af409d813117fa2da42b685691703160c257491d800a02440498f5f1781213638380051ff517ce20982df00061c1c3828b8d172e085442682350d0617642f98b9d181e04c45fe8e571709213616f8003171a0014383884d0ad224742bf8b98923b1c1c0018e5701d62e12426c003171208545fe8b9b17021ef63468b9c8f630eec48e4277a10609dc5f242df80063fe400287070e0a1a5416f8b910f46042c00a87b10c763f3460c47b185be30041128be885bf1a5400282df2036089c7cf87b085bf0b7c00180050e0e1c143de884d1d1e0f545ca801502151ef634a830d05be000c00287070e0a30a42b6847d109a0edc1ea8017002a0c147658b9f17123e3c20483610f7a1f9c3c2901d00063dac5c54c298d2a0c3416f8003000a1c1c3828bfd109a0edc1ea8015060a0c4c7658b93173e3e3c1c0840906ba1ee4406875100f2022c7b28b4e909b1a5416f80051f3e00144268b5f800640da16fcff9000a021416f901b185230ac5af4c29810a1a5480d87b10e0e00140858013038e1aec359835720811ec60018ff9000a2e7c3d88fd885bf000c20880851ff20014383870505be))))) (q (q (q (ReplayFast.packedGroup 6 0x1acc387830103a6083c5ed8bff17660b8c04a809718720544150821916f5083e0e980810e1e001c18081bb0d7e1acc382820f0a960544150824303c61d7c1708ba316d209d448342e183d21afc35982a117ea0ee409b82e105c6025450583bd1dd50b8635f86b305422fd42828bd1164a40f44ea82e11fda141c5fa80f510e201944f242438d7e1acc150870f060240c43c182e31416303c3df863b179e086613a89d4841f1c3c003830103760e8c10c8ba717ce1d2460141d38e1e001c18081bb077204dc001870703a62d0c5ff8c3d17660b8c04a80971872083c02884110ad212143ba88010ea63d5403c420f97661c4c5b08129041d025e0018b43176604dc389870720a601e451e874d01ea2074443876f005604a40b280970ae639dc61b41d38e1e001c18081bb0e5e1d7410c836103a6000c0388b3083a70ee409b80030e0e0b8c04a81d317c62cd47da84110ad21214812877483a7025417181370e0e090c20280790e9a20743b781d3082212142b441d3826e025420280790ea220343dc80030e0e10442b6847d03a62cb47ae8f671681090e04a82e3026e000c3838b4b082215a42b6847d090a1dcc3ba880d10021d6c3a980790802090c05685f0890b15bc04b802902ca04343b2806886c3152c1dc81370e261c1c094875f010a15a42b6856f08fa0d845d18bbb17422d44047807903a61d445b4880d1eba1ee47b38bb086c304dc171809506c22d54087848486c304dc242810f16ca10140e98079169a1d447c6880d061617943dc8360890b1c1c382848484331c3c0038301043201c400187071662397478742198ebe01f438981291e7e000c5988219168d1d76387830107722f445d38be7180e1d24601875d026e1c1c5ac808d00f21d4440687b90ebe02142b6847d03a62dc47ae8f688ebf1c443828f2b03c51d261dc81370e0e140c51e816102be154c03c90050fc51cbe00381bb04720e8c339872f012e07d2397c0070e1e0c04818871302520acc5d28e7b16ad083e087888683771cbc38880070e0a06ec11881e303ce062c106820f0132060400b800f07721afc35d86b30d7a020c0a181470d060a842ec87490f7a183c73c84ad1c951d260a3814300062cd472e8b2d209e06dc13a875e8e5f1c440038705037608c40f181e70316083410780991fa9083e0038705037608c40f38181001e1aec359820f00f6020c34187490e5e000c59a8b311e8e0b8c5934749801e000c35d86b316721cbe3a4884c841f1c44382823103c6079c0c5820d001e07a45ef83b9026e083c7d4800316623d1c1718eea841f000c59c80971fa906ee74587050e5e020c040868300f6001c35f86bb0d661ea40a18147054203e40dd8867041d06ee0a381430bb20ee45e78bf316de140c13a904f0ebe06ea07cc00705661c4410486bf0d660a840018707166e2f945e78bf316de140c13a80f912f9219e01487bd109b3e1c30747bd80521d223d4c0070e5e0e8c0a882b307722f945e78ba516de0b8c04a827514711d26313804a8e5f3a2c39782b300063efc59b472f8e1e001c180841307721c1c1d185690ade1cbc15987488ecb10ac025475d800601c459c4749800601c459b472f8e2604a4159872e8e6739441fe472f826e1c1c3828be516ae2e94087808f05c612160b2888310f61dd41de902489031d4c03c43a38e1e001c180867300e21c4c09482b30e0e2f945ab8ba517e6043c171850310f50b7e0148e6881f33e6402ec02d1cd1001e00186bf0d661c1435e8007010204ac02e8b91172e2cbc5c4821f0d2a40dc5cf8f4303f6078c0f38405170e2d3c0f4800f004603e402d808d21162e142a581431cf20a845b38b99095a09d424089f681f3000c59783d91ca22e4a02ec00701f20b7c02e80031f962d0a16fc695061a017400380810e261afc35d86b30e0a121415082df028e1cbc7a181fb03ce04a400b83a300061c1c3828b35165a2d2c5988b33165609d42028023021e02344378f830776219a397c007200619ca16fc6bf0d661214150869500ba0d5c00380810d761c1416f81e7002e1cb41d1c3a30c16394a396c0030e0e2cd45968e5d10e50b7e1598bcf16de09d416f448580ba001c03d814302a23e2410e432f85662d5c5d2875d17e508760018713168e2cc41598b3703f604a410cc75d16550176003805d01f3000c8018b3c80bb1acc003808301f21aec30986bf00ba2f6c61e8f950e5e020c07c8c3d1f2a1acc35d86130e261c1c0a18b03056603d45f788d103f604a202ec007010603e418686b30d76184c5fc812b01021c4c35f8705090a0a8402e81470e6608640e78f4303f6078c0f3812903d20604396874917b22db45d1821d177a0c2c056810f00460234005832f00ad1d2613a8b7916d22d342f2808d0f691cb63968be10e5a1a847d7472d8e0e27e407a886c8433086439690888e671acc35d86130e261c1c5f18b83186a1a8413a8c450bbe27e481a80f503f604a4436405d800e020c07c807b01021c14159805d00ea03dc0f3472f8542308a396c2750e65086615982188ce7000c1598b36890b001c04180f901021c140a8805d0566121403ac07517e5001e00382250e5219ca1d1c0a1001e0e8c02547298152103c0434485890a079a339c0070e0a08940f38695090a01742f9c0a903e9121605080f680bb1acc35d86130006) (ReplayFast.packedGroup 6 0x2cbc5988e5d16662cac0568023021e023402b80fb0e8a20743b14049800e08a417682d700f6012412a8f010e223a5410540498006012203ac00704520bb416b81531ffe1c1c3828b671dc601d48238b0480eb000c0038fff165a08a417682d702a62d9c7718b1f1e422da411d82c70e261c1c0fd813702522d34007810f00ea21ec44d82bb07ba0f6c72340758e261c443994029811e07cc01180568037002c8068784800f001c7798007000601dc00d802920361c3c180800700ea000c59c8b3105c6000c59b8b390e223f6c595820903da263a014c007000600a403bc075167900a60038efb0d7e1acc150870f00360c0401480758166400c76540299df6000c59a8b39165a2cc413a82e311e5006e00d80070e0e00a40a0810b0026402c3509026805300a400d901b000e3bec35f86b30e1e1c4403c82ff0536408c7fc90012016082c03b807480f3006c00380791ff2402c00780131d9601ec02380758036406c03a40799fe601e2078c01506a501e600d901b00061c145a18b31166e04c410d86951696101431d82a3149619d440187e70eaa057c03c401b800e1c1c00d81410216004c07881378e0a4072078c00700361c1c0a0810b001a03c47fc40f980062cea078c0a5008e01d60018b4300932cdc31d86951695006e00d802980060e8200dc0071df61afc35982a11fe63fe477d80030e0e2cd45a18b31165a087c09882750d2a2d2c202863b166e3f847a181fb03d22ccc595808d0046016c1dd89fa800f001c80d8075172e40dc0248b95080203c409b8b8d17222e3c0018b2f013e406c5c5821b00ba011c5c3800d003600a401781eb01f22d3c5c98b67011e0f6409d805a826f2e445c28b8d05c61c3c1808003165e3eec5c6901b17161c445c3820703d6236a078c075000e406c34a903680eb03c403a80031f7e2cf207cc143050e037203ac007000601d40788b3d183203e40518f7d00062cf4387871107621a9207ccbfb175a02540968003167a406c13b8705046a01241568c17061601e43a8880d0f72104c341868d0bb230841ae837f1d9e3052079c189035d03c60038fbd01e101d6003901b00061aec35987110e0a089c03a869501e62cf460c8be90f4618ec07c8c170d42182461081c70bb6003c0c48e51178a174460a85b9162103ce34a8075000e089c38386bb0d661af407880a101f21a8430481c7001e012c2f983af086a03ca07cc41101421c4c388839d00960044014802f090e392c1fe855f087903de1b484ae81e3406c3394075800e406c0018ae300ea2cf460c8be9175a307c05084030a061a543d18b730906305c59087c5103e1d3c03c808d1e022d7203ac0f1000e406c5f78bb300062d0c389871100ea3a545b0812904162f2408781f110bd03c6003821d20361c4c03a8129065d01d60508f0080931074138400780ea01240038b8d00062cbc388805d01f22e1c5c582070e8d01d60248b97000e2e441dc8b8d0e1e0c045c28b911ff201d41de8bea80eb02540988c048093001c38380751832012472b8c1f0a06000c59e805d01f22fec5e287070e222fa410381eb11c9012603a800718322eb409680491fca04dc5fd8bad012a2f5410980790e9e207c3c487a300062cf407b80f117d104de38787110d4903de1098003167a061c31d81d503d607b45e28b5d005a3ea2078c0a30e221c141d88e650096003c014820d03c901265fd8bad012a2f541098003167a1c14024841f014603dc04b8bc5030603c42008c17026e020434185d9036e1df440e878d047e07a40f58bb881e3000c59e80a3012e2f140c1841f012a04b410987050f6a0f0407841bb84621a0a09bc7070ad23d7459480e716e903c60018b3d014604b407840f7883e1c1c35986bd086a0e741d7856901e7158c0a884ae81e302541098003167a09cc04bc02d009501265d6812d00062cf43828c1f0806028c04b823101e2079c1ce800f0091025e0018b3d01462fec04a821300f21d44406878117d21a346108f6b04e6177c0168f87182d01de0078fa880eb1c1c04b8e57012e000c03a8b4301f23a2a03ac077012e06ec003800301ee03cc03a8137168e03e604f870500ba03e40234137880a0ee409b86bf0d66140c5fa82a102863efc0e9820f81323c520e9c75f1f8a01f403c817d0ea615bc40087e30aa501d65e1809700ee1afc359850317ea01d40a182a081e703cc5e340f7877204dc00186bf0d662d2c5f18c43013e414c2818bf500ba09bc1508bcd028639d40c1817d021a06d42b787850fce1d9c3f280fb0aa202ac31b4077812e06ec00383b9026e000c16e807716862ffc61c805d20a62f240e9807116c101de387800705fa025c0dd8077041e0b7407b82df054640e439640f7880a03cc1dc81370e221c143af807d0102086402e820d01ee079210cc0031cba2d1c7e280790ea620043d287e3059a155c137847d01c61cb2107c0f305ba0ee409b80031696310c02e9053041e01c45b2420f979a074e04781f31dd503ce00187051672027c02e80f301f3003c014902103c903ce0018047167101de03a8007012e1afc359871100f6050c0b382a101f21cb402e82071efd01d60dd9035012e101403a80990376001c11c8087056603ca03ac007012e2f1c0dd83b9026e000c07c82b316ae2cdc03a808f013e103c03b8078812f06ec00383b90d7e)) (q (ReplayFast.packedGroup 6 0x11825f9c6d71d592fc622084bd08c11f363e6846097df18ac37d45e98bd21b1a5f6c64b0e5a16ea5f5c1a904151cf636a827b1d621cf440d4be9889e146a5f3c6db0dfd2d365a6864897cb2dbc22f45b9845a06440e3446d871a16e449042fb814a2f8c0c4900b0dc2089c0d782550cca187c2cf85cf05e6096c17d86c7053611b4091817e97c7089c76b4941928224ac5f0c32912352f7e0cb81990d8d1fa63ee87e90aed2f7629c8b8897b7023c04a8c4697b3060c0cf4bd58296040a5e8c145010d2f3e0528bcd828e021a5e5c59109e92f2620e8376978f08940fc8bc58316077a5e1ce370dd516fe2cd85be978300ec4004bbf8a3a19841e643bf8a060efa5dec22904a92eee11482d897731d6c33a4bb7845e021a5d9ce8f1cc219842c14bb1846607121fdc3fb0cd201aa5d7c3fb16f12eb601d8018974f16a45d2c6e10d8d2e8e2ea866b0cda01ba1aec4090bb60d725bdc41516f52e8604d806a973f0bfc091871a973708a416d4b998be60c0a5cbc5990b792e5622084b708c12e4e390871a972314f438d4b8f8a7a11ea5c6c6dd0c562e2e38e86fc9713113c28b4b878166040a5c2c47b0d82173a19ec44906792e0e224847a96ff197438d4b7b86320dca1aac71d0e350d2e1a5801106a92de604e806a96ef00d41f88b7586260d325b9c6fb0d6a17425a0c62b16812dc636185d496df1d4433a4b6d8e3e1c6a5b5c7cf0fe616ec356845e96d318b42e74b67835217425b2c6e309651d36371829a8c7b192c3a6863c96c71b042e885cf00760c541a64b61868a17525afc7230e351e763e8879c96bb16842834b5b8e4e05c417f4b598a720f2428a4b5786823a6a5aac5a500312d463a88b4f90323ac25a6c7d108c12d2e11782d696931c9438d4b478b4a2d162d18018966b112428a4571849215c23d5c523166905be3d582e882d305bc0b4808696871d743584b418b42174259fd0070dd12cf627785f0822f0b0c0ae81168fbf40b43ef8b3b90263ac259cc59b0c792cde393871a966b110c2854b33845e3f8a598c5390a352cbe01a806886170c2c1c387bb86ba302c02241f5828e029c0fa478389121e0c3dd80d6965b0084049838d00892cae2d385069653023c1ec802500b52c9e0a480b902052c9633783fc8757028401783aa9643052406e4b1f889e14d42ac8514962302cc0a08b058236040a580c14305e605f21d7c3af009d18060a9856a843316bc10c45fb8bf618043634aeb8b621b1a571c5450e3528e618e831b0d8d080679e81210062080451c4a4b828a0b5a092c3f9024a01a251cc7e31cbe0bec0bc4a0b9cbe05e24fcc7a506990bee17d871a92fb103c1b9491d888e11ea479c39906ed21ce17c871a90df096c136486d8e4a0bfa433d02f00b121362c3817c905f054406e482d8d3e1c6a415c6610aad20a62d085ce904f02040ba48258d461a6c38d482384aa2086042843c903f199c38d481d8a861c6a2f9c22902a617ca3ffc1530ffd205606880b504d9203627084470679202e183835a900f19ec043480580760d3210ec14f0439200e06f801506e120063d28350852b0a5414786c68fff08dc73947fb8cba155a3fbce19081638523fac40f06e11fbe207843c8fdb1a7434b871a8fcf01f403d82d68fcb080c38d47e3813a049c1fc80688fc30a8c16d47d986220d323eac017069d1f2e0c681ae8edf1dbc0b247c9830e07523e3c02d008d1f1620783788f87053c78947c1828a05d20eac2111e8207523dfc23705ad1ef6330871a8f730c441a747af813a0fdc03547ad814e05da3d4c6b10ec60ba23d2c317062a1b1a3d1c71d0e051e86053843c853f037c3718298852f0a5c35c829e8f133dbc1ae408d811a3e0a3c2c4b515d512ae25584ac8f07100c7b147818a8e3a4a3bec5451d211dee0018e5c8eeb01f476945bf8d9616fa232c6cd08c9118e366846288c31b3423046eb8d921baa377c6c90ddd117e366845e8b831b2c2e045bb8d9616ea2dec6cb0b791dce40a87f48ce72094339476d904a1f1a3b4c8250ed11d9e40e8ee48ecb20743e147638f5e1eb23afc7af0f411d763d7876c8eb71fbc3f647558fde1f823a9c7ef0fb11d463f787d48e9f1fbc3e5474d900a1ffa3a4c8050ff51cce40287c88e5f20143e0472d900a1fda322c82f0c891cae40087e28017207c005470d903e1dea358c82d0e1919d6415870c8ce7208c386464d90421c32325c8290e191926413870c8c8f202c3584645900e1ac2005c72b001518de36d8ec08be31c7475245838e0a191a28bc7070a2d155e382864a8a331c1c28c451b8e0e146a28ac7070a29154e38286488a3b1c1432645078e0a1912282c7070a39008e1db8022890f000c7db44858db23a9a241c3191cfd10160168e6287bb028c73243db80062d2a1e0c003168d0ef60018b448773000c5a143a380062d021d0c003167d0e7e0018b3886c3000c59b432f80062cd2170c00316650b7e0018b30855b000c596427780062caa139c003165d09c60018b3c8487000c5a4421d846e3f5210cc5ad003107ee3938e3283a7050c06e415f8cde081a09bc0b12006037203cc59102f101de0a3858302ed01d62c3817880931c5c17e4023800e1afc35980231df60e7a011cff301f23fe403a800704520bb416b815300f63c847ff8f9d00923d0c0fd8f05026e07a400780470006) (q (ReplayFast.packedGroup 6 0x2fbe36d871d17dd40362278c3c97cb1b345f250058c4a1bf261fc61d1ac50f8e1f18c3f199d3fae3688fea8c7b00cc03745bf865a194c36686750c9218f43a7877307c607c42df4e63863e398a559c651200926fe0548254934b26fc32c8657134926fe4df865b1565401632a865313451e2e20c861283ef1e2c0fb500380aa19d43a783e29fff17542e8862d0699227644e8fff112e14ac4554fff8a5a14cc546489d8a5e14a4298889c9ff700cc0344ff9916614cc54a4ff58476081a7f9c09d00d13fc63a884649fdf167c30f85d09fdb10341e74feb8c2e1baa7f4c65717f52dbe5b784649fcb1b7c3044fe3863210541e74fb588863ed27f0ce810b793dfe7bf84b092d7186c4b54fd986263f5e06280189fa7056c43f4fd185923e323cfc79f05713f3e04180dc9f97052c16b4fc988a2006259cc65116713ed62ce86d110123ed27e3c7510ff13f0e20c82311f853f160cc818b0ba13f0e0f3801707a93f0636086b509513ee619f8c26820b052405c81049f6f12ec59d4fb590221baa7d9c6731f5f20443774fa98c42167c7d24f3b8c423cea7d2c6d90c113e7626084d714b53e6e73886c69f33114c3634f9588a603645b24f9196d620427c7c08102f93e360b78e249f170d1c7c4c1ab0ba93c660a080869cbb20443744a6b875a0e6430644b78996133425b8a6a8c7b19442cd863c986f14c461b4e518a8239421f2c53307c9392e26d8e5c97ff1b245a1430b88020c2a3e6c6d30f9911fe203847e97f7185c725478597fe2fea3c1c13d0f05034e06987848b7f19442df4115857e0452580c0a516013c5678a8f189ac719446b14c438a72310a1fdc09d07f52f6600f8bd8980b14f46024ee38e4a3b8a325c6630c953e1e0a180de8ef3053c3bc4bdb81262f6a5cac52917292c8605c8b20968319945a04125813204923bac09b0ee93a7e3838109002a1c14083808307aa052c0034e438d92390a5aec65f16b9305e38f8c168fc700c43f1463f8c7e3a7a71dc22d1c7500062f280009f0708c40434f818e321c5423d86b70dfd3dfe61e90389efb138423d4f7b89d611245c74f79844e072a7bac18903913dc6361860e977f168432f85d08e6b2efc2c1400180021cd27b7c41f1edb054c2b447cd88821f3243bc2bb057e21da3e6cf6d09761f3244dc5231135377e6ef8de90c76367a2dfc32d0b7d3db625d8441091d226e298852f11353dae37186e106e93da6370859f0c113d9e196832b123106d60c1821f03693d8e0c581ae9ec3112428b41158a4e04527afc6c70f4a3d762d580189eb70c443fa420f8286083a7acc6610b5a0f1c2834f558a823a2e3918c029ccb096c732427f816209fc06e4737897a130c2648ad088ff11fc09c87371d153d4632b85ba9c971b442cc8e4b0dd538e632b8e389cf7179473d4f4d8a46110c22f4de79022148c2218de69e97060c3da47398e721bba5dccbb90af13d2633c860c9e8b0fe43f64de78f9e117a6eec4590d8d36766f38ddd0c7636725a7c58f0b121c6a3a9c54506991236369848d0ea62d3a7a1cf9300ad3d0637182a09e77167c2e74f378b121fb279ac1830369372e0e882b48e771cec3774c899e6a32241c58dca9e6b0e141be8c869e5b1b4c7584f2b82ba15e2792c3bd0fd90e0e1c18389192d3c6678c8df9071e37ea78cc38b071a383278ac381070e0e14700478f8e1a1e3a774c1f31dd13c3e652837d19391d1e3a383609e03008c1dc4bf58a462fd277bc8110f9e119277ac59b0ca216f2779c59f0ba13bc636086b5095d3bbe23a87ec9dd7150c3f64eb38b3216ea308c6910e35183630886b50c19340668080e51a651eee29b871a80133acc2324001801200043dd4ee58cca173a771c24f06050a9e36e82a71859347e336871a99eb110422f423fa0fe08fa63accf518ea039468f4ed3888e12ba62bcc8b01ce315a763c66708793b066ea85e51bcd3ab636c8b8a9d4f14ec38d4b718cda06a45b8826c9d4b167c3074e938c82190c30447b584261ed239ac735036d3a4636086c503353a2e183837d06b539fe0c18e7b844206da1d4c02f075139e620e83729cef020c03f817c8ef308cc3bc4e7580fe01f43414e7386260f32734c217011e3dda733cebf0389035e09a80ad01ad39962288e6386421b1a08fc11f170d39760b08e5382de1bba728cffb0251392e40887f30b7530de02a82c5186d391e36886e89c7b111c70cc6e30d8d330e32b8cc28f8b1f141da4e15805601326b1c32b199f166c2dd4cc3865218742dd4c47828a2eda1f2c2c507c9311638c8129006201aa621c3c907f9309e2cf8c2698830f8461fc74f0ff12dd62e885cf00762dd2325c5a103b2160a1f2c65b00aa192c39983e4987b1b8c2544c3b8cde01941044c39866a0d0c00c4c3782321dac23140f1801a03c2619c03500dd30c663b8d7d070235fa617c6d9185b1c8437e4c2b8d92135c2968b3a985314fc39387bc984f188c2e74c258ba21b0c1364c238d420c0a610c4e917cd307e3908c1b8c621bf260cc54b0ae9305e2738be68c8f191c60ac75108bd304e332871a981f1d6c2bc4c0b8a5215e2603c6790d492fae3368bea980b13ac23d4c038cd21c6a600c719041103de36f80f696772cec3244bff83e207ac6674bfd8e4a2dfa5fdccc303da358a5fcc59b0b792fde16d83008ddb1b543764bf58886) (ReplayFast.packedGroup 6 0x440473383110c1d44460618e448d171ebc888868aa2271b8487886c6a22319940d48feea21f0c44880510d920e0b2448b510b8a562aea837c4db20dd3ed60e88b1c8d171a2c3d74f998dc63e624dcc9cb139226c44dc89c512fe09643648fb4a213155c33e81dea20f17442d191058b4a440e0618018a203097412f8018a1ff1b248398b3aa1e3098487847af806a1eba87ec08306e543ee24e84930d8d438622790e0a1f3264c75450f7882610f2878c263003141ee208843c8d1706a43454cfd99fa12246db4fd9846a071a762cec5000d34766d48df5056634727c6c4110ad51a2e34580cd16ed20b641685d08d170334345803500ca3b34332834d002e168c2e881271fb2081c7c681e716be08bc0034fd984921a7c0e38f010e353e3601a8065069a005c02f82071042079a6edc5290a562a5a3a9c65320f51a2e01a80650d1619942d08b5d0b06076c3a94ae385920aec7c6475396ee00d47ec468b8cca43c434582070d1e1a4c2e886bb0b461d4c38d468b8cca08c40dd81e70106106400b8fc51696001c1a6868b15c50c2e66d8dad1bb6360c6e98c8b011e177c00e830aa1eb1b8c22982630d8d43c633185a121e22d9a5afc54116bd43ce7588ef7123543c633187050d161a3c38d812721e13e7675484d51f393d067b785690ac605447a050f183520832877ca17144a0c9c5174c3d987a1b8c876c6c5053112fe25f8a15145a132c52144bf897e13442668a129d532a1c57084cb161d379e5268a49142e28bc51e8de71d5143ae6e18dad05c634e252dc4cf14b543a601c834d04b61e92873c0db16c943962a08b6c816b02d405b86c6817702ec36350e38a8e2c92870c53b0a29437e05d84ae9ca305a4043805f1ca1437622b8516a1b7157c06d84b2a1b31b4c3688af0a1af06a42ea50d58a822cda869c3530769264e26a84dd1325298e26a84dd14c5434626e84d514cd0fae1f5871a9d030cac74045098886148c28450cf8dbe182a865d0cf2195433686690cf89a612f453650cd94ce131c56350cb958a131c532482f895e20bc25450c98b36330a863c6b708f5431603e807b05b12a761dd8a9ca18741cc37450c181aa340a85fc43514b142f6370860aa1770c945fd4431865a10c274bce971ad91426284864ca1730aac13650b785520bfa85ac07f0ad910c61958a56884310c421080869c5712cc1b484fc97e32fc47154fcfa1223f3a859c7251d460c0a835c52520d542c636f90af8d8e3d762d48f5ca15b413c00c50ab80760d3c854c017035d3d7e36f8f5e97e320443e78bf097f319445fc47df89821f7a853c451174d1d963b287449c6f185c4b14bf98dd238dc5fc50a58db218946164a53865a0cac529455189021cac2a84955926214944aa50058e3a1b7415290048fd3148426187e91c4117c636d84e90be1428e01b80f2a143151c84fc66706a93a067408ccea13b0eec1f0509b89c61212559c7a5069d269655989a4a0630cb48185099895a12bc20d8568a12f08d47334a5b89b2130c52d4a6989a612f4534501d8caa40723efc6d30fbd4256041843ca12711447224701854a1c02848c41707a1423e22886c68a131f6c28445758dfa1c0c36d84f4801300242ba508d864e4092845c1890c1d422620b83cea10f167c8414b698cca2da2842c59f0ba5420e1b48fe49f6f1b4c7db4ac98dc22b22840c6651fdd41fe33285d695930da43074aa195422b2283dc4430776132c193845f07c21ccc3e949ada0f6196c32989aca0f72a4c32a899c9c5b110c7164ba5801e005c1a64ac9959214ac2908a8a95932a342928ac89287167c5d2491b9286186c48d50779d1e12a27cecad309ae299a72dc4db15a529de81c8e5a898b14a42918af8897f289c26b8a0e896f131425b8f9d097d1316262907714ed41e62908aca898b2b0456884c514bd41de25d84d114d141d61b8860c94ef29dc25c8aec897f2b1425f8a64a0e71b543688a08a0e31b2459d506f89921374534456580fe1592836c5a503353f3e74783d11f9e12ca7e6cfcd07f9078611281e0a0d719343ed8e2ea0d30c4c1e75013a026194c32a89a8a027272432d8abc9577136480949c7938e194c32a89a6938f271c32d8abaa0cf1884380506582da0c02831c66506a9418622384e308f5417e307860b083a0dc27dcc66b1f71417619085cea0b714b429588a2a0b30c4c1e950578da22cfa82ac0dd0965414e2a689f6a0a3089c352504f8dc216ac363504d8d821adc826487b90f6148443e504d8382184a59fc6c9167d412e71b86e8a08f14dc224847b208b0c4c821c039069d4106332859f0c3e173a81fc6d1161540f63688ab8a0771b7c3634f4b812a3d2a556caad0a5614b444f487590ea2874299887c90eb14ac2968874955b2ab429988c2a06f40dc5588533119540de295852d114d22ae81b85210a4e22aa81bcac90a5a22a25e1c6511786333a81ac6590ce540c63fc8cce982b0cac6b187f9982a1fe245dc531117540be20683d0a057132c195845e9177148c29488ba88b7103422d502780760d42812c44317c9408e1968b6aa03b0b0433a4aa18a4614bc2948aa0a0331c7431887029fe33fc43fc45bf8a5e0b042df47498c1a16ac80545e786b2186c2628eb1102e1d242f34fdf8b321b447ef4c2b8caa30aa5aac5d70ba20d1c5aa501382c22ee2807c6e10539)))) (q (q (ReplayFast.packedGroup 6 0x16942d081e680bb1b8c8474003819a000c185805d00be41f482086651fde00ec2cf861f085e2d7c1a68b751ea63ccc003831102d20b4c11b8f68880b096c5d34003819a000c217907c8007208c02e805f0cca000c7548b5f0e0a1c1c064902f009a001c13b8af3080a0e7a001c8230616017402f866520fa2d7c3828707000603248178a63009a35947628007077209dc87983db15e618ec2028c7aa0fb3e744114ddb89b62a326cdc5591711208e411842f1b361994411830b00ba017c5af8707205e359400387e715e6025c6d6c39f080a09da6b2c66516be1aec2ea85d11aca376c5af4d9b904619943828b5e904703344114d958cf2160a6b2c69f15e6001c38d4cdba0fa168c2e84b3b8cca2cea5bbc6650baa00e45bb482380be208c6b28d95228643cc13584fd1b3636b466d81ed11e1450e33291418ba244662d185a52205376e76791149b73376c569852f1561365618584fd1c2a3c926b2c30b0cca1c1438d85a1018603246b285d10b9e069478b869116b935961858d5f8e0a1fb25bbc66516ee3ffa668c529128d332e3839118998b33146ca8cd103e23592662ccc503d607cc6654cc5998a07b46af4ce79ae6339c0f98db8a23343c470c5115873e001c87bc74705c141d65f48f8d0a31208e185805d10462bcc0b29075000e209283ec5d701920d3283ac6650d4241d483e85a30672173a83ec0c31c8a2d5283ac3cf0b462dd27cfc60d219e120a7afc61b12e903fe07f90dc9ceb08940f14e19889e38626f3d0cf20e92ef638d8f9f02510596042816490470c2c02e86650b42208c5a2843304a92d16112822b0b052b862d086651fde19e45e385829047168438286650e361a7c3498b7516b9180e11281de805f00bc026430b8a8215147ce8547168a15042a2853b0a3e0c2c5de8752861719944118547168a446457081ad0a821514389871700be18545b190f70d4a39d403e80a32082167c88a8e99069a1e947af83110c0613cc135830a977b2b840d688230a8e15042a287130e2e19945de90410c3e167c74c8b6321ee01f488a8f5f09e609ac6f14bbd80ba1b2429d8b450a8e151428f8de720262ef25a2cae1034a15042a385450cca16845a2912516ea1a342c1843d00fa077a570c8230a8a01743328fef15c241f42a285411f3941f638b85410a8e39d430a853b20f944fe1558dc2a12b01ec84a4e75a1ee39d4352513d9cea43da89dc14901bd44e66d58cd503e635a2897c03b0b9d301e332861f180d43e648d84cd09a2247a411c05d0a8e15044114f1b81023c6a83ec5450a3e379c80987530d922ef615d8fb295e71f9c5de48238152208a0b2c07f04a9017602f86650e4a01742a0817102c90176066805c880b3c1447881ed06c1059638d86bb1e6641f42ea405d8e4a017c332816515e61c6c0d487050e4a41f40b384fd080a01741de839f04ee43e40f6836121e7062c0f244058e0e1acc38286bd080a094c1258f21000e0ef47478087096e105c254507d82523e8483e4af382462bca5a2c67b081a2d72579c16503523e742a3853b0a3e1c4c0b2872504d60c0c5798269018644bc3a981a5035a199435090f3168a173a879c66516c6250c0d684fd064a0d343d286cf21e6378a897c1650e4a09ac17f83030496151c129909505b5208603e882095e72f1c33285a1224a160c3478b748217052c0854a9d95ca2a7457941658e4a017c332868b02ca1c6c38286bb0baa3ccc0b684fd009e0ef413b82e121f207cc0f8839f06c2092c0f14f33825244dc0598fa10072001c78bc31300310596091816493730c4c72641658cca017c392816506061a8461241658cca1a2c57082a30cca14ec2a3851f0d163fbc4dc8f9d0c2a1d4c36481649da30f4c2d18b7786261752570c5470cca168457085d5062603247ff4ae196ee2d723a9cae10ea62c3a5bbc6650b42442459dc00f002e3ffa4dcc5470fc319943bdc5d10bae168c3bbc03906991a2e127820c80bf03343458ecd00be04840d480330e4a19943bb912f0e351dde392854700d601f403d807f013642cc3f0830080bf1a2c093805e8ea72c745438abf0ea62c1a3b8c725049e081c1808501845e079a0b2d01320e626e415e8b3a81f741cc59f405f8cca3fbc39282dd1d9a043438d86bb01f20b842ea8b77000e0bb4177839f05be3d1c78b82731f6204b415680ad1da215bc0b287710eee3ccc3c980fb0ef61d1c0f4805f040e09043ff85b90a011d1e3828ef90e8d3b4635986bd05620ef425b8ed1095d3c5e5bb80070e0a3c5c89b8e9900ca07943a35137802e004c383810b1e2e020c89ac5e3000d44ce18f83cc8d1703343455131853a0a640a780dea1af1b042ea5093a2423e64849468ba1ae1a2c064912ca25f09ac07c50b580f642d2896c42f16f144ae11981c6a2532dec84484a8a1df08dc3414fb588360dca345c68b21de44424e5cfb5139528361648a0c8d17199434585d50b4a43bc881c0c92205449e3648fb2a24b16843328b5d0aae062c884512384b60a7a890c25b1c3144761e58b5c853f0a7c14b50ef9f3a435c332868b0b46173c76690ef0a8e1fb427e83bca20b13f425850ef80222de26f3d0ef1bcd435e88e8061220a435a88fc37f1945435e332868b21ad447634586650b46435a88dc0fd0a2d446629d902ea22f196c49c50f7a1ee1a9288ac6b904b6) (ReplayFast.packedGroup 6 0x359a6b0c1f303da358290bc18917593c36188837084cb09945d641b997c6187c851401f8372007c78652159d7e071a909c2171eed0ec61d88e14818316842ea40bf817e0304303c5ff0c0e1b1a908c261209a413a907cbdf03cd19062d386410c153c4611b841d010d06f60de8f1101ad3c367868044826304c410a8766a41b086c7bb4bad8f4a2eb2834c15101bd2e061f390688bdf2e0425945e98bde17a2622c6671889482e1369157806e0342551c89f15462a3c8ab8a1ea413196432b89a8a393111c8e44acd89aa136c566520794920b245044499940a0b245234491893212443635205931e0b244bf4ceb9a7231840748cea99e705e465ac10902a932c665881f103d632d2658ccb103da33ca901d0f10e99480606d911b8dc612b2680c53b2235321e6808c869677005c0ca8b3b06a50d76183835c86f310740da8605002e0de28ffc6130c6547f62058766a3f71b648c1c679230547e67bc81911b2947de2c687a0a3eb09ac37e408d804a02328f9c1c70541468e4f682c9145d2dd64fb82c914692d1632e8b450cfa1a92286cb7506950fbe1f7850d234547c60d28bbe952314c42998a90a0d7194c83551ef82ba04528f6c447207547ae22084bb08c11e667128799056947a633291e78e462e428f2c3411ef9478e2db9070a3c31c1c29a871a98e719bc71f4c4d8d721b0c3044c4b9a62039467f4c49989631cc62481eb189931ce0f681f118e53dc635c8f7097171b745c54c7b888e137c2574c7188ee0d42625cc4b18e207cc63d51df889e14125aac66b16a9477635c826ca3b719ac2e751d98cd20d528ebc6530a6619ca462c01508aa2cc44628514a3ab412c66751d3916614a44644a37918214b457d487b90f614b42938a369f1319b41a48f888137082c04d8068a3a30b142968672813f027c04b41b9830606e28e7c1710b292cbe04e83f7165d05be36a816e959f136c5674fd58d023f528e6c6810d49472e37082a0a39312cc25684e11cf12e361528b8c9feb0aec16482b505ce073c7fa50dfa1be20ba0c9c2331dba07140c9826ca38f08cc7334b6b96d639723eac00f0fa9471600b81c4a387402c80091c184ba09b28dfc66d03523bca8dec66d0ba146ee2a1834508f53e667cc8018a373113c899478f8e22081c88a419f812608440c2801f03d608f43c7819e8f771c1c3dd51b7a26a0c4c00351b58a7a137c8d9c03908f536562d38d94a36319ac2eb50dd816643727bec4471ef946be33c8b2aa35b37042ef8d7aa1db1adc8764001881200028d5c08b008946a611881e6a34f103c1bb46af86523d42247c6af091d315e62b80eb01ca340a67dc26b0605315662a80eb01ca33ea62acc5501ce32028d2cbdf03bd468e20b8e72a3432f7c74e519f9d3e09ca5eac10d17a944ee1c98f5aa0d3103483442b784b20ada462c14d02050ebe05183ae910323140b088809cab054472a422d8b3e18842e84191832208b40e240b9817244ea8cec41506320de28cdd19b148a056c443519b82c20564465516b8cbe45aa8ccc715040d465e3348206a32b0f245985193816203828c8c14f01c5156e2ad840d0a29463e26a853120e14636049823f0089438e38f90e297170a945c5518b8b520db430751898d82145c28d83212111461e383853b06a9461636286b90959460e2d3860aa303103433d8506a2ff0f2c28a517d88a612ba8bdc2a310dd45e612791778e4a0c02757c7071d5d3ece364853305863eca83bce7d20ed45d601d8f16a2e717942ee8dd6a2e307d420784a89f8718e434986890462190420c8fc303ce005c75783cea2df08b4043516d83c6077c0cc850685eb0bd438d516b8b42160a7b0c5371ec11ece6c182751b850cc63d98330a2d314ac33951679b9217946e047898812060c3c4502d81ea40b28b2c34116d1458e36186b5053945862988b3e84f309641648278a2bf19a4392824f0d49457623586c6a2ab19941a08c26836b18147ec401b8306006c0da40d382ae034a871c6db22a9365632e8d949177019487148ab917622aa7c5c66f1f153f0e3208fc2999f19446674b618cd62d82621c6611885366e29a8d9a81ff14ec07f507d8cda41f25c1c537170530d60588f86800b0b1c00380050c720c3216ac7070e0a30d416a8e7b9d1e001a3c4c5e50f1239ea81ac6cb206909363658672848f09341238086a2b71494324515980723a64068515782b21daa8aac4e70df5454e6a58ca301ca34328a8c7e304193f560538fd482df05bc375476b8a4e110c230876b022915de0ae852d0aed453e2c18e3b0c25447e78a8c9b223e32aa8a6c0d9229712bc7da84aca293036414e51479c36382c1c38ca89f3343c47cc51458b460cec2e74cdb8bae17442d1834c96ef148c812482d9e42001a34fc6c30d6a0a6a16bc15305ad0c2e206843c80bf1b84307400380be000c18581a90cca08342a3882d0492082c3508f8e8617017c00181a90616033434f430b80be000c0d4830b0cca08342a28cdb0d1e170c59d901f16ee2d728a1c04d01f1423e5a58145029604a283ec5a5034617427f7d0111d8a182a7c7cfc503cd3b1633c868103cd3aa603e8f8e941b2834526482d8cca1c142d0882c9acb0f44003469f8cca082c185869f0ba23f142d0901e8d3f199410685c30d3e2cec810871a9047169459d430b8cca082c10685d50492)) (q (ReplayFast.packedGroup 6 0x4adc7374ff98a6614bc4454de9889e12b2689cde922e6361a688cff90a6214bc4524cbb8892115c068486d829e050c4368f1a98bf08447bb4b4d8122022c65d4b438d721b0c305476b8d1e45aa267c15b099e1daa3f8cd1118be0e14689457389c646ea284c44301ea14245a68573168504560ad84db022a1d743f88578918b13345fa47738c3a195c3b9473b8c3a1cec46252bf8abe480295ec8b509a2225295dc1c70b72089c10241d983b2154a95cc1cf1b294ade7da8ef0a55b398489984ae9e1343c478445518a06100c2a85203a55a221a784c6e31e12480a95ac447171d4ace16487a8a5630b2415b52af916a14b456952ad859221c2265c32709962dba955c6c3250512ae22784aa9bb713546ed4e23808e0ed202dc08f00b52e263288abc895712ac28a421b843e086c6bb44ab889e2e2459384aa839b388c0e6823522d54aa61d28e591de14a9e24b8b2717114a9635c86bf0d8a483a4a0c9410a354a6636a89f6a52f150c40f4ae78da62b9a815c5372531408e32b9022918b14a481543c5878a2312426c1471099156e29a855aa30319748c041178a5a045a659c3991965473e39391cea4971c9492552578cde3aba923c66524ad48a636f92289d6f07f475b51fb8c4a47ea6d6cf2f1b59465e1279196a35700748d5518b8dbe462a345c6690d152cd629b8b34a36b048492348298cbe20a28d7c65d235d3bb622391b48ef3052477642d5814e4a5a069c6bb0c4e1acc30487110e1e0e743058f530e0a1c1c21683d1000e1de421a83690ac60f04352882d05be0d5c24382d520360d8431d8399077a034c1564e658dc639923b8c6690ee13ede3668fb68c8f1b3432351098cba442286dc669203d3d0620f8f40a06319448184fff8cca3ffa2f3c6d30bcd38663838e18a1971b8c86d504fa1a2432a7c1c261209d25ae30e896a9967103c659441d8a0e155c20e8f829d7300dc75c43f1806a0c4c1f8834e9dd3023c774467782962eda1aec37f06b904fe09f86768197032c0628f5ca4ef1c8493b4f398466072a617c5990c2e12ec6174cc386223ce25b5c52b065a13345b547738d92192459f87730d52330a7c8cf910ddd4a8e36d84e30df503b606a80ec90e70fcc43947eb8fd63cb2950c5451ef93f1e36c8fa91d4a3bcc11a8eda985f3f1c67a46298c5230ba0cdc1c103354a7e12c8bf2a53b02c406f4b998e4e2e645ad50238a5e408a666c6cd19994a6e1b486df088e12a28e7c541239d4a665c18b8116694a5e2098bd0a18313248604a7794ee2e3a7e3cfc70b752fc62988bf0986f0cb42208c3699d71c946754c4b9896321294ac6df095d4a4e14f80dc9a03158468052918b4e16ac0f3528f89ee10d427c528d8cb64742678c5a100062b0619f8b6894d313545634a5b94b629a452f84c7158132ce2c887a098e300e46384cb199e232c4659528b97022c7a53bca770b294a262cf903aa50f12bc058882ea50b18ac940528385360a741199214a50319942e8527f85a6370a93ecd2519ee039463b527b8466073293cc2a510dd49de154826d0d721bfa93ac6bd24e711bc38d522f8b3248ba13fc44708f600e41a78015062e0c4c18884a9095e054477f80dd04fe001c71e509384b6424a060c65f018149c612c8808a4df1c841548c20905720ac3609194a4db1304796526b82a215aa934ca8714f2130453651779d4645da933c72516fd314e07280e718a51a4e135829c8d131a4c344871aa4cb1b0c131826118723b92740c6511d0142de39090b6a3630cfc8d84f67857a0aec4254cf9858a0b0c4c34cd3882e334a5b7c6cd16dd25060818109029a1452499cf67128224ca678c051196233c40f98cf8a4c728e41b85261801e004c068482780fa209a92fc013002e2e945aa8350928325047b383271241497606480c31eb9496e01c88009ecf3d9c4a04099813201b292cc62d177d495e31685d0a4ab0b2450b43bf88060efa929c0b71f9149462ae840f0961493e12d90ad880a42b2926c71d0c6d492e33487baa4932d1c0d4921c96870afc5a18114998333041ec8d469fe700c47f952478132310601880688d5f194c30e83290b363104357524588ae115472252438e462dfa920d19b02f234e291fd101226a1b1a622c669188948f6009800d035d00b6016804ca4770afc83852399d1e19046ca5237968e174a91ac32107a5427e2a1909ea467199c3918e32968318ac32e8b41007620a2918c2c902b205ba749c65d235e36547308e9296ff1c145bf48078cfa201a917c32d1ea148b601b917aa457036400c4e5382b2394a3b0c6ab199903b637780ed0ec22062914c5a906da1822913c3691d49488e12d859f21264202781d17b0fcd358612d917b05460bf417f8299006e0bea669c31307a933362988b4c8e6f1cdc91184d509b62b02663c40d1e052b3e26a8ace979b105c5e647e98a9a1fa20f5cd6119a6331c0f58ccca44b1c5417e52238e6e2bb439b84cf1589488635b86c50535487e04081c699d7093c17e4c5798ae33aa8ddc4472375400e162865b200507de162865b00aa14cc0fb521d8cda175290dc62722bd117e25d8441065a14bc22f51d3858240d2415c3c9105541e68e985310a5a2b42262c4c520f22b4290cc09d00cd14263668508a4271b0c35a829897a308dc5e84d97969209526b3c095242535866b08d9703e2) (q (ReplayFast.packedGroup 6 0x115c48b9325017d143e98792fb0c1112361ab8607087e12321bcc25b26320da407e81c3017a4c7c3708615085a10e404380db0ac2054c14d8e9307a2001c1bc86090d221a1c97492ce86f34c641b48ef1096a429c98c842d263e18543708e9306d2070413592e91fe6436c87386ab017e245a07ec0bd263e03f4300825b0dc249ac15040fd8c2a4c641b4860d1ee21a049859320817b4c6421380bc81a7003c99240bf9b724cb205ed3190dc21854216825b017a1c1432e85a71b2a19e48d791831d261b1c85e850f08ae4c5c71d40bd84b64c6421c842d263e1b9c67984f70e6e1b8430a9327260e070c0e08087017a0de499480d301fa02fc99540fd8d8e3ef41de40d38c2a4c6498f86e719e613dc2168439260e4c9c0e18087017a0de499486870d22070412d86e105020a1c069870708ae1b1c0088fed01fa055428c853b02f103f638385110e35034e1e880070d8e116405fc011265d02f60e081c304b633cc98c86e10c2a034c30486c706ca3f8c05e8fcb017e4c948818cbb1ce102fe12a930f0a3239c205ec6e10c2a18247f1931906ca096c06986c70382070c67980bf1c620a6c05e8459003214649928255261d02fe370825b2632034c36386150c123f8c1b281c1038633cc98e931f0dce1cdc1438eb1102220643e7875b01fa4c9405f845702aa2a840ab8579122e2bec56991e316113f9611182171b5d03f675888110d9218544d28255261e3f9428c80fd113a41c491d8f669fcb10fc7f2532f862a388a983d32704b64c64216931f0dce33cc27b87370dc21854305805f0d221a1c1b2839d077a1b1c98f86e719e61cdc27b83bd260e1c6c29d8e70a65b269415d9070a657440c9055329801a03c47115327a63e33cc98c842d0b5216ac373873722064c1a992c1a7264700c486d5317834e2094018820c99e74c642138cf2a1cf1b244d28fe510223ac448b8947262a21227f2c7cf15422694339910308c221da679d32326321b841b493271fca17f40e081c321ce1af402e8f95262e4c8c0e193190872021c3708369264e3f942fe9325263e439c2498e191f2a0a04679932303864c641b490e70d7a4ba2993c6c5052212ca992c3690962036c9905323a6320da430a860d00be1a049914fe583860da430a8fe526471b04873d0e7264310e4043531f886a4c62246c48d12a54c1e4a993071e5a20444a389390f9e117a98ec6d312a54c6e2d492fd819e4bf298cc9290c3a25ba98bc0c924154c561618760a627475c8ad88a8a6231b042ff84b2a56b3bb495a4f4f8c0a17f494a80db052238647a7530f8e321c5c35252b5869e4ad2986c6c10942017a985c55f0ac23d02984c4dd14d929a62648a68a60f2b645f888ce95df132426d8aeea60b004c1308a5f8532297c14e5263881e498a8f1c2bb0a46478c7a65303816604223f5c5210fd54c06905926125ff036494c500d8ab2403297ec0c700314bee2d39188a5d3096c30a80c924ba223c81dc1c100bd297e16880de94a302c414e488fa4a640ea446c0b301a10cde22683369117223c52f888a91132944444888c9ff34ba47fc8a4e9123224416289949dbf051476f817694ef111c29e8a76a5f30c9497bc4df256929de26f8a7694bf223c2968a5ea5eb150c5bf52e788864b9a2dac5b524e14bb62ac8de8a4ab0af481a51cf80ca151c0944f9f83223e7a7f3c7271fcd2e660b88b99239d34fe69f9255139934fe16489dc9a13342464980e51a7d1e7e9768b2a888b0744222450b97be0792222c3bb088a03d43cf850a8fd713043f547df81ea1f7a979ccb101d23122978c447216138be07a8e2e94a3149c2998a50a15f11ac06390ae911314944444b3983a22ce2823c07f010605d262acc551a5d2cd68238b34a1fb43f478952ef8da640223d8c7b112491fae2a687eaa5db120c30952eb857a41c2974c5310a5e22228a7c19d1de9223e2988529111d408e2cd92709ea32f9435590708ff314bc1968b6b0d521aac3fc8f509cbb408c72e4faf89aa3eba5fac3b7235d1e762d3914e856f03d45fa879d056d4b9e93885b51e994b96337806504154b8e36a90089e531a2c7948208a2ff185c4914fafa0463eba53dc123060510c6532843114f51016202917f00314b8610c86c6941f0cb450752df8cc23aba19bc3370f2d42f60e090bc8f130c1c3c452dd8a7a13e2076c4c901d94b6e0d4866d18494b6633581faa5af1c5c18152d58e4a4a5a7c2c7271f090bc6178871aa5a7199c5a44ccd88863332968c1231dc54b3e2a4871aa59b12f467a52cb8a6a490a964cc49198a03a465852c78e46304a962c2a10d8a12ba961c0650cde08325b5c65716d5340e15d92b08f671ecc6815097857a0afc42e4c4d924e25b430c89728aaf1b0c35c86bf0d8a183c84b8c4c8463141c2ab823123492e1611792a48df718bc1a084ef0df61c5438b8b848ba71bec35a85d296af1ad435b84ef16ad26d64da8006a2670d441a6866b1de5144e289841722654a6637184af1de21af4362805c9f6f1b2c3668ad69f331b4c94c405d80ba3e621f5c3e907d5142615f850888af1c1c363840588ae115400c431f863e101205fc365017e006244cc897114a226444d8fb6929312ec26689489e873d0c3db52c188e239c2804c6c9201108fe049823f16594ade2a68a6c983330645ac4dfd9c0a369431d8dfca2e7) (ReplayFast.packedGroup 6 0x309e30a86e12082420401d8c27002a0ce418a8311062630cc7528f69249e3eec33f80071b5a20b47988af305a242ca613c59f0c2a10bc4024a99891a001a1e8c4cd09762a62055c615017a199405583d1164f45942d2914525f90f4605e80ab0c2a2c9c5df8829034a30e406183d09773477c52043d1817a18545938bbf0dce02ac61383d10b421c1484984f71cb609ac9204b27817a02ac3328b27035a069481f801522062ee2828c8490586245a5dcc0bd184e02ac59381a907a2396c2168db91ece466c5dc503f8c2a40fa593c0bd0cca185405585d70686441c2168823164e3fcc86d4b27817a02ac61383d1164e436433286150bae0d0c883842d1cb636e47b3901320e12c9e05e80ab184e199430a85d70ba210b490080d925510f463328615245a0a8c8bd81a5164e0f4481fcc39168e173a1e8c0b107a20a5a5dcc6c920262ee481f4fd9838e3f6482852018cca18542eb88231871396e26a8e5aa07f40fc8384f4f8b4a071c9094c278dc2185437380bd015649942cf8665184e0d0c84081a508ae0cd47228fbb084e455490084f70e6e167c3708f4ea40318541b482931ed23e547b791b6a3c71b8434081c30c154536371914ca3bf056444048058cca3b9440285d08f7f052c3df517f9ff608228b9c0c71c8945a630a85d70ba20d245a340ab815609f2889c02d005e175a873c7251e81438672285a321253d7e2d292fc9ea715345854b63a2be0b546754b27a2563f645f1877492c7168c8b9495b8866108c04347838c36258a13ecf5f125102ae37380bd0cca185437090412102167c01d878309f641bc055914520be07047dd83bd052102ae3c186e7017a199400190412102256c83784fb015600ec3708615069a2d8c0268311077a3a944a1827d2481256e3c186e721c202f23c1c6e7017a02ac82090810076167c37086650c2a38c43c18b27228a111c88991b70fce10f23c1c6150dc2167c71880ab208242041a284fd1f3a0a4c8db83bd0fce025a149c59f212502ae82090810076167c37085d90cca09bc30a895b21c2439c8a2905f21e207047dd846705220064749856320b23d4c8db83b901560f041b8829307461e0c15650e7a1c24104840803b0cca18545b18e9909e612dc7dd83bd249d438682090810076167c3708615068a0ce427984b720be07047dd80191e9f0ef405a4f4187e6304a4add041210200ec2cf86e10cca1854718895b164e45142239113236e0b447518afb014602746d64b278dc20d345b184fd231648a41b68f4f0951256e8209081068a13f47ce895b005a0ef24add041210200ec19c90f10b3e332c30a86e11c6243d402e9217217a3d043408b2712b52b0e26484d515852ffe5ff8118a14f14bc450506b9f760ed24c4c2bd1311353e1dd8d4ea057136c75888190eb6058429685789fab195c8b44f67857e3d9a7e5c017002206ba7bfc533151d3dc615e89c4817b02f4720cacd12dd340622384b2882f3d8420b8940959b185c4ba4ac989c2111c7be8e591efd2a862278d0092d7136c4b44949959e185c566492192d645fc4b589208eeb1c9491286a48aa745b42a940bd8dc202f44a4843b08522a84564843b08522a843ba4ac985a239c23bac6e1054645ec9168ac9005a428c0d78775260925264a486e1017a108c333843315f60b447208e7184b60a8c8bd90a3053139061688de9854633aa4a4c0bd12920b4484a82a319d62b224a0c4490a6e146e4a080b30a35252605e89491c2a39043ba86e1017a37a4720c61522be3f541518ee29293109c21c89490cd22bea718c67f06de18223bac6e10c2a096c151917b245a48f48518f5d053e0a74305805f059e4c3433f85fb010e3a8c3ba8dac9bd3096c151917b19e7428c65dd29d05392b263708615054645ec916923d214606bc7ae8ac926092c9e06d82d10cce1c9437092011bd2461425884531c82488415081090c0a055417b86a495f71c9430a8ea3239a021a550c61522be1a0404382d102d645e24a4c3d10c2a1b8457d8aa112912bee6ca86792306457c71d4aa187a2109c370861504aa3a8c7ea81c30472182c2d581e49293109c8bb46019d460c022fec8cf1386015455b456ba1c22c9c8ef45618a4a22a21e8c2d1059e095205ec25b017a4c6437083d1019e031c7ae84670ac20da422384e1252a10d472a4561886a158a1e8c25b017a4c64370861507a210b421c80cf018e03347f980471eba15ac30083b50ac21a4434386951b5a17f2300c39908d6182436386951b5915ae06780c71eba1854199839320764bf21e8c25b017a4c64370842d084e15ac33c86910d0e18044a483d108cf1c1c22486c687a30f4400386c708ce1c6a4a4c50f0179180698c856b0d0e1a4433c8427085a096c05e86e120560f44003850f0bfb49cc363456ba6321b8405e8511038218542b0931b0c111586370851103820d9497e45118c2a182c287c5ab263512367808dac86f303d48354291889a444a146c2c323ad0956213932081fb252449d84c1127d02fe1179290817b4c6421380bd263e4c6437086e701fa0de439b84f7017e1b0c148827d051a15ac0a3861504aa182434a90eb122d09561ce8c56817f4c7c373837909ee1cdc07e81c1038602f42a593190dc218542168439010e158c0a6931d0e0e123499480bf0c12143c2d38f5d264a095205fc6790bfa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ac72d892521fd03163329165154a03145a34c2b8d86097412f8c2798722da2560cbe5115607ec30a91b11582168c88848ab83f610d44554b279d460bf2456cf7f115922be54888ae915722ac0fd8b2717c9180634190ef010218023d4d1df0f512456489861712292c9e30a8665164d22ae72d833503f621244b4852d085a21244559013015643fa422c8390ca62112300c72502ee18025f2c3351c812dde00a801101a12cee0a58b86954338dc4b043438dce02ac1554335866a03341a14a758dbe0da42708a61888e4a1a4cac9e50592289219ac99506692956550844f01fe415219ac33513eb33444b449db90da0bfc0a984b2866b0cd44cac43503f525c636290de92d7280c26689ec92b309b40649100929b0af415d898e9117054c0a784b0866b0d0c0fd888b2082420419a91109117222c492c2bd11e11d2634a87490c11222e41b89a503f61b2433988111115231e03e807b00fe05b416d9176911702ac30a843910861b5475884b501fa1b7c1b488c72652222a463c0ab0c2a10e41b486df265220bc3608e290c1e003c59d8e22906f10b40fd4833906e14b429989e0900b14ac41c434383f60d0c2168435206d1416298852f113d0d0e1a18f6703f6231c7dc901301560d0c4029155086a3e6407e90708687231c0fd91551f7242048208343066a109c1e7866508722bec30a80ab034a1c9441984cb0cfe0694332808103f610e481f86e7008e10d439b80b701661c9427b83bd18261524282869503ea33ea48fc651139104fe205813e923702ac886491983a2236a448c89104d92376340860c918f212445581fb085a269442186d5086a25ac83848ab858a23c2448d23d22ad222e41786c1211638a2431c615096a03f436f83691de2183a421c0ab120d0126987804905aa0c0a41bc8630a5621a23d8d05b118d1e0e1968a248c374804298911689971b7c913445788ae4aba0fdc1fb0dce4994265878303f6246441b87230c3626448e6866501561854455891b222645148f387bb07a61ec41dc483789961e0c0fd861b0d9220dc52a8919123e237494688111c851e0e21780ab03f6186c26591cd0f06210c368888b11ba20dc49290f9058a4892421c88b13b626544488a7514c21b542669070899707ec30d84cb0dce499230dc0ab0dce18543348921035241f496d91bd20fe1aec2d1803925fa336c87382aa89974a44265861b03f618544b8853d0e4647343328aa500de210a49ac6d30daa27d2421c71b11d6210c49a911300aa09da3c1c6670c2a0d1483f80c723c5132e30d81fb2522132c61390a7115d132e94884cb0c3607ec364891b11d6210c49a8c2b220e0c9c32d900316ee2f941db895908822c7c4a644cba522186c0fd891b0f0623ac49a91070cb6132a948c42f12e3186c0fd8971220f23ac162884292e3441c36a81fb12e1441e30d81fb252130ae1c4910692e3186c3c1897111d630ac421529181562402932c003124145fe8bf8206a39b07ec4904a55815623d24cbc02d01f1264652a89910ca6265a52ac6550cb629528b9c8950a662962718c33b04ba4bf25fbc55f14ed29b66e983871915299e04e8ffa83f707ec98c86150cca45148b99080929f4ad41b692869157237447a88370daa4aa2294c66b1d5d07ee98c8615237e251c26a931903f61b9c001905101564c640fd880520820c9437380031f323ac440887cf0a5214c44244805a1020694820803b0b3e185436f92911c620b4c8db86c708a62eb2294cf5119ea238c32a894e88af14c429488ca83f7115c533845703f612ec536861501564c6433290810e4a069441986e70b3e462c402842f1f39111612c84448cff44ec3064457928e13440fdc4570e4a4c64840904100761b9c33280ab0c2a3b3c0d2883324ca22ac35981fb069a0c44306867f0e4a1c6c0fd869523ee33ea455c72509e60ef438d83f30e4a0d34188860d0cfe1a0434a91f7212a2fda419d001239a071222bd31920821b9c00186650c2a115c127915f0d022cbc7c7820888af185498c859f0dbe38c43929081033a410401d83250dce000c33280ab1066115c948842f13f20d348db8edd2315115e98c86df2102410401d86e70006167c05581a52522115c45589790daa23ec83889038caa23c247dc2bf057a20c2419c6c9120623644198655057a07445bb81f711f63abc47b52e985a612646e152cf83a21e62954c2c5231d4a5633f836f0c194a4630a855706da4402939c1a90bad3f5e19d8fd6a4d70ce48ed47e18b721f8205ac0b501a149962cf8ea50622417a487c83501ea243a920c453229902f619d80bc9d37168c2258e9aa44b1954838521385fe17cc2ca5201925614cc41d51178a5e20e27afc5a31ebd3d3e35a86c30d761b0494180b101be02040a78f4e8fc3071c113820684fb445c47840bd8b3e0d2414840ab815610d405e86650c2a1f848a2827d1ed341f497e4aa5801a0d248f1916894ff149c2998aa484fb02ac21786e7017a000c5eb87e11ed209f24caca7f0caa26528f1c615228a173c36086bb0d6a3ae27b4c4290876199430a91450dc24104840859f00763b3c8f180871ff20dc482f8f6903821a5422682911b5a48fa7fcc44709be4afa613cff90c362a423f0cc27017a06a405580bd0c2a10bc3f04c278dce02f400180ab184e09f2883c6c90c3623ac42183e51269) (ReplayFast.packedGroup 6 0x14bc4d142b980c222b44dd42578dce0aac03082b91c4e095c7aa42b98222018406686e705564ba4169849909fa0eb46e342578d7e094607c8c11076642e2089ca47022301843288257022604447b392e305720944217861a8573095c08980610daa04447b38e25101e1e54408879b0ca24b8c8ea832505724bdc42942b98222095c128d19b15c5044608982570ca21b540308f67106a38a44888111085e388a088c6d50dd220443f98ccf064a19447b388351c52244497b879b0d92449c8eb842f0221044e36a80610cd2044c7128bf91022206c0ce879b0ec63fd2089c66904ae1b5437382ab00c21ba440887f30ed23bd40ce826d0d7e097412f90db00a200c400c881523ce094403483c510f620d48cd890f02250946334807d04a24a9410342578ca21b543738061187e38945fc880f033a42e412b8e030572033430542b985720aec9714e0380c21b5461f8bf9033a389440d876310221e6c3348ff4987f1b5403086e910221fcc0668e23019a0f5c5178c3f1c0624a21d4c3a901f138a629691269c4f30347aa4e23921639744844e11a3ce1af407c8c051c29381635c89709c0710b4512460b9c4a20443cd860a93774b3c1648e4b137537de35c897106c644024a7c6df088e137c4a74def8cda45025b0c65523a1286e7af8b60822309644c18a1b03a204440764db9818e033c9244a3f8cda45147b448c3918605647e98a3e9b5f02148b849638b3e258a626c6b526211fe626687f89243248462641b9849e06e25aaccd316a906ee31681ba97ef3fe45fb4c298e0a30a267cc5ab21792d5e3178b56862b0c5496043c58a720f12426c0a71099336e3898f3299a7168c93547538d923eda262c4c50ea5334636586488ec30aec91846a78d4e1d82656c25b241532563108fc6981f003c92f4131812a04c2110cf0523410006110800097e714bc8184ba1a2222562461c87f02c2230a57dc0391029214615f82bd10a12b5636a8bf895830aec15e898490fb33e443e4861857e2182559c2bf10f9262e0ad80ec910719ac2e8485b90b6262c162888290b70b04161885a955f19a48f34aa79c5639ba031c01100c600e47e64aa580c2449a550ce051c260e046574a939c0638441c08cac952337cc64a83811bdd27a636f86c313d2440220bc941079e020c5c3841695171cdc6f14a6b8f4a0d4e01c8352946f033c5594a298932196490249f392363012322c4471dda031c858445d89f6378a15cc6c90b362f0c22e86448223044415c49e986da184a4c4ca370a42149c46548bd9d1e334c259448f81aa123c5f948a3931222f429288a29313149c2998aa68f63416c3d88533155d246e19992fc91633e648044853a59e4ac41648fd102224a7c42948af90c611ea44cc3690dbe2982431c44b25f9210e0b88541016604a241bc2bd057e21623a4c44124e2204239ec2bb057e21fa340c6c9262a463a265c4cb1c4e421a305cadf145e372c4d8460183fe2e822b0c5a325f9156e071919102860bfa288c4eb17060cf4224855b12820ccc1e744e589c24a6a1cec39d15aa27a21cec4cd0982279a10ec89b043a14cc1b2c52715150d0e4578a91214d08ee11d88b10a5e228a11dc5310a662a4a10ec70b1136158444c41fb899227ca0a8ccff01d23212030c061019a07ec0628151086a10e4213860102a22b0406241bb868241fa0a8c061019a03140fd8427086a018433480ab0c2a054435187490ae21eec2b191932606093c169817902a906c636286b91cce2d0a0a8c439085a19a48bf819101a601a410681a11d8a144436f8615261e054435a851082a31834535860b2276431a030c83700c203140fd80ab0c2a10d42138db902a2457c0dd907321de396c8cb8eb122f206a440c8157181e2a820a8c0c51452018472040fd8c2e481a030c1fb084e031430a84e50cd207ec055843508720184127915f15f61a040b38aa522f20b1c10e87ff10c6210c12c873d01aa254c36f83691312183a030c1fb086a185405580610e920e72030c0c509ca07ec21a843900c206840d38615237e07a40a880870d023eec0d884b501fa0da41a141b18c2a10e40438681123602ac169823b220648a40d84343a452434a0d8c1b101563e64758880f0f2a210c13c8916847718543068a6b06d208ec6d7415183f6139406280610342246c05582d3086a0d0c0558081038a185425a80fd10c61b7c1b481511c5212a21a1c0ab018a068404081c509ca1b9c30a83432206370c8c5928e80c303140fd80ab0dce185485c825d0aae436c1b2806122011d2636f83690e912b5625d89f089cb07ec21c84e4958328a472044e583f6109c2724a2981561b9c30a82ab25b513962728849128e2fc44a9439d81561b9c15580fd09ee28a211dc23b0c2a1834535913b073a37dc6f68fe5047e324a552c191038a068410344e5818a07ec05586e70c2a13948df92db086a180415544e589ca3902300c6150c02457a272c0c503f602ac37386150dbe0da42ab8aa5055609b493081a71c52011c0689287016213940bc80ab0dce0aac48d82d318952a9630a8669049e457c340842d01a601a47944a298156246c93f49eb895a0e5425949898d8212ca49ac2fd05fe059c75148ad85762622282c505115922ae4f58ad51356372c51443358da224d2062c1fb086a07ec4558be5018a2b048098db9066a)) (q (ReplayFast.packedGroup 6 0x23d22e2d04f077a224412d81b113f1162e27c84f5055230b42c586b30d72418c4484125837212dc392824f0342069c3348b63055213e482783bd024a300a0dcc26b096e17145468a85209e0ef439281b905fa0514551c69714fd2a1639282a915092a362e281b9096e06840d38669151a413c1de8b49024b397c09289a103ce3002546c6690b8a06e425b872505521bfc17e86b31513051453fce5f0f5917165e584b6837312dc392824f05ee0bcc34c81b913ba0a5c53f8a85209e0ef401b9261035e187c2e286e501692a1631586ff0d72224253fc4f909ea18ac2c588910d7e0d5253cc3f9212919fe3928c22896f1c941358cfb13ba0bfc25b867f1dba28cc62b467f8e4a0bfc1688429216512de392826b006e33ec13480d1002a1a8405b84f50aea29e433f83750dca12da33fc72504d60bfc1348cfb006e034405b8ee311221a8453c8edd20821a5433f4a799dc6224439284f514b60ef417f82d1128642cc7a78ee5084645624fcc9e3125112de3d184b7077a20944fc8a73a23e24a24fcc3f313f128ce217869b169e1c1c8178f0086170fa41854a3187e60d2a513c037031a1b1c75c85a3035d287e1f48fec93bf277c63c4a118cd2093c62382091e8a45fa507cdc51a0a09d46c249fd855239b24f8d0a906a127be8008edd05f9278e8d3911e8c7718ec70e49e1a23e2ddc3fa49df9b160e046c749a180fa02040bb4981934237f41c0898093bb464c12d817e93b3096c370829905a2096c3708cba8beb17d44ebca390031274e2c8830293a329cc95b8a78939b31f464f863b193126ee6d682fc93473b7c17e49a1994e31fc31d8cae930f3c547874985898e25424c0ce131c1218ec6d3497189b2131c576481d87ea207248cd17b04b60b4467948b1855245ec12d86dd059e0b4476b8cba915b03544a848a1926e0eec4ae487990f2373244cc53106563fc46b14897810a3e9a0bfc26d006e05fa43fc5ff053921f61a0862304d6421243ccc8b0702374a435c0cf215d21a65a390f11c791c2e3858aab0a4e229a385c5250a6623021d5ca7f11410d9638583ab06ca225a432d28b25ed0f8e32883e290ab2194299852510a921964278527134120f641e852310751a9e3538b3e90c328741968a2690670aec43046ad8dd6204c66845bb8f9e4b9a231c7f30f9e16ec35684629013111c3cb44cb8c46132a1d5c65326250cf61948a0e843b1c2410e428d951a1304544427b9d9a0eac10642578d423fcc10641fb99a639145aa411183f6044426a8adf04ae044426d84dd03f62c3454292f7064a14f44068a7523ca2af458c8fe9162d095e08884c915ea07ee12b811109aa27b4404811109b613742648257096a01840fd827b051a0cf429e91e513b90cf68dd886913b220cc4f082c30ca60cf2146c4db09ba132425a89d710fa27c213dc9d1139a274c29e91e483f7202408884db09ba132412b84b500c227540fd827b13ba4bdc19286c9101a29d483986eb17862044435828d13c509ee4fe886913b209ec32882c30a3e0cf680486d1113227fa0fdc4dd099212d443289d703f614cc29389df067a27ba0fdc2c303f61944458480982221354066825713d909ee4fe89f113b2194453a8f7d217627fa12bc0611302044426a8a2f0222018413d82570222136c26e84c910121b5425a88790a7a21fc8f28a1690ff284443ec341171e1b045b4487980c2261c45686550a3e151443e900884af0444030827b04ad21d631691b090130184088827b10122464088480980c2260408884dd04ae260c50b42578222137449480610daa25c408884c910ea202437588110fe61b2443c91d704ae4bdc4068325199e287a12bc8750222132436a80611466096412b487980c20afc404c879101221fa43ac1111cb60444030827b0222136c26e84c912e21b540308a3110ea284a4c1c3411b7121d64068875143a194c559900892e325c4030898184f604424b8c111019a246626a8a2e84f71b54375880f0f2a0aec12c82c904f6039c0b748ad946247945094809a5f22f0a12bc6eb10221b242cd8bc310120c9412b48ab8e0e14d47454859806e3d8a088c9790222241a429c42d000520d60ad8986902b06a457d8b708edf0354471473d89fa20ba305c6b909fa25c21d4c1310edd095e21f8c0484a3033427e411180c21b9c155811104ae09443b080610daa1ba4408879b1b960ea442f425180c21b5437488110f9e1b9c155811104ae0ea4305873d110e094440a86551ece018436a9161145d20564c089850a621194193842f1305094603086e70556044412b83a90e7a1994128473d8daa1ba440886c9106a24445b088da8c1710d4088862d0dce0aac12b806102f20ece8cd8d3c875306a45b8826d1c620ea212bc1110dce000c37382ab022218b412b83b321e601846cf8919259e23c21d9c6650dce0aac0898c2484af0aac96d81138c5a000a088c0610222044c12b8a470ec24b3c42c4257822601843738111055619a412b872304a21cf41d9851f0a6a14fc971865315450ece334871b05a6126460443a9a4c24c8c40a42b98586394a12bc0610222044c37382ab02f2230c69e8d3904ae0eb427e425797523bba128d1e71c220ea4606411380c21b5437381110dd220443cd82ab0226095c06682b907661afc1288c0c876722b40308b5f2466193c97192cf1156) (ReplayFast.packedGroup 6 0x1e9c3c88245061e454a122cbd9048a3202187ce9719ce0e041878c5a855f12dc15480990ac21c94151853d16fe033c217806f055e1a5c8f382e1074209dc0f2836103e2269c19489c08faf22b448342af9f321c9429e8b7f0c2a269403786970f76479c74f827305c209dc0f2836103e221541578b3e8ac319942b085d48edf33a46dd8d751a1e07cc3b741b79cfe06dc1098dbc891f1ba440887f3091d1e7e06a89528e5f033c91b455783d623c2247c96f12f2432449c4391902e203c39787950fae0e443cf8557091e252a3cfc8ff065223da2abc329127112de70a84b70e0a02642ab917b04da1b1435c86c30cba1c945bf91e7123211d423c927701821e7c31988788f3f197433c879e8aaf12dc04c872516fe11e42ab49e196c63b8a2abc099096e1c1432e91e70e4a2dfc4f0882913c6155c33c8d95019e457c7b149e388ea39b24f0c099096e1c1432e91e71511268e7b18d94930b19ec6f1455789f6278225bc4b722f6026413689851c6211dc93b8929134614f435f8b3704ba4bf418886c30d721b1439389190d0a155c4b889d39242378a342c68523fd261604c89a3096e09b43628b8f0e4e274c4c28099134612dc13686c514662e3a4c2c9a3096e09b436286bf0d7245ec3938919a386471c17e44b7896e02644d18919130a10bc855491993461c9c48c89ef013214f452f8b8f0d6e1af4360844b0dfe1fb482f892912e2278a52fc9a30e4e24644f78b16923302644d184b7018e246421790ab0676391248cc099018e096c4d1853d0e4e246460990410d662a3452f4919934612dc393809916aa2e3c35b86bd123235825aac9a3096e428c58bc7271466274a546ced917c60bf24fcd0151fb9268e04c89f904da1afc3929297134611e44128a7f94f20c0a4d1c9f904da1afc04c8725252e1b144d1927708f619ec38c8929151a447c84a840f14fe42ca546c9f904da026435f8a898e4a2a224d1c09904da1afc392917b09f611d417d8b930d32268c3bb49f981321c944fc84fb0cf60ef494b84b7151a42ac57dc47918252a36546809913f213ec33d84b713c24104576cfcb15671fd45394a8d81321c944fc84fb0cf60ef4544d297150b1c9434b86a1212a29fc18149f98e4a12dc04c89f91cda1bfc31586b31f96427c067834f1f021a8484a8a7f0eed27e6392809913f230b4359909f08ea1c6c34d877714f33a1c3d049f9896e18ac91e90a50e4a0264350877705fa26847438f870f423b647cb909e93c321e40d28e9b25f919ee33d9268930b06943b5c33b25f912de3b584b692e313744c2487993fa24845c187ad0cf6278a3d6d26913a2158c70d476b8342093c3348ee319d61dac0b98501085e45fa3b5c1450f5919ee83789708bb7360c0748cf6866b322443c41b9837217742ef8dd8837335fc2ed8d888133385404c872516fe1dac0dc82fb177e13e48278335261e19e45e4874914e50cd63b581b905f602645df904f09f20cd449441b98ed602643928b7f13f206e415482f709f2413c987867b0cf2469c8fb83f314e506e64fc876b01321c945bf89e1261e0bf433e81b893f31c9467d826b13c31a5412780990cba2f1c8b585830d8622423b5c0990e0a1dac8bd89e10d4227e41548a89150927e6392865d0e0a29e24f0c76b24c245ec04c870513c20aa44fc8a898cf21b943198a318b42167406049f981321dac93089e10e4a1a8418082a916fe28c43f1868b1d392786392865d1dc60c0c136868f0c0627823b5c09913f21dac154868d150b1c945bf865d0e0a029c72f88f506162d74319476b93f21c9404c865d0e0a1dac53cca8905f91dae127876a93f3026413589f8946336548b5863293f31c94771876b0605278636185828ed7498401b81af178e1daa4eec65d0616141a47ac30b235d23667b182190b051dde15487210605026670a80988edf1dbc46c467fa32e46a48af41258e4a1a2c3f18c028133049404c82fb09f2413c33f83bd0eee0d2c3d992d28eef049404c82fb09f2413c4f089288cff049417d84f9209e0ef439286650bae4a0460985a307e61dda2e2cd53195603946874335877a209451889e085f70aa48ee8c2c813319fc17d8615024a49848bd81e511ea49dc82789dd05ee026484083351e7a331204cd04f077a185449485c5198a3d1404c49dd824a23d493b904f05f649840f2867f22f6277479e86a1198a23bc46c90c111c523d65e5867e91d733144784899a0162ec4180459d807202d219ac33511da1674475474980721a7e5bb83508cff1a7c09292610cfe0aa427c904f077a1fb417d81e50e921ece1f991588e93420427c904f077a1fb435086970c2a45ec2ea85970fc6331419ac8ef11c6236447086c9066a1d24374469f8cfe0aa4092892905f649840f284f9209e0ef43f687e30d3d1dd601c83508d3f1a8466286150b8b23a44768831113223822c5c8fb12f223a474088e085f7049439286690d160bec25b82a909f2413c1de8c0314fe397c53c44b7a32e33ac5c2826c85f704949308770824b00b413581248373051405381770852021a092c4b7037204942c589fd209e0ef417d86650cce1a1c34d889106961dd436286b904b6471c4948b4313c50bee25b89dd037204942c589fd209e0ef4392871b14fe397c0408145212a0bf41f986950b8a06b482091db05f6469c34f87b3223e))) (q (q (ReplayFast.packedGroup 6 0x1c9400d803903ea1a7a13ac01506a107d600d830f03ea0bbc74391b7103907d6187801b007218e200dc2a30b1640e474389a10552006c27e8f9d24c20ef4187806f0cce2d244948275024a447c5bb8f3d03be07d47428cc5095a238447388e911de10fc39d427592520ef43a986330c2a147c3338f4508661a341f4868b11ea45b413a458b86023ec4154801b09fa3e7493083bd061e01bc3338b491d5e162c98781251ede104c5bb87e307d212c4737910912fa3a147f7870d0b89162e1de87530c6624a430a851f1e8a10cc34588f51df209d6662858a8037099c18782a300de031c06786ff05de268474390390d5e4a5c5888273074244d417082ad04e20cbc0568305004e09d400d46ff861e033c31cc3011f620c042a182a30cce4a5c5bf8eaf1e3e3b841cf8dad112e019c7a3807302be1dc411b8f6f0d06064431c81810782176419783b908061ed2187c72514f20c3a357c1c50396005c89a92f0896f11ec38c85d4861f3fcc15484b709fa033c063847500de111c158830104ce36b4858830f0e5e24841808b7f12521a2c3578ef903d51abe41888e711d2237c47688ef0a66056c66086ae8bd320c44738e2911dd12de18084b705523e748ac8fb100de17a44b185f78cca17522f4c93309b3342c64d80e51a8512de7f980cf018e01bc22383011f62099c1548dad21620c3c25b8963250112de1808fb112421714494832389ba13644b3430f8c66304c23c82ae836f45ec16d406f9c2a01ba0d8ccb718a632fa04cc59f1e9d01be0378725036206dc15480990cca18ac0668c2d0aea1acc8724099813201bc0d881b7055200e485280cd09ea0d2c1a88f8516b6428400b83131e0222c493d41b1813201bc0d88725055239b437f862b0d664284185c0cd069506c603781b1019a01bc00180990e4a413c1a583bd103d06c604c806f0a8a151c001834a80931c94024409983621c9404c8b7f00de06dc15490a5019a13d47c28b5b049622c40e58a32836f01bc06684f8836301bc0db89fd00060c3c4f081b106460c2c8518fcb13b20dd2185c32301321c9403781b713fa0c3c066904f077a1c6c5cc830a864706dc03789fd019a413c53941b181321c9403781b713fa0c3c066904f077a1c6c5cc917b04da24a40d8911e861f09ac18741b18cce469c3f7868700fa06c2187c06f0e4a06dc4fe80cd209e02645bf800305460ef4601871b0cce24a40649193061e05c421d882516f231147f3876f16662f94225430fa09e447c185c667061506de0db809900de03345cc8a5b1e4906de135809900de033493b904f1e49026603785450a8213d40378099036e27f400141b7813201bc3158002813306dc18789e1013201bc2a2854114b62bb20dbc30f00de1c940db430f84d6026604c927722f601bc2a2854114b6151c29d85e9223e0c2e46387ee836f048c611409980de049c34585450a82296c2a386a112663a5c478406f9c2a12dc135830b013211dc03784b7055225c4494406f896e0c8c04c80cf0e4a14f415180c701c20c2c0db82a9077a4a5c18791e7180601bc97e83110e4a0ef46098b7f104a17dc3b781910e1b0314225ccc511dd0c8e04c84b70546031c070830b036e1c9415484fb0cf60ef494b830f0646304c38d8c0325fa30cc188844b0bef0ef434388250c1a24843b7444b913226840e24323813211e4185c4b704d606dc39284b705520264157830b096a19ec29e8b8f0d6e1af4360844b0e3624a425a86870fea18244908986861724a425b82a90e1a13ec217832306160e467f9868a864702642fb870d08d612dc15484fb0e4a1c1c2c8857f104a0c0459d85168617026425b82a90e1a13ec21782af0e4a17dc5bf80cf00de06dc151845b06161c6c19186870fea164441283010efe3be449083908eff18340c883910e5303144bd439183d626044e44323896e06dc39285f716fe0264154870d09f6116c067842f00de0abc151801703ca0c8c49081c91466155a191c0c70e4a2dfc18580cf08d6099c15182af05523d748ae83230d9e0d5c30387250b2228cc18082c712f601841c886e88e1b02642fb81b708f6112c55945f7813212dc15781b705521c4c29e85430a6e13ec43c85e9223e1fd42fb844b04ce17ea2fbd30f049617d684a87288bd3158c27d89d10f5a37fc6b9846d1951158633c91af1f3e36520dbc4b704d606da247d297069d06de0db8928855f0abc2b041b7896e0aa44b881b6861744541768006836f06dc04c847706150c3e392929715f61f52185c3bd0fda026423c81b6848b19e43ce41b7896e0aa404c81b7096a19ec29e8b8f0d7a1fb20dbc099096e06dc00b872505520a8c12284fb08ea10bc5bf830b24961a2c60183d318823b84003430b8e4a026425b81b7002e091423a8b7f055213ec21787ed0d423fb488a4245836e0914157c6650b4a1752122c1b701320ef425b825d0552091423787ec848b18cc2d58725077a4a5c5c180170c2a1b1c3678e4d235e123c4bd41b7896e0aa404c8863036e12d45c7867a836f12dc154809910c61c940db868b048a13ec29e842f16fe46d43b842458fc611ea0dbc4b7055202642b086330bb2218c15180c701c20b7415784fb170611ec3cb83bd019e099c97e806f0bea17a47ae830506461b1c2b186a1212a0c2c2fb8aa30112277c63a8183036e1dfc3c38fa30e1a) (ReplayFast.packedGroup 6 0x1b6c3508c2c8093074c00d806f009245ec916823103521c944f092970c661b8c31d84d8846301bc024922d22f6006c25340fb84b62242024c1d300361c94969823106060bf42198049084628440e9872504620f8c00d830306da10cc17e814525a60124788897d1eb218540ab851f0c863e741f4890311f603ec4bd43e9963a430c40c875b0af22c321b6c06f0036074c11887250606190c27e903906da00dc3338eaf0dbe395c73780b486db1c9418186671d5e09b472b918484630db412781d307c608c4350897d19a63f2a118c24f06da0f8c5bd824b03a6199c00d826d0d8a1ae4361830b234a08c42ea89210c661a5434f436d8036093c1f1806f0dbe190c37f806f06da0dbc36f826d0d8a1b0c18786a10d2a379a1f1c64303a6006c03787250cce3abc1f183031cae0fa22bec5cb0c650946125824f0e4a094475143e38036190c0e986670c1609a403782530e4a13f41f1857d05fe222c5cd46ff84d222441348e49144e1b1c05884fd12c51a7e6ef89788c1701bc305826c8c874b540e9463b84b602d40bf887e83eb092c12787251d460dcc12841d38036074c03786db150a30b20e9c01b00de074c12781f522f648b4253c25b0dc6129c27e817f1122258c05a44d984b613f498044a78dc6096c22380c7144d0fa681c910487c713f40bf84b085f346e418c82f91d0a0882185c039221d0be67f18d9516f5094643689db179e12ca0fac1d304a6209403790951e2607d43f7907b0961074e3928a7f0037074c217801a833f1c143838e8f0e261acc35e857f1eca12cc5908128825b04b409782731df60ab200dc19f00360aa412882ef819a3e741de41d3833e006c15480cd00060d2c1f1419f8036067c2a392d2833f006c154800300360c2c00d819f03a607862a0882483a7006c06682a909fa067c12986a112521fbc1c1419f8036067c1548002833f006c18582a90036074c03780cd09fa15043f68b4f1fce05c415182dd087610a41778f550d0e311477c814b05b608cc135819f124248a492e8de6833f24cc0cf41d380de006c0e981710a821c9c7f385950ab243540b8843b1eaa3114085800d225a210a0e9c01b05520a8c037872503c2419418087ef20f63f0425881d30026003412f888f125218cc1c141e183c21fbc00d82a3118d078637f81e105521fb43198697235e09ac00d80cd05523e7416e87e3041a3be449984d883c3006c15482a300de10340f082f906320dcc7f18d950c86158217cc06f05460aa400d86ff03c310348dc87ed0c6614ec36f83cd1cc20054417401b854601bc00d82ed03c21af438286b30e0e001c17b80070e0a1c1c747892907ce0e8c1d0837f0d42090a17bcfcf002a0f4a0f0c01b03c20bdc1fa887285ef006c12782f703c2006c17c82a9085e4a5c27e42f783c21a7c00d82a9054601bc13386ff05ee2c8478984a1094e128c04080830f2e0c3c51c8bdd234a0dcc6ca842f0d2a48e47ce89790e52385c31d8da885ef006c34f86ff104a006c0f0869f05ee0aa438c83e90a8614fc7ce8b770d2a25f459587290b891c3623b9158861f089c73341e18036078415488250b1207d623a84fc83c3078434f801b054601bc412871904d6174477981f483c3006c0f0834b08f220920f0c69f00360aa403780a90dfe103c3f792f7049e1a6c5a4926116ee14d41b98e851d260784494830f126638046d1806113951bfe1c189288d5f22844bb469f8d42006e135801a8cff00ec4f8458b8b42197c20e4383a23e3c541c189868a53199472f430f89ba09fa15bc7050b4e223a13fc4d3128904960d2859f111d031638285a723d9006e037801b0e4e03140928c2925b219ac50d85290d7a1acc35d92610baa0d1c06880b1117a001c280878e824b031413f801b00de049426f915920fd09fe062801b024a01bc33284df22b2175435d8f36824b006c03782a30e4e0314840866503ea17548ac866521022fdc53b91e706763c4c7da86b318f5031600d842f024a12d413f926100360aa4151806f061e0bbc5bb85910cfe07941a5872705ba0c0444c82c7126623ec0cf8921018a4a544238905128a0f3c15b8b1f12b90c3e092801b0b22006c09282ef054609fc93087270602225c3b88b77079e445479b42ef8e0a19745a7412584fe0d2c187812507420ef4121838912510496187827f24c2006c39382a905ba04941778301236a397c32e892903ca162a31cc1eb071e31222abc9930aad162e1a5893309b218e40cfcc9d1ade36cc0cf8da489b3326c6d88d6d033e368a177c30f024a09fc1a5926105520bbc7d8893309b21a7c32e8ff3125207942c5469f84fe0d2c93082ef1f620c3c49984d9003601bc0928b770e4e0aa459b86a50a6a3fcc2c282371c9a39bc0ef91091252162e2c58639871e031462488ee8b17351c0758c9c861f09fc1a5830f07c724cc1d0430f8d2e006c18783e28aaf134c4d743e38e4e397c180430f84fe24cc00d8b370a6a147c03782a90c661b7c30a834b24c20bbc7d89251255a46bc26c89290ee21374423896d12ba23bc49b897700aa0eec1f1427f803610bc00d87270a7a2dfc03792f709be0a8c154894f04fe1f5431989210d66049461981e50aad006e154830f0036286c27e8f9d077a1c94335871b0552286c27e82a300de42040fa83f30ba907d636086b50b46258c87e92868037)) (q (ReplayFast.packedGroup 6 0xed694783b48e5316c47cd4727a46613dc54546ff900e160a177d20905dd1b7e32c884e8d4f031c06780190f4a22ba0cfc19f25f9190e0b086428d3f02ac89341f58d5207d2077cd0301de0ad234cc4490a6e033428d46858c2e1fe2321c15910ad18ee15f88868c1719e42d3908281df073c077882a8c031b2480486170f5229222f7c5e51e950bbe55b865b1385092e12582ef131900066358d2f1aaa34a46a58d4317b60e0400042ef84960bba2f4c53d171e46cc3dc45539506295c1dd8a708a5314a407580e718b114a663180e919d9136650684c916e912ae23b8748894f06c49024423a406149c1e5ca3d059227ea0d8c1b118ea07cc62a42f387962a420f0cb7b03c2005c17943e98876025a1e5c3cb191e0e1c6f543cb871a0dfc648436d8656481c506849914523acc83984dd20950dae25a891d0cf50c2e86e90890a3504060808516836f0dac18581b686d737ac64783851bd90c3e0a8859118950c2e1c5837d192107460e889c0846331841188d32860736846b581f119bd0be63838ea685ef29141648a0285e716b40e94125824a2c2a177c2c310b9094e17786570cb2267204dc09b040d0946128825315ad0bbe4d5865b151d0b6e2ac84aa84a70c9c1958ab484a30ca41958a9482a305446e1424b858a0b0444240fd941a468c26a8f672406481424c8a0d01fa468c32c85310d4d03f624c80fd1419091e38287bc84630e0469a42218d861b1471884b683eb1b2c7f041e186e639e45bd80850aa5074e32e91090a0d06de64983811be1067e1e5894082e3158c0b8417389c20ccc1b183b482e303746f0416d989a223a0b5cc8d1a7a039468341259606153457840dd961e2c1c2a68af68037385400d406f91f617a2024ca39095d006e00d804901ba45ec916806f02e215043938f8516b60b4416781250e222ef4210860080df0374024801b019a01bc0b682a70d421c3c4dd81210eed01be06e804900de2e34001406f803601240b5872500920374061806f0dc6096c916917b003605cc5f380f3144e063e249829c82e7037403786e3245a096c024801b019a030c8bd8f9d09fa05cc0798a27053a4c344e9417380de037437187250092030c12d922d22f6006c0d780f3144e18cc0c7829d09421a148268b490d1e29ea06ec049003601bc06e817117323e140b986bf04da40040cf8f0082e7012406e801b024b07847c240dd8092006c03780dd019a05b4092862b0036012406e870f02e6093c7718121137505ce037804901ba1afc00d80cd02da032413687130e0e1acc38887050d7a27c47e581730242074c7e682f682e742940378777216e225c0fa416d89fa0bba06ec049003603740b5c72525a2300a07dc9590342440a06ec049003601bc06e80030c56049206ec0490036037439282fd060605b444b8bd101f63b1c35240fb81ba006c02487250606048c3f640dd8092006c03780dd01f6094c06489f10d42049427e892907061fbc2a38824824b1b6c61640fb819a012206ec049003601bc066826d12b2030c36286b90e4a092c12980dd06d6021c49a81670296311471f87ee81bb1c9439e8251185a225c34c8b9e8093006c02480dd024a03ec00d80dd009201bc60b823081f7006c06e804901f604961278ee319d63cbc0b9842f188103ee00d80dd0d7e09b438386b30e0a1af4024872700de27e40e98e8f137603ec17f89db1e3903ee81c85ee81bb0124393801b00de03748bd922d01f60c0c09286e304b638d40d4816b195a05fc22985ef0c764a0a0b5ca3725ed04960248727003603ec17e806f01ba1b8c12d922d22f6049414e818902d644ac2cf91ed016905ae06e917b00de1b8c00d825b00920494851829c824b01bc8bd86e304b648b40bf844725ee38f40c685c9035d03ee03780dd0dc6096c8bd80490e4e006c09282f302d603ec6b092f71c6a06a451b412581ba0124393801b00de0bfc168836d01f71b8c12d922d22f602d40bf829d17c6167c62680fb0aba091a06ec0490e4e006c06e83030a5204943348e5e824b0124393801b01ba0c0c91981b705fa05ac0c9903900de3f2c85592f711221b1435c86c30bde0b6c44b8373046e04920dbc0490e4e006c06e82fd060605ac0c9903900de09b40db88970d8a1ae4361825f046e17bc18592f701a200441b981259546379a06ec04901ba05ac2148ea281bb01243938221182614d417c81ad00de006c17f9233061e04945cd801b035a01bc024824f07d2034400a80dd1c924004041855f03ea0f341b98bc70d6a1fec58b84b0861f006c127806f00920fa406e872705fe2e6c2af8589230903760bf886d04be0372110c24f00920be47e5900100de006c1f4872705fe224436286b904422e6c44b886d0abe07d48c28d95162d0be6037801b0092093c39382ff2466092c13681b7112e1b1435c86c310da157c4ed830f0442461417c87fb162d0fa639384df0a7a484a1f1c4df25ee0c4495a436d8a7a2092024c01b01f20122118c6bf04da1c3c4fc89bb0d7e09b438290f306c21c3c4fc8277233e08c479082df021e0db41f185cb048602ac46981d110b90f8e35d87110d42173a1b6c23105a2092c35f826d21462c8c78042318d7e09b4359874d053239c400380d903122f8c8ba904083a7001c1dc8dad2002008a024c04903a6006c96982310eee10cc3c0423180de) (q (ReplayFast.packedGroup 6 0x2bcc88a4259888e074c1a0802f06920cec50d81f1202645ec7b381e304b2137c8a683bd10d1096681b830a848b245c4248929127213747d9421d882e43648098f67043a402426e8888843b1c2c8098f67224d07c60e98a1b0e0a1684060834103c645ec12d8e3d03e108663468e4f16b907c63738917109224a449c827d12e23eca0e9c6e700de074c43a801a83df13447a641d383c61b9c0378a1b0222030419f8f67122e23c44248907128e24a429886d50592134459f873903de1e62037c06f03a607c400d88fb05de212449c89070a661b5480486151c82182c03041f185de04447b3896f109224e448385330daa402430a8e410c3a182c49441e38c2a2efc03041d380de074c0f1801b24c2132c30d88fb128e09f426a90fe83c70444060925922b1074e037844703a6006c063834109c2033c5a384b683a704445df8615122e21243b08906833f197412240fd8a6a145a037c06f12f503b630a856080df03b407e806f033e074c0f18a6900363e644a389390e4a189c72e821900c1078e7cc88370a0a2b0c83841d38036269439286270431067e177861b1f32390447d900880df01bc07680fd00361b1412e89f305de23ec7cc9037098641c207ec0ed00de097c12e86c30d72044407e865d03a6078c1228d9509060644313864081fb04447b380ed1f3201bc12e86b90d7e19740cf91e701fa1ef4904903704b21802076c06f01da30ac00d40ed8d721afc08880c1177e1ed42e1406f80de25ea05bd009129243fa037c0ed00de003400a90b903e21c941da851f113a08745bf80b6876b3e6417788fb14d241c20f8c1f100c2006c7cc8fff0e4a18b435d8c1320fe147c19283b50dd220443e7846510a226b43e843b5886a1cda0f8c705018228c45df91590c461b92076c0c700df25ec03780ed01a200ac01c90b90036189c1da835703e108662d38d95168a20120f8c61b128e241c4a980d50f9901be4bd80ed03e208648408699076e1b3c29b87072172006c5a4865d0a222bbc03741f192f607c421144458cf236548d781911cc21832211cf9905de21244a98423099248ea211c8490a4e257a12ccf990846136483841f181da42e400d887d04d903f61228e61235d03b637280fd0e0e086422280ed24c22ddc2d886c7087e07c46888951128a12f412c41f18c361d4c0308f9914d21ba440887cf08c22b6456f902313d903b637280fd04321c1c2228a6b03e203445bb802b01da4b2c3dc40ed80363e6496584f70f8a185439b86e910221f3c44e88fb0f3a20ac342881702b638a407687ac83e31b9407e8219088a078e1698bd701c2498415581e3141a1f5c67f41e385560b4c0f18d6919aa20f489c81f10c063662222c6e501fa086485c88430035086638380cf08ce08643bf41e38932468c0f1832d1329078e24c8a29240e2dd48d1861b185d03f6372884f03c611142a480fd09ee1cdc068802b077a2ff433a40fd888a078c42782d301fa13dc39b913e888b078c42786e5019e42e4392844d134a11147cc8520889b2dfc23782338e0a4b820f1c84f0dca078c28482330036498427b80d116ee30e4015862d0f8908ce2b182d30222271c50680dd183a12b20f1c0cf21722d1c00d83410182175438887150d8e08cc2268e9103c639d477c873c909f42e4423c4350035210e9308c390cbf18b483f45098e0a197c2d0850890831e94323483f8d1a0e0a2e1c5c30b3900068cd80008b5f096c71e85af25f9011e0238e14907b238441888e317e223ba2b2c07b0ac9130e57789510986259a41dc847126e01544774839956a2bf41dd8b149057238c8f588e08c8f06345754259920a24dc4b68951128a25dc12c832d0c8d207e49f84d50f391a1634288fe8a43018457786e910221f7429088ed11ce237c47283bb103d1486975852112a9207640e8912903f238c71088e4903b242448887f91215205e420883f10761fe441c4815902a22fc29288a4902b14cc2938aa88fa31b243248b3f0fa21aac36986d508c2279a402d26103bd1ff615588148ff707247ba91c08d0b23e447e88f70d0a24023efc26d03424bf23dec9571082252c3ef89608f73259c49b88ef12a22514423896d02b630da3dace3101811eb632c865b15351ea60d2878680df018437488110ffa269447d806f0f521eb4714880520e11eb659c89648f532ab489342339ef2072c119873c8a431484295892e886f20f429385311279011e21b8046888b425c22288ee8f3b2584498893f1c6e39723c8c0a908791e1e5a38c26888b2574423852712ba25dc4238951120a111449b4781a47a23623aac53925a51cf64d083008e77185441480608e5310ac72646d7819e4bc2323c6d70882166c323467596ee498439444ad895a0aec39d44ada0f2192435884ad0ce91cee83c873d1109142639d85d4895b1f443aa875f0f221e0428484ad0f0d1e4645988b7172a2322284c7810f0e142407a8d0314011e1e5728b9515f11e065628acb205a2b4228dc51b079e42240418b870a2d10c6128843083a3074458a477f882e398c4a04771a34e0e0a3b7c1db01351cf651d8a2d095b142452143658032494c05884ac86870d94368834286cb1b2459f86e9047708ec44d881110260d9239dc7a51bb91cbe01880d0866f033c19b92fc86171b2459f86d1207a2924540910b161502de05b85350615) (ReplayFast.packedGroup 6 0x7bc21682f9022207bc1e491af03b2136492b814d20e61bac408879b05f204440f7824501de0be448b424583de0f141ba85b312521b9c31990730dd620643ad8e1f13ee28242cc82f905a604440f783c90cc2179c1ac86711be6141c90182f70a5a09120ecc2f9022207bc47883c9235e19644ba8bfb064a310c2198ee6829b0f2429c844f17d22d640a686610d2207644ad44d98e464b7a222c6d5120d0de6216801a85f3006c21681ee8587196480442458d8230620f7c5b3127207bc30e860103de0be40f780610c2a136472041ef8dce09140f7801f033a195c7ef83790586141437588110fe6170419489290c4e05e48cd82ab1a790b0e52482c311a10de600f819d0cae40dc0fa4245803e06741bc8445048a093c33481a10036189c8af8a6723520822122c6571fbe41cc1228b18888b006c933851f088a195c00f819d1fbe07d415f88d08af32c2c3fc8ada888b19e490d43798cae07bc00f819d206e23ec0fa41ef86f207bc30e90be83df1114423837902221c1433191e7115627945558a970daa1bac40887cf217e0cac0f74445908e0de400f819d022248247ef8ab9006e268a1bcc84706f218743004379908e044438287230cba0de460191e70a3e195c00f819d03ea141422286ea8a0b1b54419444590221fcc2e0832d10ed0de642381110cba1c148f388470c363d9c32f42458b3638e211dc62708890456382825b1c7a16b408a401f8182007c4b741d5a33615e200fc01f0576180c00f4119848a407a00fc01f1271045638285ae80a71334893401f86f240dc2fe823b06f2195c05581f503aa0ca408a832500de02ac8cd817904b609bc06086c90a0a402435891270d9e1b443ae84b515de2e0c223847b02321c4c02983d91c7a21bc91a8d51076231a400f8d271d7e0a1c2f680490b61045632b85fd01560de411d825b0a0a18ec80491270da22bbc0628b03022a2c2a31dc6570bfa02ac0ea832504762e0c25a91268a0b232c224c4db224d0de62fe823b00de1a041bc85330a4a2304224863b064a0ca4602917286f3195c05581d5064a0ca497b86c90a0a402432086ab0da62b9c1bc8af48d0308ec33ac53d2485193621a84228c8311245c18c05096a3ecc50b4505a5de22e211dc6570bfa02ac11d889d03aa0cb445a8ad309b638a211dc5050bfa01bc32b80ab0d92190411d86ab12be186c0ea864d065a1f6c45a8e2f15bd197e32b81d5065a251a282c6570bfa02ac0378505113a075419688b5145e2b4c26d8fb28a0b17f403786410a0a14cc292852f115114162fe865701560754804832d0a0a1b4c3688ac70a6e2b6a320c61b0cae02ac0ea832d0a0a22d45178fb3201212d436986d1158e2b6c1b4900c8c7702ac43288d517861b4c45c460b8a6607d22fec5fd057617f4301c06f0c7517f649c85fd0c3a01bc300c917120e1b544248601205625a2300c435125117f62fe8533109117f632b92e3120d075636486ad0d522fb20d9c1b303a917de26b87728b87096c7024551802a49020cdc5ab0335152638387548a6f189c3054521835237ba288cb570df50bb638387051d1e20b4003841b1eda1c3c38981530ada125411482d705da484a08ac52d02291426311906a827304e42a8413f844604fa272c4e515910e4616e91de849b2c343fc8ade80df01bc060824d05f3185472080610cf2457a126c24d019a211c8bd806f018219a439282f90722251c26a850912710e465028ad90dda2bfa126c39100dd07d60fa900880df45ec037824d0c2a018426cc5a70e4a365432e8445168a1eec17c8804849b01bc06088470a22006c0668a751f3213641778aef0dd22044290903710920b141264521937a25fc42f898b1365136606084d88a23211c288894712d21fe449c4511818225ba284c7f91cba1b545014505865a2f82265c32d0b8101be26586e7019a01ba26cd03705de2c244e188cf0bfa056c1628bfe8997030472090730182211c40f896f128e2dac49c44c98e0e11245c18f830179130e37180d908a6426225ec0d9250512de61a90690b2912b61ac8ce288df435c5c7424580620912211c4c9261108ee36486eb0476402220bc0851d850ed60e082a084c31b0435d92aa84bf111c19d914d04bd066e130819a86173e247eb42af8c464212050c0a1041909667a688c083c72dd469f8359240d074e37186c7095e0a0c00340c18dce0abc37380c104b6074c361921d1c6230ac00d87fc8183074c060801b0d1610e443a8c408183074c33680c101a6078c93090db048a2cbc90e85d70d763d12122c09b188201f40f341e383a6078c50d8983048a24e432989788183074c84086e703c616840609259064a0c2c12c90b88617030401c866d14361dbc3b542afa232491c00141d383a6033437380c90186000c43a88230f0d074e84081d284bb1c8c8f041f1a026449a0e9c25d0cbe074c8bd825d03e20cfc7b3827d128e245c42484d50d0109760e9917b03e2078c12e80c1055d09760f181f103a645ec12e82af9ece251c4788849125225e44ba86550a62134482b425d864a074c0f881e30b42096612d8947109224a44ba853109a2391c40887cf1e9a33d44af8e1912a507c60f882ae843b031c5a385f683e342040e98341005e0cec0f88a1b22f6078c10e86e3088e096425a914d04be44a412e425f86920cec434425d800e))))) (q (q (q (ReplayFast.packedGroup 6 0x99c06a81b10df2033427a86d924ba439493186871f4903568c9826b04ce006c15580010db206c437c86f703ca21ac06a81e283d735041c38c6481ab13d45bb92610956385400d923303d62d3c3348bd70fea1a1c306819117620bcc5ba920501aa32c20f5c5891049079613585992109078e27a92330956498470a801b05a634fc2c48b4f104a3fcc3349243133607940f58785060506c600d82ab090a000600d80011c2a0b4c00383b704e2078c243400184d60002083cd431a960e0463540e3a466398c1e692cb079d000600080cd1c2a006c15580e30de61be42638179000224a438e857904ce033c0638475095611ac22686c7213e0d546018687233642548d3850b170e46242b2923512de166c4bc81250c322602071d1a70036131c0bc800112520aac38e85792326427c84a8ff304ae11e43ea8c0306aa2dfc412864f1f1a3d9c8cd9037166a041c4b787f103ca1b2c4878abb01c606c447342578002006c155909f1fe6131c06380cf2326099c8d3817912521c741c1825706ea1bc43509275089a129c28580e2898f10bc2bc89290002006c15584ed234e16b43ea871d0a7a300c5bf882517ae464c0f288eb01c7131c07145ad8a7a11b63f6838281c74bcc47140019252006c15585790002428470a834b08da296c27a91a7212a0e0c3f686a10d2e038c0938123041a129a2b2c56520f5129e16984a7036d11b62bc800100360aac850834b1c2a24a423686f9234e0d2c00d82d305e6481c8d18b7509320d6419586191bf511b687283758d2e1dc2165c66908d900064948579003638543a48b7724c20dd40e482cb02f2296c27a8383107e1a843f687e300010b2e00d82ab125215e438e92330b5a16245bf861b12de0b2c4a345ad80360aac49485790e9216b49198bd716ee0dd470a919307061a8421487ed23ee43340d888f08b5b2ddc1ba8e150cd216b427a838304ae11b67a2846c8b5b1c7460185a50b12095e3348257070511b6350820c81ab0354483430398920c0c2368d5c8b4b1c7c71a4275801a09d2123c53f048d013e03880a1009d166e6a28d2118da11b46ab457980360aac332862b0e3a15e45af83550a8a13d42cd457980360aac38e85790b32006c155862b0e3a19942cdc26b16e5166623b870d0ada13d22bcc26b00360aac2bc86f920fd15e600d82ab04d615e438a86f50bad15e631585d28adb19ac719456199b2313c1c08cd68a9f098c75045078efa4b5a282cd7f080e3612222c037034a11148494209969640a410444d98b3e1b8412d862120ce1364202886f0e2a1c3c1488bad1e75136631086fc89931a8461d44ad924e25cc4a8883b12e212b218fc6dd04b60c7c0d2886e897b057460544b984b61b741e3c36d018e0f1c43741d1919a2bf441c81d101ea345a130c6b504c1113e2778eba888b1b0435d85a308890a9e31782a6888b1b8c87884bd0031110e33685a50346175217cc6e305f110ce78d81650ad9101636e871f0df9097e3838b830992097a1fec5470cd62ef20b7c16f05c10d1e19c834721e1067e313819e87a3031c36b424d8dc209321e4c6cb1fa90db612d836d063e068443742cb92a625d4165897886db096c1e2836c878f44c476c8ed70536020406f43c584b621bc06480c301e644c21bcc71d18350db6930831f863e44ac5289130863f0a6c14c921f25390a5624982948523004c006801521ea0a4427a42f984c64522175c0db028e48845b242cb8c320b2a174c3c711750b2e22084b9182900ce01992188587120c7ad83fc853f2f7c04d428d87a20a32126d00f016244c20cfd1af0906067a122c705063e46ba11dced9053907be76b829e822f0204041868281f703b408b806f02221c143738c730d223d6407d41178dce03b40378111085a24a430e82ab03de033408b85a70ac107be076806f0222151c6af41db8ac604946f040fb855603ea0ecc0cd01d905360ed92e4822f16cc1698dc706da468a037c01b01da16cc03780610e4a2dfc29d854704763902037c01b086a03b40668e5b01da0334392801b01da0de4037819d029a2dfc29d823b20e61ba440887f30d96045c0778b970cae2a5c2dd8aaa829b0de4037819d029a2b5408b40ff8a7603fc202416f8e8e0e7a0a6c24d1579045e4f28faf13d903be2bc8ab881db03bc0f782f902222b342d3842d01d903be0f782f902221c140779233022e36540e7842d1252245c0a684d70dde1e64122414da0a20bdc501919b02dd045e17c905120e61bac40882f902221c140f7814d246607a407782c3078a045c839881b0ec6203c3ca88110f360be408886350592076208bc81b0ec620443ee87cf0ed207a450189fb10e2057417482eb0fd608544fb880d234625ac07a82cb1c5a1eac7a681170a9e2ca21e2c1ef05f21b2c5248887147a29142cc89d50fba41cc8169271146a110c4068946858703bc17c81110e0a07bc0a69233131241cc3758929122e09140f782f90222206c3b1880f0f2a20443cd8705246607a431a896909ae0b0c0ecc2e705d202540ec42c390321d6c7959202848b20443b48a0313f647bc43841d9856a1f2413c414d81de0be408881ef029a365421781d91ece073c22289890dd620443cd82b5206a25fa0ecc2f91ece0be443d898f088a0b0a0a6c2f91ece03bc83986eb102205344c4903511e1053621781ee81df) (ReplayFast.packedGroup 6 0x2c406f90fb09261b8c68a8d85012200740878d1504da2f4c0c68eb9175a0c846be80591b01047e01e815701d6360c0e48505008a49f4058809102924a4c08f8cc917aa02e42498b21016200f400e847d0dc635fc5e9826d031a00dc8708bad0f9635f461881e91e86202a022c25b008902d67b9880a808b011466486b9007a055c0758d8303923614099927d0162024417487c31642464c0f580811af6345423e8d7f0a0a043c05a8a55032e0dec6188e4f1b02140c00d83ca832f34546bd8d85026235f401c9101060a0c4c159835b1b0235dc3db8503254a1d5c31a83c2826334546bd801d1b0a01644058d811ee648347bb8d77042a088c6bc8fc31b1102d66bf803d17a602d46be8c31060e0d6c097c7a70e8646aa05ac6c30d7211dc2ce40458d861ae401e815701d6360c0e48d85026649f4058809117a600c4022814f0292345412d919303d604bc05a847709c230c4494412f8a0a35fc23e8d7b00622f4c093808f032e0064182812f06b63dcc7bb8215044635e43448d88825f00a45e9837b18621ebc1fb8234811f0acc6bb404584b60ba2014c0a318ee0274664801d014e34940548d7900f62f4c075927d05d2360c94e80b108fa126c24b8d7f0a0a36140998029008a1cfc3a08f270262023c405835b1af635dc6be8305052a0664044c039003100a60518c77014e34940758d8324fa01ec94e849b1afe00a46c483870d1a361a022c089008900a605180a7025e360c0148d85039340cc93e4029814e3494099809d1992028c63b840b015235e40978d83005235f47348741165a361c1d6807b0ce23dcc0e48c310146029c03f807b24fa126c40141c9a4fa4a7423e849b039235fa097c0a3014e34940758c768053028c63b80a71a4a0c3405180a700f600a494e927c8053029c6928029026604bc6c2849719ed00a619c8d7f081202a46bc82170146027466480a71a4a022403d8bd31e461d9c7c9878d24fa0ba40148493093a03646ad818d04d22eb219cc0a3014e44ec19c849b24f90ce60518c77014e3494186c0eb1b050ba6789927c84f7446494241fd886a000a0fcc705214233c20f3c2a9214905361529279015f3eec07c40258d7600940d491bc80b7001c2468bb501f10096389870501aa0f5c0f4814d2022079c0d181f90b9607f428091a9164a0c341db83dd090e0e848cf839f04ee0f6c2048025015e016a0f3c705029a404435f86bb0d661af4336835f067e09ec1fb820d07ce3c020a6c6bb1f16035433681a904160fdc5d1412d825a0b7a06ac66d00ca05348e780b301aa0ba463983fd0d76336c89b80810b9e079c26442e98e1e108a0a6c3d50e0a108a06ac2e90b423e2c06a814d00310ba619c82e88847151c8ec885287ab108c03285470cda214c8ec862b230e3fdc669800707aa10bc73b44238a42214c317801a883306a43bd43ef96fe359438d43cf81d236521b6c2a50dba006c1e68629089e0db21e6d26f00350dfe2a584030fed0d7e2ea87110d8d05ee30a86c90c5a187c0bd8991200d0c065658aa9064e29c202cc30907b20efc3b28058846b020c7aa843c8393202c1af8dd10bca35f20e2c10f19b904fe0088017009a24a40e283cd065e1c1c35d86b30e1e1c140088015002e0edc7478f17090e0e841bf8cc704861a84346839f1b5a0f6c3098fab04e21794903813f0602395c1e041c58e0e1c140e48bb1201607142ec8271000e0e7c2068081046a40bc7d583db085e15a409f83c0879b001c1dac01b05a503d638383cd14e2000c44980f507690f36388862b2226090a1dace9f0d76467c12b8b9c874f1b6483343918b3e188436c905f1db6021411a83711f510dd60d480c085ef0a9400041f78db24014312871d00021bf20eec5412485073e36286b70769073621192f721a105ee37586d1150104066df8d7b1b8232146d5802104260e048c640d58356068c00c40098cca02ec4148bbf081a39cc00480d502021b840bd91750162437438b826b1fb20a5a0bdc66523e202ea080c829177e00ec18985a1081a040206ac40d0cca02ec2d08bbf105239cc189803b01aa0406922923e81ab035421c8665017620a45df840d1ce6002435b8101034a0e4c7a483a522ea02c425886e504d61e8a080d001031207348ba8c071b2a1c5c080916e81ab199405d8bbf034a199405d85a110522efc2068e730a1a00247b080b322e902ee7f68b8120b9002641486650b420024286870507de0e4441485a10cca160c7e2876a80130dd420688291ce62efc01d819d06260c942d087050a26152c33283a7074a459421a843904aa3e3440386ff168a07743258bef1996073c392917501d205ec00484a50175002644e80d5240a468c17b92030012468c36682f7099a07dc55f437590520fbc382837507231a44609437581022efc2d086650b060c0e0d48bc484af19941ee8ecf0ba908f637192c4805302540f9802902b208f20fac7a51d71056e440839102b629020f5c49b01c107960378110831702ac0fa40e983162162073c0e701d231ba0c5c1df031618b48798829018630e20efc1df000621620efc71d10b218ac0c581df178e43cc33e865d0d49078e0f5837f071a319a0d8c2d3000d023e0478c5e81ab14a4684400180360aac00086d901aa1aec1698007090606c437c8fa50c1e106411a91c50bc5035600d82ab0002)) (q (ReplayFast.packedGroup 6 0x4a1431587230cca2dcc87184f103571ad437e800197160002071c66504ba1c8c21784290b1a0fba01ac0c112f50026391824701c606b40d580e31682077c21a8723180e00242d0918106ee19942e880c10baa00d41a4811309f212b20d5c1df01c606ac2d086650baa00d410640e3886a013421a892903c218ac21a800901c64b7492140e38e462dfc0ef84350e46301c00485a123020ddc38286650a6a211c0f6916b16ba16e44dc85d503ea06dc886825b01c607cc145833483eb08bc2d08665060617520f9c26b052d07b634681e18cca490c2d084350b9e150429e915883bf1a8421a81df0cca16842e787050e462e4428641df8d2a2d72004c43503da06a489286650e46077c2d08705212606b40f5801b03c20b4c00485cb009a0aac169910d190a36fc6e08381125107b6332870516be16842ea924703da137c8ac41ed8b42491c33285d50ba21c145af868d043214d488e82da83d718ac87141df95c2301a0e4d19b1aa506e60dc8d1283332c6c4a88359124d065e0fd835082ef2934587815d11ad05c688682f282c7058c605414f864a1cea04cc09924f225ea0a4c1651e361cc204cc1a501320a9428884d9063d02660a4826b0cca069404c802d01f2479c27d81710ed62e0a04cc09922c905260a48b8d029e19ec29e8e1502ee09ac07c92c682ef2e3425a814f0cf614f470a8665210211bc58d91a701eb1c8c3328b7f258e097482c80f507460ee41ac8a9c829312d430a81490cca053c33d911302ee031c135916882ef19940bac0f923cd053e0dd916504d602620a4c6dd0e01051e30d843708ae15645ee4143947212a20a0c48f204d04e63fd8028809f00b402741319e7608b464a803b0fb104be1ca8c948257018497741218a7e150400f411f818217c44bd410f9d1212c2074c01325fd02d68d68dc68127130c7b6808123e5023e20f90ee81170fec3f78b5f00d101de5a7871b0e3a13ca038c6251d5901661f9843d0a7a0d2a02bc42f003d0116207839b1d0500fe0878058807b1c745f3402980522f4c01e8d2500e231dc02b8d830bb6050c61a90390dc601dc01f817d1d763e742238daf25aa1e8201fc029007a34940388c7700ae176c0a18d83016240e45828d1500ee30d43718045199200740458bd30b0e164c6c28d9b007e043472f808f10de09a48918f211af2438416a8bc11b1235f410b805908fe36046bf83eb1cc1023e2c6858725ee111c1fa84a9258e17a203bc03d1a4a01c463b80570bb602c40a18b0500ee35e401e8d2500e231dc02b85db0286024c2128029011e2edc6bb82110b0e36142b78c3508fa40e40228cc901162f4c68a8d9b027236047328728811f00f469280930b0e3614215856f00ee35e40388c7700ae176c61a847d20720114664808b1af643b461e8215011d024e01e8d2500e231dc02b85db028640e40589123007a34940388c7700ae00a42ed814302ee046c68a8123021a05f461a90390dc60114664801d01162f4c167828f05ea3c2c83a8d811cae361427280591afa0fd453585cd10dd01de01e8d2500e231dc02b85db028600a403b842b084a1cc4790803d1a4a161c6c2856f00e231dc02b85db186a11f481c80451992022c6bd90ed187a086c047cb1101fa398468a81391b0101de01e8d2500e231dc02b85db207202c40a18b012245015e0228cc900e231dc045803d1a4a00a42c8805702ee01dc0958145028636146bd8cf7011e0dec1cc83a51afe14146be8489060e0d6c7b98f77044608546c486951af1023e01e8d250b22023c02bc093021a0114664807118ee0074045803d1a4a02d434686a11b1235e410b80e900ae1d143a5879304820b747d6884d025647f46c240e983d207b40f98d7703be356a05ac093007a34942c8807118ee2f4c6c380b5071a0e1c6be8d7f1966151c333847701c30d5427e40b58126043401e8d250b220114664807118ee007404580e101d202d465940e99b0e18340dc892281c30114664807118ee0074045803d1a4a104c3d080b5a3560f5c4334093808a33240388c77003a00f4692802906f60eb41cc83a5084e024c34a8bd11af235ec10a918d03d207b40f98d7701d2356a049cd7d1afe361c1bd8045199201c463b8d89025e0d72038c03d1f7e3492022c03d1a4a048401e8d25005201c463b809302ee16442ed91b508560112049c07118ee2cbc6be803d1a4a2f4c0958141028e051468a8d851af608048da8d7907ae0fb404982151b020c242018b53077d023e00d8178808b006c107403f803605d201ec029007a3cfc63b403d82ae00f4075927d1b0602c4022803f093607ac06f824d010623ca01fc045007a055c0758d830392361493e8505023e02d4047817f08ee35f46188021029e35ec68a8133012209b401f901510da2f1c66481e90436043c537403f804204cc0488d79042a00fa047c14f010214146c28133016202445e9810d04da033409880e1092612740fa808e81c3038427b86dd053104c60868d7b02ae15bc2a08b5b0252405c6bc82e30751023e01e8c311afa35ec68a85051afe02c45e9847d092612740988cc90062023c119920e816b047c01e815701d6360c0e48505008a3614099927d016202445e982e901be1b8c23e849321f605246648031168e35fc5e9826d031a3adc3e581ff175a35dc6bc8d7d186202d462f414997a6) (q (ReplayFast.packedGroup 6 0x3c607c9282812703ac06c86e3043a45f41cb800d0026057c22980f713d602cc131801525fa45ec08f817901e20b7c2a79195012508761d280eb801a004c075822109561c3410e823584d6265a110c0eb0aa21b8c06c917d04d600b411640eb802a0884063877481cf171407380ea845b114c13182f901f2181a110c00d009a114c06c8263002a1b8c1108f0905f203e4944921484430034026845301b2098c00a80130dc64bf474c822122fa0d942a8841b1286178c01282ed222908861528001056108761a385c900b9085e87d874c81770da405d862301d206ac61c415f86ce45f47e484ae81d731740758cee80d30aa410b406780ce057c034421b8b962f0210cce150779085e39087030c62006a108cf391ef20bf2107c0ed0931080635e91b7171d04fe09f913483ff193457741fd835209b20fac2bb256507ce3218835109507c61a58933190d01b6802806c83db195c297832d08c507ae05586ea83c7068410641e18e0e3c1c73d41df80360aa460f412f89a23e42030c665208204bc03041cd82f2466c0e2c1e300b506ee00d82a706d906de1498444835b111c0c686a681d300340744145828a0baa0bac52502e906ae2d5903a831f1b045534047816212da015c02b008d0126228804882f7096c6fb41758ca6427208bc36b1f39044e134822082230dec2ab40bb8a120aba030c6210cca02ec8208061067604c2082c717227a4c3a07ac6dd04b60a9475e9279078a385406480f301f203960c787ca817718948408cd30721026633792c30e5e083204bc2a50dba096c01780f924b501b638e86250cba19e48fd91f90d4901861c88ef280b735346a3838118dd015606380cf0f5206ea020c3d7003d00fe39292f48043033400f400986821cea000c66504ba10bc0308009000200fc06084350c2a015401080410352228c53181f08083006c0d4885a8043025c0308001085e00fc06080550c3e185421a8009003606a47b380210e120d0a010c009086a015401f80c100c2006c08881ad00420d5c02d80411f2a0342020c42f001200fc21a801b018206a400080610c2a187c04b8f6702f60104364802121b21bbc036881120e20d648eb8655133d025e000803f0182172c21a81cc80db00fc000861f0c2a10bc804865315710186000862b0225010602a80010c56044c45a80010c56044c217803f00aa187c30a843500821d4440c88d1257a391a020c041114e0c9c44a4041a57a096201fc001006b18ac4bd4021804210d4000861f00aa18ac4be811316ed008602a80010c5601b421a805b085e00d400485b30e4601842ca845b0d1a1a842a080990182172c53380bb012e2d3401084dd0082041c6fc8ce31c1600fc0728d1b020a3432010c09701ea37e46718e0b1a96383c6da802106120f64099837f0662359a07ac4d514c629741dd8a4e817732846518c9718a2137426a83d9149d026604c8ca11946027e13f855281331abc04bcd4901d6381a030c06d074602ea02ac0550cca01842ea86bb23cd01860d6806100da1994135817480c3087402ac72300b600d429e80010c3e10d403091a70c561854036842f0b96030407a8b1a8003016c01a872300aa000429e84ed0b29000602a8b8b0cca026404b8435085e027c1a6813f00aa438c21a800101761e8a04cc05521c610d439181aa812f015487184350cca1c8c0d585ce80c314f426f859480ab10bc02a80c100da0024030843500060dd431e8099035a00d41358096817719945a74097803601847b380bb111a025a05dc89509ba186c4228aa48133090c8f44055886a000c00d805b085e00d400486650e46015429e8a3f0b2a2f5c26f809905560b4c506883b19a9015640a801b0832092c4e38055096a045c05d8acb06022dba05dc945138e092c666405581762f5c0db81c503be015452b84d31529077e56584d314e1071644984d31165015613f8999150628540ac8055077632f20dbc9c70496205408b81b714e22a0c52b8a1502b2353a0dbc9c7128a06dc6668aa8836f1b34193902507ca26da08bc815112622fc452908d1165038e35d8c12813f44bc2e840979a32071469e406d876210d41f48ecf20fd016e036805b085e00248488153000e187c08b86650e46077c0f0405b80b60b92036c05b05ca025c21780092122054c003803500da45e40f6409780da002433287230d4a46fc08b406d80da025c2bf8484812f01b4315884700b60024332872308660b9408b86a480db25ec2bd842f00b60024848866500da0b940a98007166d01b63328723085e01b402d90b508661a9421487ff07dd01b6391842f00124244373811300b642d403680c10c5a025c071405b885e0024848855d0cca1c8c21a843b0af6016c34686a1036e161202dc66500b61aec2c2405b887610bc04f81eb086a000c0368009212219942e8809700b6161204fc43b03d615742af857103fa10bc33287230af6027a0f0c6a50af61fb20efc1df03c107b62bd87231a3e3c6a0f0c57b1049077e2178009212217cc00341b78cca1a9431586bb136a001c001825702a6123404f8bd681c7016c609409f87de2edc8bf4035885e199407181b7006a18b404f81df00b6397a0efc0090cca097422d41b7836e00d40fe8a6681c70024332842f017619943918e5f01c60b5441686a4836f18ac87184350b2200047464035806a) (ReplayFast.packedGroup 6 0x2a5c55c84cd1fd62044407881910361e543ad87630f360aec1648279056a058c0d982e680a714dc0f2404981f62ac2020c04900822122024c0cd012207a44a686e7012201d40f4805301da079402486791b2a0f3c0c890b90d72067c5a1409180de07a42d9917b05460674851825b00ea19640f480531fbe09347b8407580ea0af4029408f8a6e2922029c0ab13ea19644a3805312d101d60f486e700de03b40f280490cf236541e790b9032203244f4404980de03ec024907313ea19642d980b6809316cc16080490c2e2072024c5b3148228ac51089150ff1010608680ed0cb20b140558041089225a2020c52d12d1009e020819d12de03b432b80ab0092009c162860a804f25bc4658041033a195c076852b004d01264b7885f01da195c020819d0a66009e7b3818a803b0334013800b003a40e40248477012201d42584049803a033497b8178803b002c1558027003a023c8228049001606c45574049819a002c024408f803a033400592f70091007604780cd004e002c00e809314fa03b45434093804e411497b840d087a028c07586690462078c18c92fc81230c44821401d9a6e023c65c8ba9019a009c00581e9003a34d41f187ef0152431405186691a5a08346988c61042a00dc6618d3307b208fc55b8d3d01da1fb452b8a2308ea0e2c875401d9a6e023c65c80cd004e002c0f48093012200747de8c6081272ea45574091a12a208416c8d311c2a0d5c630809108f234cc11883d914fa03b452b4091975220943f68d2d1a7a08541c3918c811f03347f9404982ee03b44614027819a009c270800b088e0e4c59785c3009209b4063882f0db61a2c15540498342246c013c4e1001607a497b8f7d25422e0c53a8717004e09a4047809100920aac6dc87fb0fbe0d8c04982d30202083c50640938f8e04dc08740919efa023c013871704d633ec0538506811f009c74a81a10d4205cc97e404984d63082013c0270db62cf2013c00b004e0aac27080cf02f609b2013c24f1efa1c648a8400b888e045412d81a30016012440684e1004e0ccc047870707a6001c04986e31db21a4c371809081271b8c07b809181b23eec0d6408f8016045412d81a30092009c3718447031a138442080f701b22eb2013c4e10dc6111c97b8f7d17061c4c01b818d011e009c323408f89c2111c07b8ba72455016e04880951905012606680490016068c078825b022a1b8c223801b011e210497b805b02f2248431983b2811f2484319802d0485016e135800a8093012412d83d0809308d4005c0cd001645ec270880d04b60454223804908f646cc199886f011e024c02d408f8dc61c443838119013641640eb800705ae0a0c4f5405b822a20340d1825b0dc6111c71e866902bd0126005880d022a1b8c22387190e26047a013c0491caa050a005c669019e1b8c223800b004e016c75f92fc80b7009c97e805b04b6002c71e802700c716ac4be405b80c61b8c12d82a1001638f48b18027088e12bc680847502a61c6c17892fd17be40a48cc402784b6002c71e80630142032c97b81a301e2045437185a9063a01246808475004e458c15082f1011e03348cd8179124218cc6ac8d231a8e34ac02d87891a99009e005825b1c7a16a400b87e08017018c05080cb25ee0454137844708fa1c4c17083a1055a11ec013813d002e0c1480f8fdb04e6035c05687590016060c0c2832f20360d8209ec707088e074c09e8e7d000e10447b6413d855a03e438386e3088e12cc8e483c11d1e04f4003807305023c041cf41d3855a03e438386e304de11f42ec81d309663a3c00382811f420cbc780827303060e7c10981bc83a71c1c35d86e3092a39f400382811ede184a065c1a304b61b8c2238477095e446c188841b1f6a0d3c049870705da44d4103822f1eda054c2104093888e38f485680cb0125018e0d1825b022a1b8c22380d900c611dc01c80a1035a1e941a7801917be4b94597820a835b1c1c10e831320ed018e0d180f1022a111c0d680cd03a61c1c389847b0936088400780630231088635d80a101f2090c143805f1241074e06681ad25ee04543718447023e150c3cb849b254e074c050801b039a24a208fc11f0231087607c8eff000d06b606680cf0359074e2a18062835b4bdc06c81a301e2096c050801b0c6605e4978919b05bd068e12d81a31ebe38f20d1c6bb0e263e248f2914303461c4c8f286bb1f12045423e81ad000e0a04141802504de01341568a99065e3c047d091b5073e09cc0968f47042602b47ab807307fe43ba0d6c0250e0e19b408a81a91da1068e0d184df0e26479435d8f89004a1c1c078811508fa176402681ad20b241020d6c0f904de001c1dc82830502008c156832f073e084c1588fa1088609cc28081bd030e0d820d1c71323ca1aec7c480250e0e096c08a844708f60cec82c8007035a012c0e9828305020dbc88d82ed1eda054c7978ff31ca20c2c0eb81a320d906b60038447035a012e07c8ed5009506b600386bb03a60a0c76440f181e2096c27186e3029a06b493c40f188f203c20afc5b10c8e047e007829e81e3138c83087171d7903ae11888210be9028676680a10095024e07580d90dc608748be809308a60e5c00980f704c6005497e80f1023e10bc1a9409381d60364371821d22fa0e5c22980f704c6024c078c26b01e1024e049917b2335)))) (q (q (ReplayFast.packedGroup 6 0x25f470a847d00460034033807300f600c40e191cb094203648908f830bf600642d3823901a6142a03dc25b093612442ff91ca80e7096c2f585f90942472a018c07b081e00c421e8667012500c604987f525ee02b44be807b0036103c70a847d004600340338073054a3dac12d87150e32021c06d855f257e472c9768e6f0b2a073c302816d1e3205a44028bb30e6a00c4055808b071e0e2426989cd15b900c668e826b006202da049c07b081e021c05687f512fa006c2078e1508fa008c006825b01b6472c0e085ff0c0e43d470c888f093e006c0648a0b196901ce207825b010e036c8e581c10bfe223c0d38031017d019e00d869b001a02b4207897d1c2a1fd423e802300f60a947b5825b00ce26fc0a48f1b0386410435086a3104a460c8e5851f143e128c24d856b0ef201cc8f38b5f085e1d4c4d2808b04d604840e88251013e024a045c0d71a3901ce70a82a5003610f40be88091c7e3e740458d1c80cf006c00680ad081e25f470a87f508fa008c03d825b00ce448487a8e19093e12840e78019239606d42f080731049022e05581771a860e3463540738192042406981550b1a2772033c97d0fea103c12d85ff2396036c2b8400d803602b4207897d1c2a1fd423e8023054a3dac1408283001a2bcc350869b0d2a17cc00590cf1cde2d3c0c7400d80f6103c00d80ad12fa38543fa847d0046096c033800d0116052c05380a900e6004c2d58e19021502a600d86690411029e207807b011619dc006897d033602cc00c408b815a01ec033801b12fa022c135910303362d2c84785470a824252045c0ad04d602b403d8067081e006c4be8e150fea11f4011825b01160f44053408b80f6103c00d80ad00ce02fc141897d1c2a1fd423e8023054a096c1e8926101510036056807b00ce103c00d828312fa38543fa847d00460a9412d800f001a032404583d1014e02a405fc669041902a61638e9d259202a405588ee81534b24088883111de0ae446d40a7854a096c00d84b5092213f405f8147169e08143278f670d3e25ea045c26b01590036006800f0296440c0814073911e167c0d74067881e006c4be8e150fea11f4011825b00e6022c018826b2206223c05f80668117103c00d897d1c2a1fd423e8023001e33e47a2808a80e700c404583fb07f21842011c5d906ae09bc38285e3090e078489a802315320cbc141839f055a084c0538273026a06f40398181030e3b141b040a7823a1efc096807280f73854207809d015201ec6d6913480f725f43fa80ad054a3dac12d80a70026003422980d9056e01142fd8453015201ec03e80c70166256c21d930f1fc613f45f49098814f25f43fa825b0036029c00c90ad09421f9c0e740a7815a09ac05340d7815625ea053c0a700f601f44be87f5015a0a9412d801b01920f44820895b0876007c27e81771f3a09446a140cb91d602de31c8110815b02b44be87f51c2a03e4116825b038217fc00c91ed019232b2056cf6b12fa1fd470a80f9045a096c80784a11d7209b2051ca470f0628ba050d07d0cca3e3c8d482490d49026e15481e7027102566f285df1ba9024e0498a6514ae285454185bf1331024e2698111152a2b74516901d0e9e0f82048c0dd0ac6451a03ad02f1fda115407e403f81221acc35b80531636436405580cd007e18cc03a923323ce2abc29e90ab17ae193c32e91071f96373c66e90090a360f7c1d5403f819a02440298b1b086a00fc04a842d0125025621a80cd02f21acc055809502b61a7469e40958cd205e460187bb08ea158c09281db1a76136c5dc403f886a03340298b1b05ba2c4c01f8b0a8127009c55c409184b60f1a047c0150fbe48f203ac63320de1172029c4b90e3a3af436e83791c2a03e4926825b10de00dc03a86c104c21f2c029817f0a8e4762029c6dd0e3a3af41bc8e1501f221bc029807584b6085c14a823a80a721bc01b86dd06f2385407c924d182e0db412d86c104c21f2c05880db02fe19a48ec8127104208240f7403f91a215bc07680ab007e03bc56d8a49159e1bbc40887cf0a922314581403f81da136c15f80ab1c52194432b8a49157200fc58c404981da033407d8053156203ec0298ad30092294c4fa86571252187409740538092014c03a804901f6296402989f5065618742668ef70ddd014e07d892b00a60124494405380a627d415d85f680a727d402480fb03ca01bc37384bf00a6023c50c89cf0cae0cf436a8bfb1d6228ac408876d17ea0f82047c0fb00de289403ac7f90c3a24a2029c04900de1b9c25f89f501f628744308ad31426195c30e8f908093014c0ec804901f601bc512806f00ea28ba024c06f00922434029c0ed019a012407d8053011e0a344968f2d10221f3c07d89f50d920aec33985b719ea24aa047c61713ea1b2432b808f00ea2b4c9368811057619ca047c93b0cae27d40f286c9065a0aec3588f510ebe0e7426682b525722ba203ac6d308be12ec5a8405380920aec4fa80fb0d923e6437588110f9e014c146912713ca2a5c54f8cf5088216d2029c657201101260f2804900a60764047853700e9023e32b81e500823fac7f48fdf1022206c196819d0f361d8c4d889ed0cc63fd203ac1d901f616cc72080ee80a703b4066804903ca01bc5228a2f0ff2185c047404980de03ec51280ed019a01240f2863501f60104029907313ca) (ReplayFast.packedGroup 6 0x6e497b824d007d003e016886e800f003c006802f00221b840038013050e187c75240138b3e1b8412d80f91286096c3d2847117421672003c0110dc200bc007825b000e03e401c80b124b611c48564007801a003c008825b0dc20a0c14380070f4a005c0098774802f199c8214013801a003c00880130dc20a0c14380070d3a11e438d40078d7646dc3c5800680270044370802f001a096c0d5801301f2005a009c011001a003c143805f062e31c4008800d001e0a1c306805f062e1aec01d81ab0dc200bc12d86950d22004c00c863f0f5e4bf4065403b8dc200bc12d82a5012e39ac07c84690a1e1b1a012ca4d02b2235a008c01b004a00442e5862b0085009601c802f001e003412d8b8b004a2484121803b019a20041a586e305161c9a01dc02f048600340078b8b004a096c255874908f200ec391842f008e1f543718016807700340078b8b004a12ac12d803b0dc60a2c4c2403b803605e43a48471005e12ac12187a50d8e410c1f389411caa3f0433d81c8804b02c401c800100060ac40688471068a425406f86e30952104412f8568802700ec0a040118c660a9438e80970c6e12e2007c01b001e0a940088013004a18cc021c0c10002000c0bb801b02f200bc16f87ed08f21eca012c0130022003c006825b0dc2009402191cb0382187c00b902107e2001a00bc7a5002d010e370825b0502187c021868d0c25010e35d85ab062e005a012c6e100260044007800d04b6006c01c8025019a030c02181651eba187c34788010c260a048db4043801a003c0088013004a030c12d80cd00721b8401780432102496a021c25b0d7a05bc02191ca804b00bc012804b21021d22025c0390dc2096c063847100860a840b790ac80871b8412d81c11c7617b478b878f0d8d009601c86e104b6006c0b2861f0d1e1d2406384711eba42b43098f31236d008e0bb81f30082230a00cc7a5237e005e97e925a8027003400981ab0022003c12d8017237e00e400c8749018e11c459790212159006601c91bf03561b8412d80cd01864974400834b1e2e017c0038f310131005e00986e10022003c017800d04b6005c06680c92266497418987a500be001c798816e802f00e4006801303560044017825b0036420400a84ab0e920cdc0638471137e411488a90ac802b070c46e4013802611dc0098011001e0a94017800d181e13f40188243054a13e437184fd04b600e492984b30b02496c2b690e88027004400782a5005e003412d801b00260a141408015181e005c82783bd003203045df92810b8e2e043609119007243a44468a0b1662039c0188090803300bc1de925a802f00e494c4015802a3b4c00b4015819a00e40638b47062e1aec00a4017819a2cbc01784671c9e2a6418a86c680270034008800f054a096c1378013054208f435986b5002e00bc00c904f0046440c18992811242364c6fa8e0d1956343c6ba8e17043e010c09d8f3508023bf2011c7491106456200cc0cd165e00bc00d876b066e248400f80e7141619a42564017802e012c0669281002b00bc00d892120860fd450580e68027003c12d82890026071c00b8195009611c423386c71c9e001a009c5b9001e0a2401c800d00220a9412d8085044e06fc8db92990f4a440c97e8b2f0eea413c95d80c108950046135800f805e096c07c800f0dc2403c0e0826d242e004c0088275043617241d384050521004e0e086e1005e03e4006825b242e004413a821b036e413c27c8a6d1bc5004612d80bd011d003e017800d04b6006c009829b0e9a0a5c36e91dd007615f476b818900fa021400880f3001e005488188270031004e017801b0026008c319857d0006000478187c10562315a011c25b0045004e12d801300471b7414e8ed924f1004e12d826d04b63b6414e86e3005e003400d87e7082e004400981a5001e005488187c10033315c23b84f88027006c490867f02d603343e04011805e03e40fe86691242016438d8dd7191a0e146f1858f09f5003e0fd800108790036006800f00220064188802f00263dac12d803913ad006618887f506223dac12d801b0032021420b836f23e50066188802f002643d41b9859f0099004e7b5825b00361c1407c81e10542105c1b9837108fa008a008c00d002202c400c4011801a003c06c83110111003e006831100c6004c01783111ed6096c008800f0032128424d81ad0d8d0066786808301bd003e0088013001e0c4412d801b003211dc5d283511c8a21bc15284f91c32124474781e1000e3c041cf802521ed0066188825b00ba0064066801b208e209c0bc837306e2292c100864480330044009800f06223dac00d8ba506a2391403380990622004c00783511c8a2e94335804b0022498479e8123058625f41b7819b1df20062033c86f0cd6096c79080a5054249840df81e1024603546cb405d801e0c447b5825b18ae2df415286c708e2498400183508023003c188825b0e0a01741b98371018a004202ec07f010610542c5841d0cc21f52026c0c704e9012e009800f032e2e92008d22306a1003612d800d002e0054008831906360c74025800700b9012e006831d0636004400a801704b60134033804b00bb017485691a680cf0c6c18c8011002a005c12d8285050228e41198f010a0209ac3c740318002248200cc373226a01ca006c0ad1ed6096c00d840f0fea)) (q (ReplayFast.packedGroup 6 0x1fcc0558ef5033a45ea009c51512bd004600980110ade16cc0138003085a24e2009c041019a011c017894d0d92004c4fa891f0ce5004e01b86670082033401c894d004609744af8013136100de02080cd005e253401b404180860102023c1dd009600bc4a680cd008200de2d986c905de00dc339402f9022001c01c40238ca219642a092431391004600880ed129a000c027842d09d6007c0ce802f2412001c40887f301561b242e083251706008c4af402f800610b42d980470cae00ba023c6c9129a03b40558007102620443f9804f000610b400f819d0b82011c453404f909203b40038811009e01448e98531128d014607680510a6226c2028c003000e20444a685b30d9219cc21582ee809f28bc298898f000e4954408404d8092001c40887f30156007c8a787b0809710b40014047864a0ca48ad89291ef6257a021c4350005004e29180128077195c26540398092150492181e4806f26a429789b0800b0c9c4944003800a000a01acfbd02a1005629c895e8007000c4b78015009100ce8868c4a806337a416782d104aa0012017c6df113d00b602a8004804b05840fa40038036000a011c5270ce5000e00c800112520c8c48b80050002006400189691092241c0ae8ae28033006438e862b0002199417d81df0d6a00bc2e74019802e1c743158665004a008c00c8f1b00022eec0b2871d0c5619948db803116e600b47a0879080630004315871d005f0694135876b0e060e942ba402d8c5619941d285d6804718ac332871d00462dcc135870280470004011802d005e0e9423b84f4805f1c74315866501c6173a016c6650e3a008c31586a5002e104c27483cd05a604fc60940238cca18ac38e86a5002e0ebc000802309d20f3427186db0aea00b409883f31e7500b638984130002199401683f3020a3a645d28265177d00b649486650b9e20a42d190ef12fa05c2011c62b0e3a199401183a5004b175c2e786b523e9008e00b8023075e18ac00084f5019a469c00d892908e60732011c0610909006600c866d16ce1c7400c866d0b4202840d4827b24e62cbc5f540198352030401a4017971618c40024015800a079432e8705000a2d7c0764013800e20443648672801f03344534007800e003621a8004800f02ac3778aef03d61b4405586ef000e136c585400781561bbc25a800701760012003c00d001602ac37784b503d61b4400984d7000e003c4e280411625004e5848011808226f2007c4470c4e0da407b801501b60952006c0ab1cb61bba003c00714f900160028928800f01044cd4005801a001c00782a5002215bc00280131c2a09ac2bf8b4f0b22162434d8017006248cc00087ed0d0e19a40e28a9302662a842058019004a24cc01192f7019a329400f8198804b36cc6b78dfb0bde3632011c933070203345eb8db71ae2364467282131dd1006602d826f050e0a0417981330816088c24090490e560b342aa82e319f9005e370801100261624002800f169e15fc152800d0fda1a1c0d5860d0c120a1c2d48c4d25fa13e2009ce15002e004c003800d07060014008800f054a09ac34b8b5f0d42479c00f8ff3128a02fc269883b19c1005e21780108027001c0068383000a004400782a504d610bc00087ed0d2e479c0908430800b001c0068e1507460e84002837d07790016008800f054a001c006801b074215fc2c882df000a13e413580cd00ae0092002c3a30782101c35987050d7a432c7ca84b31d960874141828704e63d9403a827104ee0f5c002808c8023003c152801b0026005c27d84fd019a002c0bc826b1c2a004416f4017800e003c15280130e26045c10c4013801e09ac009800f054a001c00680171f3a006470a8383004600b42a3846c805b1a8400187ed0d2e10c43f18e97041a23ba011c013000e003400780191c2a0e0c30a82a50036096c064802d01d2005c7ce89f5018218cc41f86a10fda1a5c908924f0fc6151c15b843f041a008a00cc00f054a005c7ce8013000e003400d8179005e05dc008801f0cde013c00c402f800e003470a8106805b003c15280171f3a004c003800d1c2a0064016853b08d900b60068007001e0a9400980171f3a385400c8003001a001c00782a50026005c7ce8e150032006c06180c9070618544fa86330d421fb434b87e30a8e0834927843f08b2091426280238dde20443e7846104a62b0455240198706006c0bc810702ee0044165801e802f004c00782a5000e003400d8b83019a05e470a8383002e19ec08381771dd6007a00bc6e3088e12bc72a84a88027003c1528007001a006c27d84fd019a002c0bc826b1c2a11d400887ed038900460bb80c10045003e003800d0036003c07c8335002208c42c88fad1cee01e43d081450cce03340918076802321bc01b8007001a003c19a80f9002e15843f18019002200cc06684f5036e004a008c86f001e03e4003800d066a005c2b0802d00ca0042016c0370fc6006404e8ffb00d6033410180e08033163c5a787e5175d005e00b8001000e003c00680f9066a005c008805102ae1504094858f019a006405c84f901ea16940f8401990de00dc003800d001e0cd407c8f550025005e00880cd000e0034007833509fa2e34038805280271b8c12d80f301c9004600d919b10de001c006800f066a03e42c78589169e00dc12d80010d0e1fb4601889101e6) (q (ReplayFast.packedGroup 6 0x2124003800312d2009c4b786571272007400a84cf128d000600080070a8e24e40028657005d001600880070a8a251c00189690d9a147c0028916800f0004003802e801300440018969109214b40bc891702c2005c48382d3221a2eac0fa40078022245c001896902c2005c48386cb000e24e400e89f5003207d2003c6cb0cae004448b800312d214ac002c017004a241a001c0010022009c4b78003003624e4004800d086a001c17b83b5001644344a3834b004637b2001c001003624e427384f109da254c4a3852f000a4b343e9872d000600bc000801300da25d2001c00109ce254c2768947088213c425a801b127225e4007896f17e6000c0fb8974801f0044000801b127225e427689470a5e139c4a984f1000a4b343e987330ea21b3438f8917203a05d4478848b001e347a00dc42b0a7e199c008800d221a0ed400d401d80020024005842d05ed006e000802b04e22db200cc0010cb21944478801912f1005e00b800080331c148ec4013800648ba008c001055200260008017000201c44ba8011003a17640e5802900120ed400c91a70026459a00cc001003a00442ec81cb005200241da801f22ce00f424d871d003237242ee8dc70016385407c801b1cb21a5c6df8933006638fc03c401f8002002c01a871d0d1a15d2009c01d0d1a02d2004c0010be2000480c80110bb2072c00480130041002600885d90396007400f80010bb2002200fc001084e10e434a8bd1003d00263188009016900861d681b8802717640044011800200b41da8237032608a4010803500620f340f38777006e26844ba80010022079c1e68039185a06e435b919d002500e600083ad00d100b60008085010200d438e802d164e3aa2010c021006a00e401d40218002241c0408085006a008401f8ea90e420f342ad879f1a0900fe000801d1b8a08a400f403980020f34018c0351d520204169802d803a3ef4016401f8eee0b4a00ec001006a00fc1e681e70e420b1c17f8157008200741db82fd014a00e400f8031008e010c8ce80450135011e57887e913fd0116760868f0129010e8298a028063000401a803f079a1c8416382ff05fa029400e8039003e01042ad81e7042200ec507401f800200c401f87210022006c03482c705fe046c00f86b7075a30b2018c001007e006c0188068803b000401f801b00d20074018c02709de49841d682fb1d56278401f401d803a00c4008401d800200fc39082c705fe2c44000803f006a010c1e68037003a00c6000803f003601a41d68001008a00fc1e68035008600dc39082c705fa08ac11280410ab6079c1088c2d03721ad4018851d141e36745034045800200fc1e681e7001201a2021c001007e1c8416382ff02ce095400d40418376000201fc001002e443201ac035108e00348864035908e0034169800d0002305c8c9803509e23854187403b92a615344b44039979a00de0408eb480633d4c578402d9e26312a005c00109c6002c36d8a61005a10b401880cf1986418438b839b254500b684d84e300161b6c5308447006e0c440168566806f138c034800b21361b6c5308b7b0362111c83087170c6e4a8c1338a39008900c62b986db09c601a40058447019e031c5308031168e044c363402d81063c4c8a5400b805a111c00586e3019e00040a687cb24f100c63828fe3036100be00c896e804f0064000402389a624a2010c4ff0ad1007e28b895e803b14644af40118a76257a007c53512bd002620788f2800f0ca44944001800225ea001c619125100060078007000215bc0018375019a10b400488fb206e23c449c865b0891001e003896f003a21241ba892506ea00042b789f5128e23c426680110caa196c4bc81f91271007615f800712de00044a384cd0ade27d4008800306ea10b413e4011a24e053c7a84001800e25a4000896e801f25bc003c0110096008c003801d003e068443140078046076400786570046012c00885b30156001c00588110fe6096c066801f033a16f45cb8597004e008401f402780460334025826b003d008637080af0d8d00760668022801f008c06680ed0096004400780311449003e15d82dd0096008c2d986e7002200740078021157a2a7c328812b019a0132010c04b004616cc373801105ba00740ff800309d62abc01583bc801f008c33a82dd0096008c2d986e700220074024800710321d6c010854b153e2ac42608577001d008601381a10041009e00388190eb60b7454f8ab1019e13040b087eb12be03fc81b81d48047004401181e5009203b43828f548047001c40986c9004600bc01380370cae010c4fa88770c9100de013804b152d009e01780270156001c40887f3033a008c025803b0006001c51288a7006e10d4558403790321d6c26684bc805f009c00880ab000e20443f9819d1dea008c40c875b009600bc01d8a25157a1c1426a8f5513ea3ff4558402f804628bc15d80ab000e20443f98027033a3bd40258011152e2b7c1e487051eaa2b4a013c0030096007c011800710221f3c40980ab0d92096c06480c3086a27d401381ed23d6376c2308465087e16cc54f80a30dc60aec1198b890c91009e0258023086a001c4088a2f15a60aec1e48a96804700c4008c023002201044e4865d00de001c40887f3015616cc001917b245a06743c08679138a2e5c21682ee8047004403780071022) (ReplayFast.packedGroup 0 0x80090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34911 : (runProg 6 (evenMask 217) (s34911,get4 s34911 0) p34911).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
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
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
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
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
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
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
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
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h74 h76 h84 h90 h93 h94 h104 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4185 u20 20) u63 63) u84 84) u127 127)
  have u67 := (R (R (R (R Z4186 u20 20) u63 63) u84 84) u127 127)
  have u5 := (R (R (R (R Z4187 u20 20) u63 63) u84 84) u127 127)
  have u69 := (R (R (R (R Z4188 u20 20) u63 63) u84 84) u127 127)
  have u12 := (R (R (R (R (R Z4767 u20 20) u63 63) u76 76) u84 84) u127 127)
  have u29 := (R (R (R (R (R Z5114 u20 20) u63 63) u84 84) u93 93) u127 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s34911 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1118,Z5492,Z1118,Z1118⟩,⟨(R u7 Z1990 7),Z6520,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2656,Z7813,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z330 71),Z4986,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1372,(R (R Z5701 u63 63) u127 127),Z1372,Z1372⟩,⟨Z2196,Z6835,Z2196,Z2196⟩,(R u120 Z2858 120)⟩,⟨⟨Z638,(R (R Z5097 u20 20) u84 84),Z638,Z638⟩,⟨(R Z1656 u94 94),Z5828,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2304,(R Z7249 u28 28),Z2304,Z2304⟩,(R Z3121 u122 122)⟩,⟨⟨Z811,Z5235,Z811,Z811⟩,⟨Z1822,Z6228,Z1822,Z1822⟩,⟨Z2486,(R Z7591 u28 28),Z2486,Z2486⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3873,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1148 7),Z5603,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 Z2058 104),Z6596,(R u104 Z2058 104),(R u104 Z2058 104)⟩,Z2694⟩,⟨⟨(R u71 Z366 71),Z5007,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1393,Z5725,Z1393,Z1393⟩,⟨Z2230,Z6863,Z2230,Z2230⟩,(R u120 (R u104 Z2923 104) 120)⟩,⟨⟨(R u74 Z689 74),(R (R Z5132 u20 20) u84 84),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R u65 Z1704 65),Z5902,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2351 62),Z7408,(R u62 Z2351 62),(R u62 Z2351 62)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u90 Z895 90),Z5260,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1853,Z6296,Z1853,Z1853⟩,⟨(R u121 Z2538 121),Z7652,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3596⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z4915 u20 20) u84 84),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R Z1206 u56 56),Z5633,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u57 Z2086 57),Z6704,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z2761⟩,⟨⟨(R u65 Z431 65),(R (R Z5035 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 Z1515 62),Z5754,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2248,Z6944,Z2248,Z2248⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z733 71),(R (R Z5151 u20 20) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1752,Z6004,Z1752,Z1752⟩,⟨(R u126 Z2390 126),Z7461,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3353⟩,⟨⟨Z958,Z5301,Z958,Z958⟩,⟨(R Z1895 u5 5),Z6360,(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨Z2586,(R Z7734 u28 28),Z2586,Z2586⟩,Z3656⟩⟩,⟨⟨⟨Z290,Z4953,Z290,Z290⟩,⟨(R u121 Z1276 121),Z5667,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2159 u10 10),(R Z6783 u28 28),(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R u126 Z2806 126)⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z5063 u20 20) u84 84),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1609,(R (R Z5788 u63 63) u127 127),Z1609,Z1609⟩,⟨Z2270,Z7012,Z2270,Z2270⟩,(R u121 Z3059 121)⟩,⟨⟨(R u12 Z777 12),(R (R Z5172 u20 20) u84 84),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1791 u3 3),Z6080,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2440,Z7510,Z2440,Z2440⟩,Z3437⟩,⟨⟨(R Z1072 u69 69),Z5457,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R Z1945 u40 40),Z6444,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2626,(R Z7763 u28 28),Z2626,Z2626⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3835,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1126 u94 94),(R (R Z5502 u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1996 7),(R Z6536 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2660,Z7821,Z2660,Z2660⟩⟩,⟨⟨Z334,Z4991,Z334,Z334⟩,⟨Z1376,Z5708,Z1376,Z1376⟩,⟨Z2207,(R Z6841 u28 28),Z2207,Z2207⟩,(R u120 Z2908 120)⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R (R Z5116 u20 20) u84 84),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R u1 Z1666 1),(R (R Z5842 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2318 u61 61),Z7261,(R Z2318 u61 61),(R Z2318 u61 61)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u65 Z840 65),Z5241,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1832,Z6244,Z1832,Z1832⟩,⟨(R u104 Z2491 104),(R Z7596 u28 28),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3877,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1163 71),Z5611,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z6616,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,Z2700⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5013,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u90 Z1433 90),Z5730,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2236,Z6878,Z2236,Z2236⟩,(R u57 Z2939 57)⟩,⟨⟨(R Z702 u94 94),(R (R (R (R Z5137 u20 20) u63 63) u84 84) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1724,Z5942,Z1724,Z1724⟩,⟨(R u62 Z2360 62),Z7419,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3318⟩,⟨⟨(R u90 Z908 90),(R (R Z5267 u63 63) u127 127),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1859,(R Z6312 u28 28),Z1859,Z1859⟩,⟨(R u121 Z2547 121),Z7683,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3615⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R (R (R Z4920 u20 20) u63 63) u84 84) u127 127),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u120 Z1212 120),(R (R Z5646 u63 63) u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2115 121),Z6717,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z2769⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z5040,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨(R u29 Z1554 29),Z5761,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u12 Z2252 12),(R Z6961 u28 28),(R u12 Z2252 12),(R u12 Z2252 12)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z742 71),(R (R Z5158 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1758,Z6024,Z1758,Z1758⟩,⟨Z2396,Z7468,Z2396,Z2396⟩,Z3375⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5309 u63 63) u127 127),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1905,Z6380,Z1905,Z1905⟩,⟨Z2596,(R Z7740 u28 28),Z2596,Z2596⟩,Z3675⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4959,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u90 (R u74 Z1322 74) 90),Z5673,(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨Z2164,Z6787,Z2164,Z2164⟩,(R u126 (R u120 Z2813 120) 126)⟩,⟨⟨(R u12 Z555 12),(R (R Z5067 u20 20) u84 84),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5797,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2276,Z7032,Z2276,Z2276⟩,(R Z3092 u64 64)⟩,⟨⟨Z788,(R (R (R (R Z5177 u20 20) u63 63) u84 84) u127 127),Z788,Z788⟩,⟨Z1799,Z6176,Z1799,Z1799⟩,⟨(R Z2451 u127 127),(R Z7522 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3452⟩,⟨⟨Z1076,Z5466,Z1076,Z1076⟩,⟨(R u104 Z1952 104),Z6460,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2640,(R Z7768 u28 28),Z2640,Z2640⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3859,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1132 7),Z5589,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6564 u28 28),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z2664,Z7830,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z339 7),Z4997,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1381,Z5712,Z1381,Z1381⟩,⟨Z2217,Z6849,Z2217,Z2217⟩,(R u120 (R u104 Z2912 104) 120)⟩,⟨⟨Z656,(R (R Z5120 u20 20) u84 84),Z656,Z656⟩,⟨(R u65 Z1689 65),Z5853,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2328,Z7300,Z2328,Z2328⟩,(R u126 Z3197 126)⟩,⟨⟨(R u65 Z849 65),Z5247,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1839 u40 40),Z6260,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u104 Z2498 104),Z7616,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3547⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z4904 u20 20) u84 84),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u71 Z1171 71),Z5618,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u104 Z2071 104),Z6644,(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R u120 Z2709 120)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z5017,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u29 Z1459 29),(R (R Z5737 u63 63) u127 127),(R u29 Z1459 29),(R u29 Z1459 29)⟩,⟨Z2240,Z6903,Z2240,Z2240⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u7 Z713 7),(R (R Z5141 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1735,Z5972,Z1735,Z1735⟩,⟨(R u62 Z2367 62),(R Z7444 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3322⟩,⟨⟨Z917,(R (R Z5276 u63 63) u127 127),Z917,Z917⟩,⟨(R u104 Z1863 104),Z6324,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2556,Z7708,Z2556,Z2556⟩,Z3632⟩⟩,⟨⟨⟨Z247,Z4927,Z247,Z247⟩,⟨(R u120 Z1224 120),Z5655,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2123 121),Z6724,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u62 Z2777 62)⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R (R Z5050 u63 63) u127 127),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨Z1585,Z5772,Z1585,Z1585⟩,⟨Z2256,Z6988,Z2256,Z2256⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z749 71),(R (R Z5163 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1762,Z6044,Z1762,Z1762⟩,⟨Z2423,Z7477,Z2423,Z2423⟩,Z3385⟩,⟨⟨(R u29 Z1032 29),Z5434,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R Z1921 u69 69),Z6408,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R Z2608 u122 122),(R Z7747 u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3710⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z4965 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1352,Z5685,Z1352,Z1352⟩,⟨(R u74 Z2171 74),Z6794,(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z2825⟩,⟨⟨(R u29 Z605 29),(R (R (R (R Z5072 u20 20) u63 63) u84 84) u127 127),(R u29 Z605 29),(R u29 Z605 29)⟩,⟨Z1639,(R (R Z5810 u63 63) u127 127),Z1639,Z1639⟩,⟨Z2285,Z7203,Z2285,Z2285⟩,Z3106⟩,⟨⟨Z800,(R (R Z5183 u20 20) u84 84),Z800,Z800⟩,⟨(R Z1813 u67 67),Z6192,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨Z2458,Z7550,Z2458,Z2458⟩,Z3470⟩,⟨⟨Z1082,Z5474,Z1082,Z1082⟩,⟨Z1957,Z6480,Z1957,Z1957⟩,⟨Z2645,Z7778,Z2645,Z2645⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3863,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z1141 7),Z5598,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),Z6580,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2669,Z7839,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z362 71),Z5003,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1389,Z5718,Z1389,Z1389⟩,⟨Z2223,Z6857,Z2223,Z2223⟩,(R u120 Z2917 120)⟩,⟨⟨(R Z678 u10 10),(R (R Z5127 u20 20) u84 84),(R Z678 u10 10),(R Z678 u10 10)⟩,⟨(R u65 Z1698 65),(R (R Z5865 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2345,(R Z7360 u28 28),Z2345,Z2345⟩,(R u126 Z3207 126)⟩,⟨⟨(R u65 Z856 65),Z5256,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 Z1849 104),Z6280,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u57 Z2509 57),(R Z7643 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3589⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z4910 u20 20) u84 84),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1177,Z5628,Z1177,Z1177⟩,⟨(R u120 (R u104 Z2075 104) 120),Z6664,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,Z2731⟩,⟨⟨(R u65 Z424 65),(R (R Z5028 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R u29 Z1472 29) u61 61),(R (R Z5746 u63 63) u127 127),(R (R u29 Z1472 29) u61 61),(R (R u29 Z1472 29) u61 61)⟩,⟨Z2244,(R Z6936 u28 28),Z2244,Z2244⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z720 7),(R (R (R (R Z5147 u20 20) u63 63) u84 84) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1744,Z5988,Z1744,Z1744⟩,⟨(R u126 Z2382 126),(R Z7449 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3333⟩,⟨⟨(R (R Z941 u3 3) u20 20),(R (R Z5291 u63 63) u127 127),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨Z1876,Z6344,Z1876,Z1876⟩,⟨Z2576,Z7727,Z2576,Z2576⟩,Z3645⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4931,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R (R Z5662 u63 63) u127 127),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2131,Z6755,Z2131,Z2131⟩,(R u62 Z2790 62)⟩,⟨⟨Z535,(R (R Z5058 u20 20) u84 84),Z535,Z535⟩,⟨(R Z1604 u127 127),(R (R Z5778 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u12 Z2260 12),(R Z6994 u28 28),(R u12 Z2260 12),(R u12 Z2260 12)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u12 Z770 12),(R (R Z5167 u20 20) u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1773,Z6060,Z1773,Z1773⟩,⟨Z2428,Z7488,Z2428,Z2428⟩,Z3424⟩,⟨⟨Z1053,Z5447,Z1053,Z1053⟩,⟨Z1931,Z6424,Z1931,Z1931⟩,⟨Z2613,(R Z7753 u28 28),Z2613,Z2613⟩,Z3722⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4982,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R Z1363 u28 28),(R (R Z5692 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u74 Z2180 74),Z6814,(R u74 Z2180 74),(R u74 Z2180 74)⟩,(R u120 Z2852 120)⟩,⟨⟨(R u29 Z618 29),(R (R Z5092 u20 20) u84 84),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z1650,Z5821,Z1650,Z1650⟩,⟨(R Z2292 u76 76),Z7227,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3117⟩,⟨⟨(R Z807 u76 76),(R (R (R (R Z5189 u20 20) u63 63) u84 84) u127 127),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1817 u67 67),Z6208,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z7578 u28 28),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3488⟩,⟨⟨Z1103,Z5483,Z1103,Z1103⟩,⟨(R u104 Z1965 104),(R Z6496 u28 28),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2649,Z7799,Z2649,Z2649⟩,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3824,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1121,(R (R Z5493 u63 63) u127 127),Z1121,Z1121⟩,⟨(R u7 Z1992 7),Z6524,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2657,Z7815,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z331 71),Z4987,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1373,Z5703,Z1373,Z1373⟩,⟨Z2200,Z6837,Z2200,Z2200⟩,(R Z2877 u127 127)⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R (R Z5098 u20 20) u84 84),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨(R Z1658 u94 94),(R (R Z5831 u63 63) u127 127),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2310,(R Z7253 u28 28),Z2310,Z2310⟩,(R Z3123 u122 122)⟩,⟨⟨(R u1 Z814 1),Z5236,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1826,Z6232,Z1826,Z1826⟩,⟨Z2487,(R Z7593 u28 28),Z2487,Z2487⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3874,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1149 7),Z5606,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z6600,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,Z2695⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5008,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u90 Z1421 90),Z5726,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2233,Z6865,Z2233,Z2233⟩,(R u120 (R u104 Z2924 104) 120)⟩,⟨⟨(R u74 Z691 74),(R (R Z5133 u20 20) u84 84),(R u74 Z691 74),(R u74 Z691 74)⟩,⟨Z1706,Z5906,Z1706,Z1706⟩,⟨(R u62 Z2354 62),Z7409,(R u62 Z2354 62),(R u62 Z2354 62)⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨Z897,Z5262,Z897,Z897⟩,⟨Z1854,Z6300,Z1854,Z1854⟩,⟨(R u121 Z2541 121),Z7663,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3609⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z4916 u20 20) u84 84),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5636,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u57 Z2089 57),Z6708,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2764⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z5036,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨(R u62 Z1516 62),Z5755,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u12 Z2249 12),Z6950,(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z736 71),(R (R Z5152 u20 20) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1754,Z6008,Z1754,Z1754⟩,⟨(R u126 Z2391 126),Z7464,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3359⟩,⟨⟨Z961,(R (R Z5302 u63 63) u127 127),Z961,Z961⟩,⟨(R Z1897 u5 5),(R Z6364 u28 28),(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨Z2589,(R Z7737 u28 28),Z2589,Z2589⟩,Z3661⟩⟩,⟨⟨⟨Z292,Z4955,Z292,Z292⟩,⟨(R u121 Z1277 121),Z5668,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2161 u10 10),Z6784,(R Z2161 u10 10),(R Z2161 u10 10)⟩,(R u126 Z2807 126)⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R Z5064 u20 20) u84 84),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1614,Z5792,Z1614,Z1614⟩,⟨Z2271,Z7018,Z2271,Z2271⟩,(R u121 Z3060 121)⟩,⟨⟨Z778,(R (R Z5173 u20 20) u84 84),Z778,Z778⟩,⟨Z1793,Z6092,Z1793,Z1793⟩,⟨(R Z2448 u127 127),Z7513,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3441⟩,⟨⟨(R (R Z1073 u69 69) u93 93),Z5458,(R (R Z1073 u69 69) u93 93),(R (R Z1073 u69 69) u93 93)⟩,⟨Z1949,Z6448,Z1949,Z1949⟩,⟨Z2631,(R Z7764 u28 28),Z2631,Z2631⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3840,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R Z1127 u94 94),(R (R Z5505 u63 63) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1997 7),(R Z6544 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2661,Z7827,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z335 7),Z4992,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1377,Z5709,Z1377,Z1377⟩,⟨Z2208,(R Z6844 u28 28),Z2208,Z2208⟩,(R u120 Z2909 120)⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R (R Z5117 u20 20) u84 84),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨(R u1 Z1672 1),(R (R Z5846 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2320 u61 61),Z7268,(R Z2320 u61 61),(R Z2320 u61 61)⟩,(R u62 Z3193 62)⟩,⟨⟨(R u65 Z843 65),Z5243,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1833,Z6248,Z1833,Z1833⟩,⟨Z2493,Z7608,Z2493,Z2493⟩,Z3531⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3878,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u71 Z1165 71),Z5612,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 Z2067 104),Z6620,(R u104 Z2067 104),(R u104 Z2067 104)⟩,(R u120 Z2703 120)⟩,⟨⟨Z387,Z5014,Z387,Z387⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5731 u63 63) u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2237,Z6879,Z2237,Z2237⟩,(R u57 Z2940 57)⟩,⟨⟨Z705,(R (R Z5138 u20 20) u84 84),Z705,Z705⟩,⟨Z1726,Z5956,Z1726,Z1726⟩,⟨(R u62 Z2362 62),Z7421,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3319⟩,⟨⟨Z909,Z5271,Z909,Z909⟩,⟨Z1860,Z6313,Z1860,Z1860⟩,⟨(R u121 Z2548 121),(R Z7688 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3616⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4924,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u120 Z1217 120),(R (R Z5649 u63 63) u127 127),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 Z2117 121),Z6719,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z2770⟩,⟨⟨(R u74 Z484 74),(R (R Z5041 u63 63) u127 127),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R u29 Z1556 29),Z5766,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2253,Z6978,Z2253,Z2253⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z745 71),(R (R Z5159 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1759,Z6028,Z1759,Z1759⟩,⟨Z2401,Z7470,Z2401,Z2401⟩,Z3378⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R Z5312 u63 63) u127 127),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1914,Z6392,Z1914,Z1914⟩,⟨Z2602,(R Z7741 u28 28),Z2602,Z2602⟩,Z3677⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4960,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u90 (R u74 Z1328 74) 90),Z5678,(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨(R u74 Z2166 74),Z6789,(R u74 Z2166 74),(R u74 Z2166 74)⟩,(R u126 Z2815 126)⟩,⟨⟨(R u12 Z564 12),(R (R Z5068 u20 20) u84 84),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5798,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2279,(R Z7192 u28 28),Z2279,Z2279⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨Z794,(R (R Z5178 u20 20) u84 84),Z794,Z794⟩,⟨Z1802,Z6180,Z1802,Z1802⟩,⟨(R Z2452 u127 127),Z7531,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3454⟩,⟨⟨Z1077,Z5467,Z1077,Z1077⟩,⟨(R u104 Z1953 104),Z6464,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2642,Z7769,Z2642,Z2642⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3860,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1135 7),Z5591,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6568 u28 28),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z2665,Z7832,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z340 7),Z5000,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1384,Z5713,Z1384,Z1384⟩,⟨Z2219,Z6852,Z2219,Z2219⟩,(R u120 Z2913 120)⟩,⟨⟨(R Z674 u10 10),(R (R Z5121 u20 20) u84 84),(R Z674 u10 10),(R Z674 u10 10)⟩,⟨(R u65 Z1692 65),(R (R Z5856 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2332,Z7303,Z2332,Z2332⟩,(R u126 Z3198 126)⟩,⟨⟨(R u65 Z851 65),Z5248,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 Z1845 104),Z6264,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u104 Z2500 104),Z7628,(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4906 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1172 71),Z5619,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z6648,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,(R Z2716 u84 84)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z5019,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u29 Z1461 29),Z5739,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2241,Z6905,Z2241,Z2241⟩,(R u121 Z2954 121)⟩,⟨⟨(R u7 Z714 7),(R (R Z5142 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1740,Z5976,Z1740,Z1740⟩,⟨(R u62 Z2368 62),(R Z7445 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3325⟩,⟨⟨Z932,(R (R Z5284 u63 63) u127 127),Z932,Z932⟩,⟨Z1864,Z6328,Z1864,Z1864⟩,⟨Z2560,Z7710,Z2560,Z2560⟩,Z3635⟩⟩,⟨⟨⟨Z262,Z4928,Z262,Z262⟩,⟨(R u120 Z1228 120),Z5656,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u121 Z2125 121),Z6727,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u62 Z2780 62)⟩,⟨⟨Z493,Z5052,Z493,Z493⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5773 u63 63) u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u12 Z2257 12),Z6990,(R u12 Z2257 12),(R u12 Z2257 12)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z751 71),(R (R (R (R Z5164 u20 20) u63 63) u84 84) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1763,Z6048,Z1763,Z1763⟩,⟨(R Z2425 u63 63),Z7484,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3386⟩,⟨⟨(R u29 Z1034 29),Z5436,(R u29 Z1034 29),(R u29 Z1034 29)⟩,⟨(R Z1922 u69 69),(R Z6412 u28 28),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R Z2610 u122 122),(R Z7750 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3712⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4979,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1355,(R (R Z5686 u63 63) u127 127),Z1355,Z1355⟩,⟨Z2173,Z6795,Z2173,Z2173⟩,Z2837⟩,⟨⟨Z606,(R (R Z5089 u20 20) u84 84),Z606,Z606⟩,⟨Z1640,Z5812,Z1640,Z1640⟩,⟨Z2289,Z7204,Z2289,Z2289⟩,Z3107⟩,⟨⟨Z804,(R (R Z5185 u20 20) u84 84),Z804,Z804⟩,⟨(R Z1814 u67 67),(R Z6196 u28 28),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2461,Z7561,Z2461,Z2461⟩,Z3471⟩,⟨⟨Z1088,Z5475,Z1088,Z1088⟩,⟨(R u104 Z1961 104),Z6484,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2646,Z7780,Z2646,Z2646⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨Z35,Z3864,Z35,Z35⟩,⟨(R u7 Z1143 7),Z5599,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2021 71),Z6588,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2674,Z7849,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z363 71),Z5004,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1390,Z5719,Z1390,Z1390⟩,⟨Z2224,Z6859,Z2224,Z2224⟩,(R u120 (R u104 Z2920 104) 120)⟩,⟨⟨(R u74 Z679 74),(R (R Z5128 u20 20) u84 84),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R u65 Z1700 65),(R (R Z5868 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2346,Z7379,Z2346,Z2346⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩,⟨⟨Z859,(R (R Z5257 u63 63) u127 127),Z859,Z859⟩,⟨(R u104 Z1850 104),Z6284,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u57 Z2512 57),(R Z7648 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4911 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1182,Z5630,Z1182,Z1182⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6668,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,Z2735⟩,⟨⟨(R u65 Z427 65),Z5029,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5748,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2245,Z6939,Z2245,Z2245⟩,(R u121 Z2958 121)⟩,⟨⟨(R u7 Z722 7),(R (R Z5148 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1746,(R Z5992 u28 28),Z1746,Z1746⟩,⟨(R u126 Z2384 126),(R Z7450 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3337⟩,⟨⟨(R (R Z942 u3 3) u20 20),Z5292,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨Z1879,Z6348,Z1879,Z1879⟩,⟨Z2581,Z7728,Z2581,Z2581⟩,Z3647⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4933,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5663,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2136,Z6760,Z2136,Z2136⟩,(R u62 Z2792 62)⟩,⟨⟨Z538,(R (R Z5060 u20 20) u84 84),Z538,Z538⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5782 u63 63) u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u12 Z2261 12),(R Z6997 u28 28),(R u12 Z2261 12),(R u12 Z2261 12)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u12 Z771 12),(R (R Z5168 u20 20) u84 84),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1787 u3 3),(R Z6064 u28 28),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2429,(R Z7491 u28 28),Z2429,Z2429⟩,Z3425⟩,⟨⟨Z1056,Z5449,Z1056,Z1056⟩,⟨Z1933,Z6428,Z1933,Z1933⟩,⟨Z2619,(R Z7755 u28 28),Z2619,Z2619⟩,Z3733⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4983,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1364 u28 28),Z5696,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2183 u122 122),Z6818,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u120 Z2854 120)⟩,⟨⟨(R Z621 u5 5),(R (R Z5094 u20 20) u84 84),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1652,(R (R Z5822 u63 63) u127 127),Z1652,Z1652⟩,⟨(R Z2293 u76 76),Z7244,(R Z2293 u76 76),(R Z2293 u76 76)⟩,(R Z3118 u122 122)⟩,⟨⟨Z808,(R (R (R (R Z5192 u20 20) u63 63) u84 84) u127 127),Z808,Z808⟩,⟨Z1818,Z6212,Z1818,Z1818⟩,⟨(R u104 Z2482 104),(R Z7588 u28 28),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3489⟩,⟨⟨Z1105,(R (R Z5487 u63 63) u127 127),Z1105,Z1105⟩,⟨(R u104 Z1966 104),Z6500,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2651,Z7801,Z2651,Z2651⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1123 u94 94),(R (R Z5498 u63 63) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1993 7),Z6528,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2658,Z7817,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z332 71),Z4989,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1374,(R (R Z5704 u63 63) u127 127),Z1374,Z1374⟩,⟨Z2202,(R Z6839 u28 28),Z2202,Z2202⟩,(R u120 Z2905 120)⟩,⟨⟨(R Z647 u69 69),(R (R Z5100 u20 20) u84 84),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1659,(R (R Z5834 u63 63) u127 127),Z1659,Z1659⟩,⟨Z2313,(R Z7254 u28 28),Z2313,Z2313⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u1 Z817 1),Z5237,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1827,Z6236,Z1827,Z1827⟩,⟨(R u104 Z2488 104),(R Z7594 u28 28),(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1158 71),(R (R Z5607 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 Z2061 104),Z6604,(R u104 Z2061 104),(R u104 Z2061 104)⟩,(R u120 Z2697 120)⟩,⟨⟨(R u71 Z368 71),Z5010,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u90 Z1424 90),Z5727,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2234,Z6867,Z2234,Z2234⟩,(R u120 Z2926 120)⟩,⟨⟨Z693,(R (R Z5134 u20 20) u84 84),Z693,Z693⟩,⟨Z1712,Z5910,Z1712,Z1712⟩,⟨(R u62 Z2356 62),(R Z7413 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R u90 Z899 90),Z5264,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u104 Z1855 104),Z6304,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u121 Z2542 121),Z7665,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3610⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R (R Z4917 u20 20) u84 84),(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨(R (R Z1208 u20 20) u56 56),(R (R Z5637 u63 63) u127 127),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u57 Z2095 57),Z6712,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z2766⟩,⟨⟨(R u74 Z473 74),Z5037,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R u62 Z1520 62),Z5759,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2250,Z6955,Z2250,Z2250⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z739 71),(R (R Z5155 u20 20) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1755,Z6016,Z1755,Z1755⟩,⟨(R u126 Z2393 126),Z7465,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3372⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R Z5306 u63 63) u127 127),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1902,Z6368,Z1902,Z1902⟩,⟨Z2590,(R Z7738 u28 28),Z2590,Z2590⟩,Z3663⟩⟩,⟨⟨⟨Z293,Z4957,Z293,Z293⟩,⟨(R u90 Z1316 90),Z5670,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2162 u10 10),Z6785,(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R u126 (R u120 Z2809 120) 126)⟩,⟨⟨(R u12 Z551 12),(R (R Z5065 u20 20) u84 84),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1627 u28 28),Z5794,(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨Z2273,Z7020,Z2273,Z2273⟩,(R Z3069 u127 127)⟩,⟨⟨Z782,(R (R Z5174 u20 20) u84 84),Z782,Z782⟩,⟨Z1794,Z6100,Z1794,Z1794⟩,⟨Z2449,Z7518,Z2449,Z2449⟩,Z3443⟩,⟨⟨(R (R Z1074 u69 69) u93 93),(R (R Z5463 u63 63) u127 127),(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨(R Z1950 u40 40),Z6452,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2632,(R Z7766 u28 28),Z2632,Z2632⟩,Z3755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1128 u94 94),(R (R Z5508 u63 63) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6556 u28 28),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z2662,Z7828,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z336 7),Z4994,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1378,Z5710,Z1378,Z1378⟩,⟨Z2210,(R Z6846 u28 28),Z2210,Z2210⟩,(R u120 (R u104 Z2910 104) 120)⟩,⟨⟨Z652,(R (R Z5118 u20 20) u84 84),Z652,Z652⟩,⟨(R u1 Z1677 1),(R (R Z5849 u63 63) u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2323,Z7274,Z2323,Z2323⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z845 65),Z5245,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1834,Z6252,Z1834,Z1834⟩,⟨(R u104 Z2495 104),Z7610,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3879,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1167 71),Z5615,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u120 (R u104 Z2068 104) 120),Z6628,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,(R u120 Z2704 120)⟩,⟨⟨(R u1 Z398 1),Z5015,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u29 Z1450 29),Z5732,(R u29 Z1450 29),(R u29 Z1450 29)⟩,⟨Z2238,Z6881,Z2238,Z2238⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z707 7),(R (R Z5139 u20 20) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1729,Z5964,Z1729,Z1729⟩,⟨(R u62 Z2364 62),(R Z7434 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3320⟩,⟨⟨(R u90 Z910 90),Z5273,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u104 Z1861 104),Z6316,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u121 Z2550 121),(R Z7693 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3619⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z4925,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1222,(R (R Z5652 u63 63) u127 127),Z1222,Z1222⟩,⟨(R u121 Z2119 121),Z6720,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z2771⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z5045,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨(R Z1578 u63 63),Z5768,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2254,Z6980,Z2254,Z2254⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z746 71),(R (R Z5160 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1760,Z6036,Z1760,Z1760⟩,⟨Z2402,Z7472,Z2402,Z2402⟩,Z3382⟩,⟨⟨(R Z969 u67 67),Z5431,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z1919 u69 69),Z6400,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2605,(R Z7744 u28 28),Z2605,Z2605⟩,Z3707⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4961,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5679 u63 63) u127 127),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2167,Z6790,Z2167,Z2167⟩,(R u126 Z2816 126)⟩,⟨⟨(R (R u12 (R Z569 u10 10) 12) u28 28),(R (R Z5069 u20 20) u84 84),(R (R u12 (R Z569 u10 10) 12) u28 28),(R (R u12 (R Z569 u10 10) 12) u28 28)⟩,⟨Z1637,Z5800,Z1637,Z1637⟩,⟨Z2280,Z7193,Z2280,Z2280⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨Z798,(R (R Z5181 u20 20) u84 84),Z798,Z798⟩,⟨Z1805,Z6184,Z1805,Z1805⟩,⟨(R Z2453 u127 127),Z7542,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3458⟩,⟨⟨Z1079,(R (R Z5472 u63 63) u127 127),Z1079,Z1079⟩,⟨(R u104 Z1954 104),Z6468,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2643,Z7772,Z2643,Z2643⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1137 7),Z5596,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2016 71),Z6572,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2666,Z7837,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5001 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1386,Z5715,Z1386,Z1386⟩,⟨Z2220,Z6854,Z2220,Z2220⟩,(R u120 (R u104 Z2914 104) 120)⟩,⟨⟨(R Z675 u10 10),(R (R Z5122 u20 20) u84 84),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨(R u65 Z1694 65),Z5858,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2342,(R Z7322 u28 28),Z2342,Z2342⟩,(R u126 Z3201 126)⟩,⟨⟨(R u65 Z853 65),Z5253,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1846,Z6268,Z1846,Z1846⟩,⟨Z2503,Z7639,Z2503,Z2503⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4908 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1174 71),(R (R Z5624 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6652,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,Z2719⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z5020 u63 63) u127 127),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R (R u29 Z1469 29) u61 61),Z5741,(R (R u29 Z1469 29) u61 61),(R (R u29 Z1469 29) u61 61)⟩,⟨Z2242,Z6906,Z2242,Z2242⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z716 7),(R (R Z5143 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1741,Z5980,Z1741,Z1741⟩,⟨(R u126 Z2377 126),(R Z7446 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3326⟩,⟨⟨(R (R Z938 u3 3) u20 20),Z5288,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨Z1868,Z6336,Z1868,Z1868⟩,⟨Z2566,Z7714,Z2566,Z2566⟩,Z3642⟩⟩,⟨⟨⟨Z267,Z4929,Z267,Z267⟩,⟨(R Z1229 u84 84),Z5659,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2126 121),Z6753,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u62 Z2781 62)⟩,⟨⟨(R u12 Z503 12),(R (R Z5053 u63 63) u127 127),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5775,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u12 Z2258 12),(R Z6992 u28 28),(R u12 Z2258 12),(R u12 Z2258 12)⟩,(R u57 Z3022 57)⟩,⟨⟨Z754,(R (R Z5165 u20 20) u84 84),Z754,Z754⟩,⟨Z1764,Z6052,Z1764,Z1764⟩,⟨(R Z2426 u63 63),Z7485,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3388⟩,⟨⟨(R Z1046 u5 5),(R (R Z5442 u63 63) u127 127),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R Z1923 u69 69),Z6416,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R Z2611 u122 122),(R Z7751 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3713⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4980,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1358,Z5688,Z1358,Z1358⟩,⟨(R u74 Z2175 74),Z6802,(R u74 Z2175 74),(R u74 Z2175 74)⟩,(R (R Z2849 u56 56) u63 63)⟩,⟨⟨(R u29 Z609 29),(R (R Z5090 u20 20) u84 84),(R u29 Z609 29),(R u29 Z609 29)⟩,⟨Z1642,(R (R Z5813 u63 63) u127 127),Z1642,Z1642⟩,⟨(R Z2290 u76 76),Z7211,(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3115⟩,⟨⟨(R Z805 u76 76),(R (R (R (R Z5186 u20 20) u63 63) u84 84) u127 127),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1815 u67 67),Z6200,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R (R Z2475 u40 40) u64 64),Z7562,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3472⟩,⟨⟨Z1089,Z5476,Z1089,Z1089⟩,⟨(R u104 Z1962 104),Z6488,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2647,Z7792,Z2647,Z2647⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3866,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1145 7),Z5601,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2022 71),Z6589,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2680,Z7851,Z2680,Z2680⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5005,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1391,Z5723,Z1391,Z1391⟩,⟨Z2225,Z6861,Z2225,Z2225⟩,(R u120 (R u104 Z2921 104) 120)⟩,⟨⟨Z680,(R (R Z5130 u20 20) u84 84),Z680,Z680⟩,⟨(R u65 Z1701 65),(R (R Z5871 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2347,Z7393,Z2347,Z2347⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨Z864,Z5258,Z864,Z864⟩,⟨(R u104 Z1851 104),Z6288,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u57 Z2518 57),(R Z7649 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3593⟩⟩,⟨⟨⟨Z141,(R (R Z4913 u20 20) u84 84),Z141,Z141⟩,⟨(R Z1203 u20 20),(R (R Z5631 u63 63) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u104 Z2078 104),Z6672,(R u104 Z2078 104),(R u104 Z2078 104)⟩,(R Z2744 u61 61)⟩,⟨⟨(R u65 Z428 65),Z5032,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5749 u63 63) u127 127),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u12 Z2246 12),Z6940,(R u12 Z2246 12),(R u12 Z2246 12)⟩,(R u121 Z2959 121)⟩,⟨⟨(R u7 Z723 7),(R (R Z5149 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1749,Z5996,Z1749,Z1749⟩,⟨(R u126 Z2386 126),(R Z7451 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3339⟩,⟨⟨(R Z943 u3 3),(R (R Z5297 u63 63) u127 127),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1885,Z6352,Z1885,Z1885⟩,⟨Z2582,Z7729,Z2582,Z2582⟩,Z3649⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4935,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5664,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2141,Z6762,Z2141,Z2141⟩,(R u126 (R u120 Z2800 120) 126)⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z5061 u20 20) u84 84),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1606,Z5784,Z1606,Z1606⟩,⟨(R u12 Z2262 12),(R Z6999 u28 28),(R u12 Z2262 12),(R u12 Z2262 12)⟩,(R u121 Z3048 121)⟩,⟨⟨Z774,(R (R Z5170 u20 20) u84 84),Z774,Z774⟩,⟨(R Z1788 u3 3),Z6068,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2432,Z7503,Z2432,Z2432⟩,Z3427⟩,⟨⟨Z1062,(R (R Z5453 u63 63) u127 127),Z1062,Z1062⟩,⟨Z1934,Z6436,Z1934,Z1934⟩,⟨Z2620,(R Z7756 u28 28),Z2620,Z2620⟩,Z3735⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4984,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1369,(R (R Z5697 u63 63) u127 127),Z1369,Z1369⟩,⟨Z2189,Z6821,Z2189,Z2189⟩,(R u120 Z2855 120)⟩,⟨⟨Z629,(R (R Z5095 u20 20) u84 84),Z629,Z629⟩,⟨(R Z1654 u94 94),Z5826,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2294 u76 76),Z7246,(R Z2294 u76 76),(R Z2294 u76 76)⟩,(R Z3119 u122 122)⟩,⟨⟨(R Z809 u76 76),Z5214,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1820,Z6220,Z1820,Z1820⟩,⟨Z2484,(R Z7589 u28 28),Z2484,Z2484⟩,Z3498⟩,⟨⟨Z1108,Z5488,Z1108,Z1108⟩,⟨Z1975,Z6508,Z1975,Z1975⟩,⟨Z2652,Z7806,Z2652,Z2652⟩,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3833,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1124 u94 94),Z5499,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1995 7),Z6532,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2659,Z7819,Z2659,Z2659⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z4990 u63 63) u127 127),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1375,(R (R Z5707 u63 63) u127 127),Z1375,Z1375⟩,⟨Z2206,(R Z6840 u28 28),Z2206,Z2206⟩,(R u120 (R u104 Z2907 104) 120)⟩,⟨⟨(R (R Z649 u69 69) u93 93),(R (R (R (R Z5101 u20 20) u63 63) u84 84) u127 127),(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨(R u1 Z1663 1),(R (R Z5837 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2316 u61 61),(R Z7255 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u1 Z823 1),Z5240,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1828,Z6240,Z1828,Z1828⟩,⟨(R u104 Z2489 104),(R Z7595 u28 28),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3876,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1161 71),Z5610,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z6608,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,(R u120 Z2698 120)⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z5011 u63 63) u127 127),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1427,Z5728,Z1427,Z1427⟩,⟨Z2235,Z6872,Z2235,Z2235⟩,(R u57 Z2933 57)⟩,⟨⟨(R u74 Z696 74),(R (R Z5136 u20 20) u84 84),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1723,Z5918,Z1723,Z1723⟩,⟨(R u62 Z2358 62),Z7417,(R u62 Z2358 62),(R u62 Z2358 62)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u90 Z907 90),Z5266,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u104 Z1857 104),Z6308,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2544 121),Z7671,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3613⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R Z4919 u20 20) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1210,(R (R Z5642 u63 63) u127 127),Z1210,Z1210⟩,⟨(R u121 Z2112 121),Z6716,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z2767⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z5038,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨Z1553,(R (R Z5760 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u12 Z2251 12),Z6957,(R u12 Z2251 12),(R u12 Z2251 12)⟩,(R (R u121 Z2964 121) u122 122)⟩,⟨⟨(R u71 Z740 71),(R (R (R (R Z5156 u20 20) u63 63) u84 84) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1757,Z6020,Z1757,Z1757⟩,⟨(R u126 Z2394 126),Z7466,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3373⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5308,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1903,Z6376,Z1903,Z1903⟩,⟨Z2592,(R Z7739 u28 28),Z2592,Z2592⟩,Z3672⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4958,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u90 (R u74 Z1317 74) 90),(R (R Z5671 u63 63) u127 127),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨Z2163,Z6786,Z2163,Z2163⟩,(R u126 (R u120 Z2812 120) 126)⟩,⟨⟨(R u12 Z553 12),(R (R Z5066 u20 20) u84 84),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5795 u63 63) u127 127),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2274,Z7031,Z2274,Z2274⟩,Z3071⟩,⟨⟨Z787,(R (R Z5176 u20 20) u84 84),Z787,Z787⟩,⟨Z1796,Z6172,Z1796,Z1796⟩,⟨(R Z2450 u127 127),Z7520,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3447⟩,⟨⟨(R (R Z1075 u69 69) u93 93),Z5464,(R (R Z1075 u69 69) u93 93),(R (R Z1075 u69 69) u93 93)⟩,⟨(R u104 Z1951 104),(R Z6456 u28 28),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2634,(R Z7767 u28 28),Z2634,Z2634⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1129,Z5588,Z1129,Z1129⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6560 u28 28),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z2663,Z7829,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z337 7),Z4995,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1379,Z5711,Z1379,Z1379⟩,⟨Z2213,Z6848,Z2213,Z2213⟩,(R u120 Z2911 120)⟩,⟨⟨Z654,(R (R Z5119 u20 20) u84 84),Z654,Z654⟩,⟨(R u1 Z1678 1),(R (R Z5852 u63 63) u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2326,Z7288,Z2326,Z2326⟩,(R u126 Z3195 126)⟩,⟨⟨(R u65 Z847 65),(R (R Z5246 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1838,(R Z6256 u28 28),Z1838,Z1838⟩,⟨(R u104 Z2497 104),Z7614,(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1169 71),(R (R Z5616 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z6632,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,Z2706⟩,⟨⟨(R u1 Z405 1),Z5016,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u29 Z1455 29),Z5734,(R u29 Z1455 29),(R u29 Z1455 29)⟩,⟨Z2239,Z6883,Z2239,Z2239⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z710 7),(R (R Z5140 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1734,Z5968,Z1734,Z1734⟩,⟨(R u62 Z2365 62),Z7440,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3321⟩,⟨⟨(R Z913 u84 84),Z5275,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 Z1862 104),Z6320,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u121 Z2551 121),Z7701,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3620⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z4926,(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u120 Z1223 120),Z5653,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 Z2121 121),(R Z6721 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z2772⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R (R Z5046 u63 63) u127 127),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨Z1584,Z5769,Z1584,Z1584⟩,⟨(R u12 Z2255 12),Z6983,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3018⟩,⟨⟨(R u71 Z748 71),(R (R Z5161 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1761,Z6040,Z1761,Z1761⟩,⟨Z2403,Z7475,Z2403,Z2403⟩,Z3384⟩,⟨⟨Z1023,Z5433,Z1023,Z1023⟩,⟨(R Z1920 u69 69),Z6404,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R Z2607 u122 122),(R Z7746 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3708⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4962,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1341,Z5683,Z1341,Z1341⟩,⟨(R u74 Z2169 74),Z6791,(R u74 Z2169 74),(R u74 Z2169 74)⟩,(R u126 Z2818 126)⟩,⟨⟨Z599,(R (R Z5071 u20 20) u84 84),Z599,Z599⟩,⟨Z1638,(R (R Z5801 u63 63) u127 127),Z1638,Z1638⟩,⟨Z2282,Z7200,Z2282,Z2282⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨Z799,(R (R (R (R Z5182 u20 20) u63 63) u84 84) u127 127),Z799,Z799⟩,⟨Z1808,Z6188,Z1808,Z1808⟩,⟨Z2454,Z7544,Z2454,Z2454⟩,Z3469⟩,⟨⟨Z1080,Z5473,Z1080,Z1080⟩,⟨Z1955,Z6472,Z1955,Z1955⟩,⟨Z2644,Z7774,Z2644,Z2644⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3862,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1139 7),(R (R Z5597 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2018 71),Z6576,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2668,Z7838,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z361 71),Z5002,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1388,(R (R Z5716 u63 63) u127 127),Z1388,Z1388⟩,⟨Z2222,Z6856,Z2222,Z2222⟩,(R u120 (R u104 Z2916 104) 120)⟩,⟨⟨Z676,(R (R (R (R Z5126 u20 20) u63 63) u84 84) u127 127),Z676,Z676⟩,⟨(R u65 Z1695 65),(R (R Z5859 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2344,Z7337,Z2344,Z2344⟩,(R u126 Z3202 126)⟩,⟨⟨(R u65 Z854 65),Z5254,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1848,Z6272,Z1848,Z1848⟩,⟨Z2507,Z7641,Z2507,Z2507⟩,Z3579⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z4909 u20 20) u84 84),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u71 Z1175 71),Z5625,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u104 Z2074 104),Z6660,(R u104 Z2074 104),(R u104 Z2074 104)⟩,Z2722⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z5027,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R (R u29 Z1470 29) u61 61),(R (R Z5742 u63 63) u127 127),(R (R u29 Z1470 29) u61 61),(R (R u29 Z1470 29) u61 61)⟩,⟨Z2243,Z6913,Z2243,Z2243⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z719 7),(R (R Z5146 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1743,Z5984,Z1743,Z1743⟩,⟨(R u126 Z2380 126),(R Z7447 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3328⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z5290,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨Z1871,Z6340,Z1871,Z1871⟩,⟨Z2572,Z7716,Z2572,Z2572⟩,Z3644⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4930,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1235,Z5661,Z1235,Z1235⟩,⟨(R u121 Z2128 121),(R Z6754 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u62 Z2789 62)⟩,⟨⟨(R Z519 u3 3),(R (R Z5056 u63 63) u127 127),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5777,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2259,(R Z6993 u28 28),Z2259,Z2259⟩,(R u57 Z3034 57)⟩,⟨⟨Z758,(R (R Z5166 u20 20) u84 84),Z758,Z758⟩,⟨Z1765,Z6056,Z1765,Z1765⟩,⟨(R Z2427 u63 63),Z7486,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3390⟩,⟨⟨Z1050,Z5445,Z1050,Z1050⟩,⟨Z1924,Z6420,Z1924,Z1924⟩,⟨(R Z2612 u122 122),(R Z7752 u28 28),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3716⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4981,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1361,Z5691,Z1361,Z1361⟩,⟨(R u74 Z2177 74),(R Z6808 u28 28),(R u74 Z2177 74),(R u74 Z2177 74)⟩,(R (R Z2850 u56 56) u63 63)⟩,⟨⟨(R u29 Z615 29),(R (R Z5091 u20 20) u84 84),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨Z1649,(R (R Z5816 u63 63) u127 127),Z1649,Z1649⟩,⟨(R Z2291 u76 76),(R Z7217 u28 28),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3116⟩,⟨⟨(R Z806 u76 76),(R (R Z5188 u20 20) u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1816 u67 67),Z6204,(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨(R Z2477 u64 64),(R Z7568 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3473⟩,⟨⟨Z1101,(R (R Z5480 u63 63) u127 127),Z1101,Z1101⟩,⟨(R u104 Z1963 104),Z6492,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2648,Z7793,Z2648,Z2648⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1146 7),Z5602,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2023 71),Z6592,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u120 Z2693 120)⟩,⟨⟨(R u71 Z365 71),Z5006,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1392,(R (R Z5724 u63 63) u127 127),Z1392,Z1392⟩,⟨Z2226,Z6862,Z2226,Z2226⟩,(R u120 Z2922 120)⟩,⟨⟨(R u74 Z683 74),(R (R Z5131 u20 20) u84 84),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u65 Z1703 65),Z5886,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2348,Z7407,Z2348,Z2348⟩,(R u126 Z3302 126)⟩,⟨⟨(R (R Z885 u20 20) u26 26),Z5259,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1852,Z6292,Z1852,Z1852⟩,⟨(R u121 Z2535 121),(R Z7650 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3595⟩⟩,⟨⟨⟨(R u12 Z152 12),(R (R Z4914 u20 20) u84 84),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5632,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2083,Z6700,Z2083,Z2083⟩,Z2758⟩,⟨⟨(R u65 Z430 65),Z5034,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5752 u63 63) u127 127),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2247,Z6942,Z2247,Z2247⟩,(R u121 Z2960 121)⟩,⟨⟨(R u7 Z725 7),(R (R Z5150 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1750,Z6000,Z1750,Z1750⟩,⟨(R u126 Z2388 126),Z7457,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3351⟩,⟨⟨Z954,Z5299,Z954,Z954⟩,⟨(R Z1893 u5 5),Z6356,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨Z2585,(R Z7733 u28 28),Z2585,Z2585⟩,Z3651⟩⟩,⟨⟨⟨Z287,(R (R Z4936 u63 63) u127 127),Z287,Z287⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5665,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2157,Z6764,Z2157,Z2157⟩,(R u126 Z2803 126)⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R Z5062 u20 20) u84 84),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1608,(R (R Z5785 u63 63) u127 127),Z1608,Z1608⟩,⟨Z2269,Z7001,Z2269,Z2269⟩,(R u121 Z3058 121)⟩,⟨⟨(R u12 Z775 12),(R (R (R (R Z5171 u20 20) u63 63) u84 84) u127 127),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R Z1790 u3 3),Z6076,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2434,Z7508,Z2434,Z2434⟩,Z3428⟩,⟨⟨(R (R Z1070 u69 69) u93 93),Z5455,(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨Z1942,Z6440,Z1942,Z1942⟩,⟨Z2623,(R Z7757 u28 28),Z2623,Z2623⟩,Z3737⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4985,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1370,Z5698,Z1370,Z1370⟩,⟨Z2194,Z6827,Z2194,Z2194⟩,(R u120 Z2857 120)⟩,⟨⟨Z632,(R (R Z5096 u20 20) u84 84),Z632,Z632⟩,⟨(R Z1655 u94 94),(R (R Z5827 u63 63) u127 127),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2295,(R Z7248 u28 28),Z2295,Z2295⟩,(R Z3120 u122 122)⟩,⟨⟨(R Z810 u76 76),(R (R Z5221 u63 63) u127 127),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1821,Z6224,Z1821,Z1821⟩,⟨(R u104 Z2485 104),(R Z7590 u28 28),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3500⟩,⟨⟨Z1114,Z5489,Z1114,Z1114⟩,⟨Z1977,Z6512,Z1977,Z1977⟩,⟨Z2655,Z7812,Z2655,Z2655⟩,Z3806⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34911 ok34911)
