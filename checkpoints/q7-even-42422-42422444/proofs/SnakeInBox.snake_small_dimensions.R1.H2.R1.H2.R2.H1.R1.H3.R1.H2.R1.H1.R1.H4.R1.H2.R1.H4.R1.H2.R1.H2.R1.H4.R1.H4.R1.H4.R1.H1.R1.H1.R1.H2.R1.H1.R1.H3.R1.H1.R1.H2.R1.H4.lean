import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s36541 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244301) (lf 972878683977744396) (lf 57349)) (node (lf 15100813471) (lf 125353386082362) (lf 15100813471) (lf 15100813471)) (node (lf 56630151028807) (lf 1117010363385823272) (lf 56630151028807) (lf 56630151028807)) (node (lf 15504023779) (lf 123158993305676) (lf 15504023779) (lf 15504023779))) (node (node (lf 352267) (lf 3440961) (lf 999900282413105174) (lf 352267)) (node (lf 129204361732267) (lf 1026943869403299936) (lf 129204361732267) (lf 129204361732267)) (node (lf 13758980291) (lf 9150503889449974857772) (lf 13758980291) (lf 13758980291)) (node (lf 62129454227497) (lf 630578722877046792) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1812111379) (lf 3359091) (lf 8560181050895361425440) (lf 1812111379)) (node (lf 864788446912544912) (lf 8412490002516081475612) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 679955) (lf 123157516910646) (lf 679955) (lf 679955)) (node (lf 8855504637150434525356) (lf 7305604282303086018568) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10404224882845128286218) (lf 9328607272) (lf 828759099868315690) (lf 10404224882845128286218)) (node (lf 105565935485086) (lf 8855473069064303984668) (lf 105565935485086) (lf 105565935485086)) (node (lf 14967087307) (lf 9150503900445091135552) (lf 14967087307) (lf 14967087307)) (node (lf 7986667575) (lf 7969849198544423469064) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1204359) (lf 3162395) (lf 7969687075554907602964) (lf 1204359)) (node (lf 2886000675) (lf 1008911878976176192) (lf 2886000675) (lf 2886000675)) (node (lf 127008023044291) (lf 15435874344) (lf 127008023044291) (lf 127008023044291)) (node (lf 13134568226422340206660) (lf 8486511197877514797142) (lf 13134568226422340206660) (lf 13134568226422340206660))) (node (node (lf 112710479093893) (lf 3293515) (lf 101165404815386) (lf 112710479093893)) (node (lf 90673421238059478307602444) (lf 1080989264223535204) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928551661581) (lf 8634112148975479734316) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905372803301) (lf 5534653800828964536328) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1946329107) (lf 3416479) (lf 1044931877552914468) (lf 1946329107)) (node (lf 12349489300) (lf 864776894657544220) (lf 12349489300) (lf 12349489300)) (node (lf 48934106488855) (lf 1053947873035026490) (lf 48934106488855) (lf 48934106488855)) (node (lf 1080995317913796814) (lf 8781370829800298774536) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 85837127663781805736280084) (lf 136348770959400) (lf 7969876242132420296752) (lf 85837127663781805736280084)) (node (lf 141300197695665) (lf 1080958476085461032) (lf 141300197695665) (lf 141300197695665)) (node (lf 761885) (lf 8634103152771341254720) (lf 761885) (lf 761885)) (node (lf 136904835801273) (lf 8560199052099731406856) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 4630618117) (lf 3309861) (lf 7305766418486741418004) (lf 4630618117)) (node (lf 56628540153895) (lf 1008916276754251848) (lf 56628540153895) (lf 56628540153895)) (node (lf 5973286981) (lf 9150404810258172526636) (lf 5973286981) (lf 5973286981)) (node (lf 57731273252903) (lf 8855464099248444571744) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1302673) (lf 3490135) (lf 7305793443383040573466) (lf 1302673)) (node (lf 4228243495) (lf 1117021359777448042) (lf 4228243495) (lf 4228243495)) (node (lf 778319) (lf 7379562420672666271798) (lf 778319) (lf 778319)) (node (lf 109412288167125515646877738) (lf 5534689829625983565832) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 14429905047) (lf 1105931) (lf 1044943972181000228) (lf 14429905047)) (node (lf 9076653869361651925142) (lf 8486367050803601473564) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804653068487) (lf 1117004865827602490) (lf 135804653068487) (lf 135804653068487)) (node (lf 141303419363505) (lf 7453232278088559411208) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 4228128799) (lf 1035922481624170540) (lf 972886383511928902) (lf 4228128799)) (node (lf 14161584323) (lf 125351036928040) (lf 14161584323) (lf 14161584323)) (node (lf 15101321423) (lf 112163608428616) (lf 15101321423) (lf 15101321423)) (node (lf 1941725) (lf 6125012663782550487052) (lf 1941725) (lf 1941725)))) (node (node (node (lf 1122439) (lf 3211569) (lf 747680004066017302) (lf 1122439)) (node (lf 26940786663433) (lf 1035940073810214988) (lf 26940786663433) (lf 26940786663433)) (node (lf 119310502109321) (lf 8412580083304722071596) (lf 119310502109321) (lf 119310502109321)) (node (lf 9076843046387410583718) (lf 8855491123045232099428) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 3288473613) (lf 3457381) (lf 8191102054232423186464) (lf 3288473613)) (node (lf 35737416605737) (lf 918820090991149084) (lf 35737416605737) (lf 35737416605737)) (node (lf 7583948873) (lf 8412634131997808754742) (lf 7583948873) (lf 7583948873)) (node (lf 7584194661) (lf 6124994647185017716744) (lf 7584194661) (lf 7584194661))) (node (node (lf 14564139157) (lf 1026906486007955484) (lf 909828290939273254) (lf 14564139157)) (node (lf 94905178115550791936065562) (lf 112160655638556) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8120967257) (lf 15704342586) (lf 8120967257) (lf 8120967257)) (node (lf 811059) (lf 7305703361494888349704) (lf 811059) (lf 811059))) (node (node (lf 14966579351) (lf 1008906381418037302) (lf 8560181067388035842110) (lf 14966579351)) (node (lf 112713432342723) (lf 1035937872303685672) (lf 112713432342723) (lf 112713432342723)) (node (lf 141302345490649) (lf 8855491107652069310536) (lf 141302345490649) (lf 141302345490649)) (node (lf 3318163) (lf 972854491231846412) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548869) (lf 3211535) (lf 8560172032700990390284) (lf 548869)) (node (lf 15100813469) (lf 136348770959418) (lf 15100813469) (lf 15100813469)) (node (lf 98530627489893313900199942) (lf 1053965465221333032) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15772475619) (lf 125358016593996) (lf 15772475619) (lf 15772475619))) (node (node (lf 1400971) (lf 3547567) (lf 7969849206241004863510) (lf 1400971)) (node (lf 1053936882281627786) (lf 1053965467436007520) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15772278987) (lf 8634040091381441675308) (lf 15772278987) (lf 15772278987)) (node (lf 66528037642313) (lf 720652914447876108) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5570256915) (lf 3252619) (lf 101166210138148) (lf 5570256915)) (node (lf 1080969475564880016) (lf 9150359765465805717532) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 6241804357) (lf 8855473083357955145782) (lf 6241804357) (lf 6241804357)) (node (lf 62129856929839) (lf 8559982879317617229832) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 711654513434574986) (lf 109960491499560) (lf 1044936280029069354) (lf 711654513434574986)) (node (lf 35738356162593) (lf 128653330300956) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967005339) (lf 8486466149786613104704) (lf 14967005339) (lf 14967005339)) (node (lf 16577781975) (lf 7453367386077380771848) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1335435) (lf 3326235) (lf 7010483405318030360596) (lf 1335435)) (node (lf 12013854883) (lf 1053947875249963072) (lf 12013854883) (lf 12013854883)) (node (lf 8486466157489772093574) (lf 1117024657037197352) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 13134568226422339960868) (lf 123159664394326) (lf 13134568226422339960868) (lf 13134568226422339960868))) (node (node (lf 7526974222789667537028) (lf 3178833) (lf 7305658335394219212826) (lf 7526974222789667537028)) (node (lf 129754184655018) (lf 15301640203) (lf 129754184655018) (lf 129754184655018)) (node (lf 112713566560397) (lf 8855491092258906521644) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150666052579048063176) (lf 6124949611188743929864) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1220755) (lf 3539325) (lf 111063023042596) (lf 1220755)) (node (lf 34638307680279) (lf 1008892084880883740) (lf 34638307680279) (lf 34638307680279)) (node (lf 65426780905495) (lf 918844280247222330) (lf 65426780905495) (lf 65426780905495)) (node (lf 1080995317645164718) (lf 855758700152127496) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 88521223397517) (lf 819749693805658119) (lf 882809992917844030) (lf 88521223397517)) (node (lf 1153027620231119024) (lf 864791188308672552) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1810589) (lf 8634112159970596012096) (lf 1810589) (lf 1810589)) (node (lf 1121531562716496056) (lf 8781623031379431981064) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 9463472261) (lf 3309863) (lf 7453376399873705295892) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 1035937874786959432) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259970569) (lf 963864884029112364) (lf 57729259970569) (lf 57729259970569)) (node (lf 108203214755541699262988326) (lf 8855473106447699329120) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1433739) (lf 3162463) (lf 8560181047596826542106) (lf 1433739)) (node (lf 11879702695) (lf 1117024658043895920) (lf 11879702695) (lf 11879702695)) (node (lf 7449731147) (lf 8412580088802280210486) (lf 7449731147) (lf 7449731147)) (node (lf 131407411962027) (lf 6493920521460625080328) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 12416376981) (lf 819740903416971292) (lf 828755801064947750) (lf 12416376981)) (node (lf 1515703) (lf 105563585773596) (lf 1515703) (lf 1515703)) (node (lf 9076798002144061571222) (lf 1080981565829988410) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445818464107210014896) (lf 8781397851398063046664) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 6375596059) (lf 1116987274648551468) (lf 972888582535184458) (lf 6375596059)) (node (lf 15235342531) (lf 475176) (lf 15235342531) (lf 15235342531)) (node (lf 14967038159) (lf 117661166649416) (lf 14967038159) (lf 14967038159)) (node (lf 17249018049) (lf 7305604284502109274124) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1122313) (lf 3408183) (lf 6494001593950499291158) (lf 1122313)) (node (lf 57727649128485) (lf 1117004866834595916) (lf 57727649128485) (lf 57727649128485)) (node (lf 1044945627757707400) (lf 9150449846254446313516) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129454243941) (lf 131956697071716) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 139273) (lf 3457383) (lf 8191147090228696973344) (lf 139273)) (node (lf 62126769446953) (lf 1035913683047612444) (lf 62126769446953) (lf 62126769446953)) (node (lf 5167980561) (lf 112162400469046) (lf 5167980561) (lf 5167980561)) (node (lf 7315693613) (lf 7010438362724686807048) (lf 7315693613) (lf 7315693613))) (node (node (lf 14564139145) (lf 1053928083772227612) (lf 1071957877524906022) (lf 14564139145)) (node (lf 4362575917) (lf 8855401011470265925660) (lf 4362575917) (lf 4362575917)) (node (lf 123709622509769) (lf 7896107289032050409536) (lf 123709622509769) (lf 123709622509769)) (node (lf 2023635) (lf 8781442887394336833544) (lf 2023635) (lf 2023635))) (node (node (lf 53330676293663) (lf 1053942377691824182) (lf 8560181070686570725444) (lf 53330676293663)) (node (lf 112713432342661) (lf 963882476215304232) (lf 112713432342661) (lf 112713432342661)) (node (lf 141302345441441) (lf 131954818023496) (lf 141302345441441) (lf 141302345441441)) (node (lf 3482023) (lf 7305658327697637818380) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548883) (lf 3326223) (lf 7305586274501646270484) (lf 548883)) (node (lf 12953329809) (lf 900825483422728199) (lf 12953329809) (lf 12953329809)) (node (lf 113812943986883) (lf 1035953265466703912) (lf 113812943986883) (lf 113812943986883)) (node (lf 15772442787) (lf 126457528238156) (lf 15772442787) (lf 15772442787))) (node (node (lf 42334217805837) (lf 3211591) (lf 8560181045397803286550) (lf 42334217805837)) (node (lf 26941055131661) (lf 15033491552) (lf 26941055131661) (lf 26941055131661)) (node (lf 5167996997) (lf 8634085127377715462188) (lf 5167996997) (lf 5167996997)) (node (lf 108807456308923179341512744) (lf 855760903269236748) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14161191059) (lf 3449251) (lf 972868784883023908) (lf 14161191059)) (node (lf 3691405347) (lf 7379517370382741323804) (lf 3691405347) (lf 3691405347)) (node (lf 1531274456747098180) (lf 131953610063926) (lf 1531274456747098180) (lf 1531274456747098180)) (node (lf 13503521126143398363182) (lf 6493974564656153624584) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 51129505521691) (lf 125353386082344) (lf 8781541985277836836906) (lf 51129505521691)) (node (lf 1441187619047604256) (lf 819749693805658152) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 122060556288154) (lf 117660629778496) (lf 122060556288154) (lf 122060556288154)) (node (lf 2039929) (lf 8781532959386884407304) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1597603) (lf 3490077) (lf 828753600833699860) (lf 1597603)) (node (lf 1017911383730471075) (lf 12886007872) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 48933166964805) (lf 7084369473998944649260) (lf 48933166964805) (lf 48933166964805)) (node (lf 129757943210210) (lf 8855473100950141190230) (lf 129757943210210) (lf 129757943210210))) (node (node (lf 647185) (lf 3342673) (lf 7969759136447480545306) (lf 647185)) (node (lf 1433647) (lf 1080990363735162982) (lf 1433647) (lf 1433647)) (node (lf 990904631520952460) (lf 131952938975276) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1117024664621465800) (lf 7010393326728413020168) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1220741) (lf 100064618266635) (lf 882809985133166628) (lf 1220741)) (node (lf 11437512784544503578662) (lf 1080949679992553500) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311441748167) (lf 1117002666804314170) (lf 119311441748167) (lf 119311441748167)) (node (lf 7584210993) (lf 999873890375467016) (lf 7584210993) (lf 7584210993))) (node (node (lf 720662262378037388) (lf 864785695783780396) (lf 999903583229689918) (lf 720662262378037388)) (node (lf 1597507) (lf 1035927976698888232) (lf 1597507) (lf 1597507)) (node (lf 1826911) (lf 8855491103254022799424) (lf 1826911) (lf 1826911)) (node (lf 1007725) (lf 666609713080860684) (lf 1007725) (lf 1007725)))) (node (node (node (lf 13221601413) (lf 3195179) (lf 828747003898052630) (lf 13221601413)) (node (lf 819750800901554310) (lf 1117002668079775816) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99135754527523827993837576) (lf 1053936877918699564) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 131407277777095) (lf 9150639026026098540640) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1695879) (lf 3342687) (lf 747685501624156192) (lf 1695879)) (node (lf 12819226795) (lf 16107266160) (lf 12819226795) (lf 12819226795)) (node (lf 13893198023) (lf 7896107283534492270646) (lf 13893198023) (lf 13893198023)) (node (lf 1071986469458493610) (lf 7305577260705321746440) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 12416376969) (lf 900805696441352220) (lf 828759099599880230) (lf 12416376969)) (node (lf 16711622839) (lf 9150485866255372320796) (lf 16711622839) (lf 16711622839)) (node (lf 1777753) (lf 1080987063388209210) (lf 1777753) (lf 1777753)) (node (lf 1153054011597586608) (lf 7305676339897124077576) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 10805829787) (lf 100064886734902) (lf 1044957171689521246) (lf 10805829787)) (node (lf 1613893) (lf 1026926274868150312) (lf 1613893) (lf 1613893)) (node (lf 6510338137) (lf 8486529204579442917448) (lf 6510338137) (lf 6510338137)) (node (lf 1157561459784024256) (lf 828750301761896460) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 9740205152083120300038) (lf 3391803) (lf 6494019608349008805910) (lf 9740205152083120300038)) (node (lf 10920940892388331913224) (lf 1008923973335646294) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1663051) (lf 9150485875051465343020) (lf 1663051) (lf 1663051)) (node (lf 66528037642343) (lf 128658296356966) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9731940489) (lf 3441003) (lf 1044936279357980704) (lf 9731940489)) (node (lf 91882494649641645491159056) (lf 10469310492) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 7583899665) (lf 8855401025763917086774) (lf 7583899665) (lf 7583899665)) (node (lf 15906726093) (lf 7969669054559328321544) (lf 15906726093) (lf 15906726093))) (node (node (lf 972878684649324680) (lf 1116978478823964700) (lf 7305793449980110340134) (lf 972878684649324680)) (node (lf 35738356244535) (lf 8486511165991677591580) (lf 35738356244535) (lf 35738356244535)) (node (lf 14564384969) (lf 9150485886046581620800) (lf 14564384969) (lf 14564384969)) (node (lf 1728691) (lf 909828288926007304) (lf 1728691) (lf 1728691))) (node (node (lf 10625612834976808796176) (lf 12214255623) (lf 8781560015069509140550) (lf 10625612834976808796176)) (node (lf 918844288368394372) (lf 1080976068271767592) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1153045214564941984) (lf 8855401037858544992332) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3178761) (lf 828755799320117260) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204357) (lf 3227927) (lf 6125012668180596998164) (lf 1204357)) (node (lf 8265006124671624773776) (lf 963875882433953856) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 127007486189767) (lf 15301640232) (lf 127007486189767) (lf 127007486189767)) (node (lf 59930162520133) (lf 9150666036628746534988) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 95118293082253) (lf 3457353) (lf 828750302701420570) (lf 95118293082253)) (node (lf 59926403915789) (lf 1035953267949748324) (lf 59926403915789) (lf 59926403915789)) (node (lf 6241755205) (lf 8634103141776224976940) (lf 6241755205) (lf 6241755205)) (node (lf 128108608659657) (lf 1044926381270302758) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 12013756563) (lf 3187075) (lf 972870983906312228) (lf 12013756563)) (node (lf 12282388643) (lf 8486322014807327686684) (lf 12282388643) (lf 12282388643)) (node (lf 1531274456746983444) (lf 963875879145439290) (lf 1531274456746983444) (lf 1531274456746983444)) (node (lf 132507192058063) (lf 7453205256490795139080) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 51129505521685) (lf 128652189450280) (lf 999900284157935664) (lf 51129505521685)) (node (lf 106115691323553) (lf 963864884028997672) (lf 106115691323553) (lf 106115691323553)) (node (lf 794717) (lf 8855446067257749012544) (lf 794717) (lf 794717)) (node (lf 206716307046488) (lf 8560181037701221892104) (lf 206716307046488) (lf 206716307046488)))) (node (node (node (lf 2483101701) (lf 3277089) (lf 7305703368091958116372) (lf 2483101701)) (node (lf 1368103) (lf 918844284475113544) (lf 1368103) (lf 1368103)) (node (lf 7047028807) (lf 8264961094718503436332) (lf 7047028807) (lf 7047028807)) (node (lf 1892455) (lf 9150666042126304673878) (lf 1892455) (lf 1892455))) (node (node (lf 647215) (lf 3473749) (lf 882806692369694746) (lf 647215)) (node (lf 7449485359) (lf 15435874315) (lf 7449485359) (lf 7449485359)) (node (lf 1062970472097415308) (lf 1008906378532044854) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 59930564976683) (lf 7969624018563054534664) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 10256777031044682629126) (lf 117656804573195) (lf 1044942872669356068) (lf 10256777031044682629126)) (node (lf 101717107957927) (lf 7527136358968959959068) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415303) (lf 1026932871938015290) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507192107241) (lf 828753600028393480) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 990879889489035404) (lf 963864887317676076) (lf 909834889216999492) (lf 990879889489035404)) (node (lf 6644342851) (lf 12214255656) (lf 6644342851) (lf 6644342851)) (node (lf 1576312652513787934) (lf 131954281152576) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 761917) (lf 7305577262904345001996) (lf 761917) (lf 761917)))) (node (node (node (lf 73735) (lf 3391789) (lf 6125039690877872898070) (lf 73735)) (node (lf 8486322024707295297670) (lf 1008918476045942860) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107668906183) (lf 7379562415175108132908) (lf 128107668906183) (lf 128107668906183)) (node (lf 135805726941383) (lf 136354475212896) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7600842271574581133446) (lf 3514795) (lf 6494001599448057430048) (lf 7600842271574581133446)) (node (lf 16040583343) (lf 774704900767809564) (lf 16040583343) (lf 16040583343)) (node (lf 16040714439) (lf 9150485880549023481910) (lf 16040714439) (lf 16040714439)) (node (lf 7584194667) (lf 8559955857719852957704) (lf 7584194667) (lf 7584194667))) (node (node (lf 12416458901) (lf 963856091224653852) (lf 8560081975002093977638) (lf 12416458901)) (node (lf 16711688377) (lf 8412634117704157593628) (lf 16711688377) (lf 16711688377)) (node (lf 53332287348809) (lf 1080989262411497530) (lf 53332287348809) (lf 53332287348809)) (node (lf 974899) (lf 8560054936911655288840) (lf 974899) (lf 974899))) (node (node (lf 10671579287) (lf 918834388870463542) (lf 7969876249829001691198) (lf 10671579287)) (node (lf 6778593349) (lf 12885426216) (lf 6778593349) (lf 6778593349)) (node (lf 6510321697) (lf 125357748158536) (lf 6510321697) (lf 6510321697)) (node (lf 3227907) (lf 101164465291276) (lf 3227907) (lf 3227907)))) (node (node (node (lf 900799099506311300) (lf 3522875) (lf 7969786155846221561878) (lf 900799099506311300)) (node (lf 58827831861283) (lf 1080981567373705302) (lf 58827831861283) (lf 58827831861283)) (node (lf 12175328513094859710474) (lf 8412634126500250615852) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 66527500754985) (lf 9150666053121420951658) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11879456905) (lf 3309935) (lf 8191210140623480274976) (lf 11879456905)) (node (lf 106114751766673) (lf 7379472334386467536924) (lf 106114751766673) (lf 106114751766673)) (node (lf 12396716473472877395984) (lf 8486511180285328752694) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 16175177901) (lf 5903651732698609958920) (lf 16175177901) (lf 16175177901))) (node (node (lf 32437673631771) (lf 94567060045864) (lf 8560181054193896308774) (lf 32437673631771)) (node (lf 34638576148527) (lf 123155772080156) (lf 34638576148527) (lf 34638576148527)) (node (lf 16711950553) (lf 8412634137495366893632) (lf 16711950553) (lf 16711950553)) (node (lf 8121147479) (lf 1071957875511640072) (lf 8121147479) (lf 8121147479))) (node (node (lf 10625756967207516209168) (lf 105562444922938) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1026932878649892996) (lf 1026938369496236072) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 6913040483) (lf 8486511192379956658252) (lf 6913040483) (lf 6913040483)) (node (lf 3293449) (lf 7969786150348663422988) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 90117) (lf 3260685) (lf 1044936278015803404) (lf 90117)) (node (lf 123708011454623) (lf 126452897726522) (lf 123708011454623) (lf 123708011454623)) (node (lf 56630687899719) (lf 14362001448) (lf 56630687899719) (lf 56630687899719)) (node (lf 15772459235) (lf 8634103159368411021388) (lf 15772459235) (lf 15772459235))) (node (node (lf 614411) (lf 3473729) (lf 1044936278686892054) (lf 614411)) (node (lf 129204227498147) (lf 1026943869671735392) (lf 129204227498147) (lf 129204227498147)) (node (lf 129206375243971) (lf 112161729380396) (lf 129206375243971) (lf 129206375243971)) (node (lf 66527500738633) (lf 891787501265010696) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5570207763) (lf 3391859) (lf 8191327234213792120864) (lf 5570207763)) (node (lf 1080969475564880044) (lf 8486276978811053899804) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1761491) (lf 8634103147273783115830) (lf 1761491) (lf 1761491)) (node (lf 1957999) (lf 7453178234893030866952) (lf 1957999) (lf 1957999))) (node (node (lf 10671595675) (lf 105562176487464) (lf 7010555475006696325162) (lf 10671595675)) (node (lf 864796144030826654) (lf 126454307012636) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14967087259) (lf 112163071557696) (lf 14967087259) (lf 14967087259)) (node (lf 16712130791) (lf 8191210127429340741640) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1335431) (lf 3195163) (lf 720657306655916052) (lf 1335431)) (node (lf 3422871587) (lf 1026926277485690944) (lf 3422871587) (lf 3422871587)) (node (lf 7896134315035445444742) (lf 1080992560946429992) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13134568226422340206628) (lf 8634085150467459645526) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 112711552835717) (lf 3342667) (lf 855768595756777498) (lf 112711552835717)) (node (lf 97318390292621) (lf 1117018060974129252) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939107644646129676) (lf 8855473077860397006892) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132506789388489) (lf 5682227753418909384712) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1946329093) (lf 3441021) (lf 104465953177636) (lf 1946329093)) (node (lf 1458324) (lf 900805692213379100) (lf 1458324) (lf 1458324)) (node (lf 47834326425623) (lf 1080969471201902650) (lf 47834326425623) (lf 47834326425623)) (node (lf 1080995317913796782) (lf 747672307484622856) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 85837127663781805736280076) (lf 1105960) (lf 8560172052492199690288) (lf 85837127663781805736280076)) (node (lf 141300197695649) (lf 1116987273641295912) (lf 141300197695649) (lf 141300197695649)) (node (lf 6241755165) (lf 8855464081656258527296) (lf 6241755165) (lf 6241755165)) (node (lf 1153058410315186392) (lf 8781559980984648679432) (lf 1153058410315186392) (lf 1153058410315186392)))) (node (node (node (lf 2483200005) (lf 3162407) (lf 7969849205141493235732) (lf 2483200005)) (node (lf 30239724199971) (lf 1008916277022687304) (lf 30239724199971) (lf 30239724199971)) (node (lf 7047028805) (lf 100067101294636) (lf 7047028805) (lf 7047028805)) (node (lf 61029808136231) (lf 9150612004428334268512) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433745) (lf 3178841) (lf 8560172040397571784730) (lf 1433745)) (node (lf 7449468967) (lf 15704580202) (lf 7449468967) (lf 7449468967)) (node (lf 909391) (lf 7527136373262611120182) (lf 909391) (lf 909391)) (node (lf 131407546245347) (lf 5682263782215928414216) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 7896026205551422750854) (lf 85771235426332) (lf 1071965570347876388) (lf 7896026205551422750854)) (node (lf 9076626847213796245654) (lf 8633941003393546321948) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122609976533143) (lf 13690830906) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507057856689) (lf 7969741112153366380552) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 6375612447) (lf 1053936880133685292) (lf 999907981276201030) (lf 6375612447)) (node (lf 15235326147) (lf 126450682773544) (lf 15235326147) (lf 15235326147)) (node (lf 15101321375) (lf 8265105225299742343240) (lf 15101321375) (lf 15101321375)) (node (lf 17181802716) (lf 6272586616372495335436) (lf 17181802716) (lf 17181802716)))) (node (node (node (lf 1237127) (lf 3244337) (lf 792716001010810902) (lf 1237127)) (node (lf 57727649128487) (lf 1053954472319729740) (lf 57727649128487) (lf 57727649128487)) (node (lf 128106595131529) (lf 8486367059599694495788) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266164902) (lf 9150639028225121796196) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 139277) (lf 3506533) (lf 828755800662294560) (lf 139277)) (node (lf 62125695672361) (lf 963856087935942684) (lf 62125695672361) (lf 62125695672361)) (node (lf 7584096335) (lf 8486421108292781178934) (lf 7584096335) (lf 7584096335)) (node (lf 7584194637) (lf 6272568599774962565128) (lf 7584194637) (lf 7584194637))) (node (node (lf 12416458889) (lf 1026906486276390940) (lf 972878685722574886) (lf 12416458889)) (node (lf 4362575931) (lf 8265105201110486532124) (lf 4362575931) (lf 4362575931)) (node (lf 8120901705) (lf 16107044922) (lf 8120901705) (lf 8120901705)) (node (lf 679987) (lf 7453277314084833198088) (lf 679987) (lf 679987))) (node (node (lf 14966841503) (lf 1026920779927552054) (lf 8191327250706466537534) (lf 14966841503)) (node (lf 125907571876035) (lf 1080973869248479272) (lf 125907571876035) (lf 125907571876035)) (node (lf 123710025179297) (lf 9150639012831959007304) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326211) (lf 6494001588452941152268) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 155659) (lf 3244303) (lf 7969885229540465754124) (lf 155659)) (node (lf 106113677893777) (lf 1105978) (lf 106113677893777) (lf 106113677893777)) (node (lf 98531217785703672605851654) (lf 1080987063388209192) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007363) (lf 8634112166567665778764) (lf 15504007363) (lf 15504007363))) (node (node (lf 1663115) (lf 3195205) (lf 8191210135125922136086) (lf 1663115)) (node (lf 1053937981793255562) (lf 1080987064931844192) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15772246211) (lf 8855401020266358947884) (lf 15772246211) (lf 15772246211)) (node (lf 66528037642281) (lf 76974068629516) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10134659219) (lf 3375481) (lf 855775192826560548) (lf 10134659219)) (node (lf 1080969475564863632) (lf 94568469331996) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 6241853509) (lf 126456051843126) (lf 6241853509) (lf 6241853509)) (node (lf 62129856897071) (lf 8781343808202534502408) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1286173) (lf 112159246352424) (lf 7969849217236121141290) (lf 1286173)) (node (lf 35738221944865) (lf 9150666010240467468316) (lf 35738221944865) (lf 35738221944865)) (node (lf 14966939803) (lf 8634040102376557953088) (lf 14966939803) (lf 14966939803)) (node (lf 16577781943) (lf 7969876220142187741192) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1597579) (lf 3375389) (lf 7305631310497920057364) (lf 1597579)) (node (lf 15235080355) (lf 1080969473014235200) (lf 15235080355) (lf 15235080355)) (node (lf 8486466157489704943750) (lf 16107044904) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108474425541) (lf 8855464093750886432854) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 7527046280383705464964) (lf 3211601) (lf 8560036932408750424090) (lf 7527046280383705464964)) (node (lf 1062946280693907596) (lf 15301959780) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121509793800333) (lf 9150638997438796218412) (lf 121509793800333) (lf 121509793800333)) (node (lf 1117024664621465828) (lf 6272523563778688778248) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10537312403) (lf 3383707) (lf 118759604551716) (lf 10537312403)) (node (lf 30239992635415) (lf 1026906483658801180) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151174) (lf 1008916274136809530) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1076488969238724782) (lf 891787497707962376) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 86322065875085) (lf 819749693805658123) (lf 891817192172601406) (lf 86322065875085)) (node (lf 1153027620231119008) (lf 963870381587218472) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15101305037) (lf 8855473088855513284672) (lf 15101305037) (lf 15101305037)) (node (lf 1153058409375531192) (lf 8560289124092278980616) (lf 1153058409375531192) (lf 1153058409375531192)))) (node (node (node (lf 10000343173) (lf 3375401) (lf 7969885233938512265236) (lf 10000343173)) (node (lf 88859811120685952419553286) (lf 1080973870792310856) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7047159881) (lf 1008900880973905964) (lf 7047159881) (lf 7047159881)) (node (lf 131407277777123) (lf 9150621011627589025888) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1695883) (lf 3244383) (lf 7969903251635556663322) (lf 1695883)) (node (lf 12819243183) (lf 1117024658312331376) (lf 12819243183) (lf 12819243183)) (node (lf 6375989319) (lf 8486367065097252634678) (lf 6375989319) (lf 6375989319)) (node (lf 131407411765419) (lf 828743704423596040) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14563860629) (lf 85770967138332) (lf 7010528451209908797478) (lf 14563860629)) (node (lf 16711622839) (lf 7527172387765978988572) (lf 16711622839) (lf 16711622839)) (node (lf 9076770979996205891734) (lf 14362001466) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1085498367919587504) (lf 6494019600652427411464) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 4228112407) (lf 1116987274916986924) (lf 999917876880851032) (lf 4228112407)) (node (lf 14161633475) (lf 918839882200645672) (lf 14161633475) (lf 14161633475)) (node (lf 14967038111) (lf 8634085142770878251080) (lf 14967038111) (lf 14967038111)) (node (lf 17248952545) (lf 7969687071156861091852) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 9740061023700435124228) (lf 3424567) (lf 828753600967917590) (lf 9740061023700435124228)) (node (lf 57727112224777) (lf 13691314252) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262138234951729288) (lf 105564659515436) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66527500755045) (lf 136354743648356) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3288604689) (lf 3309929) (lf 855785095008075808) (lf 3288604689)) (node (lf 91880723694654925561987088) (lf 1053928081825529884) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 7584096333) (lf 8265105215404137693238) (lf 7584096333) (lf 7584096333)) (node (lf 7315497005) (lf 7231799291609604079624) (lf 7315497005) (lf 7315497005))) (node (node (lf 828750302433935496) (lf 1080949681536499740) (lf 7305766428382346068006) (lf 828750302433935496)) (node (lf 4362575901) (lf 9150548916650155622428) (lf 4362575901) (lf 4362575901)) (node (lf 136904298930391) (lf 8265042170506912530496) (lf 136904298930391) (lf 136904298930391)) (node (lf 2023603) (lf 855785093397463048) (lf 2023603) (lf 2023603))) (node (node (lf 35736342732817) (lf 1080963975187660854) (lf 8560199085085080240196) (lf 35736342732817)) (node (lf 125907571875973) (lf 1008918473160097832) (lf 125907571875973) (lf 125907571875973)) (node (lf 1153045214564942040) (lf 136352864600136) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3514795) (lf 7453232280287582666764) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195157) (lf 7969669061156398088212) (lf 77978150488493595035746308)) (node (lf 15100813457) (lf 900825483422728203) (lf 15100813457) (lf 15100813457)) (node (lf 118210990497987) (lf 1053967664244621352) (lf 118210990497987) (lf 118210990497987)) (node (lf 1876069) (lf 8855491109851092566092) (lf 1876069) (lf 1876069))) (node (node (lf 80999653353768227677749252) (lf 3227975) (lf 720660605190799386) (lf 80999653353768227677749252)) (node (lf 59926672416811) (lf 15033171979) (lf 59926672416811) (lf 59926672416811)) (node (lf 5167996941) (lf 8855446056262632734764) (lf 5167996941) (lf 5167996941)) (node (lf 108807751488355205487591464) (lf 747685507328426016) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10403111059) (lf 3473785) (lf 1044926379994693668) (lf 10403111059)) (node (lf 1499315) (lf 7527091322972686172188) (lf 1499315) (lf 1499315)) (node (lf 1531274456747098132) (lf 136351656640566) (lf 1531274456747098132) (lf 1531274456747098132)) (node (lf 132507192090855) (lf 828750301493461000) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 15944730714125) (lf 125353654517800) (lf 855785096081817648) (lf 15944730714125)) (node (lf 1441187618913386528) (lf 94561892663336) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 120960373571738) (lf 8412724209487914467392) (lf 120960373571738) (lf 120960373571738)) (node (lf 1693419988264484952) (lf 7453376393276635529224) (lf 1693419988264484952) (lf 1693419988264484952)))) (node (node (node (lf 7158066364012550996100) (lf 3178785) (lf 7305658332095684329492) (lf 7158066364012550996100)) (node (lf 55528357437477) (lf 12885426187) (lf 55528357437477) (lf 55528357437477)) (node (lf 57729259987013) (lf 7379517379178834346028) (lf 57729259987013) (lf 57729259987013)) (node (lf 127558718603460) (lf 8855491115348650704982) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 385035) (lf 3375445) (lf 7010555466210603302938) (lf 385035)) (node (lf 3288719403) (lf 1117019160485757030) (lf 3288719403) (lf 3288719403)) (node (lf 1062962225558880396) (lf 136350985551916) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1117024664621449416) (lf 7231754255613330292744) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 10537312389) (lf 105562176487435) (lf 891817184522125348) (lf 10537312389)) (node (lf 11437512784544503578646) (lf 1116978477548388380) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610110881991) (lf 13422362682) (lf 122610110881991) (lf 122610110881991)) (node (lf 7584194609) (lf 1044909887320260616) (lf 7584194609) (lf 7584194609))) (node (node (lf 990879889489084564) (lf 900814492534374444) (lf 1044939579503476798) (lf 990879889489084564)) (node (lf 4765294659) (lf 1053942375476805672) (lf 4765294659) (lf 4765294659)) (node (lf 53332690001999) (lf 9150639008433912496192) (lf 53332690001999) (lf 53332690001999)) (node (lf 1007709) (lf 6124985642184786214924) (lf 1007709) (lf 1007709)))) (node (node (node (lf 13221666949) (lf 3244331) (lf 7010456384819777716246) (lf 13221666949)) (node (lf 1035923583015338118) (lf 13422878792) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119310502125765) (lf 1080958476085575724) (lf 119310502125765) (lf 119310502125765)) (node (lf 131407277777063) (lf 128657893703776) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1433759) (lf 3408225) (lf 792721498568949792) (lf 1433759)) (node (lf 16040452267) (lf 16644104312) (lf 16040452267) (lf 16040452267)) (node (lf 14966972619) (lf 8265042165009354391606) (lf 14966972619) (lf 14966972619)) (node (lf 1062978719843958954) (lf 7453151213295266594824) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 14563860617) (lf 900805696709787676) (lf 7010555472807673069606) (lf 14563860617)) (node (lf 1581241) (lf 109961632350236) (lf 1581241) (lf 1581241)) (node (lf 6510288983) (lf 1117015860944044090) (lf 6510288983) (lf 6510288983)) (node (lf 1007735) (lf 7453250292487068925960) (lf 1007735) (lf 1007735))) (node (node (lf 10805829783) (lf 864791193341919286) (lf 1071978769453793374) (lf 10805829783)) (node (lf 4899512387) (lf 1035933474257109032) (lf 4899512387) (lf 4899512387)) (node (lf 53332690018337) (lf 8634103157169387765832) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162371) (lf 7010483400919983849484) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9731907717) (lf 3440955) (lf 828755799991205910) (lf 9731907717)) (node (lf 1400875) (lf 1008923973604081750) (lf 1400875) (lf 1400875)) (node (lf 58829174317131) (lf 109962706092076) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129454243913) (lf 9150666050922397696102) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10805715085) (lf 3457387) (lf 1071957877122252832) (lf 10805715085)) (node (lf 106114751783085) (lf 6715389547731715719196) (lf 106114751783085) (lf 106114751783085)) (node (lf 12396644405983100600336) (lf 9150548930943806783542) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 15906726061) (lf 8191029983444245594120) (lf 15906726061) (lf 15906726061))) (node (node (lf 972878685320429704) (lf 10470088732) (lf 8560172046994641551398) (lf 972878685320429704)) (node (lf 35738356244527) (lf 8634085118581622439964) (lf 35738356244527) (lf 35738356244527)) (node (lf 16711885015) (lf 109964048269376) (lf 16711885015) (lf 16711885015)) (node (lf 135255098540210) (lf 972878683709308936) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10625756950164884652048) (lf 12214919222) (lf 8191327255104513048646) (lf 10625756950164884652048)) (node (lf 8412634141899923931268) (lf 1117004865827602472) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1153045214564909216) (lf 9150548943038434689100) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3211529) (lf 7010528436916257636364) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335429) (lf 3277079) (lf 6272586620770541846548) (lf 1335429)) (node (lf 1335331) (lf 1008911876090232839) (lf 1335331) (lf 1335331)) (node (lf 127008023060679) (lf 1053968763756265512) (lf 127008023060679) (lf 127008023060679)) (node (lf 59930430971973) (lf 131955086458956) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 112710479126669) (lf 3162443) (lf 7010483408616565243930) (lf 112710479126669)) (node (lf 90673421238059478307651620) (lf 1080989262411497479) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7315497029) (lf 8855464070661142249516) (lf 7315497029) (lf 7315497029)) (node (lf 136905372803303) (lf 104465953677374) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14161240211) (lf 3219847) (lf 101166881308708) (lf 14161240211)) (node (lf 12282388627) (lf 8855256896282189807644) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 1008911876090232890) (lf 1761367) (lf 1761367)) (node (lf 132507192058031) (lf 7969714090555602108424) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 33537319477261) (lf 131950455947304) (lf 1044936280431722544) (lf 33537319477261)) (node (lf 141300197744817) (lf 1008900880973791272) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510321741) (lf 9150593972437638709312) (lf 6510321741) (lf 6510321741)) (node (lf 136905775456473) (lf 8781541966586139164680) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 4630585349) (lf 3326241) (lf 855785094202769428) (lf 4630585349)) (node (lf 30239321546787) (lf 963880277192015879) (lf 30239321546787) (lf 30239321546787)) (node (lf 4899528713) (lf 8412535047308448284716) (lf 4899528713) (lf 4899528713)) (node (lf 57731273482311) (lf 136353804124246) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 81605370723245044590002182) (lf 3490133) (lf 891813891624452122) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 15436177510) (lf 3154468903) (lf 3154468903)) (node (lf 1695823) (lf 1026920777309962294) (lf 1695823) (lf 1695823)) (node (lf 61030076604459) (lf 8190984947447971807240) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10256777044239291965446) (lf 123154362793995) (lf 909835981346619428) (lf 10256777044239291965446)) (node (lf 105015642841255) (lf 7896071240443822080028) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311441649815) (lf 1035940071326974010) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507192107185) (lf 7010510420318724866056) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1302559) (lf 1008900883859898412) (lf 972885284000301124) (lf 1302559)) (node (lf 5033746499) (lf 105557411708968) (lf 5033746499) (lf 5033746499)) (node (lf 12913153249393488019486) (lf 136352327729216) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 1711434935858593852) (lf 7969660049559096819724) (lf 1711434935858593852) (lf 1711434935858593852)))) (node (node (node (lf 188423) (lf 3457325) (lf 6493974572352735019030) (lf 188423)) (node (lf 26940786663461) (lf 1026932874287022156) (lf 26940786663461) (lf 26940786663461)) (node (lf 119310502125705) (lf 7527136367765052981292) (lf 119310502125705) (lf 119310502125705)) (node (lf 9076870068535266394310) (lf 8855473108646722584676) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1187857) (lf 3375461) (lf 828753601639006240) (lf 1187857)) (node (lf 1450033) (lf 819740897712603164) (lf 1450033) (lf 1450033)) (node (lf 16040845519) (lf 109963377180726) (lf 16040845519) (lf 16040845519)) (node (lf 7315742821) (lf 8781316786604770230280) (lf 7315742821) (lf 7315742821))) (node (node (lf 14563942549) (lf 963856091493089308) (lf 855785095410728998) (lf 14563942549)) (node (lf 34638576050203) (lf 8633995046589074866204) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769431) (lf 15301640250) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007715) (lf 828759097586614280) (lf 1007715) (lf 1007715))) (node (node (lf 12819095707) (lf 963870384875814966) (lf 8560172060188781084734) (lf 12819095707)) (node (lf 6778626117) (lf 918844280247222312) (lf 6778626117) (lf 6778626117)) (node (lf 6510288929) (lf 8855473093253559795784) (lf 6510288929) (lf 6510288929)) (node (lf 3260675) (lf 855760899175383052) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1138699) (lf 3350935) (lf 855785094336987158) (lf 1138699)) (node (lf 90067113590792198824411146) (lf 1117010364392734806) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12175328513094792527882) (lf 8486421102795223040044) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 57731273269289) (lf 131957099724906) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 11879587985) (lf 3408241) (lf 7305793446681575456800) (lf 11879587985)) (node (lf 132504104607917) (lf 7527046286976412385308) (lf 132504104607917) (lf 132504104607917)) (node (lf 12396716473472743178256) (lf 8634085132875273601078) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 15906676941) (lf 6125012661583527231496) (lf 15906676941) (lf 15906676941))) (node (node (lf 32437539397651) (lf 94567328481320) (lf 8781541983078813581350) (lf 32437539397651)) (node (lf 864796144030826654) (lf 8634103132980131954716) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16711885001) (lf 8486421113790339317824) (lf 16711885001) (lf 16711885001)) (node (lf 8121147447) (lf 7231979435594699227144) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805829789) (lf 109960491499578) (lf 10805829789) (lf 10805829789)) (node (lf 1630279) (lf 1035945568885194792) (lf 1630279) (lf 1630279)) (node (lf 7181475939) (lf 8634085144969901506636) (lf 7181475939) (lf 7181475939)) (node (lf 3326217) (lf 855785093665898508) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 155653) (lf 3326221) (lf 1071957875780075532) (lf 155653)) (node (lf 10805813393) (lf 131950455947322) (lf 10805813393) (lf 10805813393)) (node (lf 56630687883331) (lf 1026943867054456872) (lf 56630687883331) (lf 56630687883331)) (node (lf 15369789635) (lf 8855464088253328293964) (lf 15369789635) (lf 15369789635))) (node (node (lf 1155211) (lf 3506497) (lf 1071957876451164182) (lf 1155211)) (node (lf 783720904639398026) (lf 1035951068658057312) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 15772262603) (lf 8265105209906579554348) (lf 15772262603) (lf 15772262603)) (node (lf 66527500738601) (lf 909801899774525448) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1812127763) (lf 3473779) (lf 765703198936973348) (lf 1812127763)) (node (lf 1080961229026328720) (lf 8633850931400998748188) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1728707) (lf 8855464076158700388406) (lf 1728707) (lf 1728707)) (node (lf 62129856929895) (lf 7969687068957837836296) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10537361555) (lf 105562444922920) (lf 7453277332776530870314) (lf 10537361555)) (node (lf 105015575691422) (lf 8855491083462813499420) (lf 105015575691422) (lf 105015575691422)) (node (lf 14832787659) (lf 8265105220901695832128) (lf 14832787659) (lf 14832787659)) (node (lf 16712130775) (lf 8560145008904202862600) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1597575) (lf 3244315) (lf 6125039689778361270292) (lf 1597575)) (node (lf 6644097059) (lf 1035933476472012864) (lf 6644097059) (lf 6644097059)) (node (lf 8486430125394151096454) (lf 1117021358502264872) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13134550210374361710628) (lf 8855446079352376918102) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 112711552966797) (lf 3391821) (lf 828753601236353050) (lf 112711552966797)) (node (lf 130304007577741) (lf 1117018061242564708) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793849541) (lf 9150620983040286703660) (lf 121509793849541) (lf 121509793849541)) (node (lf 136904835899593) (lf 5903588682303826657288) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1243008891726479364) (lf 3473789) (lf 107764488110116) (lf 1243008891726479364)) (node (lf 1507476) (lf 918820090991296540) (lf 1507476) (lf 1507476)) (node (lf 52232641372183) (lf 1116998268757737530) (lf 52232641372183) (lf 52232641372183)) (node (lf 8855513644349823500462) (lf 792708304429416456) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 85837127663781805736230924) (lf 327691) (lf 7969885249331675054128) (lf 85837127663781805736230924)) (node (lf 141300197630113) (lf 11543085096) (lf 141300197630113) (lf 141300197630113)) (node (lf 1843421) (lf 9150611986836148224064) (lf 1843421) (lf 1843421)) (node (lf 1153058410315186360) (lf 8191327221019652587528) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 4630683653) (lf 3227943) (lf 8560145015501272629268) (lf 4630683653)) (node (lf 56628540137507) (lf 1026930675263766600) (lf 56628540137507) (lf 56628540137507)) (node (lf 4899512329) (lf 864785690750566444) (lf 4899512329) (lf 4899512329)) (node (lf 108203214782563847118798918) (lf 125359358771296) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1695889) (lf 3277145) (lf 7453376403172240179226) (lf 1695889)) (node (lf 7449600047) (lf 15704342539) (lf 7449600047) (lf 7449600047)) (node (lf 5302214727) (lf 7896071254737473241142) (lf 5302214727) (lf 5302214727)) (node (lf 131407546245323) (lf 5903624711100845686792) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 10805764245) (lf 774704907143184412) (lf 972888576092618788) (lf 10805764245)) (node (lf 9076653869361651826838) (lf 8855301932278463594524) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571270) (lf 1008923970718318650) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303419314353) (lf 8191102041038283653128) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 2080595991) (lf 1080958477629521964) (lf 1044943977549987910) (lf 2080595991)) (node (lf 13624729795) (lf 128649974464552) (lf 13624729795) (lf 13624729795)) (node (lf 123710025162959) (lf 8634040106774604464200) (lf 123710025162959) (lf 123710025162959)) (node (lf 17249018097) (lf 828747003226963980) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1368199) (lf 3309873) (lf 101165136379926) (lf 1368199)) (node (lf 57727112241161) (lf 1080976069815566412) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044953874296258756) (lf 8633941012189639344172) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 9076870067985174806694) (lf 128658162139236) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 2214731785) (lf 3539301) (lf 828759099197227040) (lf 2214731785)) (node (lf 62126769446957) (lf 1008892084880736284) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510190665) (lf 8855355989767643299894) (lf 6510190665) (lf 6510190665)) (node (lf 7584194605) (lf 6493929528659879837704) (lf 7584194605) (lf 7584194605))) (node (node (lf 14563942537) (lf 1035913685262712860) (lf 999900283486847014) (lf 14563942537)) (node (lf 4094124077) (lf 8412679153700431380508) (lf 4094124077) (lf 4094124077)) (node (lf 66526963769417) (lf 16643981370) (lf 66526963769417) (lf 66526963769417)) (node (lf 13651140118577370775602) (lf 7969786148149640167432) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1318945) (lf 1035927978913873974) (lf 8560262132181328658494) (lf 1318945)) (node (lf 125907840311491) (lf 1117002666804314152) (lf 125907840311491) (lf 125907840311491)) (node (lf 141302345490593) (lf 128656283091016) (lf 141302345490593) (lf 141302345490593)) (node (lf 3350935) (lf 828753600296828940) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548875) (lf 3260687) (lf 8191327223218675843084) (lf 548875)) (node (lf 123705863938193) (lf 475147) (lf 123705863938193) (lf 123705863938193)) (node (lf 98531217821735768226848774) (lf 1117015860944044072) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15504007331) (lf 8855473095452583051340) (lf 15504007331) (lf 15504007331))) (node (node (lf 1155085) (lf 3227973) (lf 7305793441184017317910) (lf 1155085)) (node (lf 1417261) (lf 1117015861950873696) (lf 1417261) (lf 1417261)) (node (lf 8634004080183119200394) (lf 117659287601196) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129453998121) (lf 747674512212148236) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10403094675) (lf 3408249) (lf 891803990382395428) (lf 10403094675)) (node (lf 1466419) (lf 819740897981153308) (lf 1466419) (lf 1466419)) (node (lf 5973254165) (lf 8855491097756464660534) (lf 5973254165) (lf 5973254165)) (node (lf 110620845065368920025317422) (lf 720650709586149384) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 18143888236565) (lf 117656804573224) (lf 8560172049193664806954) (lf 18143888236565)) (node (lf 1441187619047702576) (lf 131951865233436) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 122060556353738) (lf 8855401031261475225664) (lf 122060556353738) (lf 122060556353738)) (node (lf 16577650871) (lf 8191237149027105013768) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1335443) (lf 3391773) (lf 7969714097152671875092) (lf 1335443)) (node (lf 12013887651) (lf 1116998269764829248) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 16643981352) (lf 1646665) (lf 1646665)) (node (lf 130307766132933) (lf 9150611998930776129622) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 7527046286980976582794) (lf 3244369) (lf 6494019610548032061466) (lf 7527046286980976582794)) (node (lf 129753983303820) (lf 1053968765702455398) (lf 129753983303820) (lf 129753983303820)) (node (lf 130305886822541) (lf 128654404042796) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080992019110461640) (lf 6493884492663606050824) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10537312389) (lf 85770966892555) (lf 127555697704996) (lf 10537312389)) (node (lf 34638307581975) (lf 1035913683047759900) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511405016791359471638) (lf 1053952271081603130) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1974385) (lf 909801896485879816) (lf 1974385) (lf 1974385))) (node (node (lf 88521223348365) (lf 819749699509993516) (lf 909831590682116158) (lf 88521223348365)) (node (lf 1153027620231053472) (lf 1008906378532012072) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15101304989) (lf 9150620994035402981440) (lf 15101304989) (lf 15101304989)) (node (lf 1007723) (lf 8781650052977196253192) (lf 1007723) (lf 1007723)))) (node (node (node (lf 13221568645) (lf 3522857) (lf 8560181044298291658772) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 1080973871060746312) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5973286921) (lf 1026915279751823404) (lf 5973286921) (lf 5973286921)) (node (lf 128108608643271) (lf 126458870415456) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1302663) (lf 3277151) (lf 8191327230915257237530) (lf 1302663)) (node (lf 16040468655) (lf 16107233392) (lf 16040468655) (lf 16040468655)) (node (lf 7449731143) (lf 9150449851752004452406) (lf 7449731143) (lf 7449731143)) (node (lf 1071986469458690250) (lf 7010429355525432049672) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 12416458903) (lf 85771235573788) (lf 7305676356389798494246) (lf 12416458903)) (node (lf 12953526455) (lf 7896107269240841109532) (lf 12953526455) (lf 12953526455)) (node (lf 9076798002144061472918) (lf 1026943867054456890) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153054011731837104) (lf 828755799051681800) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 6375596055) (lf 11543085067) (lf 1044953873154637912) (lf 6375596055)) (node (lf 15235375299) (lf 963875879145439272) (lf 15235375299) (lf 15235375299)) (node (lf 1008928926440472734) (lf 9150593976835685220424) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 17248952513) (lf 720652908609404940) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 9740205138888510980100) (lf 3522871) (lf 7010510428015306260502) (lf 9740205138888510980100)) (node (lf 57727649128457) (lf 13690830859) (lf 57727649128457) (lf 57727649128457)) (node (lf 1044953874296258696) (lf 8265042159511796252716) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 57731273498697) (lf 8855491124144743727206) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 270353) (lf 3359083) (lf 891813892027105312) (lf 270353)) (node (lf 91882494582086001678942224) (lf 1080949679992406044) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 7584096329) (lf 8412679167994082541622) (lf 7584096329) (lf 7584096329)) (node (lf 16175177963) (lf 7305586267904576503816) (lf 16175177963) (lf 16175177963))) (node (node (lf 972865490509791368) (lf 1080949681804935196) (lf 7453340380972290916390) (lf 972865490509791368)) (node (lf 4094009373) (lf 117658213859356) (lf 4094009373) (lf 4094009373)) (node (lf 15101272279) (lf 8633977051981774651456) (lf 15101272279) (lf 15101272279)) (node (lf 1859795) (lf 882806691161735176) (lf 1859795) (lf 1859795))) (node (node (lf 53330676293661) (lf 1080963975456096310) (lf 8560262135479863541828) (lf 53330676293661)) (node (lf 125907840311429) (lf 1026932871938015272) (lf 125907840311429) (lf 125907840311429)) (node (lf 1013431976714764448) (lf 8265105227498765598796) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3547567) (lf 8560036924712169029644) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3162391) (lf 8191029990041315360788) (lf 1106053)) (node (lf 15101075617) (lf 918839882200645639) (lf 15101075617) (lf 15101075617)) (node (lf 127007083520195) (lf 1080989262411497512) (lf 127007083520195) (lf 127007083520195)) (node (lf 59930430972003) (lf 9150639015030982262860) (lf 59930430972003) (lf 59930430972003))) (node (node (lf 81000833945388945089052676) (lf 3260743) (lf 6125039693076896153626) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 15033524320) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 9150593961442522431532) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789404901) (lf 104461859536932) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 12013723795) (lf 3506553) (lf 792726996127137828) (lf 12013723795)) (node (lf 1466531) (lf 7896026204447548293148) (lf 1466531) (lf 1466531)) (node (lf 1531272257321074708) (lf 900825483422728250) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 132507192090831) (lf 7231844327605877866504) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 18143888187405) (lf 126452897726504) (lf 891813893100847152) (lf 18143888187405)) (node (lf 106115691389105) (lf 864785690750451752) (lf 106115691389105) (lf 106115691389105)) (node (lf 122059885199514) (lf 8486511185782886891584) (lf 122059885199514) (lf 122059885199514)) (node (lf 206716307161192) (lf 7969885227341442498568) (lf 206716307161192) (lf 206716307161192)))) (node (node (node (lf 872488965) (lf 3211553) (lf 7305676346494193844244) (lf 872488965)) (node (lf 88255274378863047984037892) (lf 12886040640) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 40136939708425) (lf 7527091331768779194412) (lf 40136939708425) (lf 40136939708425)) (node (lf 129757741859012) (lf 9150639020528540401750) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 385055) (lf 3391829) (lf 7305703371390492999706) (lf 385055)) (node (lf 3288719399) (lf 1117019160754192486) (lf 3288719399) (lf 3288719399)) (node (lf 1062970472097464460) (lf 864791188308705334) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1925227) (lf 7305541231908302716936) (lf 1925227) (lf 1925227))) (node (node (lf 1237015) (lf 109960223064075) (lf 972881979022753828) (lf 1237015)) (node (lf 11437512780695877238806) (lf 10469457948) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135804653084887) (lf 963882476215304250) (lf 135804653084887) (lf 135804653084887)) (node (lf 7584161841) (lf 6272640657369000624136) (lf 7584161841) (lf 7584161841))) (node (node (lf 990879889489084556) (lf 900814492802809900) (lf 1071961177267748926) (lf 990879889489084556)) (node (lf 5033730115) (lf 1080963973643681832) (lf 5033730115) (lf 5033730115)) (node (lf 53332690001951) (lf 128655746220096) (lf 53332690001951) (lf 53332690001951)) (node (lf 893021) (lf 828743704692031500) (lf 893021) (lf 893021)))) (node (node (node (lf 882786900221427845) (lf 3260715) (lf 7305604289999667413014) (lf 882786900221427845)) (node (lf 1035927981061849222) (lf 13422362635) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595147973) (lf 1116987273641410604) (lf 128106595147973) (lf 128106595147973)) (node (lf 135805324288199) (lf 9150666047623862812768) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1695903) (lf 3440993) (lf 101165807468576) (lf 1695903)) (node (lf 12819226791) (lf 16643981323) (lf 12819226791) (lf 12819226791)) (node (lf 16040714443) (lf 8633977046484216512566) (lf 16040714443) (lf 16040714443)) (node (lf 1071985919098699946) (lf 7969660047360073564168) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14564139159) (lf 918820094950866972) (lf 7305703377987562766374) (lf 14564139159)) (node (lf 16711688377) (lf 7896125283639350624284) (lf 16711688377) (lf 16711688377)) (node (lf 5973401673) (lf 15033172026) (lf 5973401673) (lf 5973401673)) (node (lf 974947) (lf 7969759126551875895304) (lf 974947) (lf 974947))) (node (node (lf 12819112095) (lf 900819990092513334) (lf 1071984267011932264) (lf 12819112095)) (node (lf 6778560579) (lf 1053947873035026472) (lf 6778560579) (lf 6778560579)) (node (lf 6510338081) (lf 8855464086054305038408) (lf 6510338081) (lf 6510338081)) (node (lf 3195139) (lf 7305631306099873546252) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13490004101) (lf 3473723) (lf 828759098526138390) (lf 13490004101)) (node (lf 58827831877675) (lf 1026938371845161046) (lf 58827831877675) (lf 58827831877675)) (node (lf 12175202411205714526218) (lf 7896125292435443646508) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 62129454243881) (lf 131956831289446) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11879456909) (lf 3162479) (lf 7305766425083811184672) (lf 11879456909)) (node (lf 132503030849709) (lf 774704901707366428) (lf 132503030849709) (lf 132503030849709)) (node (lf 12396716463577138528272) (lf 117659958689846) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 16175177957) (lf 8559964864919107715080) (lf 16175177957) (lf 16175177957))) (node (node (lf 972878685320413320) (lf 10469212171) (lf 7453376409769309945894) (lf 972878685320413320)) (node (lf 35738356211759) (lf 8855446047466539712540) (lf 35738356211759) (lf 35738356211759)) (node (lf 136904298930377) (lf 7896125303430559924288) (lf 136904298930377) (lf 136904298930377)) (node (lf 2023543) (lf 999900281473581064) (lf 2023543) (lf 2023543))) (node (node (lf 87046201075363972919820304) (lf 12214255627) (lf 8560262136579375169606) (lf 87046201075363972919820304)) (node (lf 1026930679425286276) (lf 13690830888) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1153045214430691488) (lf 117661435084876) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3227913) (lf 7231889365801174908940) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1597573) (lf 3293463) (lf 828747003763834900) (lf 1597573)) (node (lf 2617548835) (lf 1008911878707740736) (lf 2617548835) (lf 2617548835)) (node (lf 118211393151171) (lf 1080990361923141672) (lf 118211393151171) (lf 118211393151171)) (node (lf 57731139018789) (lf 136353133035596) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 112711552868493) (lf 3195211) (lf 7305631313796454940698) (lf 112711552868493)) (node (lf 90673421238059478307651596) (lf 1080989263955099748) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5167947789) (lf 9150611975841031946284) (lf 5167947789) (lf 5167947789)) (node (lf 132506789404873) (lf 1044939575409836094) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7748434236364146507923) (lf 3375485) (lf 891809487940616228) (lf 7748434236364146507923)) (node (lf 12416606357) (lf 9150404801462079504412) (lf 12416606357) (lf 12416606357)) (node (lf 52232775721031) (lf 1026926274868150330) (lf 52232775721031) (lf 52232775721031)) (node (lf 131407411994831) (lf 8191075019440519381000) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 51129505521677) (lf 131950724382760) (lf 7969849220534656024624) (lf 51129505521677)) (node (lf 141300197744801) (lf 1035922479140667432) (lf 141300197744801) (lf 141300197744801)) (node (lf 6510321693) (lf 123158187999296) (lf 6510321693) (lf 6510321693)) (node (lf 141303956185305) (lf 7969903241739952013320) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 1409392645) (lf 3178789) (lf 891813891221798932) (lf 1409392645)) (node (lf 56627600613411) (lf 963880280480464968) (lf 56627600613411) (lf 56627600613411)) (node (lf 48933166964745) (lf 8486322023603420708908) (lf 48933166964745) (lf 48933166964745)) (node (lf 61029942616135) (lf 8486529217773582450784) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1187979) (lf 3359063) (lf 972878684917268506) (lf 1187979)) (node (lf 4228243499) (lf 1080992562758418538) (lf 4228243499) (lf 4228243499)) (node (lf 647243) (lf 1080963973643714614) (lf 647243) (lf 647243)) (node (lf 109412288176133265261609034) (lf 8559919828922833928200) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 84023517546408279781031942) (lf 131950455947275) (lf 972886377069330468) (lf 84023517546408279781031942)) (node (lf 105015642841239) (lf 8265006121918684200988) (lf 105015642841239) (lf 105015642841239)) (node (lf 122609976631495) (lf 1053954470104891450) (lf 122609976631495) (lf 122609976631495)) (node (lf 141303419363561) (lf 7231871349203642138632) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 2214846491) (lf 1026915282369413164) (lf 1044942878038360132) (lf 2214846491)) (node (lf 13356277955) (lf 112155286781992) (lf 13356277955) (lf 13356277955)) (node (lf 1576312102153994270) (lf 8265060189303468556360) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 2105581) (lf 828744804203675660) (lf 2105581) (lf 2105581)))) (node (node (node (lf 319495) (lf 3522861) (lf 828750302432985110) (lf 319495)) (node (lf 22542605918217) (lf 1026932874555457612) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147913) (lf 7896071249239915102252) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870068535266394278) (lf 9150621013826612281444) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1140957193) (lf 3391845) (lf 7305658338692754096160) (lf 1140957193)) (node (lf 35737416622121) (lf 85765799608348) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510207053) (lf 7896125297933001785398) (lf 6510207053) (lf 6510207053)) (node (lf 7315742797) (lf 5903633718300100444168) (lf 7315742797) (lf 7315742797))) (node (node (lf 12416360585) (lf 1008892087498440732) (lf 882806693175001126) (lf 12416360585)) (node (lf 94905178124558541550665770) (lf 8855355975473992138780) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526426882121) (lf 15435874362) (lf 66526426882121) (lf 66526426882121)) (node (lf 1007699) (lf 7010555456314998652936) (lf 1007699) (lf 1007699))) (node (node (lf 14966579355) (lf 963870385144250422) (lf 7969885257028256448574) (lf 14966579355)) (node (lf 6778560517) (lf 1008916274136809512) (lf 6778560517) (lf 6778560517)) (node (lf 12986944728738600517664) (lf 9150620998433449492552) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3285391) (lf 882782497342259212) (lf 3285391) (lf 3285391)))) (node (node (node (lf 106507) (lf 3375425) (lf 891813891356016662) (lf 106507)) (node (lf 90068884478223274941366282) (lf 14362402902) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893214411) (lf 8633995055385167888428) (lf 13893214411) (lf 13893214411)) (node (lf 66528037642341) (lf 136355146301546) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 792721505079361672) (lf 3457393) (lf 8560172043696106668064) (lf 792721505079361672)) (node (lf 132503030833297) (lf 7895981168451274506268) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728595) (lf 8855446061760190873654) (lf 1728595) (lf 1728595)) (node (lf 15906676909) (lf 7010456377123196321800) (lf 15906676909) (lf 15906676909))) (node (node (lf 85231410240267290920763402) (lf 100064886702120) (lf 8781559997477323096102) (lf 85231410240267290920763402)) (node (lf 105565935550638) (lf 8855464061865049227292) (lf 105565935550638) (lf 105565935550638)) (node (lf 1117015867454570696) (lf 8633995066380284166208) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 7986798679) (lf 7305766411889671651336) (lf 7986798679) (lf 7986798679))) (node (node (lf 123705863954589) (lf 117656804573242) (lf 123705863954589) (lf 123705863954589)) (node (lf 47833655337027) (lf 1053959967663112232) (lf 47833655337027) (lf 47833655337027)) (node (lf 7181492323) (lf 8855446073854818779212) (lf 7181492323) (lf 7181492323)) (node (lf 3178765) (lf 882806691430170636) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 286725) (lf 3162383) (lf 7969849200743446724620) (lf 286725)) (node (lf 12953329821) (lf 131950724382778) (lf 12953329821) (lf 12953329821)) (node (lf 56630687948871) (lf 1035951066443415592) (lf 56630687948871) (lf 56630687948871)) (node (lf 15369789603) (lf 9150611993433217990732) (lf 15369789603) (lf 15369789603))) (node (node (lf 1269899) (lf 3522881) (lf 7305766419586253045782) (lf 1269899)) (node (lf 1053937981860438154) (lf 1035951068926492768) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 13893198019) (lf 8412679162496524402732) (lf 13893198019) (lf 13893198019)) (node (lf 57731139051561) (lf 1044909888595886088) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 5570224147) (lf 3506547) (lf 792724797103849508) (lf 5570224147)) (node (lf 8855301943827497320592) (lf 8855211860285916020764) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1728659) (lf 125356540198966) (lf 1728659) (lf 1728659)) (node (lf 62129856929871) (lf 8191047997842755108872) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10671579283) (lf 109960223064104) (lf 7969786166841337839658) (lf 10671579283)) (node (lf 1581121) (lf 9150638988642703196188) (lf 1581121) (lf 1581121)) (node (lf 14967005387) (lf 8412679173491640680512) (lf 14967005387) (lf 14967005387)) (node (lf 16712130743) (lf 7305793433487435923464) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1204363) (lf 3277083) (lf 828750302298767380) (lf 1204363)) (node (lf 11476983971) (lf 1035933476740448320) (lf 11476983971) (lf 11476983971)) (node (lf 8486466154191170060422) (lf 15704342568) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13134568224772871192612) (lf 9150593984532266614870) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 6346382602072256233604) (lf 3490125) (lf 7010510430214329516058) (lf 6346382602072256233604)) (node (lf 96768634470540) (lf 15301640199) (lf 96768634470540) (lf 96768634470540)) (node (lf 130305886871749) (lf 126455380754476) (lf 130305886871749) (lf 130305886871749)) (node (lf 136905372803273) (lf 630578717038575624) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10537312403) (lf 3506557) (lf 108863999754276) (lf 10537312403)) (node (lf 1499191) (lf 963856087936090140) (lf 1499191) (lf 1499191)) (node (lf 65427317907479) (lf 12885426234) (lf 65427317907479) (lf 65427317907479)) (node (lf 1080995317913600174) (lf 101164196855816) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 88521223397525) (lf 1138728) (lf 8560262124484747264048) (lf 88521223397525)) (node (lf 869299194036617376) (lf 100059450884136) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1810637) (lf 125357211287616) (lf 1810637) (lf 1810637)) (node (lf 1153058410315055288) (lf 8560262102494514708488) (lf 1153058410315055288) (lf 1153058410315055288)))) (node (node (node (lf 4630814725) (lf 3260711) (lf 7305793440084505690132) (lf 4630814725)) (node (lf 88858040197222780681601030) (lf 1035937874518523976) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166948361) (lf 918828887084318764) (lf 48933166948361) (lf 48933166948361)) (node (lf 108203214782563847118798886) (lf 8634112177562782056544) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1302667) (lf 3342681) (lf 7969885237237047148570) (lf 1302667)) (node (lf 11879702699) (lf 15704612970) (lf 11879702699) (lf 11879702699)) (node (lf 6375989323) (lf 8265006136212335362102) (lf 6375989323) (lf 6375989323)) (node (lf 131407411962059) (lf 6124985639985762959368) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10134659209) (lf 819740903148535836) (lf 1071975465952673828) (lf 10134659209)) (node (lf 12953526455) (lf 9150449837458353291292) (lf 12953526455) (lf 12953526455)) (node (lf 8191327264458147414166) (lf 1026938369496236090) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153054011731837160) (lf 8560036922513145774088) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 4228112411) (lf 1080958477897957420) (lf 1071965575314260038) (lf 4228112411)) (node (lf 14161600707) (lf 136347495383080) (lf 14161600707) (lf 14161600707)) (node (lf 123710025162911) (lf 9150548940839411433544) (lf 123710025162911) (lf 123710025162911)) (node (lf 17249018081) (lf 7010456379322219577356) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1630343) (lf 3359031) (lf 891795194289356822) (lf 1630343)) (node (lf 26940786647049) (lf 1080976070084001868) (lf 26940786647049) (lf 26940786647049)) (node (lf 972888033719779464) (lf 8855301941074556616748) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1908841) (lf 9150666049822886068324) (lf 1908841) (lf 1908841))) (node (node (lf 3288473609) (lf 3359079) (lf 7305703374689027883040) (lf 3288473609)) (node (lf 35737416572945) (lf 1026906483658653724) (lf 35737416572945) (lf 35737416572945)) (node (lf 7583932489) (lf 9150503894947532996662) (lf 7583932489) (lf 7583932489)) (node (lf 7315693645) (lf 828744803935240200) (lf 7315693645) (lf 7315693645))) (node (node (lf 14564139169) (lf 1035913685531148316) (lf 1044936279760633894) (lf 14564139169)) (node (lf 4094124061) (lf 8486466129995403804700) (lf 4094124061) (lf 4094124061)) (node (lf 12691900407449987498056) (lf 7527172407557188288576) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2023651) (lf 8560081958509419560968) (lf 2023651) (lf 2023651))) (node (node (lf 35736342749213) (lf 1035927979182309430) (lf 7969885260326791331908) (lf 35736342749213)) (node (lf 125907840344261) (lf 13422362664) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709890961569) (lf 9150666034429723279432) (lf 123709890961569) (lf 123709890961569)) (node (lf 3449251) (lf 7010510422517748121612) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 286739) (lf 3293455) (lf 8560262104693537964044) (lf 286739)) (node (lf 123708011454621) (lf 1138746) (lf 123708011454621) (lf 123708011454621)) (node (lf 98531217821735768159698950) (lf 15033172008) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772442819) (lf 9150621000632472748108) (lf 15772442819) (lf 15772442819))) (node (node (lf 42334217707533) (lf 3162439) (lf 7969885235038023893014) (lf 42334217707533)) (node (lf 26941055131685) (lf 1117015862219309152) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 8412724198492798189612) (lf 1679437) (lf 1679437)) (node (lf 66527500509225) (lf 792710508485935116) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 12013707411) (lf 3424633) (lf 909818389160312868) (lf 12013707411)) (node (lf 3959873587) (lf 7084369465202851627036) (lf 3959873587) (lf 3959873587)) (node (lf 6241689621) (lf 128655075131446) (lf 6241689621) (lf 6241689621)) (node (lf 13503521126143666798638) (lf 6125039683181291503624) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 18143888236557) (lf 123154362794024) (lf 7969885246033140170794) (lf 18143888236557)) (node (lf 1441187619047702560) (lf 136349911810076) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 122060556353690) (lf 9150548936441364922432) (lf 122060556353690) (lf 122060556353690)) (node (lf 1117028512710705334) (lf 8560172030501967134728) (lf 1117028512710705334) (lf 1117028512710705334)))) (node (node (node (lf 1597587) (lf 3440925) (lf 891794094777729044) (lf 1597587)) (node (lf 15235113123) (lf 1116998270033264704) (lf 15235113123) (lf 15235113123)) (node (lf 4899528773) (lf 819749694074175532) (lf 4899528773) (lf 4899528773)) (node (lf 1062977070778040516) (lf 125358687682646) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 7527046286980775231620) (lf 3260753) (lf 828755800259641370) (lf 7527046286980775231620)) (node (lf 129754184654988) (lf 1080990363466727526) (lf 129754184654988) (lf 129754184654988)) (node (lf 1062970472097464516) (lf 9150666019036560490540) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1117020816129425608) (lf 828739306377019400) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1286293) (lf 9060024331) (lf 130854232637476) (lf 1286293)) (node (lf 65424633159703) (lf 1053928081825677340) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610110882003) (lf 1080973869248479290) (lf 122610110882003) (lf 122610110882003)) (node (lf 7584211049) (lf 972852292208590856) (lf 7584211049) (lf 7584211049))) (node (node (lf 121506572181645) (lf 94567328596012) (lf 972881985465417790) (lf 121506572181645)) (node (lf 1153027619828400288) (lf 1026920777309929512) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 14832738461) (lf 126456722931776) (lf 14832738461) (lf 14832738461)) (node (lf 1007675) (lf 8781695088973470040072) (lf 1007675) (lf 1007675)))) (node (node (node (lf 10000375941) (lf 3162411) (lf 8781541973183208931348) (lf 10000375941)) (node (lf 127005875298467) (lf 1117002667811340360) (lf 127005875298467) (lf 127005875298467)) (node (lf 7047028745) (lf 1035922479140782124) (lf 7047028745) (lf 7047028745)) (node (lf 135805726957799) (lf 8855491120846208843872) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1433735) (lf 3318163) (lf 8781623041275036631066) (lf 1433735)) (node (lf 11745452199) (lf 16107044875) (lf 11745452199) (lf 11745452199)) (node (lf 7449862223) (lf 105565330604086) (lf 7449862223) (lf 7449862223)) (node (lf 1071986469458690218) (lf 7231790284410349322248) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 14563942551) (lf 864776899690758172) (lf 8781415882289246978086) (lf 14563942551)) (node (lf 136902151184567) (lf 8265042150715703230492) (lf 136902151184567) (lf 136902151184567)) (node (lf 9076798001593970114710) (lf 1053965465221333050) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153054011731804336) (lf 7231889363602151653384) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 6375858207) (lf 11543863340) (lf 1071975470918910040) (lf 6375858207)) (node (lf 8338874188302428700867) (lf 1008911876090232872) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1843297) (lf 123158724870216) (lf 1843297) (lf 1843297)) (node (lf 17248821441) (lf 6125039685380314759180) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 79791760605864921497911300) (lf 3359035) (lf 7305658333195195957270) (lf 79791760605864921497911300)) (node (lf 10920940892388331929636) (lf 13691347020) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1044953874296242312) (lf 8633977040986658373676) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 57731273498665) (lf 9150639029324633423974) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 401425) (lf 3391851) (lf 972878685319921696) (lf 401425)) (node (lf 91882494649641645491191824) (lf 1116978477548240924) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6510157841) (lf 8486466144289054965814) (lf 6510157841) (lf 6510157841)) (node (lf 15906726117) (lf 7453160220494521352200) (lf 15906726117) (lf 15906726117))) (node (node (lf 972878685320429716) (lf 1116978478555529244) (lf 7969849215037097885734) (lf 972878685320429716)) (node (lf 1564735) (lf 8412724189696705167388) (lf 1564735) (lf 1564735)) (node (lf 136903762043081) (lf 8855337980866691924032) (lf 136903762043081) (lf 136903762043081)) (node (lf 1859763) (lf 891813890416492552) (lf 1859763) (lf 1859763))) (node (node (lf 53330676293649) (lf 1116992772475125814) (lf 8781695121958818873412) (lf 53330676293649)) (node (lf 1026932878649893058) (lf 1053954470104891432) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9445746397716005191840) (lf 8412679180088710447180) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3383707) (lf 6494019602851450667020) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138821) (lf 3211543) (lf 693635708891643924) (lf 1138821)) (node (lf 123708011454609) (lf 918839886428602432) (lf 123708011454609) (lf 123708011454609)) (node (lf 118211393167559) (lf 1117018059967332392) (lf 118211393167559) (lf 118211393167559)) (node (lf 57731139264581) (lf 128656551526476) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 81000834017446539126980612) (lf 3342663) (lf 6272613645666841002010) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 1035953267681312868) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928551710733) (lf 123156845821996) (lf 59928551710733) (lf 59928551710733)) (node (lf 136904835916005) (lf 101166210834470) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14161207443) (lf 3539321) (lf 101166478606372) (lf 14161207443)) (node (lf 1466515) (lf 8264961085922410414108) (lf 1466515) (lf 1466515)) (node (lf 1531274456344330260) (lf 918839882200645690) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 132507192090799) (lf 7305631303900850290696) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 33537319477269) (lf 126453166161960) (lf 972878686393663536) (lf 33537319477269)) (node (lf 106115691389089) (lf 918828887084204072) (lf 106115691389089) (lf 106115691389089)) (node (lf 1810525) (lf 8634085138372831739968) (lf 1810525) (lf 1810525)) (node (lf 206716307161176) (lf 8191246156226359771144) (lf 206716307161176) (lf 206716307161176)))) (node (node (node (lf 1409359877) (lf 3244321) (lf 7969759133148945661972) (lf 1409359877)) (node (lf 10773348921001831055364) (lf 918844284206678088) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5973286983) (lf 7896026213243641315372) (lf 5973286983) (lf 5973286983)) (node (lf 129757943210180) (lf 128657222615126) (lf 129757943210180) (lf 129757943210180))) (node (node (lf 647199) (lf 3424597) (lf 855785094605422618) (lf 647199)) (node (lf 4228259887) (lf 15436144742) (lf 4228259887) (lf 4228259887)) (node (lf 8707854107422429315212) (lf 918834384642457654) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 59930565173291) (lf 7453115184498247565320) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 10256632915856606773254) (lf 112159246352395) (lf 891820483057057828) (lf 10256632915856606773254)) (node (lf 105015777091763) (lf 7379562406379015110684) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610110881943) (lf 1008918473160097850) (lf 122610110881943) (lf 122610110881943)) (node (lf 13577312605488510992432) (lf 6494001586253917896712) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 990878240020267148) (lf 918828891312324652) (lf 891820490707484740) (lf 990878240020267148)) (node (lf 5570601027) (lf 1116992771199516712) (lf 5570601027) (lf 5570601027)) (node (lf 12913153249393488019486) (lf 9150666030031676768320) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 892989) (lf 7010429357724455305228) (lf 892989) (lf 892989)))) (node (node (node (lf 1105927) (lf 3309867) (lf 8191048005539336503318) (lf 1105927)) (node (lf 1035927981531652230) (lf 1008918475777507404) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 110514274869385) (lf 11543199788) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407143526599) (lf 131956428636256) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695919) (lf 3490145) (lf 891800691847495712) (lf 1695919)) (node (lf 16040452263) (lf 16644137080) (lf 16040452263) (lf 16040452263)) (node (lf 14966972615) (lf 8855337975369133785142) (lf 14966972615) (lf 14966972615)) (node (lf 1941613) (lf 8191020976244990836744) (lf 1941613) (lf 1941613))) (node (node (lf 10805747849) (lf 918820095219302428) (lf 7969786164642314584102) (lf 10805747849)) (node (lf 2039993) (lf 8265060165114212745244) (lf 2039993) (lf 2039993)) (node (lf 8120901719) (lf 1053967664244621370) (lf 8120901719) (lf 8120901719)) (node (lf 974931) (lf 8191120055436793167880) (lf 974931) (lf 974931))) (node (node (lf 14966595743) (lf 900819990360948790) (lf 7305793463174249873470) (lf 14966595743)) (node (lf 5167980613) (lf 1116998268757737512) (lf 5167980613) (lf 5167980613)) (node (lf 53332555800609) (lf 9150611991234194735176) (lf 53332555800609) (lf 53332555800609)) (node (lf 3219847) (lf 7969714092754625363980) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13490069641) (lf 3506491) (lf 7305703369191469744150) (lf 13490069641)) (node (lf 58827831894059) (lf 1035945571099918422) (lf 58827831894059) (lf 58827831894059)) (node (lf 99740291179273090748661770) (lf 8265060173910305767468) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66527500755017) (lf 136354877866086) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10805715081) (lf 3285391) (lf 7969849211738563002400) (lf 10805715081)) (node (lf 132504104607919) (lf 7084324429206577840156) (lf 132504104607919) (lf 132504104607919)) (node (lf 12396716473472877428752) (lf 8412724203990356328502) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 16175177933) (lf 8781325793804024987656) (lf 16175177933) (lf 16175177933))) (node (node (lf 1269787) (lf 10470121500) (lf 7969885243834116915238) (lf 1269787)) (node (lf 35738356211743) (lf 9150593952646429409308) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101272265) (lf 8265060184905422045248) (lf 15101272265) (lf 15101272265)) (node (lf 8121147495) (lf 1044936277747367944) (lf 8121147495) (lf 8121147495))) (node (node (lf 10625756967207516225552) (lf 12214951990) (lf 8560289158177139441734) (lf 10625756967207516225552)) (node (lf 1026932878448541828) (lf 1008923970718318632) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1859683) (lf 8412724216084984234060) (lf 1859683) (lf 1859683)) (node (lf 3260681) (lf 7969759128750899150860) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138823) (lf 3326231) (lf 7010456383720266088468) (lf 1138823)) (node (lf 2885984291) (lf 1008911876090232843) (lf 2885984291) (lf 2885984291)) (node (lf 127007486173379) (lf 1117019159478976552) (lf 127007486173379) (lf 127007486173379)) (node (lf 59930162274341) (lf 8412724221582542372950) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 95118293049477) (lf 3244363) (lf 7969714100451206758426) (lf 95118293049477)) (node (lf 90673421238057828838834188) (lf 1080989262411497483) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7315496973) (lf 125355869110316) (lf 7315496973) (lf 7315496973)) (node (lf 136904835915977) (lf 5460866824533992112136) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1220629) (lf 3391869) (lf 972874282441244708) (lf 1220629)) (node (lf 1507506) (lf 100066027552796) (lf 1507506) (lf 1507506)) (node (lf 52232775720983) (lf 1035933474257109050) (lf 52232775720983) (lf 52232775720983)) (node (lf 131407411994799) (lf 8560009900915381501960) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 33537050976269) (lf 136348502523944) (lf 8781505959779352690736) (lf 33537050976269)) (node (lf 106115288670369) (lf 1053936877918584872) (lf 106115288670369) (lf 106115288670369)) (node (lf 761933) (lf 8486529200181396406336) (lf 761933) (lf 761933)) (node (lf 141303956185273) (lf 8191264170624869285896) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 2483134469) (lf 3195173) (lf 972878684514615316) (lf 2483134469)) (node (lf 30239724216359) (lf 1008916274136809479) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259986953) (lf 8855256905078282829868) (lf 57729259986953) (lf 57729259986953)) (node (lf 61029942616103) (lf 8634103170363527299168) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1187975) (lf 3408215) (lf 8191210137324945391642) (lf 1187975)) (node (lf 7449468971) (lf 1117021359509012586) (lf 7449468971) (lf 7449468971)) (node (lf 647239) (lf 12214288438) (lf 647239) (lf 647239)) (node (lf 109412288176133265261609002) (lf 8781280757807751200776) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 14429708439) (lf 136348502523915) (lf 999907975236206628) (lf 14429708439)) (node (lf 7010591510958326464662) (lf 8412580074508629049372) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 118211661586583) (lf 1080976068271767610) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507192074417) (lf 7305658325498614562824) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2214846487) (lf 1035922481355735084) (lf 909835988728627270) (lf 2214846487)) (node (lf 13624713411) (lf 117653516009512) (lf 13624713411) (lf 13624713411)) (node (lf 15101321431) (lf 9150503904843137646664) (lf 15101321431) (lf 15101321431)) (node (lf 2105565) (lf 693631310845132812) (lf 2105565) (lf 2105565)))) (node (node (node (lf 581639) (lf 3178801) (lf 7305631311597431685142) (lf 581639)) (node (lf 57727112241189) (lf 1035940073541779532) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906181) (lf 8265006130714777223212) (lf 128107668906181) (lf 128107668906181)) (node (lf 8781695141208057757862) (lf 126459138850916) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 2214731789) (lf 3424613) (lf 7453232291282698944544) (lf 2214731789)) (node (lf 62126769446959) (lf 864776894657396764) (lf 62126769446959) (lf 62126769446959)) (node (lf 6510207049) (lf 8265060179407863906358) (lf 6510207049) (lf 6510207049)) (node (lf 7315742765) (lf 675614713312362504) (lf 7315742765) (lf 7315742765))) (node (node (lf 14563844233) (lf 1008892087766876188) (lf 891813892429758502) (lf 14563844233)) (node (lf 94905178124558541550665754) (lf 9150503880653881835548) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510288969) (lf 1080992560946430010) (lf 6510288969) (lf 6510288969)) (node (lf 811091) (lf 7231916385199915925512) (lf 811091) (lf 811091))) (node (node (lf 12819095703) (lf 1008906381149601846) (lf 8191246185913173721150) (lf 12819095703)) (node (lf 97926681079912863791333380) (lf 1026930672914726952) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025212121) (lf 126457259802696) (lf 123710025212121) (lf 123710025212121)) (node (lf 3293443) (lf 891789696731217932) (lf 3293443) (lf 3293443)))) (node (node (node (lf 221195) (lf 3408193) (lf 972878684648833046) (lf 221195)) (node (lf 90068884532267570048622602) (lf 14362435670) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 129206509478091) (lf 8855355984270085161004) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129454227529) (lf 136355548954736) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1543675923) (lf 3482023) (lf 7969885240535582031904) (lf 1543675923)) (node (lf 132504104607889) (lf 8264916049926136627228) (lf 132504104607889) (lf 132504104607889)) (node (lf 712787) (lf 9150593966940080570422) (lf 712787) (lf 712787)) (node (lf 15906480301) (lf 7231817306008113594376) (lf 15906480301) (lf 15906480301))) (node (node (lf 10404098780955983101962) (lf 9060171816) (lf 8560262118987189125158) (lf 10404098780955983101962)) (node (lf 105565935550622) (lf 125354795368476) (lf 105565935550622) (lf 105565935550622)) (node (lf 14967087315) (lf 8855355995265201438784) (lf 14967087315) (lf 14967087315)) (node (lf 7986798647) (lf 7453340364479616499720) (lf 7986798647) (lf 7986798647))) (node (node (lf 12953329823) (lf 123154631229498) (lf 12953329823) (lf 12953329823)) (node (lf 47834058006599) (lf 1080981565829988392) (lf 47834058006599) (lf 47834058006599)) (node (lf 6913024035) (lf 9150593979034708475980) (lf 6913024035) (lf 6913024035)) (node (lf 3195149) (lf 909828289194442764) (lf 3195149) (lf 3195149)))))))
set_option maxRecDepth 524288 in
private def p36541 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x485a144c0890511109603384248287018c0a140a9810a02a2053c085014d02b604280ac80f3018403c4189810e0622213c067084d10a603384288847019c2115239878a48e29a7c6fb0f854bae975806aa64b176c2269324a583183c0194813806e039c40992c090b723fc42d534d81ce4b029a5c7cf24154d2637f82a8a68f15bc3c287a2a68b1f3c906528b851a4a2a97ec6ff095d201e97e84c10baa201c48c8833115207dc17284f68857019c21553438b9a4d06281859290ab1bcc155482790aa209a451c7bf0751212643d88a29043246441047df80261f7c424531181fe04da05dc0bb2622201a99fc1d301b14cf621c92b2a6770b4c39552fd81de4bf2406c80d01754ce62bb85f4a66f4aec04b533586b6283a999c73109e94cc61c481f0a56f131495b532f8e0a30aa996c88f0fe14ade02c8083256e4c4a404c0bb113a2022125c24b01754cae448889d92362272994c2fd01b14aa602c9328912702ec9548138901702ec403880b123224243f88893265301b40048408a64f1114279532580e24c8e96381f6827b071c03f813ca6430e2459b531f915213ca09ec105065a04f298ec0c506114c6e1938384a63300d404b53178e0a2e0a989c4bd00b20eec989531580b24c4e21d840aa623246445484f49023204405d530f80b204e2911c5d524454c363fa88aca6170f9431a5309900e02ea983d28f0491240e49089030ec94c1602c825d007201aa981c7f510c54c060b085f4a5ff0e2417848658baa13e2125c86504954a7e05d929f03ed4bf626080baa5f7206441252a3802602ec95187d490af233c42b52f9859a1caa446c90911194bde39f9224912f21ec44b52f5872a1cfc18452bba57602ea979c8090175488e05d84f92446201a978c2cd0e8d4bbe01b805901ca0634036881390260492976d2df07254bae96381f0a5d3016406e809300da4b9e3fa880084f7020413d52e586d20b841c94871924221c242ac8f710a94b8e458887b10094b8610a85f4a5bf243c44047e58fca22c23efc8cf0fbd4b761648250a5b71e5496cc7bb121a248448f414f8a9e053c2a252d7829205141d547eb8fd622ea96ad2590bb94b4e1a9831ea5a30ba41c6487d9032214a437c86f125621f2487c911121d203e40780baa59f047c19048b5924222d2966c12f06411fbe1c687ef10dd4b2e3359214a5930ebc945c0f32515204e409891b0fe54ae607892b890a309f405d92a310a1213e48c884e908b242442252c7906e1fd648487f4a583017413092c0827b016c05d92a902794b16495886ea58703541c2486190a2218417652c1806e01aa3ffc91b0ffd217e42f82eca4331d943dd921912014a4631187652522236a95fc91b10a121964328844a55f017495752bd837a063c05d80952577201c48c87fca573021402480a6a56f225c3f2c0bb0fca204295ac80b01754ace05d840b10164ac64848892a55f088412452ad87761494207486192362182955d2a901751f763ee80ba9033242440c52a990322196484880a8fbb1f7440647e18fc22192945c085035a4a2a40ac91910291f5e02d87d6a533016c01c80e500d64a3605d928d0fe1206e47b88268fbb1f7440d813690874a6442152a7838a04da952c9191085208e48d8822911f246444752a392362022950c83303e54a7e9468832a53b0e1416583aea537030418047d7820a02ec40487d7104605fa423c81b11ee211a94cc9190fe14a5e1a9837ca52b049441a92939236204a948c92b120123be49088eea51f212405d87e1101d217e05d885f251b2464403528b809e029a47ec0c101860e12436c34b0f491fa639b837f8fd223f21bec37f01a60df23f6c7ed10d908ae114822b0ee54a2634f87a28fd71fac48a487d90fa0e3a943c1410685026e04d84b8a4d349a443747e7921e1f9c440838ca50b1df4201852aa5070c4c19052818f0e0d2c3d3527f8f720e3a3f7c7ef10f949f62ee84ff11aa49ee45b8512a4f30e3c199927790fa219e4958866a4eb035c2e6527383c60e0a938c357064149be2d387c2a4db1e142b987c924d70d543d348b7922222da934c92b1215499e07d8300a4cb1a9c3d15263916622f649588bca4c30bfc17b80d88e731ce43e1525f85a20a1292ec6f124b7169c24284aea4b3243c48888d4a4af155492ac4ff0a21494e92784391f2949463e387aaa49f112c21b8f98a49b019c21287890845492e0048005000212fc21b8521081204e4924c895248f23dc40d524580ce1344921c4252483193432a8772a47f032c0688032a47b18a491dc7bb11be244449145478f12151c03384d1084948e603384d1084548de26d80d8a46b1f243d552338f061ea2464c919119148c62d584b8a45f02fc0668218a45b0c24915c0d3043148a603080f900f1489e030846300f1489607d839f0611488e48c88a8a4430b34394454d8a9a1da42a3521f8ee20c7a90ec7bb071a247c490887ea43716bc3e152199256247290bc227050948563ca86232427243446ec92111b9484614d920f8f76216c47f8924a41b1bfc905c5ab0f8548263e38351240f15e43d34e258ac2155c71252058ef61e5a901d20306c60dac5985203968a0d9c691520186d60db463351ff968a0da458351fd8f5e0c3c1b8836306b947ee8fd855b0aba35aa8fdcd690aca3612137c24104dd47e627384ed1bfd) (ReplayFast.packedGroup 6 0x404c80a853320214aae0df92ab027551060ed82d106f50c2e2b483f086070c2c0618302a87f16bc05281b8a87b0b2c1c2543b89b64882a1cc57924a150de47094358bf2188aa19c4ff0aa6144a948c5f9252150c63e487c2a85f1e1c350942d8f8a1e92a15c5030b1d50a60868188a84f1bb43e1542589b61ca2a11c3c508490fe637a875087df1f143e1401d87de00741fc542180a212a4a0fc3bf07e1507635093e6a8371dbc31a54199176248a935c78524d5505e24293b6a7c71b6c9f15415916a2374310875f0a21504e2cf83db09454fae3da87b900fa02049f554118d4618baa07c353064950363e585f4a817241c47686c0a8131db431854078f961f0aa02c6030d99500e2d384850b1950064188922a7ff181c01953fd91764fee48a8796a7f30b441c053f78f9a1f0a46ac8d311aa22d49fac90f0a261d5c3cb53f38c0e181401953e18b3a4f829f8c8e712394fbe2b0851107a212e2994c2f526514fb696f838e841b08340fe80d8a7d70b9414e53e986a60eba9f3c6030c614f9696c8792a7c7020c04093da91e3243c47853e180fe01f41b593df83da068a9eec90f0f2d4f6e2fd86c0a7b31f3c3e153d78106132446c53d5810a03cc06c50bf8b4e164a82bc3bd08a6108a480c64711d22402829c0510151072682981c50391414e82b9053039a42fa82bc1cb038e073c82b41c98392071c84553d3902a1ff29e8c03b01ce09b4224806ea79f182436653cd8b5a06e29e5c03b086a102c9e4d32d00d94f1e02480a8a78b1724281858ca78707640898188a7831bfc25b53bf8c121c9a2f9c5770bdb17cc3df85ec87370b2c180830507364e0a9b6c09326da07ca9dec11903114eee91a92510431489e07c804d244d4ee60e5832d026d4ede28185a50b7e16329dac10d03a2069c0c45365877a150c9b253b381c6010424e8096a6d31bbc9b4411b8312046c2c647df8fbe09229d8c1e30b994b0630892c0a75f00bc087811108564eb632b86590ee54eae04281b687930f241e38772a75316ac25753a7a57a0fc29d2c3a50f850e861d087c2908708749828843048d4e8e189831ea7430c143e683aaa73f135c215539d88aa10929cdc4c111b14e6603181df01b14e5e01a8445093a01b49cad2e701294e4e3a287c2a7231bc4369538fa4ee0e329c6c39506f54a8640a92a0a717180c3175389859a0c029c3c2cd0e7e0c1299fc063267d4e1615f92b4a7071bdc3e1538186121be4156537f8dee486a9bec1e3246d4dee394872726f3182436953778bb613ca9bac3b308114dce38a80d8a6e3042c0a1536f83e602549b6c7ff10694dae95e83f4a5d700d40c792eaa6b3136c9ac523785b248da9b4c6030da54d9e3048660a6cb135c2115363893a02529b0c03500d51f6e92387daa6bf030c0608380a6bb4b1448e535b91b24a829acc2d90e514a5694a81f2a5f704e497d817ea6af233c3875355877a10aa9a9c28d01554d46193837aa66f1fd4037532789b20ef421253258dc24bba430c2b310c209f298cc6e111e54c5616c8380a6231bc43e1530f8a5623043b25309820a06f44008803103220e409b81f1064e0e1c1bd5307877a0fd297fc5db03e54bbe3dd8887071d4ba62d58218a57b0f0c1e08772a55b072446c529985b20e0a929c7c50f550d163d086b0867f0cfc3b58344900f03bc40347d783921f5a927c0592649491603e9336a4870174983424b80ba092a916c0df257948060339242a3ff06fc94c45478a8e1522495c3c5248924a6074932690cb13044324927856e4bfa09ec2c10279249626392ac92430404977491f80fa4ba248dc66724a5246607d922c922306fc9884909837e4c3a47fc4bf262923e603e931891ef1134927406f80b201ba035c05900d501b602c806c80e3016403846c18f5a1b0235fc7ad0d7d1af63d686bc82fb01fc0be424780ba091a04bc07d012d09f6040827c82ff01fc0bf440b80be102a049c07d012511de04184768813017c204440f80be103a206c05f0819060603f8180849b0174126424980ba092209cc05b027104ee02d813a826f016c09b4475810611d223cc08308f1025603e809488f7020c23d435d8f5e0d721b0c7af06c10d7e3d7835e84ff020413f48f5a40247fa435c91110d5237e48888de91e7248448f48a59242229242cc92110b120b6490882c8fb324243ec48d992324c223e9c9190fa5226e48c88f49113246444d48879112221a43cc88910f12176444885c909b222442648d791b2235a460c8d9118122ee46c88ba914f2364453483191b220c2476c8ff11e523a647f88e8913323fc44c48e191fe23823f1c92b0fc5239e49588ec91a324ac473487b90f62342463c87b118d22c643d88b0919f233c47c48eb919e23aa420c8cf1081233647b88cc918b23dc462483991ee20e23eac91b0fa9222e48d888a907f246c41f47bb92521eea491c9270f75247e48f87ba923b24743dd4907924a1eea482c9230f751d964838764920324143b247e392021d92009c7e300251f6e3ed80128fb31f6400947d58faa004a3e9c7d300254bae072805925d54a9e082805b254d4b7603292dca4bf022492f52658f8a4992057c085015d02ae04280aa84a30194128448d8116123212cc06504b10956032825484a70194129425780ca095a145c08905150a160448284850f022414352178112)) (q (ReplayFast.packedGroup 6 0x1f3c1a980c9018e0e14a61c215075552d604580850de212d2a59c75f064a047c28b49e9939e275c0d885a513d152b63b7831e93d3169c1a9895f14b2024404580850056005c0448ff104ea27a49b48a8329470fdc1ed8ffca937022c04493690da62a0c2fb83db0ecb1d949fac8bb0a2140762cf90b0a0031bd43e149d793ae06c44bb4fc78b5e12d20d8c085010e06c252ec6eb14b9277636986d50dda1ca24ebc59d139e0d943d783530ac240744eb877b0f2e243447986e91555275e2b0859d010a021ca5a89e311e63f1c486811f0f2e1e6480087790d0627742b889d6a03b15842ce901ca7bb1bd4813c6010c6140764fb808b01124da41b287af240a243447986d70dbe530c3e689e90f853ed6813901d031e3ed29aec6f721554b86045808925c1235646a85dca5c31b9c36e89bd26d2270a935c08501121bf415649e7810a022417d89e6a19f1f0415547118e22233c4074fb1a046063c7d84a6394c6264c335899694c719e43428a9893d3165c1b287af13d21dec2d285a72966298c37590b1a7ba2412857c0cb018e022c04394b90b9a1642855c08b010a12d284bc5fb0c4540a634587949f8f16642b08923120a22ec9fa4a5d8116022436f86e914b926b63e081b4929f26b4814894f295a009c063814301920dec84b8fc706ae25c2325c64b0ee5425e56b8573294a1efca5c4fc7829a05247e35029941e432c4d6c94f004e031c0a19029135a15cc56b50298f922b5a4d6c0c7004e050c4a789ac9fa71ebc9ae836093cf1be415547e98fd2241a4d6d26b15ad253ea568a0f2052253c4bb90b1135a279c1b790cb25ae3f4a4f3c97706ce279a80dc90711c218824f3c36f0b2e1f043d780cb0192022c044937b21961b4496b94c3158e528c3dd887906c209d44e749ada162283ca569029129e25dc1b785970f82022c04490cf25ae528c8558fd3139e279c13a8ac70da21cfc4d649e78112021c4f34fd3818e009c0a1808b010e3f4a4d6c0c9005209441b38089010e26b44e789a7212e2aec3898ac704ea279e80d814d215d26b63d7808b011226b44be94b5120e1eec470887906c209d456393690da618244f189e70cd608cca1a50ab8f7e228c0a683aca12f19e412090aaa037021404480871f86425c0ca901aa19f283c865894ea163253c8148a0f2162526c865d2e113ed27661b889d8a16340a4a66808901161f0406580c926f61b4406380270286021404385030b4e1654a67853721963f2c85890cf0d76124c53154cd818e009c0a18a0f295a40a44a7897706de022c04394cd25ae3f4ea678fd30a0614dc2ca54cf81164edc2b08a94a9970324a6554cda05203243e08089010a0aaca65c0bd06114fc613a93f10d7d253ea56894f12ed532619994bd0f29531e9bd86d0a9371f04042808905f60aaaa49c7af06ca524a4a7c94f2052031c064838529352976531936914b9528e1a994a2a98b1dbc19154c3a9862af437289c2a9871b6436f89c6a937526c96bc7bf25ad526e7e3814d010a021ca4d54bf8d0a19f44ce49d38f5e524a4a7d029295a283c06480c706f6253c4a489d306ce165c3d78085010e52fc479887f071e07947e38149207f40fc85b54bf8f82021404494b5055a26b24a7d0290b2e1f04a568a0f0f5e04d40428089061e1deca5f894f06c60ccc434886b10e223cc44091fd071a0b6c14982ab128952fe06380c906f652b40138143017a022c04293b704323f1c0a4903f010e42da7e3c085010e3ede7db8fc6a06f1deca5f5029818e009ca5c81429fa70214044835b1fee064c81b4fb79f6e40a40c98fd2a5c30dc451a509b8f9e4b827e3cfc7213553063718922a97f0ccc3cb94bd8fda245aa5dc8bb122a4812a5ac08b01121b7c37494b513d152e60458087268152de01a94af80da4b9c47c54ad810a021ca5794ab0f7e52b20d8c207036152d69b489e2a967158454454b1840e0eaaa57c085010e1f04a56c1b5028a06daa55c5a90f8552a604280870b5a08240da41b1825e06c2a53c7eb0a2552963c287a6a9470c3419054a186fe241a93dd27b1209527ea0c8510a93b2374479875b0c45407e3c285730f921e9a7e3d01f032a3f1a7dbc18d031e3eda7ebc1931fad526e85b8ffb032640ea81fcffb031e43aa800d03f217a064c8005499859e089c129549780a202aaa4ac7550ebe14aaa49c6df04ea2474962835ca92308b41178772a91f0f041fb869907e152362f185cca73b0ef49ce548b81f60e7c180548989920eec321840ea90f041444954858b4e50aaa41c083098e2362a40c26d22cd51fe0988324a8fb03d415180aaa8f7076c0c4547983aa0362a3bc0fb28eb075c06c5473888a46eaa38c4d90851376e341867d1bb551be33886770cd63752a36d2130f2951ae1b4838ea8c3018ca304a5b8bf6189a51bd46b146e0f6452d546b87b60f5c5225469a40a0da496c546786d20b9490e54658e6e0dfc48953c9a7921022a31c567118e1feaa30c0670a99517e01a84930129517640d8803012905f60e2810502f911e63fe888908f1516e0369459a61a13d2a2bc8d71245515604482d101b1514e37886cea8a30b54128544f8b5206daa26c7d50fe5224e02d8892a897087c14a827aa8931e2c3b95447818a030c39354458566087c147827c83b307640898142a88714cca11c4d7085140562689422a027) (q (ReplayFast.packedGroup 6 0x101601280152a3a08ec2bd83f5023e199c2a88061080a2904540857307b21b8453884ff0a2a22e445988e1117a1884a4a843b1ed910162bd84ed14a508eea8e857b047654742a88025002a101476783f50d2e1a842b9893509da234a49ac06714e22a14201903c91a72a2c5578a790fa7166427f928524c650ca202c23b2a3a15440318061148215cc0b58599147a079493e423baa3200dc030806302d6081c0f2951d0af603a4333855100ce015c01280152a7e101434d869707ea54ec49a8a4100da25444c38a4b148a16643f981210dc21774a9b88d313aa505411d83d50fa91016a8e9519006e54fc03185730af603a403380572a82470c840843b01fe24d40368a3d148e1fc420287d3048a54dc4ea554181a203342e6553faa3a15cc06880cd00ca17348b25519aa3a034406680610ae65462a9ec06700c210bc7b74ecf80ce3b3c21d8445208d3b3e03380611da210bc76755278d36549aa9dc43b088a46da4f5c9eb2a6a263aa9cc025002a18b41fa51f78c8247421a7c787069e481a7d5c06700c23eac8fb844f1f2d3eae21d84391f55547e37e87c2a3e7019c0308fa5087647caa8ed51d2a3d54d635286a12a4f261c276899aaa3f547c1ab91caaa3f019c031951f131e54742a685531319547ea9c83550f921e9c3c194a52a6e54d4a8f85532a4d54e6031806106ae05cc0b8812f245d54de3c3834b2a1554d6032951d22c9543e174839293d71a5c350950f2a4e13b44f58241155d41862909060a7970ecc9e54a1994320ba453c553380ce01940308f3f2a6344341339154aa5f019c0328061086e113479f552daa5a154c2af8a3caa5b29042aa8a70aa1f1a5c352950eaa57096c12e8f64a6074c0c176552981a2033403380632a361732a93c9df04822a12a92c0d1019a1e142e6552380ce018c0308eed1dbe3bdc772864304b62652a90c661277e198aa8fca7713b609044c6551d81a2033403380630b9a1e14a8dc5030a9554662e68f74aa2f018c0308ef3065a3e0a8e9d1c30c86474aa8ac06723853d9e12d8f66aa2716bc1f855119e4e096c7ad511b84c2097488d550f93aa0904523550d8dfa506ea0d831eaa1701940318313068554263008660aa0f019c0308f6f04ba449aa82c06700c23dbc1309194a5531fdc44a843b2551490e15a9242a4f307140e39278aa070ecc2188408aa0313cc99bd337115953fe91f8424a9fb136421254fb818a030c39554f98572038495a54f784560942407c05b039a203aa7ac0f30352029aa79c3cd0ee51d3e02983f68e971d2c3de874ea9e306aca1453c58b4e11f49e254ef838a04140c692faa9db03c403c54eb8ee6135436383cd091953a648688dd0c41539e3bb8792a9cb1e343b954e387b253862fd8620a9bf16b42f854dd86924a0aa6dc3d9282953663e081b50366013c05554d7890a12daa2bc60128ad535638285fd0d79534e37f80a5055553461f183eb0065533e374836904660b8415054cd80a202ba9bcc08b01124de2a58d14922c21aec8b44a4d956a19d44d04a49a962199c0d889e706a629244ce8ab10cf219ec56594cd14992926a588a490d1619c44cb4a49a962269c33383530d1a19d455a8a49299b15ec91a54b18362279ca58878315a22b5c34589a6a963199c0d889e706a6481ca588acb133a1a149358aa0a96306c4a58867d0d1649ac4c954b186a6199c90381b113421a049358aa4a9471e0c903c7c90f4941d60d88353011602140448087055a0c7c3e087710b2526d683a9151065a464a0d8ca0f136a481c0d8549b84ea2b1a903c353240d277606580c9011602243b3878313b9481e3e785a50116021c2c98769240d4c462d587cf2621515e34c862e936b26d40d8c1b115ad4baea568630a03f0a5c7f84a7f846618a24dac9b506a6407c53f4fd38ade52924dacfd313693fd60de92ea9fa70d4c3e480c9018e0e14a584a438f061e924ddc3bb254526de0148250936b146c3e489f706a6022c04390e30f4a1e9c7fa85910b2616c427e877128ae290c4dd89b709d626d2521c7c90f4a1e9ca2b8a5d06ca1ebc52185991fa5515e045808528ae117c258545781160214015801728ae4b3e04580850df612d2521c5510f020c3c3d7808b0112257c2bd8a43259e526c5439285117e240c2fc85fd15064da4544549b8116021401580170d2e515e1fa84b0a59f290c2d083650f5e297452c83d7293d3fd61a987c90a36438c3d3855113ee1e0418787af010a00ac00b80890f82165c2d3945707e24b3c52189bb12be29641eb809109fe526c7fa82751511515e3e4857b0f4d26d628d80cb019200ac00b8029136e271c350869b0d4e26f41fb825112f6270421589b507b609042019170a59f169c2cb83530f92146c87187a70aa21ebc9678945136e0d9c27f92e1124622ec28883d70af626d27e9d4191fa54b3e1b287af0b4e29742cb8353124622eca19811f0649438e06580c70116021c3b485cd0b293f4e9679432952b515c2ee456b8ad652920d8c1b113ed1f6e3ed891093d316ac9ae49d7842a0eba0d8c9cf13ae0d4c0d8897713d209d436f830f06ca021404485a11fa62a547f8818f042a438a4f4c9cf13ae0d4c0d889e912ee032c064808b0112533454494a314b21bc436886d30f8618243e68728a947022c0448a8926d22a0c042802b002e123c04894a2a99b) (ReplayFast.packedGroup 6 0x2364035823f026d003e007842d047629fc2be8aae9ed33da484e81931fa93da60ca818d1f912abe22680d1019a17348f9400f8a3629fc222844d1012137c27284ef085a019c0328063004a0054557800f07ea3da2007c00f0a361114226806700ca018c7b4d1e71d9e42348b8816701fe43ec48492470fee4c1489b400f8a36113c226842d00ce0194031800f22f242448fa904d02ce03fc8808909248e1fdc9829140801f184c28d806700ca018c7b48167001e41bc86e9033006e03fc484881725263e8a7d5c4ab0f853e8e031806700ca41bc07f80cd004204940c5818d031242a2007c62b0c26019c031800f2026419c01b8a8b843a0974982852f8fe620fc11b4023925e2362007c1670c26146c03380571f46008c146800f260a44fc86b902f0a6a14bc07f934d0ee6242488e88170ffe23e45458fdf2266508477b808322752a2e06780cd066e4e32007c06700ae1fc43f98815107e04e409d800b000a003c07f88d9205e08fc11a4023819e02fc03380230fe24c1486b902f269a4474180834d072a2a2c899402380ce015c0118815027204ec00580ff065a236482082bb24be40d27d1c16700ce02d40e581bf21ea435c12e8843064e4a5a7b4c06700ca018c0308015211e45dc825816d227a00dc07f821d04ba4c143f887f3102a1ffc41f8139277208d40e291dd051a431c1cb94f5245e402c0c580949e1712143664aaf94fe1114226880909be13bc2168aae9def0cb416092aa955f146c0338025002a05840ac91e721fe0fd40318067211e06fc03291770046184c89e825d00724c1410e87f10fe6205441f8909027608d4005832d051a47fc8ee82bb24be463a53fc55f101201840338f9714fe137c27780d1019a3e540b081671da23c5c557851b0b992abe030806700c63bb40df80ff00ca3cfc06780cd11260b0415a8f7d1ec20e541c04a7f80c2019c041807f1f26162c78049e58dfe029425c480989da2b3421d843909be139403088091f563ddcaa0851b13c9289601280150dee1bd41f949e5887210ec03084371f4e058476c89d51f5627940b3895093cb06fc07f94ef02723c2440b858b113a47dc7d04809887610dc216823b01a2033403088090b9a15f47d2480989de139426f8437087629fc3e6873d0e8a10b43de87bf1e16279421c880924c52796032806300c2015c7a18f391e8a3b847a48f370b160ae47a08083077611d44248811037e059c78748098a06146c031806113ca162c51288091dee49f47774a259f5249f47ce49e5819e0334033806300c23eb42a786430f1a1e241c1951713c9202611d8025002a0fc41fa84b50c561a543668aaf037e20243218a25292a07b405289649013018402b8f691f460ad404183bb101211d2557c061155e190c7bc81671e412abe5598aaf0f3149f61dd9489265611d2931c42f0876137c272823b00c249f2785c42d09de137c21b843b085e29fc3de87bf0f9a1cf43a2843909ca08ec06880cd00c250dc2e693431e16498c7b64f0b8a3601940318061004a00541f883f52842121434a82af292a3c2c7708efb1e923cdc03f81c50572521a785c0612a46190c7b48ebf1e160ad403e8ec2a92b2ab45598a25137e1eb42cc879906d21b7c96c54379f4a50ac2be4a7f885e10ec26f84e50476018453f927d9eda3e34931c061085e018c21d8eeb086e3e2c216857d02ce058428d8f151d9e06fc07f8139102e2274a778eff0b163e248fbc3bb08e93b0e0e2948694ff009400a842d07e229fc9374aaf922a235c5224a8b80ae0cb4160893125552a165408ec51d3e063c7614a8195023a940c98ef8950306540c68ea294ff009400a86f70c5a0fca49ac06100fa020c49b8eaf09523dc2469c2c3056a3de439f8f5a8477547411d89350f42234c53f842d019e02fc033806500c2009400a8a811ede457ca9d83f50d4254d41849504950310b406780bf00ca01840128015087610bc79c8f6d07ea1a84a9a83092a2129fe21687a100ce018401280150ae629c4540869b0d4229fa540c98f143a033c05f806700c22a2c18482e91eb610ec8ca4a7f950a0fd42018a77aa763dba53ad44d00d9292e03380611ede10e47bb4a4780ce018476c84391da129162cc85dc947b173478e49d580ce018c0308ef508723bb24a8c06700c23c7c21c8f16926b234c7d5951d01a203342b985cc91a7294c2bd951c8fa707940b5423b86aa1f24a8e823b0f4a1e0ca928fab0fa6545403291f722c91f4e2bd8a46880b00ec03683df11161fca11dd51d0af6294c20286a10d2e08ec08f951d0ae61f4ca8e855111a613b449a47d3888a54f2202c23b023e54743e4857b080a254433385510ae61f4c34d952714962a7453c84e50b320f6427f8a650a2622e44708987138a26e637f926e930f1ba453f47d3aa3a15cc11d811f0af610144a88551130e291454b87d314e9261e11d951d02b615cc08f87c90af610144a886670aa226e45258a3d148e166452084ff0a26261c4d988b90dd208cca1b49b9847654740ad8573023e15ec2028951004a00541fa866709ca1f24a8e855111a616641ec8519117222cc47088bd148227542fc86210dd226e427f928493ab29dc52f89bf0dd22752520c2fb075d2756a8e855109fe4a14a71925d15592546a8e855114822a04545857307b21a6c49aca71150a13fc94292630a29)))) (q (q (ReplayFast.packedGroup 6 0x91c03080671ede15740b3823d1e2e03b40318eed037e15e42a885cf01fe019479f80570bc23e5c29384c1032e07cc41b881912224ee419388be832f15743e7806100ce018c77681bf0b9e019479f8e83048e033c05f8015031606640ca81971d6a02a424783d306123d8245fd22d1ef90f4e07682b507a61ccc8588ad287a7015c49e87e4865f091c03080670aba3c5c11e842d017e00542f887c30b6240bc8bb86671f0e0cbc0c581951d6a02a437f80a6865f091c022806100ce03b40318eed037e15742e780ff00ca3cfc741805703e620dc40c891109fe0f4c195832f0a5622fc4608903122a08943cc893f0fb108f603080671e2e1f2c11e85ab27051f6e0ca936e847b018403380631dda03fc0328f3f085a015c012801507e23e1c7dc8045146e1a541eb893714be262c11e83d304821f6a817c06700c23e64817868f0d12266a817c06700c23e64564868d133d40ae36f90b08abb01840338f6f00c63bb42ae8f9502ce3c5c81585d5152140ae03380610a36034406685cd1f2d157628f85590aba08ec54650118e7a1f0a78ac06700c23c542178f169f73019c0308fb91f0e110c7cc4fb988723b4e2178f8e9d9310bc7af452f8e864892123c52f048e019c0308ec91ede3b462178f6c9d9f019c03287890cc13b360318061085e3baa51bc42d146d3b261238ecd02c23b3a762c42f1e7914be222852e9d830a5c04b452f8876091c7668067236e05848234247885a009400a83f10a5e3b340b082469d3f019403080ed1e1d201e7d684f187424e4c8c74247848e201c265852f1d9a018c030843b08723b0476c85251da2018474f8ec900c63b040e6848f00ae13c43f280ed1d891f963f284f689e313c47dc4e9f80fa020c74f84a91da53ee60308ec900c63b040e680571daf404c4084ed18baa3b160b38ec4900f14bc766824700ce412c40385d502ce40aa403c06700c23b44227904d02ce40ac76b806700c640440308ed12082073407480652066015c24788071f7212a482494830fe24c14817480780ce018c80880611da241040e684c101d2015c03e80351022203492288b11072201c27b81f720721cb41c3918ea08301940339033056a0b0416190392082413c1ca873f231d412e29781611d9940f613a91fc9d971fac3cc4aaf81ca2aba297c2470a5e0184766806308763b2c773815b0a4a3c4c2ea8a910ada29f2809c87b0b7514be7668067207a056c03080671ede14bc8764f1b8ef21e5a557c105155d3b3612385b100ce44dc82592ab02b23c6c8099133089a43fc2ea8ecc9e3716c495581591e354aae0ac85eca52f149453e522d819e03343e78382a27b039c13082b511b2224c3f8800500d5431e29282611319286650c898ca097019c863843b089a412a863c06700c2431c768513780ce48b421d844d2381291e21d8437148d3c6e21d84370b62518403180611e363bc42ea852514e1404e2d8946100ce018c0308f171f2a176c776851f14e1291e033806112363e9a123c2470876291c8099137048e44f42268067085a4704222929723cd4a3e15d92ae90870974421498393360b944c1527d85b60984a99513d8f9e1f2c89e843b00ce463c8d2c44d234944f621d913304c2268a4a0c383064e210a123d1372026291c216806700c248b41238f95226611047c38f2b252e1f3c3e5918f25563d82123d22d00c244f42168437085e12fc7c592631e5e49f403280611e8608740318ef1019e033402b87cf0f9617948c78f1b1eca06fc07682b504b64a3c7c08383064e091c422894125694a3e15a81bf00ae0cb41c4824712664a3a955c25b13454a5e931927d82b217d2931c025002a16ac1f8522d80ce01847b784371ee547fe37c87c2a3e706fc0fb513d80ce01847d284371f2d44de89e8a4700c244dc0b08f74a31f033c05f8308a26f291c809913d226e10b403085df0bc210bc0b0913b1ed944de89e9137148d44f68098a47085a019c89e85df0bc2058489d953a8a5f009400a842d07ea184c072806700ca10ec297915ea2ef009400a83f50df60fc289fc43b21d944f6033843b02c2470a89dc025002a0fd49a783f0a027404c548513780ce01840b08f6e9d9b3b3481a513380ce0194a979176a06b113489e4a8b889a113c8fa4a47948e019c0308ed101d23b3c0329033085a009400a83f5151640ba76dc90d116a146276bcecf085a3b1a76ac261131d3b3612e898e948f10ec5234a8b8c262a2a763c025002a0fc2557c18f155d291e523901300c23b5c81a8edb1276146c0328ec700c63b0476580cf019a015c76484bf086e3b540b38ec501da3bdc955931b1d993b6e0318061226615b40b64ec980c2019476380cf017e0b0c16082b51db63b3497a8ec88447089411187e2a267178c863503580c23b2c81a8ec502ce431e21b8ed4a06b018476b8063085a07940b690350bbe17847678a472a721f0a84ec7eb0f2540d603095411dad404e2e7800e801722549589247256a002c09c500b8bf61b6c3114fdf8eda1d9c2a54f679ece3d1a516c96f03da28b27e4c6b30d62180431a4fad819e02fc3a186b30dfa0c12331c07f2459197e33187670cbd2a2e01c8a8a801f10b4033806500c2009400a84ef1012003c7b7915f2a760fd4309852faa0e449c01c9305043a14ba7d1d305224d2abe03e8035012a20043fe87f51032) (ReplayFast.packedGroup 6 0x6a4782439780ca01847a18057073e0e5c7b28f81056a03bc19681cb0fba0d344984391885a45da197c02300c21f0c2f29461252e3e92152c24700c208dc15280431e4d0a962ae848f0a4e018411b842d048e018c77380ff004612fc2178f6d054a073429283911eb60cbc40b87ff09c2292c0328f39019e02fc02b91771e4e08743ea83bb1ee2129425493a51d5e038c04b8893051a234c183455d80c208dc2168023085e3b1c7b64527846e0184011842f1eda10b449a848f1d8d0e4603080631dce019479c8025002a0ad40778893126a123c1f842a589c208dc0308023054a44da197c4e1046e01840119137048e018c77380ff006e0a967ba85e310122a4211dc819027108de21d8022832f009400a84ab07e104de0318170806f073429281388047019c0cb80372a76065c03380370046113c8e2402380ce00dc0cb806522be03a401187f11f45008e01b8197048e018c033907d01fe10b4152823701d204dc2f191c3039a130419785e90bce008c8ca83990aba1f0a011c06700ca457c02b8261056a008a09bc037048e018c033907d01fe10b411b823b23860734032915f072204e409b851b064e009400a83f513d615f21c8c197006e019c074806522be491c3fb8fa2865f018c033907d00ca457c02b833f23560b0419689310fb908ee01b8067054a018c83e82370cce1544032915f0b6208ec0078a8d065e0e441b7832d067e277a1c8c067232a07948d58399143a0e4496f8798865f065c03380370b62003c0328ed522bd08de1238063006e018408f8170806f0a940cb8067065e22fc8d288bf085a149c1238197006e019c0128015226609849a687f3107e40d410e83f50c2608da45fc1670549024e14b80928a4f0a940cb806702ce149a297c2e506d20e4a197c32f073e10b406780670a5e1574409c445089e47a22aec0cf017e009400a8a25060e1bfc37e83f2865f0cbc0b3842d00ce009400a83f10a4f113422291e6865f0e7c17584f100ce059c54542eb819a02fc2d792e8854b065c123806700ca0cbc87690dd05d6439c293855d054a204c227910121ae097405f8015015213c44c585ad09ca263a409c55d054a019c227910109e212ac409455d80ce033c05f8015014e02ac2d7844f220213c43a183048a4f019c01b8fd501ba1574293880101260a3406780bf127d149e0338fd501ba019429390dc9027111487d455d80ce062c7b48021019a0622293c7f5260a435a175c24700ce0cbc0cb80cd0042149c0c582eb03123da2175c247032e0cbc03385270316018c82f80ff00ca43749a687f1102a4ee487a87f90fc20ad413080e7017e0054053828d05d60e1c032806721ba435c06780cd1281149e033806320be03fc032881321b90cbe1238197006e10b4033806500c6039445f8527065e02dc0df906f20ee111426f934d04c242343f987f70ff620fc41c88b103f2018c033806520de009400a83f107ea419c2478613043a13dc1728234865f065c12380e5006e137c0f988370fea0cba293c4e109be065c227844d088a149c45f824701ca00dc216855d01fe06fc94a44df8b9e137a2aec06700c6009400a908d211e42443d09513100d149e45f8247023e018c030816b02da15444968197048e039401b842d00ae111422785270b9e15b42bc855d12b225bc0e184c109fe1de40f98793106e20cc48587f51032236445e806b0a5a244411f806700ca45c48bc89370f42201a49fc353060122fe010818b019a091c0cb8445089e062445f493d8b9a163249bc025002a169c1f848c18b4e12d2197c32f00d522fe0c6818b01ca019c05f806500c6015c00a8f69215242ec82a90c1219202a40df84ab095212b486284f1010612f485a934d056a4a322aec5510ada15e44ac896f09fe1de429588c127f5149e26f895c89c3091c08f806300c205aa1e9c2c305764642197d27d00ce54cc11ec25d2239065e0338061048e3dbc0cb823d1f2a0cbc78b83d30b9e018403380631dda06fc07f8139103220dc40f887b017e005407681f30316065475a80a9014e169437f87c30bc23e5c26085b687a7018403380631dda091c7b78197065e3c5c0df80ff0272206441b80ed09be07cc0c5819507a63ad226fc5d5001d0f4e076806100ce018c77681bf01fe04e440e87e1248e019479f80bf00ae005405384df1ea20f4c15184ed09c23d8449d82b51019137e076806100ce018c77681bf01fe04e440c883700ca3cfc066802101020aec44984df03e606240c68f0087a702fc00a80a7051a019403380611e7e0a8c7958f6104b60ad407582ec8747065406f8094865f019c030823d02ce3e5211ec06100ce10b406680bf004a00542a8855f0a1a158c7c383f1065e08f41d185ab04320d6454643a3a2ee1f0c1d1922f0bca1f1ca308a7a865f10b4012801500ce01842868f8707e245dc2b1855f00c63bb407f85af065e0f4c08f81b887a715443e183d30b625184104952c87a7019c0308f970bca5474546432f885a009400a83f10b5e45dc032806700c23cfc0318eed284202947c9808311ee12f42788f61056a03bc44981bf038a3c5ca7a8f00847b01840318551023e05b20cbc24700c2019c0318eed023e10b42ae81971f2a147c2208f971f0e08f4931913a847b018c03085e502d9065e2a8806100ce15747b7857902ce065c2d2832e832f)) (q (ReplayFast.packedGroup 6 0x1c8448d473381f20c22391c72111ee3e9a390c43b15150d0e3c68543068518362f48dd70d162f7a2f4c68d0d12305a2f3c3db07b22f6a2aec3db1c1d13be334867f0cfa3772274cdd728de374226fc06101e248da256c44d0bb613e2253c0f1278d0ffe57d83db16010ff60ee942887431dcc95e839f8c1a00ca1cbc7cd0e990e2e1da849108e90cbe32894fc847b54c4130823c808f011c221861d07bd0a963e2824986ae1e92123c6f10c1e120c36642438b5a08de3e591fe844b077c1c141f98e42035c391419980a2029a0cbc07f020a071495140b38dce1882011c7770bf253a43ca40138ac2155c538400f8046003c009843b00c6018421b8ef08027018c030800f054a008c009843b02ce3b72049c5af0371004e00984a6808706540494013848e008c152800f002608dc4ea87a1085a498c2e7806300c2009400a81670ada3b741fa83f10c26123c76f8043095a3b92021c06100c60194770821d097e0ad412d80b300c2018c0328ee104b6087402180ed017e00543fe8833107a22a41d1823509ee3a8414682e5014e062c0fc40b3a54a0924201898c802710ec766400f885a13a449b83a109d2003c046842d004a00541f891770969003e0118247054a0cbc11b84e9074210e425f842d02ce0194030800f1d3e3c3c7a08ea91e8e137c04181970f42004c4038f368027018403281671e1e06fc07f8021002604e44498819056e20dc79d81f303160634a3d8efa802710b40cb806100ca0344066851b0a4a3d141cf85cc801f091c01182a5065e08dc27483a1085a059c07f806100ae003c931917700263c644a884ef01060eec27884031e1a3c44021821d04b60ad43ef4013885a13a40128015065e003c1f8848f048e008c11b83a122ee498c2bc856d0b9e10e425f855101fe01842f3840307fa14942948523002602cc0cc8083072e3e7a0ccc0ed037e12fc07f806100ae0ffc2ae87dd0fca22740fb81f306561ccc1c582e90332490c11284751d0a4862059c24700460a9411b83a101da06fc21c84bf01fe015c059808307fe227423a40b380c23d8c2788fa08027008c12380ff065e1544152823709d20e8425f8439001e15b42bc842d004a00541f885e70a4614a41fe80ed037e45dc1fa92630b9e0f440b3805701660ad416182bb0bd2207c41d891103e6090c09180128bd3008c1fe80ed091e12d42e78439097e091c42488b109ee17a43ed80610dca1b644e48abf08ee4da41518f628fb7047c39b88fb10b222d492b87b903320a744b7943f139117a63c9890d122622d41bf87370f6a14422f3c0ed037e173c02b893914f6179c09c400f8046091c152832f046e13a41d08439097e059c2a880ff00ae003c28d857309de06fc07684df027224ec54685e790323bdc4498837056a07dc0f9836b0a4f1f9c3cc44ef885a009400a83f1091e12fc07f80d1019e018402b8f1901060eec7868043043a004c44b88492912103c23b8f210c721ad4395400f8046091c152832f046e13a41d084bf085a059c07f8061094e3c6475289510106065c293800f09da13bc0e6852514f2224c51282b509e23c42293c32f054a059c11b802300c203440668a710a4a28f2253c4df15210e86274842d004a00541f884e9046e0a94011848f094a129c2548527074217a43ed8247007a08dc19782a502ce038c2788951037e179a3edc237065e0a940b3802300ca018402b8ea51d5212fc21c80ed09be06fc75e918f0e5a1cfc3f282c31d7d17a6030807d087213c475e452789d212a411b806500c2149c03e8ea91d5a3a9c12d892e8a4f13a4254848f065e08dc15281670046091c03085271e223a9425f80ef0bd207340e28f1d0b163be22f4c03d00c2019478782b500ae491414b8f0c8a4f13a4254848f065e08dc1528167048e03fc011806500c2015c0df85e91d523ab425f80ed09be0ad4293855d0a4a07cc75d858b150117a60df8247007a037c2f3c4df0fb5178e2a7857c8a4f06fc075889287ff205c1ff92f289d3008c11b84e900c2149c76482b5065e0a940b38f1501d606fc12380ff00ae178c26f81f70aba0d4c49945e380c208dc29380231d920cbc15281671e2a0e241c384e9056a03ac0df8247019a008421784df1ef6178c0f9818b031a062477f45e3837e03fc0308057106e157440c808100fe24447a78eff064e51022aec8371066206446c83ff87fe04e2293c237065e0a942168fb90f423eb47e4802300c208dc12382a5065e3ee439f8527099a13a43d081671e2a06fc07f842d002a157407684df100e178c040807d12763d3c75985ab28f9178e16180cf019a018402b87dd064e0cb49c68f7a8abb10bc0114527885e3e42274c06500c23b12270c07d01063faa256c42d100d0e7e8bb83978bc21f0a197c02308760cba1c8c195031a3f2a197c023086e091c08f806300c205b42168061004610bc7c5839124c645dc1974391819a018412382a501fe008c52384bf085e3e2c1c88f81072e033c9a882a50046291c030842f1f16091c07f84bf072e12b406680bf04320e7c27080570fba073453f834913bd138603280611e86033c15a82c31eca4bdc7d444ad80c213bc27480e301de295c75c8f6505d612b4278439180c2033405f839704320e7c0328f4300ae0b0419681cb07221f7427784e901de295c7b282eb09e10e7e03e807f1d72) (q (ReplayFast.packedGroup 6 0x53f61bf8882a9f30ba462c54f3825e0c8aa76c6f50c6153a61718736a9cf22d428994e3823e0c8a3f4c2e50fd1535e1a59282a9ab35cc1b48c72a96b04cc19143598af60d6491a4d6f89d613946b7549586a21ea2a46c2e90e6d52261728736a90f0fac31954838b3e37f2a39c7051c9951be3d68e7ca8db134c246546187ae495aa24c601286d4dc60bb9370a8231bd4a0850c1a1821f6616b825084f7106c236421f843e1f64429827aa88318043195437883643027dcc7791f7150d637a8636a8671bd486b541d8036502e01883f0a80b1804a245401a8021b7436f8c76a80337ec3758c90926322ec4984ef98b5e1bec0508ef8a7ff33fc2af8cd89d973b2c28a4f5185c20e326e3c56319a5370e6e38dc29c4f16647a84dc39c4e155c2b18dc29c4f37342aa8e26a7f71dec3bb8d0aa7eb0b1c07a8304a1f317442ed90f8a7df43dc2ea91e2a757021c9d553db840a06e4078816ca78f1dec3bc8cc4a773035c0628304a72f4e5c36e93af8dbe320a9cbccad0dd6385a6f0cde10dbe1b646584ca999521b7436f86d918fd32ae65586df0db232ba9c6c6df0db230fa9c1c6f507dd3f2e37d8fcaa6e307940d952338af648ca709c8f310fe0e4a655ce790dca32aa6f0ce7b0dca32b2654cde11c261bac6544de18dc61b9463e4dd39bc219f43448dd29bc339843418de0a6c74d8c37286e119314db63bd8d0ea6c739843748ca8a6a7013c05341a18b3a06829a8cb7b0dd22c129a7c04f269b03d405352d5a5aa1e5a98dc68515e14be69098792a5ef1bd430086950c5d4bd636d86df16014a6636d9298a5e34bc46bb85a316794bc62cd859d16714bb6170921ca34b1bd48d243978df20e5a3f3c7e70f294ba636d946d29c1489616d9224a5c31ba447952dfa9c2238e9fa88e2813716bc04d52198c0e18d230bc61724314b2e37383db293d4ade46f8880a55f0f6ca0a52ab84664852954c7c50d4e1eaa952c56119ed4a6636f8c60a52f16ac2f552958d4e15ec3d5527d89fe1f8a872d0e511c5498e180874aa4b3166458b524f8bf21ddc96552458c6e18c41f693fea48707b41c95237a5e21d42916d2f90ea148960f28392a42f1e2420d854495171a0c54551c38efe19ac96d50c98eee43222f7c2150bdd0f2e1e594f2a34b1f143508746a333155c2b08e1ea2e31b6c8b844a38122128a8cac091053d45de46f883e9c07380c37486e718f9380e64c86eb1c0545c636f86dd18f1229e0488923114e128a89dc6350c621a8c1f851378b3e16642d08b56a26707b4977510185b60aa287fc6dd21f71b6c6bc50f58dba1b6c5ac50e591761462871c69d0cbd435e30086950c6143263358794a18b1b9c0114e2d9c86154c71650c18f12196a85ac3c509a21232854c55716c5427e3d685fb0db6423e91d8622a11b0e24519506f8f061992833c68f0cee304282ac0d50705413e2ee92590f25378e33e867f1bc541361b88f1694a7003c5294a4f801e293a75ac7791d69412e163828aa093076c1c04fa38dc23e8a7f5c5611fd61e62823c177036941061f389e4a0734bb43cb50358db64f6a819c685184d40be1e889e49fd716bc48688b527dd3f5e3c485449f4b1eb42fe877712063e927eac8bb11c528de117863091e31ddc4788a369f970f9ca2b4fb98aae42c27d6c4d50e4d3e9648687949f4719f47cbc8f3121a1e627c9d40103493e463c1865a8e4743942ea91988e431c843914f75a82a24327b4c0ef01753d8ea398f729ea3158428c48f791ee05ca7a2c3d924ad3d061f386349e43157c2a98dc49e3b0fa425c4f1983da3c5e9f692049e2b0fb431a4f058d460f9c2344f0183a203621cbc2fb072d3be61f684b89def1b843dd4ef18db2399a76ec2c706113b564868792834307b40d04ecd83da36da6e3c55f0ac2154c6e34ec983a20862763c6d90db62df2762c6d90db63902760c7ad0db617eca054ebf9cf21b847314eb985a61c9a75ac55b21613ab607495009d53037c9b64ea781d2493a256c0e90959008e3358022808703ac0214ea581d24aa274fc07d29f13a1607281f29d0713649d74ddb81d24ada41fc6db107d14b63bc852c89bf021426f4abf807e3b02545c6db29c52a062d394d694ff19ac6ed4a7981c64d8a538c1d72919296e3e5875094af038c9cb486581da2192493c0eb124d249602f8924923f00d448f433984520ce21c5c4bd07150e8e01e83a293cb16bc4f24a418f9a2902525c5ab2969291e3c290e2947b1b6c52d4a378db25352512c1e3253128762cc943293d71bd4a0e491180b6244247cc0dd11f1277e37794048ad71f1c2b549d58dd64b824e4c12f29b9263e3d78a0e92bb0124a764951859e485a4a0c4db05a6036249fc4d70a66415a49dc20f29bd24e62b8854c926f19bc11986e9286924d616482569017202c001800d27910ce619c825492671b843104931922a539a478c8f10f2d24be3b786609237180c377863091f71fc403648f7a6e205d2469c4d505a61b2c39242ef915a1cc415c92b509f213d40f4848f26a60bba45fc36306ce2cea44bcb6d06ce352a41fc3db14b520f641e883f0dc61b84701483f907a39843738e12907b1b6436e86db1c0914b62ab84ff0a590e461c88fd7213d20263be87791ced17a633f85e8900f19fc33986891cb91f7e21d88128fb7377c3828de48f431e2c300865a8e43) (ReplayFast.packedGroup 6 0x32418055dd8c6218dc3b794b507e1554637a95dd2aa2578c30283e50c5d578e04595df2489578605f80cf0601577e0958185036d5546aa8848cabbb1bd49c955618cbe558491c55db8d1e19dc6105579830a55e2ae9c0d72ba50b1e16382cd0d9d56862d486030dea5682aecc2c705094a6e069929aabaf0da4aeac36318ad4e26a7d9388aba703141804a79808229e2ae8c3bf0065573e1a995969a5715842b18d2aab9b006c018913aab1f03fc09c557585f60aba4d9c9b32aea06bca0755758dea4fda6e3c6032ae915966e385652b1d3d461b48f50ab97446c5f255c99ee6465c1309162ab8f04bc0b855c589ae1092a05d40b1965570e6b283711a2557063018634ab7f181431a54e586265392addc481095d0a7e13a829ea27f44fc78949b3936656e63b794f293671bd44d98634ab5f060c2c7558f99a6158466c55898dd62fd2aa8c6050c6126ce37a90d71365498e1b283691a4d40463c583190ee526ce4d9828d010a01448089262a92f0a34a6a8de51bbe2f9c6e78deb0b321eb436f87770cf24f929afc3711ac1498e37a86312b62180c05f80cf01a21cac931502b9bbe19e45f3501193660a3402886f5202203d43a2921b0155404637a902b0b5a1f2c808874ca3170ef4ad5502ba842563c9b495911366462c6dd8daf1a4e36746da85990eee1ebc1b2902aa31702140288a5313665084ac793692aa2199c37a95af2b220a34a4b80f326be53ec8c5874d0f7e5624ac88799121a21c41b4812f13920c8c0d995bb061a05dcadc8360aaa3021402895912842199c2be812f13920c8c18695ab07ca16a49a081772aa2502c3cc890d10e256f469382751b6956f61b495bb2b720d7aaddc28d272e358465f8d550f5a1664a3455b986e209d4687558fa84218ac4d9828d2b1e56de18a94f2ab3b2ee45e4837117b1563e37a82892b66277a88dd58f1e4e446c884518ba33a44d4147918aa81739f413a8d649367014404286f5281626cc07a8301019e5674ad855b58872113c7b7559da81601444d980f501561bd43a2921a9367567437a940b00a202144d995b0ab671b4c38b8284ab6318c43b786050c0e0c8cad4c12b006531b62b08c6cab3b5084ace940b00a2021437a89b32b5256be1f295ada9e656ae18a8317006556a6a4b94fb0e9a1f2c4e495912b4f315c64b8cb318d64e5c3d783630b320c6e9fd90b086330c6418d55a598e2157c64a55a383c205caacec62b28161bd44ef86d30e7a1c5c90d8285006201441f8558fab3a563aabad5750d9d0c6e18d8032a27b017489e55a1a72618c28e4c679184d42f62ed90ea9bb747248b191af23823dcc8e790bd0586190c0e38ddaa8171bd4a0582a900a202941f886050c621d14a55559f8dba35daa05d40b00a2029437a83f10c0a18c43339407014a09ccaa8c9c92b025644aa88e531c9a38046aa8e590f5a1b742cf877706c64f92aa8d59f2aa255f2acfc90d10e2567c2728d4323fa33a2acfcd3323fa336aa05c051014a502ca1089deab3b099c12d8f38ab370dc41b18f1683f7060c0fd81b2a8171bd4acd940b05521cfc318860507e1502e169940b0515566e37a86030c6216a480855998d4618c2ac9cf772337466c1309166a80f16b4a035591ab22564a943c78d250d565e0978324ab2b56546b8855f1b3556562b185611ad5564e6f5855f1cb156462b185611b9d5606ac08d9cab1f454488d8f5a9017017c405558d814a3f1aac5c36306c1495e69992571a955626abe8e58ab0f043c0888772ab0b075c2e65571aae245441328f5aa78316bc9e055838b521632ac0cd7309ca360aabac6030de655d4318557f95a6268c33c8ab6aaeb1bcc154873f2ae955f670e84e51bd555ee60682411c9555e6283858eaaef1b8c9f25575855a0aa404c9573859a0c22ab8c26304da3ce280ec557203955be05282acaadb0efc31a556b8f9655a62d6954c804b0054012806100ce0fdc233446b802a0094030806707ee11aaab3c2090be555962b185571b89558e1ec9514aac31e2432e555f83b205b2aaec77b1a2126ce00789b28d8309cc23886c0a28f030c0608382a28b44648a286bb228d44a688b912f0d7644a2aadc3bd084d55662fd86bcaaaf19b473955558d061a1433e8be2aaa708242f65551a7f61e4aaa7c78b0cb9551e1ed9546a81b15dca0644f7a5c613daaa6c2090be9552e1198c2caa27544c1504515823e1452aa4c89d115515d63c18574a5130f6433f92de8aeb1f1c2ba9288aa8f0f646df554587a211aaaa1cda706d2327aaa0c6df193d54fe3e69261075d54f63c48773073f182c1cf55398aae38a2a98c77b2a6154d63428c0eaa6317ec36d9530a4271b6c90955338d0a2f32a98c685255549f63428ba4a1cb49f446d44658836119241fc3db21ca20faa97c6e928cd1f9e33e82e50fcd425e11990970f3154b63358685180d45c63d69170a4271e4c84bd213212d549e04694ce909b0f6c1ec8dbc84df2394426826eaa4b04cca91c0a1012551cea398e56aa2f16bca8b52658f0a15bc932551d8ade1ea29b1d3630db21b7c36d8c9aaa334bcc44e838aaa2f1bdc1f746bf8bf61afaa8ac7ad24765382a89c85d11c953f6a7e838ca2ef17f43bf87050c8f0904323441188220f3a8b8d1771209380e8b88e02aa230f242155507823e1544289550585ae53daa80c0c50b99))))) (q (q (q (ReplayFast.packedGroup 6 0x18c2889c44523413fa626d95cc9ecf0904b004f339fd23d9c7994fe99fd2098412e91209fd3444c1339158800f45ec8aa80071fd159a602c805b00be3bb28a1c4bf0986450a9ffc5d503e9012602493feaccf2a2c2b192f8acc31dec814549789b6594a84cc609292d3f16b3090991f89599637d8636acc71c4c9e75661832a3f12b2fc195031a3f02b2ec481079d4d9e06e806ea3e307040768810a2fb0b4c14551758efe0904af8502da3fa0dc43f750218b4223ca7e8cfd122ea18f48be4fd18c8218fc8f84fb39fa23eca80cc72726ce1ca27ddcfbb2042063c8164fd1a032063c8124fc59fa206347e2509983264262739d65b1ce6305c6148669183d596eb2d965d182a19c4608565d8cd619f460e565b8cf21a143458e5a9ce739cc73386751cb939ce33786811ce559663438e66936f26dc06c406b807201aab2bc26d00e1595601c806caca70b643935651820a04e2b27c68515d95936082817eac9752441425649837e57f2b23c3c307e55916a48925eac871e44359406b84ce01aab20c83903ed58fe1dd84c5081558f601a806cac771dec3bc8cd0822f045c0a15639861e0d7ab1bc1dd03113f0e040807f1f85511e37b86f1288d58d60c7803f012958ce8af832d23554fbe3e385f4a5ff03b497f50f9a1f24fba58bcb1715ca09045b842cf8c021a5c3184227844e0b3c128563189a20f14215562f859a4c749105377886e4dda1a2c45f06890f361e685930b1e18ccb05c3bf28d90cd6377960a80bb016c02e8334ac5b1ef4154562b8df20aa2b14c485217d589e16b8256828305040b9530381ce4c0c03756258fd63c6ab11c4bd09e954763c2951cac4356ac0198129064150b61a5942c879b1db42c78593079a51b2b0fc331066a072c09c561d8b520fbab0dc7710ed61522b0cc12f27b5585e304865cac2b122c2c65613868e4a0ab08c36711e557be1a393a2a7bf23b4af743ad85f61f341d65333861e16741b393df06e220ac962835ea337168c1b58f9697df01a4ab8919a91431b8c5f748578db21b745f841d183a2062223cc0ef2665001e35d82b90992124c23c82910012001c23b827d10ae228223cc49305221aec07784c908f2025ab07c22b04a9540e2659502ac1b12fc2909502a7a713141dd8408850f04040de817e845f0a1c142822f0d9943a62e981c31d090e761ce87c2a1cf0e8c9e989109d731b2c75c505ba1d2439c292905aac17180c3675609a2c60cb48d75607912a491c09c478d8f1a29f2b02d1b50c8646aab01c6cb091958061878330abff13fc29555fd81ca07c4963806ca47748ec05952d58b32158496a55fb8b424f92afcc30d0fc55136a26806eabef1684afac4ff294f529c3c955f38a4a4f22af8c30f06e20cc2af7c6bf04e60aa23a4c6f90f9a0bec3a455ed8f16542a9dfc783277e1982546c51b0026154c54655eb8df21d0415741a1a9220a2a021c36b034100f601e80429d4b12fc75255df8b52577aa4bc6ed292d4f0605293c0aab31b6caac46bf8db61afa49dc7cf127555e637f8f14a9c31b6ca7044df83c6137a55fc0e1157d2a063788a80a31316948c452798b5255e2904c6fd2b41218e3c3920885df218c1774aaf80b62aba3eec05b0fb91f5e0de9278896701fc3eb400b80b6002a258c4b30f8212c2ac7c1bf2b1d57a6222803b00d94f26752843b248e2424008800527913b0e03f8ec2abcf106c2b8846cabcb182c21155e185d24872a30c59f28c1577602983f0aba3050c18b8320a7db4fb43ca55778ce255daae6c2cd28ed17760f6859d0bb948b69168746ab87570c73c86e31c29570e36c86dd1c3156f615782ad05e60a2aadcc0d301aa1c9aad6c6cf12a21992ad3c37107194ffe07880aaa727078c1c04a458b32167c6de45658aca4ffa4d9c9b3148a16a49c955a18c0e18c2ac5d5c31b7556068ad825d1ed54e4e37a82ad272618c451b86032ad54e4e37a9393055d435e30390d6aafb09748b1556b855a0abc17a828a948b29142a8956b2b22291214dc275053555b62ab85631ad146262df942aa00744b480182952311291652286f5280d0a3e147838caaa31ebc3d68d60a9cb1bac36f8d3ca92f1c4c3674a4f8dd61b7c6be4a45948a293c72c8ad70b5226ccabe86f509720f941f695aca4af16642cf8dfea1af1bd4ae6501f825a01527fcd181203e445a7fbc6f50c6a014c7fc4a45948a1bd4adc8630948b3fdc2d489b30dea12d4ae786670f321a5452285a9136653cc18995a7292e435c0f29187825e06e286bd0d72b0144ee2cc859f1c013fdeae78a530d2a40543338799121a22d44388a450b5226cc37a94f3061a1dbc18a8317062618d488c83ed00a6569c7fb81b702ee56f4ac04a45948a44ec34a87130e9544ee30186f50c62573c2d486f50f86180c4d986670e7a1e6436789df121a09cc45a8871202a180c31a84851fef0efc1e883f100a652d419281b703721dc4186876b02ee162c0b385452b02562c7fb5119811657427fcc6f52ada44ea7f0cfe1230e3fe414a911e9fef35542cc92569fc33f8414782971fed3f867f08291223150262cf8bbca1af245c44392e5181e13945fa4a458b52573c4d986f52b42574caf095510f861d1486b929b096a5024ae995dd0c0a560c2d885cd29ca4fecad38797122a245c46b8887025e06e40f28a451b3a4b9460755e3817a) (ReplayFast.packedGroup 6 0x2f43e2830917de269a13bc667069e41d20cbc26504da09ac88341799412001c4d0826505562b040bc95ef00b2032c06480c7003e02f404580850112021c4db894f06a645847f290a522be452483580dd006a13141dd827904ee065a0bcc9a105562b04003826500b2032c06480c7003e02f4045808500f602240438a2f02f226dc4f78a09129e0dec1b8914b214e3f9c8b6906d22d609e413b80dd006a071408284c5137505e64e48a0912e226841558ac1000e09ac1368265019200a40bc8251068e57bc93580c9017a022418089cb04ea44521a3c0c9005209444d082ab1582001c13680690cce2a9434386810db6294456583f7151e0d04af78a2e868316741b387af03da384a155c0892d0e2a943378681156a4264565417992e24434155817901124412155c08b221d05e635c800702f20214043843f05563f8c7e0835b1fce0e5451785a12cdd0aae13a80dd006a124ca57417980b2022c042807b0112021c8b08fe5214a457c8a480dd006a05e40bd84c5077609dc13c92a2800f032c064808900520d34b4382ab0682094c003857f15822ad4504926b139609d43958640800f0d041a382ab069a199c2078787000e1f1c43640078cce16f43c380cb01925a1c3928007259e1efc436400780520324129800715622a1c2758a60800f001c2058f488c7b526c5074007811219040458fd1010a18fc31e80068c83190431f863d229919068c88641229d102e3208f9a868f0d041558667068e2b5c3c3942c86a3064c7e74347819202f43338309069e103a1a0c2ab069a032405e86670f420d041a8943306990d061a0840b24d65a1c044942f1582268450489cb04ea3d2c1708a2f068e3d32205d687019603243934341ad0e032c0648667125e1c9c2de878b07f21f34517840b068124bea1980c9017a0d46935830485570aac1a8926b0699103e5268aca86a3032405e907506010aae15580c9018e0e12155c34d0556283c4fb835124d6273a1a8c3712d0e2b1c044827523060b844d342ab946a021404481b10dfa0aaa1a6c351069a103c56b49258ed624ba207c0bd002e199c20787c500f215ec2bac3570f55103e06580c9018e007c05e89b7124a199c207857492fb022c043876912fa291a4c4c5cd12fb16942c949258f0615d21a6c3510cce0d342dec787017a005c03c857b292915d64ce8aba869b0d445528089134219bc3408ab515961e2c84c8ac10682102c51789e7069a28244e5823304ea445a205c0c9018e0e1c1c04341a9ba0d24189814706810d461a8840b0aea2a6455a857f15621a044cb457f8f0e199ca16457586a2199c555866f0cd226843c3942d15a10d4620583510aea03240148259018e02240438f351df60e1499a8f3a8aeb190455d440f81960324a90440b8816032406383852bde0e02206c18f03e5102e31c83510116021403d8089010e2b5c4be894f131210340e4840b1d423b8c7798eef057a132c1dd805f01c64cf2206c66712fa253c4c480cb018e022c0428089010e10342078eab1ea62774044808b1ea60214755802b002e15d41fa857f1e9d103e3c1808b010a00ac00b808706b63a8c781840f0aea0fd477f857f896210e451c440f810e022c06580c7268617342bf85730a95103633380cb018e022c043840f268617343df93470819103e2ba840d887227ea205c97d129e262431c80850112021c2068ebb1e0e3d5c1ad82bd0816224495f944b1e61102e0458f9f077613140158017081610b421983f51f19103631c808b0056005c0448087099614942de8f031ea60d6c15e8925081e10341d9842d07ea3e22492c08b01123d4c0428eb711224afca258f2c8b7b18e44928895119a149426581cb0b79262631c808b010e3dfc77e89e31dd226247c149e381163dfc0428eb10056005c4f1857507ea10e47bd84b11473125451c49e381163dfc0428eb10196031c043866713bb4d0c2e687bf0b4e4d1c21c8493147126260e281050a4a581c492497d8f06032c064808b0112199c1a587a50f7a1f149bd94ad1f210d664e38abd04ea281a1a8c35115ae021c04580cb018e199c3c183572d2d0d463338abb2d3627744ce89e30cde19b406480c7004e00a412989891e7e49941a8814312fa3bb41968f7d06b20e0a4f1c9dd019200a44c982531e7e09041a589e2933b5a74337866913395a76550867513255a6e552866f13410fde015801713d20fdc23456998a0616524eec0870116032c063866713ba5a5e3d287bf0f8e4d0c2c849dd8196032401489dd0f0e1cac12c8f9b0c7e3cfa922c6fb24895a563b5831e8c5f1bec31756938df20fbab48c7ad0dba168c479568f8b421664594568d805e141485f968bac6e163297cd2f929c1599e3419666ad1316645bb56878112022c9b45685855a5a0e07a80a8ad031eb436c90b0acff0db42ce88f2acfb17ac3e08746acf70f6ca70567993ce06c2996d32d27a557a607495e8aa2b1b6ca8a53ed8ef64fb2009c01314f559de7f48746aceb25740b656738c121b3a323c77f0c8d50be1a5942ea2030d8c1b891fd071a09cc880567186e259be3d7836324394f7e16d93deacdb0944114831eacd714cc91c560185aa53daae6c5810f85468685f83fd0b190a6e1b2829a8677505476a422b8ee6199411582d506760942057c04f015d45ee18a831ea2b31bf481351218dfa)) (q (ReplayFast.packedGroup 6 0x3ed242acdaf1aba0dc4685484b9a0e369c1b88d5a908714e42988772902731ac3d5cc4306e2315a3d1d2051a0d1e865d28679194d1e1e2d495ae8e5716bc257471581d24cdc2ef455d8aba397235cc4bf0bb610dc27c4641803602a231ec0dd296d177e248962288e703a422684f9261a01b21c0d49905590ce63899616860f224c00582718022102212fc25f225a459c12e8f7684bf09c4132825f1e4d09c6884826b1e71080610085ec849755c4ac941a5a15e03620cbcf330496065c0d28f330496065c79242599a9633d41b88d9084973ccc134826b04be3cda0d2c2631e4504f63e281a50f560d543e286ed0f8616943e286ed0f8606943d18787027a1d4416d961d0b4e093448d824b04a735cc1b583631645092e125887f19b635ccad38d32849b1ebc699424b948a37646e086e711e5069637685df0dda06949c5813d0f8a1d1c389857324ba15445228ddf1b9237046ec84ff07b617e428888b911c202cc3378be684470da41b58af8834b09640d2413d8f8a1bb43a886b907021f1437687470e260ce41838223087204f2111c7c50dda1d1c3898339060e10e411187c50dda1d1c3898339060e10ec77a42238f8a1bb43a887470e260ce418386410e2a078429b872a827b294c37687c50e8e1c5491b87510e260ce418386b908e651dc21d8f1f027a3e149be82ff01ea451c75e83270c7a014c48d8ed9003a123c873413d8f8a1bb43a3871306720c1c21d86b9246e04f419682531e8d04f63e286ed0ea21d1c3898339060e294c38a92370d7211cca3b843b1e3e06fc0768e87097e017c16d82531e8e0b0409e8f0903ba036407a8ebd0c7a01f402992b51db22064488413d8582017c03f813d256a100c2918529108a092c126821d0446212c138472b8b9a177e2ef83ee8d731f1437687470e260ce418386b90e4310e421d8ed28d731f1437687510e8e1c4c19c83070c8205a421c842f2379190639080f900f2013421c842f086e47b219cd443284615043d143078dda1f143a387130e2a48dc18383390e423e6440980e90af215cc12985cd22f207840f1909123c20b041968843228118f69f3801d07ea0efc4604473802e00acb4383f486730c1c37687c50ea203e419c835923d10ce622091f502d24712183c6ed0f8a1d441838339070303e41acc04d00f10ce61ac816906710d66225844323cd0ce622191b6860f1bb422784431f0e0fbc12cc5a712360072129c91b04a6096414fc01b00620fd2129c7870f4a094c19c801b26d5069637683ee811f16b4104940c800f023c9358007134e1a14555408f817a03244a281a50d720c0404741a5825e264a047c945146a273c4bb808f053e255c4a289710f42263c06480c70116021c491883108e616941c085930ee229bc048863d010a02247f98fef0712538c0d2429f853e1efc857429f92e21e84047898f12ae001c482890f06b2023c4ab89710f42263c4a2891d258a0214044886d053e288449789ff04ea47f44f083491ff10a7e4b8808f128a255c3d08007053e21b404280890cce0c1c0f68a170e5602447f7826913090c1e4c78854853f25c4047895708e61e84333829f1386320c8b883f913790a7e4b8808f12ae25144c787a1000e241c42d8667053e190418388558ea21f0404580870b224d042d8897d152919064b8808f0f42263c4ab8007120a243c1acc95b240a0d644a44473ad0e21521acc00712b6250a14fca59125e27fc4af8091053d0c1e0f68a170e564652047c971000e032406380bd0c825a1c9358945060e0d641bd894f12c61a2c4a68981130a25ec13a808b010a01ec044808705ca023c4ec9182811f09d48c290ad20e23fbc8c18473038a0414047837306e21f724b1ca671456281c4f68abd138e167c1b1830f06e2274a1acc0bd019249ac1839687010a02241a489c912c6299c4b68359138e02447f849638692001c044868b130a25344b182e5130209d48c0494dad0e26624a2d5ef14911ae635c894d06ca25124b8c9710c82022c04286fb1181265e3bc901c93270214043944e92fb155c2b08a7292e3169c9ae495b810e155c2b0895b2312257a4b3c4ff0aae144a4b1d26b12f5254e902926923f9250e4a18313131e001c342868f0cf2258c4a989670dea49aca0294571f9613f41e887a1293d1cae4fc872b2d0e49ac514827513611cae4fc80890e5625c44be909904ea28a2395c00713ce1caa4bec007137a1a144bd4971800e288c3358a2690ab022484c88548d730dac1b6836713f21ae44d7439187223eea4abc5a10b3e16644ab89e912bd24be003808915125a1c84c8a830cd62a1a436c00712f61a1433c89bd2866270242aca63000d1e8652e89d519051cae51186851309190632080068d73001c4f3926b0c8319044c9868b15411906a5f8006881f02140448854800f2b5c00380cb0056009c00b80290cce103ca7f842b0aff0d5ca8e440f800e032c01586670f0615fc2118573081d15fe2bd857e8b7b432c4e8457f8f06199c207c3570f51102ea0c8a1c87ef16943e143958de64de21a7c6ff24350d363b5876f0cb50d2e37086d9154a5a1c56043478dca519a0bcd2c523f9007e333843f1025001e0038179003e0aae189834b063d09e67d8901684ef3f3484981932045007e1ab801f018e032c05e80c9136e09dc333827912fa1e9213cc6670192) (q (ReplayFast.packedGroup 6 0x2d4a907c6e30dc23822905c2810da147de1399098a3eb1c7c9e75195a32a2d228f4c0dd26c144ce2ce9132a3cf39fc61682e91b7546de1b89638a32b0dc458f5191a3261cc48da45478a06151a8c5c5a10b322cf28c3c5991cad46162b08d36a3072fb43708bf08a8f151c2c651818b7e3f428bcce7b0db639a28bbc6e10db239926d1cda30db636c2160c1ed27d90af616082bd22913b3672a8ecd1715151e281942b2786151a8b9c76b0a950cde19b837ca2e31dac3b881a0908f58e41ae8ff1108e4a3a8b6c115134d45ae1fe81d10bd9453eb458592a29b1dec67a514b8f02344a206c1bd0819450637294889f371b9c7cd4e8780763a1a4e9c0ed13a544b60df813a8d7303b435c511789025a3214dc6df0535445606f9634a21f039cb2b4479898611e2886c2612901441e26291f6933b12444ce49bb897e26ea882c6f52b31439e15193f493ab022c4ea50d98dee4ea2869c0dd2c79434617d962aa19700d49b34eb989aa3ae285ec51d2a050a1e0c68286a15b1be4aba4acb835a2b2a849c6ef2715424637696629f8701f47e142ef81d60bba838c7772aed41b637695b2a0cf1be4ab5502d8db64a22811c6db25bd2abe0df8aae907f167c41f501d8b4e56ea80bc5ab267107ee2d481fa9ff31a0c8334ff381e6414a206c0df08193fc60e29650898f131c24885d50716552449443f380a20efc25483f2946b076ca2a4711839e1c424a4ca35086e252251aca35088211347c34a35946a479a7f7c5ab0df60f9c2574fd18f964a5a788c7c91e213f369dd88f69f2317e433585571f210cee2cd83db0ac20cea7bacf750f313f1648e92c52c713f063bf8f669f771f3417f86f50d461d427dac66b0dd24f927c8cf9124a925c649b92b725c9196e30095090cb60b5c4b84fb18f9e16b42fa4f9fa8ca1e527cdc59f255d3e561b595e09f270dac4824f919faa18827c4c7cb0b5617c27c1c3d125ed3dfe26d922c9eaf1a7c9194a398f9a28e27a9ce771cfe1c1473e4f4b8db61ba463242a186da02442d1920f05413d26375967e9e8f180c4d98f3787ce504279ac6d30d9a0b4c3944f33acee1d42428c08110a13cc602983f49e5b42f48d74f258cea45da791c7c51df93c7e1658305018250f2788c3551e1b0c7c3b587a69e1717e453f4f09a4ee0cc2783c6ef2b813c0e3d7830f12053bfe507876d2c513bf62b994a49df7154c511426b84ba09ac8b94ef58f9a509a779c4ff0ef2529a777c5a9230d3bb625f93c88e8306fc0f9473b8e821cec3e14ee98db6558a329c6532c4d3b8e1f396649db33b6457b836315e93b661b4836516413b4e1b6836b18bd3af61b6836718a93ac6033918a8bcf179c7588bec9d770f242114eb7805a00c4a0e924507e93ac62f383d717bd04ae099812b073d3aae3d796109d47169c25c4ea18d46246a744c3711ae53a1e22390e9258e2702733c4c708e9396e0da804f0365384e482875b0c4117162e285ec97df1b9c36e8e6496474fcc5134acb81e6201e02780a88cff0f24213467797ce1a146ec46738f96509a334c6770cd219cc5ef467797c219fc60844e989d2201c56586830cee396a565c8071596399a3c3c5c30f0d2b463788f0a9597184c4039556848f00c4142828905a6091a563c56127c92af655e8ac71e22097486c4ac784ce096c7874abda1a63c3413090d09577010406f818f156b51740bf494d8df22532311d5130c452ac63d7836721612a9637b87cb24152a863e686f905f61d4254cc71726e52a3e35296950f512a263c086850aae57d2543d5ab06452a0ea62863294ff0f6c0594a738eb64852533c6010d32521a531c7570ea6168493d4a6186924e8a52ec31306924a1a52cc41b2a112946a7e8736949b084c2f94a498116134ca3a4a478f7a0ea251cc2fb075128d64a484451f2928be7448f9290bf01f4159829110bd28ae37689df2c8e1b32514c31702560c8a453c36d0dd6229a513c6fd0c690f3648d83cc944b155c511c4ff07b6167c2884a2186d24b8250bd5351c89283e2429390940f1684b4449ff8dfe56324fdc4c1039e23624fcc2d928f10c0618293f70601276607589d890931304071849302fe20a440d8849100611d4004809493ef1efc0dc44ef81da4e6a274c4e914fe13bc6f349ef80a244624f6c0e52be511fe23f89e98de24f3a4f1d47b24be16a44a745bb8baa16ea4b1c3bd0845226e01d844512c51c3e44d870e8e2b00ec222871493c3089c15648418876258a11ac73f2ae5087612e821d0072258c11a88410ff127769978c2693b30ae495a49d3897e06fc21b852113a6003418349d3886e274a4eac4d5059a26024e9c1bf0a42002a4c7c1c1131d255e1de895693a31bcc15749cf85a61b2c14549c7870e28924c4c1c31311270e26182c525692706072806c8017002c20449bd916213ca4ddc42f26e926de1b1902c80d7039c03549b18e5a48824d7c4d90855269e0ef8142934303ec99f499d897a26661da8476865f0b6419784d9005603624c7c38903ed26262609222930b078c36589889303018407c80d892fb070415b88d892f7020415e92b492e3136c393496d81860314394496381d201ba4afc0ef0e6a13e24adc45706b1192e327864a92af1154197494f813206e24a6c6f729b12526217843b1f15251637486e71905250e2b08d92925f1584647486d9f8a) (ReplayFast.packedGroup 6 0x2a44552849680af015c3bd80cd017e019c0318061080e199c351869d152e297c23383d109e24be40b68aad04320bac33940578ef61cb4518897306d6015a203c06700c211b21bbc01513e625cc203872d0efe414423580579462003c02b85510aee4814548890d122e07b496a882d110e0e3c1c993e106ee0dd42608f6888d7033405f806700c60184012846707a213c4235816c89e3047c7138aa51521101e4b989b5002a1cb44f98045001e28c405f806700ca01845348f050dee2a8c4cf8241080e11b4233894b154a2a440f689711e1e2af431e84f126ba3f3a4a5c0cd017e11ae5528218880f01140078a3100ce019403085770ae205840b38a9114f607b48128f0f21ba048c074840728b50056518894b091e125c9178a9113e601140318061002a25840b6811f06ae25942358ab30ac22562235c69d286611aa4b2c06700c225bc4b28e270d3a55124b0c5510af62b4c4b98959a40a2434b48806700ca2b0c55b871321c5125e2bb8024802b167c4f9804506ae3f342a885770ae205840b38a91092e268c5189205121a22d43bf8015017e123c054859f00ca090433c8a2d03da25844ac86a324aa3a647f684a11d6928b6518800f00ce019403193ed25aa40e482c90dd06ee0dd426580ef0a4a002a24bca91002a02fc24780a900ce01940318a7b145a25bc4cf824120b23a4c86e8fcf204a149454a819321c2125c84a858b21bd3f3624780249c4f1584a5d8e2692c328c40f68a2d12c20cee373833a804b019c030846d0d46009272ec5572c4a27f62d08e5c936b0d5c02246178c2e527a4a3c6e70bf248ea0d4c363236d01164da8ad3008a2a445188a5300ca018c0308577026e05cc08f812f03ca27f484485571e3606a483f9163121a0cb445a8fcd128d4226529806300ce422449c8a7ca11316fc53e50519462252e1b5836312953b9e333846c93fb01840318a53008a2a442bb817303ca04dc08f8a3100ca0cfca85836f0f1a06a62ab8f1b121a245c45a888724fe259a022ca3114a6018c03085990ac201140f281ed0fa605ac0d4811f2111011602285610b9e294c82889c92a161dd496a8067245e43b4031905d0a4a431a022c5611462294c0228ee720a219ec4ed8797122e221c4fe836323a30dc41c750c79462019c032806300c248bc4ac905d21da436c789836b218e40e2828c5610b32019c0318571127204dc2d8811f11a93b9e0228a3114a607940f681a90fa7018c030857102e506a6031806112b20496097816a808b15842cc806300c23c6c27f890d116a144c08f87d309fe16642b08f1b121a22d42899255008a047c28d85cf019a02fc031806123a23b9caf487f3252605ac10c818b14ae049407f81011f7a06a482851d18cf64b52897c1c303e53b9e033806300c23b9c2928f6ea24f582483f50899e361fac4b34fcd8b42259a4dad53713693d0e7a19126936b294c0678fcd0d4e02fc1848a31019a01940318383159a27cc4d182e913693f36529951d019a02fc03180610af6571c7e65087ac66421a7a1c643225d39762ab92549bbb099c7a14c1fa3be422233dc7790ef6276a336c36506ce2c22330c6610cda39743438ddc8cdb19ec3378dd68cc32f9460b866d183d0d363b7876b0ee21984a82834c826f018409b50838d9a1b4c169964a9f330b448b847df81ae0e12390c7df0e423e62697d0831a5213ac697508389ca13b469f4fbf985e0db458646bd8e0a1af27b3d5a104a93c061b88f67297a49a273cc5610aae3212731c49311f127b68e891c509964714878908313da3dda6f1c04b00f109e62b6820084ef09dc13c4dd39ba6398c6f18e789bab021c780427784ee06540c68fbe8c1b1b34ade45e98afa0c1e6e191cc8537217414d400d801a55543068dd50d1e3052006c00d1bce5964614400d8bd218343408be480170c1c006800aa79f0b846dc42ef89860bba9e4c5571c614b8e17082e9195d45363bc914ca56712f424984f325c6025a8f1c6f914b513361d984cca3bf477c292851f23b9477e8ef852123c5133602f84cd256541f628e907ca7771dcc9d0c50727414ea610485ad03654e862828032a73716042c581b2a71f1bfc918538b8aae15845fb537586a60e9a9b9cc2917460b945eb536789861cc427c45eb8bea075c2f553618b3e155c838535d8956414a9a3c21301f938e63d78d648577389472a85531c7109f611082bb04f94cfe2299014a0bf06f40e2905ea67b1bcc30882830d9d4ce6352951c89ab1354b01411d8a0e04724a0c08912814ab603f92aca3df147c7f851eb83b64ef28cad1951669228e45183af042227e235ec49b09221af28c6d1ef231a1aec8f54c6d8ac631b299bc5e723791526281854896bf16842cf8b5e8b8312242d285c10b214cd606980c103be074c9d0929aa65f1824421532ba77a03342d391172b5540761f0901ca49349247f8531b81020acc95a52df975a15845db52cf8f821ef4aa652c7a20e4cac9e952b78dfa1a8c31b920929a1188e1b486e905c208cc31152af8a3a147c8434e078ed61dbc32e4199896a06642574c9da55e381c3758c9ca55f1ba43738c80a5470a0c1185297890a27a2944cebb0cc93c26784838ea50f1b84755527786e24e3c8ba486f86e221bc8db509387ce424a934c7770cf21e5292fc699204d48ce98d8b7ea4470dc49f652158ac6)))) (q (q (ReplayFast.packedGroup 6 0x2a465178cc1145e3a2468a4a2f9a660dc466d4289a9220a22473c091145d0f261e4920084df09bc49b48db8cf2374235fc8db11ce1afa546c0c324552a1e7578f4d052a3c9a53ecfbd20ca0a548394a7b94f6124c2488ffc94f746e424e8ffe94eb05dc8db4a6ba87e48940f34a6984ea26da532c76d0ee24a224a0cb510aae2d3210bc2170be9188e0488622801f003c4a04a5f801e4eea529c00f2741228e00788a294a3003c95b4a35801e28d2524c00f1e6528c60078a86945b003c5914a19801e2922505c00f1d6d0e7e007839e940b003ca9e412b801e04aa501c00f15310cbe007832e93df003c4f749f9801e27e2500c00f202127ce00793f2834b003c0d249db801e58824e2c00f1fd126fe00795b0936b003c88c49a3801e56aa18cc00f0631267e007953e9337003c92243a1801e0e824cac00f29a126460079476931b003c994498b801e4f52106c00f0419260e007937c92ff003c93040d9801e0362019c00f006525e681794e092e707b4297422384462cdc1b68c5892e31b744cb496f87b63e4230bc5a10b322d3a08dc11b0b2118563bc84ff061e25bc30b86150c361d924b7c77909fe4f943c9890d116a3c0c30c9254926717ec97c85091e05238e33e87b907b625843aa875711c624ca4b5d49f0eae42c24b4c12f287d259637f94308167167c1ed833b0eaa1d5c47180b292c33e6c76a495984823c224aac57904124fba4a5c6092b590a6e14d900a92730dc48994931a502541ca6b492d8dfe55ba492c37f0dc24f7c39b484786c60c3c1b8877b2be23ee442383329243243486448e58ef64b6a46ac93704660b8414dc29b11c9202e342866b17c11f4e27f90228f1b53347834747ab9a277a33dc00f27425854019452b801e4b02278c2e914a11336378926e853b09cc14e449b8076039453a44978dee48c223ec00f026656a217ac00f014a079c17a82fd0b5e50fc0db8dd508fa27fa235c0fb1db9093e3e587468027093caa7400f8026294c00782eb8af63c42132c7530eba529a09bc4ff24f5049637e92ea81a30d4c3e794c280cf1bec9a540138026268a032d1c122c6190c8e740638f7e0eba012c77122e500862d290008027294c1758a91001e0d4c00985510042584ca8595ed023e2b4c3c68ab72afe24c450e40219416003c1a98125002615c4569867b0aa200842cb8a7d0b4e25cc5358e5d09362ac2009c2eb004a004c03380631272003ca9480618ed64b4a012c00f2bde00841758a9100c2169c0128a6909d62b22030c00f06a604dc08f806100c605cc0f280210b2e0bac548806700ca24e42d888d480cb19ec0f2800f00ce019403180612b9247048b18f7320fe0e6413291af209e0cb429289da819b13fc7814021801e0d4c175849708d6034406680210b9a0c7c0c487710b1d004e5468012892f019c031893905d616c4548800f0ae20d4ca9487d30eea079496a8ad288d7003c1a98124880f1bcc36742eb85d60d4c00742eb8aee0baa092c00f00c60184103812486ef0f642fc8f451faa24ca175c00f00c6018410a8172851f169433940cf84ba41a205fc1770351015e1b48371051e47f2022c6f30f85003e0228349001e294a00ad1df2115003e4f98015017e015c17580cf019a019c031812f06460dec3b8876b001e15442ab854b1431003e3bd82db0f2e24341bb8613001e101c3338f9a880f245c443890d10e228c423582e905c228145328407138911ae48b8887121a21c4518898312fe262c4bc84078dfe44021bbc917110e24344388a31080e260c4bf899106ee25e2203c917110e24344388a3105d20b845028a9d138a0dde37e910085d727cc02b877b017e0b6c00a8a31019e03340478a910ac204bc191837b0ede441400786670d3a0bac4c88a971e022802175c77b146215843cb8917110e2434438859906760bac1708377137e280c37c910086ef1dec7808a0a85d71dec5188797122e221c486887112fe26544c587af06c61bdc7da910112f1003e3bd8a310f2e2434438800f00ce01940308197124a25fc4c8899506c60dc433591b71e2e3e14490904483cf029437f82ae817f26d44f9801515a60114033806300c21dec05f81e502ce082454885990ac24b543cb85b1121a24e445a846707a2495453e40bf8ef628c4097806300c205b42a88797122e221c05f838d06e2282a05fca3106c6282a00ac9f3002a015c175837712e6018403384070aa228c43bd836b017e0e4c440890f1dce1e5205fc5510ef6033c05f806700ca018c030830903ce1e543338197133626343388fdf1d9e26520f3c0cf017e0c2451881e703d60dac007806700ca018c48b8887071a0dd4235906913a64552235c06700c601841968ee520ee12fc405440794620dac3bd80cf017e019403192052072245c0f6888715220e342bb830922ae0cb483c437785d628c402b801513e6155c9028917110e0ddc548840706d6490a203d22f1462155c902890d116a2a442cc925507a2242c45e891306fe13fc3bd800f125a25ac8c784070cce11ac96a852b03de07a424b84eb12d249744aa44978db21cdc3828709099911ae03380630b62175482d440780ce0184234437780ae27cc2ab82eb002a15dc8c780cf019a0194031915720f20cb41c1919c85d700544d18a3105d22b3202bc9b515a500564da8ad313e600541bb80570ac2) (ReplayFast.packedGroup 6 0x437e33b835314c2001c333831f064a0d3420a90dd8262268a5d3ca61174e1a1465d503387b6360a589c5a10b3e2c4a7fec5a11ff929663c48a589dab31843428b949877298461d86851721382e5dc86851a0d340e3d69033156d33be5308d030d0a2eca33bc6771da9335666a86df1865338e3bc877b19dd328637586dd194131ee7058c7b19c5433601789daa18f1c0c9f84c7b98f635ec8288d3a9ed31e5c7b4890ca1734cec1544f878b3242c26d4cda90dbe318a5a9c24d1b9e2d4cb3f8c72803f007c21c84431f0d422e63c859b191d1a266a6859b1a7119de33b86891bd21a2c5f34d239a460d8c1b48c529a47319c1b28d228fd71dec3cb87eb20fd1a2633b86890d1e30aa844d5b9070935467278d9919fa324c8288d50a0ff41e44b54b5d8b42167c5ae50798eba144283bc5a10b322b92839c36d06d62e525bcc5a10b322de2834c5a5229d41962d09258830f294c0c390be8cef50cc33b505b86ce0d9456c50599b4e399464f8d5b20a309d44a9504f92a6369a81cc7cd20720ea2822c0070cce0d3421089a2a0730eac0ff897ea057056c0b083aaa04f1ebc3d68c50a04b0f943175023813a12d2806c36906c62e4c3458c529fd31ebc3d68d209b573fa434586791b55215e80686790ce2215c611500da01a39b436e8e0c9dbb1bec76e50118aae3882395c4692c62544439584b1018a029a806c6d90dc6382a6fcc5990b3e37e2738c7ad1ce140062cc94829fff1eb473d4bfb8cb619c42ab8bfa8cb7155c5ff45f1a04e1f043de9441123617d432d85f09ffb167c5704ecf97aa2f2c7678bcc9ff31bf41574ca38cf2328a7f6cfed1ff219c42b08c069ff315846054fed8d1619e42b08e489ceb19e473a4fe9985619c45e94fd58f5a309a7e8cfd10d1619e42cc8e489fa33f3c3388599180d3f3e2cc8c0a9f9b0d945ca4fbd9c4a1a2c9c54fb5ab122e9232dc93f0cb52e0e5788679170509ee2b4827a9f63170c2f84f698f5a23ccb4893ae9bdb15842ab8dec9e67574c9164f27a01a43340c791029e33393433c8c0e9e2f15842ab8d849e1f1584a004f098a6649e2773c10b06453b7600386670c6e0f944cd4ed98cce2a8276ad5db20553b3e3d689969d6f0da41b58b009d6b5334024846e9d5f318c1b28d1e9b3f367c33c8bd0969b3b645a68e9986ce0db46224e93842a50326aecca706ca357246dc8db18093a266eb8c190cf2397a6ebc66b17bf1a1461048db8cf238f2405cff910163fe446d8bde821b453c08685928673426438983390e9225426eac5990b3e2faa6e8c0c12a0135c602881b89a630dac5934d1582ba11b2569c3d124a9293600386670f9615dc526967d04022b4a660d27d193d31c61b48c4a96a32f643428da68cbf197c32e84d72bc92d361b58ed88cef19dc347868318312c8e23e81b894931f2c00386670dee3f445248a9c95a71c6c06c44198e32106432f4acd83c6036210bc21701b12ace5598ac98d0a19f46154ac38f5a3ee2150c6eb054104ae2d285f4802704cc095801314bd04760c2811c956f1eb47324ab39cd21a2c60c4aa38b3216845b74a9786d6408253ac3db25d1288e6f5820799b6081c54b967912f234cc5518b531bb21dec3e685a11446564455886d70dce49bc6e046198c323c0a511cdd9144615442ab8dc9042a2a7400e8dc107b62acc10a80d106a617144cf81db2171288e511836f01a1288e3bd8a23121a29d43c94aad8b7e1522511c871116a58e45598dc914462a946e04845908a4a3a54ec7cb15392a5e66d877b155a25e41298207049a34cc6ec8b531ae656442ab85a11b922acc8db887310f2243c43587bb152e4324af886db0cce377c11c8de50f120ce2559c17723112ab64bc82531522081c66d8aad16a635cc78c8dce955b336c54887cb0ef6094c1268d331bb22d4c6b985a11e2e2ac430a81e50dce37246e0856d153b16ac2fa4a758d0a2f9a4bcc20712f229d466d877b049a34cc6ec95911b9e16643cb890d153a31cc3e68be70d0a02cc1a78dc0953b0d949704a7592f2081c66d877b1bb22a743e68be70d0a25846e086f724dd275e24586cc92f3336c54882070ef609346998dd91ae60d8c4bc95911b9e48148268599121a0794858887125c21b9cb1c8c731b8205dc0dac0a50b5e06d24bcc5ad0f960d8c12694271bca1b6c4bc88e523861eec34287ed10f2211a4bcc59f26fe3702499c7d1243517be1139560899b1f3c4eb42079bd600341038979099a154469995910aae169449985ef1b9113361268dd919b637a45a9877b0dc257ea103c00d0b5213342a88a75040e04bc1a981b912ba05d253ac4cd1a6625e4499ccdb1ae656442ab8a971b9224348c4887114e913366998979155a37646f486e1049a336c3bd89610f264f946e0890d0b32373c3e784cd12663792556cd3312f22a446ec8de919b635cc3bd830f240a258448689171b8221c4443835d071a09cc16d82e529a631ca4bcc979154517be3e785bf0bdd25e64bc8d31001a2ab254ec55115392ab61b28c7106c635c46eb8aad040e04bca1f86b3003a551c8de4aad86c60d4c6b84979801a34cc1b189790aa235cc54e959092f30d943dc87b71bb2336c6f48c7311c61dec6e08793121a2374a0a897907a249746f24aa39a660d9c5a94a9d841e3ec254cceab12192a5e3ca877b19b52a5638e871f01b1)) (q (ReplayFast.packedGroup 6 0x1fb477188568fdb3f2c8ac8ca884f718e4093867714c2199c128897322b23f2c654827b0be22d743458fd51ffa3b3c3dd88790fda3ee45d58847177d2d765308677024e09444b985f104f6199c8ac8fcb2aba3ffc5ae8ca90f7642c443c8b848be3299c16b86670f120c7c19181590be12e162ab8cf11c663634645903d1a9125ce4b98b7d8d1619f460c4973824e25cc2d08b7c84f715dc3338353042a03445c2827b0c812e1603a82d725a519060b98641134d25ce09382510cee3ffc530866712e6106c2bb8d1492e72984093955d12e63b648584973824e45e21d0cb1b170a2c1c5a2903d1661094633b8a610cce2ebc53382d704a20c7c191815d2bcd09465308677175e299c16b92d304a10b5e00386670b6509460938677175e3ef4128868b1f96199c8ac8ca91e320b5c44089050f5a30245758bd512e62e7a16bca61121e3c6c9028baa84a319dc5d7866714ce29840038d9f0f12512452c904505ae094401694410a060e826cfca61024e3a4c7128677175e3f2c333915919523c647ff90b0975f3c6453082e70d1619f46028c13175e158484a42e79e32049c7fd877b0b6a1eb454f90b10b6a049c1738ec6953f158454dcd9f1c8116d60938e610d0a308a173c67714c2199c173841b0ae23452173c1271ff6478c60a8e41107a123c33b842d1c4a38ac902890d122a245c45a88d7110e287408f82e7281e368a2d9c34d082a268a173ca9b153e39040f685dd071e0e4c2da85b306ea0b9c05d51e3824e1a1436d8c2297032e04338868b15d138c6718867917fd477e28185bf242d405e3e78215202d29362b08a4c9bfb158472786dd1bf946762b08cfc96fb593c5be4f19824e19dc89b919d1e323f2c33e8aa2a373155c58a519d9e3219c42cc85a116e143062d0859f16b542563bd968091431b644504b8195da19e45c04d0994c234245da50118dba37c27fdca611a0a1a145da4ed98cb61a1476c4fb38d0a39a27bfc3db1cb93cde093965a9e3316642d08b7497f72fec33c93c89df3155c6764ed98aae38aa757c7790ef633b2749c7790ef633c2684c6791a112d9e6c4836b16cd367e3428c0a99d7106c904860121822962320c175021605ca20cc7710ed653dc70341278cee049c32084191d113186335885488331064093867714c2001c33394f3062a0d348338415013e268a424d1ad236242dc4248ffa96a317f40664a4d8aae33aa4f0c5612a71106633b8419024e199c17e91e3154219045a844198cee049c3338aa10c8210645528b508833049c33b84190c83001c528441994c2049c3338677149a3a2406b86f90832094432089e0949b049c33b800714a2049c37c8677000e199c63091e31b3e26342e18a4c98c3049c76c8b51a4662d441b58c6094a329443958e7182520c8a68ac34d0646345418f4d9f8f9648b2627ceaf06d20d8c6274d5d9ce231ec85843519f66597c1a8909499c7167c69c493b8b32364a1fcc5612021084e3bb8ce2824f084c33383f9233a1bd449d8127272e44ecaa8821314c246e418d8d5d0cf22e941b28bc892771f2c1278a5b245a136c49d93888e571dbc18a8317132a5042093d19d07f21bd41098677000e199c1f38f371df204763b7876713e6049c966872b08de054408e472b8ae205a439547a18b32167c6fb43f98cce19dc10987a10f9646741fc86f5049e4e243e58e93042a1f042f98f7f049d2cb66cf866b0d0a2f4a581cb2d16060d9c6274b2d86da0d945964b838ac239123d0c7a1042646e23d0c2130cee199c7448b831e32167477187a0a393318c58183691681318e1b5836d18c53da62b08cf88f432e0c7b4836d0f413da69cb8a6127f60c6c7b491c91ce1328681e8d5498f7328463d51c3a0b2341a8dcc5611e31236e2b088daa36f0db462b519d84263a228c7c503285616349e190b50a9945ce8f581db223350a419048dbaa5a236a881c3651a35084ea198212a1c3167c826cce91dab360c1b88d428e33167c66142138cee084c047871899bf16642cf8cde942f16646ce47198e32166450b4cefa66a0eac0f1854e8e33084c38c808f0ced33069318c6a987715846804c2f863e0c9409989a28eb311f419147198e3250cc617471998761c64a198758996b498caea8c6a8eb3554470191730eb21dec65a90b083bf078c0ef854c996b33041b291189877573c1094c2f8ac2285a5d3cba706d20d8c6174ba7996a0d946184719a31e19dc7e58719174e41341b28ed4974f0da41b190e08e33463c33b8fcb22e61d645a88719142d1d666778c3b174e524c1b2875922051c662b08718a31f1bdc10990df8f9a486a7d8c5a10b3e2d827a5c5a10b3e2ce2705c5a1161d084ea1982130b4248ca630ce0b24652d662d0859f16b1080e1018fb0842750cc1094a4986d60da458547198ef655448589205121a416451086db19591c462678710842748cc33b80070cce292463087cb14b615dc3a587c10e321c6ca0685eb04260362630d0df1c160db41b590730d0a3182681cf4b25323682524c2db1a06437c33b8b4d22e6463c2bb8a4916a2380c90e518fa1be2d34705517394c2212c3428b5122320dc45dc51558dbe3992826cbbb0d0a3472705ca6116a2285c0f6856122324134705511997921a146ad51039a0629843c88cef18761b7c68390b10d0a4b7a871d2f526a143865c986851899) (q (ReplayFast.packedGroup 6 0x1edc3c9890d11de3b3c05286ff1b0e13fc6d5522b8f5a1dec055922b245e35e436e8ac6a45f1eb436d8ac6a45702ac78b87b91b4e1dec3c9890d0f5a242c65192259f3635d26b7cd6f1acd485ea8a8d06a3c71dec3d692daa3bf1a8c77151cf8dba23926c4cf251b1108de2d28236973f2e7c02b8bc4a12f1b7c84b4955a08226ca2dac9a3063d08a634c89550b6a08a4a794b95979e2e545dd8365158d35466918d50a34311ac4964ceb8d3233aa825c2ad20960aba83fcd99240641fc5a2519d86c6258469f517192763faa730c7ad15be2f3c7308b949bf31b7c54b4d5d989e37e46ae4b9386c60da45c9516d8d4626ca8a5c9352c4e1d3288bc2612325431e37c80c305fa42a68b882a8a12b1dec90287ad12161b6c4b085091fa2239282dd05b0466258462d480b901606a283fc59d1f2d416e4b08bca962726e45894c678dbe1b6463350458fa226e2812c6d91f25404636f86dd18b532866508c969aa31eb40558c671aa21b7c563500d83f2473a7ffd2db2d021b7c6334ffb8db21b746bf4feb8156550c96d4fd186c60da46234fcd98b60d9468b4fb3861e14227c3c9612cce359a7c2cb8d262e249279bc6db1d9d3c66375859f07ae41fa195c4ff0ef60caa765c4fd1d953c06902890d116a1dec3d6968111ca49548084eeda4d61bf4318876f137d3b6636e8ce49da71b7c36e8c349d9f17ec97c8cfd87a21b02624d4691f2e0d8c624467799fa19da195c5fd1f4a100c324832b0a5926fea5a89be8c8b4b1c3224b0d86d60d8c5864e9386d60da45794e7598ba2cec6c28e618dbe59fa729d4e518a1202e0c6959a8407169410142078f22081a059c5610165198640586609c9303bc9b34e418eee3c02718c779229529ce3a98a72941700a450545bb898216ea6cfc0ed1b3d34c60768d309c1b0394776499b9c1a266a52cc6992891255634c8a588b8f16b44aa42798b8e09e2715c5a7222d383630290249b8f0cf48b64dab8b323faa42fc05928990386070885e914f168c4534ac78b322b1a4c2c4db130929ce3d88a729417006c505497d81d625f2277c1c309dd16ee0e185ba9b47169c8d04d9f897e4dda698c1c327fd34763798dc698db31b4ad24a2da4d628b2360c92d0d824f0268ac561215132f665e836d06ca2cba684c36715e532f66288367160922fe45f8d3119792c3e587836d18612cf67698b3c99fb31741b68b3a994717ec6514ced967a0d9c68d4cbd917e3462651c4ff2bf2539a645c7d318ca0d9469047d386d20d8c62843ff987e0ffc9e3896087ff184c3dc836906d62bf41ff87d2987f30fc59c836d18b530fe1b4836b15f5306e60d8c6506da2d0a60dc36906d62c125fdc961164b2c9468b836716712f565c08d2106ce2d0a5d8c3631a852ebe3c9890d0f721edca6d4b9d9b4e2e161b18d5a94cb1da45324b8186d60d8c5974b2586d60d8c5924b7d92c22d8221ad1e11f0a10d48ed4b3f8f121dbc59f89a296eb4af43a74b6fa57a57723f1c84b0dd2204a284c5fb25d214243f14b5d8ac6155c6e44b3f88421992598d4b90a062812595c5a116fd2c1e2cc8e52953f16647224a9b9d6228124cbc59919ed25ce172935f071919e68108b888cef408459d4671a0422cd2173d14d25b5098e48292db11be1d543bc877b0c4233b2055c67905ce02ac33383530249049e131919681570b9c05581270cee19c41b695cf170119de53086770cf2299c16b92d305cd18de82d8add06da2e4a173c6790156049c33b89970dfa001c33391591b5618dc1b583eb05ce2e02338c9730ce21a2c5ce49978156049c691868b201a3f345dd467996fa19e2450c8a116560db462648a186ca0d9c580411d823a2cac1b58d1c90af215c5988365160d215e1b3836d18a51fb65ba836b1b3109465b7836b1b2504761b18367167d02ae33b811d0ce21a2c3f6825114c202ac5d84847965616746a6460b8c1610541f085052cb9094612887ed96fa04722f8c56923bd09ee2cf8dec84a3298433b827b0157299c16b80ab29e609422daca590fb2512213dc11d0d16049c33b867104f602ac60d87ad0ef6215a13dc6d918363f2c45040ab823a1a2c33881270cee298413d80ab18410b9e9048a29132a28b2055c5ad041204bc0d993cd0cce2d742bb8fcb0be2456405581d92c3109ee08e868b0ce209ec610411d824e0b9c7fd8a61024e047417386771a12467467e8fcb19ca166c5c242e785ce047409385b50f5a45e43bd8a9b153e3e1a173c2e70ef619dc53087ed108e299c16b94f2908f047409388470f5a215e7e88fed21610b9e08e885705ce3cdc42bc11d04a21fb442387ad024e2e0408e88570b3a23cc486877b1fda1e5a08ec11d024e19dc53086670f222ebc4cb8e7308360d34a794997824e047453086770be2265a5d7c27b024e265e73a8c2a823b047433cc1271f6630aa08eca61024e557433b85770cce1fb45d7812f041216b40d993cd16ba07649ed811d1f964564055411d841219dc09380070cce38c442387ad132e19e41f3862f0df650fc08e4baf824e1fb413d8bfb1702211c3cb85a10f5a4b625d5c1e328792e1609386670fda45647ff90b1024e3ffc33b8a610cce1d543bd8e931a1a30fc65e90c728912d761f58133150519e65f886791c1925ce6518ba090af302c33c8e48908f049c61186791cd91fb609386770cce) (ReplayFast.packedGroup 6 0x49546a240cd833e1eb43bd80ab019a380c0fd913718ba0ffc96d41fb9c061eb43bd80ab03f6088c7f541fb825e0c8c1869094819b03340cf80ab03f644dc3d68487179a2392243c36b16fd07ee06691370ef6067c05587ad0db64b6c1b58b7c819b1dec0cf80ab0f2a243443887ad025e07ec24386890352566c4a9817703ca06cc2cb88e50dba1adc0668dee8d131eb434491cf1a71121e097877b01561e5448587ad0db64b6c208c323057f0c34284421fa7c6556481a82bf043d07ee0cf83630ef6356c097899303f60d8c0558795121a23bc3c892f9175e0f4451183230822467424389611a6d121e1b187b90f2a242c48687ad09d6328c69a4411862a1dbc3b587710b521be4833809f134624f4154898d090e104249ec273034240d406b8471127931760558e031d6e4b6a626c0492abd211e42386df25ea323c6268b0183da566a423c7ad11ca211c3d6905106e2323c8998b0098b305dc0d48d5a979b1b747044b4581561eb47d888e49683082454e4b3d8df615dc7e583e71fde48c4b1892b908cd2b7e7b88f790d763d32569c59f18fe414469f497189fe48ca47ac59f18ed19de074806c8a2b257491382ae84471a24828908a833f1dec4b88ad3167a088c3d680ab0f2a24340cf8c6716923a64810419f833e55b43bd87950dfa145433b86010c6a0f442d08e5d1b1a22fcb404677922623a46c38b448a2b1bf4935956d0ef61e5448588bd122623a448688b516762d0459b946109fe180459c86352af20f941e885151461067e3bd8795122623a448688b50f5a15dc56f8bcd18ce19dc47a8fcb0d323d2c75a92db0aae259c0cf900e91eb319c3d6902111ea41cc7928c62979b1bf492f85a11b562d166c68d8917992bde935950d063e0f8c1f589a295bf2cec5a28adf1506155c34c915915ee0c0c17191a684471dec5698b3d14b655b40558793121a25c411192f707a2364445a89fd1691088e3bd956d01561e4c48687ad169208dc1118c5d0dbe19da111c77b01561e4c48588bd122623a43d685a118b24f94111832b2391316605586df1b520cac62c4d87921a22d42d089fd1abb259c1e8811f1aa353145134a5b8dea1f2c2bb86a314a2296c6a89237291604aa6a8c6f50f9615dc3518a5b246e4a6caf195d324ce260447b4b3d9b4e36443bd80ab0f2a24342fd84ff1e06349a569cb3d23f625c43d6877b01561e4c4868913121623a445e8d5123162b4c73a8b4d25b61b7c6338af718b2397419583d125ee36a2569cad31b2130fe1e88a2c95a735444b8877b167a02ac8c591fb0f26243445a8c3f06461dbc5698a26987f462c8fd8793121a22d46c34b3d9aa225c43d6877b01561e54486891311d23c5c6ae8b3d1b1a39d437e8bcd24be362259ed18b0ef61e5448988e9121a22d43d68dab1ffe22d48c58dab11ea2cf47308f2523923f2c2758c3e9b5749ac6c383230ede0c5c9154d87823e259a6aed18b0ef602ac3d68a511aba35be5a692da9abb1a8c771901094a349ac5284d5192e21eb43bd80ab0f2a24348c58d5111e61b6c6d34d51917e369c8c58f170ef61e54486890b0f5a328a5a0cb3716760cac5a04c5f8f5a23ccb4890fa95072b7c5a28f25168125c64b885ad04121e44541812f295206cc0ec8a8b18be346ea9189b3030a266c37d83231f92345e1f289a298bf02ac3bd8971150604bc2d682090366076454587911366317c3d68ffb1b06167c96d45e18b5a26cc37e83230f86027c5188eed1f921dc42f083bf2b052a2e09785ad041206cc0dc85771a352a0e3bd80ab150655b43c9890d11ba081c5458da699831bdca034a8392e204bc2d6820903661dec05585770f2a243446e8a830be64b3c6d394e107a2162c2574a8381561dec3ca890b121a1eb4541859f1af23ecc68b4c5f92e216b41048c5f1aa204bc0dc81b303b225740b68d5d198135a637d8fc92cc935762d68a290646027c5168771062a26d4a8f85e12b0535462d682090aee04bc0dc81b303b2346e0b6922f009231147f74c5f98be34662ab8d9098bf1dec0558795121a242c3dc87ad1b4e328c6c84a83815623743bd8a830aae361cb3d8d7495072a0c3d68ca31b4d31162c585f2950748946c349719b3a25c476780ab0ef63c5c3d68791150616645639681188a317c4d98d8c98bf1b5c3c884ff246626cc6334c458ef61eb4563879113663fea541c9711d9e02ac3bd8f170f222a0c37d89b3188a02946d584ff1ad213b46c64c459aa213b4a6a4a8381561dec78b8ecf12e22a0c6b484e51ae92a0e3c9890d116a1e444d98d6f28c213b46bf49719d9e02ac3bd8f170f2624345418d8509fe25c46bb8fcb1b2a17f468d4971988a1eb44b84c4581561dec3c9890d116a1ee44b3811f245e2d468818c5e95073b3c055877b1e2e1e4c48687ad15063f2c68c8ac720821b7c6d48c5d16a2311268ccecf150641046604a839d9e02ac3bd87ad150604bc563922f20212a0e767877b1e2e04bc9178d19245e02ac3dc8793121a22d492a84ff07a202ac1918a83061a1a647d28d5ca45f49ac51483230ede48ae18a8995144d3b3e76780ab0ef63c5c3c9890d1b0a364c27f85fb1a373c0c68d4ecf81561dec3d6922b1d9e48bc6c38ac709fe1b5c94c9233814a36aa917c0ab245d3b3e0558f170f26242c48687ad0f723b3caa18ca31a3334641b28c5c9d9f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x94a360c77b0f26244c47487ad14a233ac5418ab11776347c792907e8b3705341fcc791079f04bc91786fd0b521f0c4d987d084f723cc563816d8b3e35da0a6c7ad0ef602ac0a68d0302da364c6bc859b2a864f920b6c77b0156416c909414d8ef602ac0a692f102da05340558da70ef62fea0a6c7ad0ef602ac0a6827b127635e436e93e484f7053436d80cd025e1eb43bd80ab27ca4be42cb83d1275601547c3414d8ef603340cf8da680ab15c4097959729e601543b8876b0ede0534518419f81561e4c48688dd0f6e04bc3c885fb0c420f44acb94f30ee21dac3b78baf12f215c40a680551462022404280bd01924e041534055813e01d402a414d8826152c2a283cf029a4e6a0b6c7ad0f264f944868c5f21e903363bd80ab033e1e54486891710e2221c066855102da09ec2d583f90d8222fc59e8b5c917f082409793cd0366076454596748d831bec88088be87f3067c066816d04f61dec0558795121a1eb41fc86c11282155c2858b651bf2321a285c7ad0db64ba428592da8d8302ac0cf80cd02da09ec1fc85ab0aa21dec3ca890b121a21c43d68209025e06cc54e817726c606a42eb836925b653cc18685091ab5175e2ab8c8c87f30fe436d868887f30afc3bd8795121a1eb41fc92db0aae2a5c28592e916c90fe61b5855716d90afe104896884f71dec0558795122e221c48988e9121a21c43d6827b057e39e41b486df207a4e2c47292e50bae155c6a2427ba3320fe43bd91990bf61b6c97483d10f2a243447787ad0d822a5c68a416d819a05b413d86df0dba155c63a427b833e03340b6855104f619c45a2894186d60da42ab8afc84f705b4066819f01561eb473c8f0f06d209ec4724671841216b409793cd189a06ca1fcce792a624e2a0b6c0cd0ef6067c0558795121a1eb40b683f90aae19c41b59691152e1b646f84671819a158c2ab816d0aa21dec0558795122623a415f867107f21bf43c88b6912822b8c36c925f1e4a2d9c5a24671841204bc9d493cd245e0764b3a43f98ef602ac3ca891311d208dc15fc6fd0f22370c528925f1c4a4e2c79283f882db03343bd819f01561e5448688dd0ce220f40b68b4506d6155c15f8b5482db05b4066877b033e02ac3ca890d10e204bc9d48177035222fe2ab8d4a8d13155c7174671846e05b215fd67b16c905b6066827b019a1dec0cf80ab0f2a243446e87ad23321b6c2fd92db06c629fc8c240cd857e1ed43dc80cd02da1dec0cf80ab0f2a24343d685a11616414433842bf819a05b43bd819f01561e5448688b510e21eb45a688e50dbe2df462b8c8d0447202c4b340cd82da1dec0cf80ab0f2a245c443890d10e2088c37e9101019a0afc2d08b34857f1dec0558795121a21c437e8917110e440445a890f0f5a0ffc6a49025164d033611b80cc844705b43bd80ab0f2a243411185a116da13fc5bf85fb1e062cd2111c16d019a067c0558223154a0afc36d86d91cd10afe3bd8795121624343d692db152e2db4651811c844705b4066877b033e02ac3ca890d12161eb411b883d25b60dac08e87ad194625845aa416d819a52a40b6832b019a0824097816d198250fc0cf80ab26c6088c344905884471dec3ca890b121a1eb462492db1946550a0b6c19f0ef602ac3ca890d10e20334104812f0b5a06cc0bb81a903b24f34a548917110e1eb43c88223151626cc4ae816d0bc232a415f87b928122b4c17490e107190afe3bd8795121a22d462492db1fa25184a6a4223833e1dec0558795121a21c40668209025e16b40d981770352242c3d68223057e338a111c19f0ef602ac3ca890d10e20334104812f0b5a06cc0bb81a9117e1eb411192da917f1b6c36e8d38844702ac5ce8961176103363bd819f01561e544868871019a088c45f8971169a2914b4790510352566c0c8859915fd29163bd8795121a1eb496d86df16fa317436f8c85148a312a62ec1ed2b36315a5bec6df15ea2bf4522c4ff090d25c637d877b0f2a245c443890d116a21c4880968f07fe352a45fc8bf12e22a8c83b85a10b3254c457f49718ef602ac3d689711d6e550496d49718ef61e54485890d0f5a1b6c51088e506d6328c57e48bf81561bfc45f877b0f2a245c443890d10e224f6880968e917f1dec0558795121a1eb445f811d25b624f46a38b651602387a49ec4ff1ab6121e3bd8486917f1dec3ca890b121a1eb436d88e5194622fa111c0cd0b5e04bc9d5822306571beca79876f062e0c5431a83e507da00ca111c32b0156067c0668223238602ac344c77b0f2a242c3d682bf857e53ca195c0ab033e0334111877b0f5a0cac96d86db23850cae3bd80ab0f2a242c48687ad0f6e550c6518c48844704bc3bd8795121a23bca1f8f37014a0794acd82231ff20bd48d042238dfe35344b88d46819b067c3d6877b01560334111913706562d3434492da865744dc3bd80ab0f2a245c443890b117a244c474890d116a21c43d686fd220224f496d96810dba34d469f8a51286634a41958d3a927b22fc1ffcd5d24a9088e0cf80ab0f5a088c1ff86890d6f44ec47246898ef602ac3ca890d0dbe1b7463a8c4709fe121e4a986b71e050ffe11195d7033d088e09780cd0ef6067c0558795122e221c48688710f2248bc37e832322021dbc31a83d11366088c1ff8a45200234bc2738d3687ff02ac78042238f2a243445a87b91a5e) (ReplayFast.packedGroup 6 0x154114c12f1285053602a80cd021212e4055814d04a61dec3ca890b0dfe1404243837d0b5615b4489890d0f5a2a5c96d8123232a08a497485090a16028c287830d1f0a410c0948b308a031dec3ca8917110e243443887ad127a121c47286db0db23b147638d590ac22c02243c36b06c62cd2129c6d922f1048e3d68a9716fd025e0918096829b01543bd84b901561fb2084c4b901560154066851b04a605345a6819f07aa1eac9f68c970ef61e544858867121a1eb42b08ac703da042457a43dd83da47421eac77b0f2a243443887ad0dbe40f4b4788e4829b0154522814c821321c41b881a92b3606f4084425380aa053437b877b097202ac3ca8917110e243445a88710f222554528894324d604c40949101145a0f944d1831f02c2056454e821f9a565a3c4bc410990e21dec18781a9090e0ccc08492fa829b12e402a80cd0f5a1dec0558253029a067c5a6821f25b61b6c36f892f108d087e3bd879512161eb45518fb32d1d05361298a75025e033402a814d0b5e12e4129877b01561e5448688710f5a087caa18ac71515087e37b877b0f2a242c433890d11de23743d685fb25d2402c1e883dd07aa0c8c18684af00ba1424481847125b628842808363043d2a2e6a6903d191d29d636d954084a70154066819f0156033402a84b914ea094c3db86db10964fb45bf81ed1c89094e3bd8795121a21c448b88870dee24f43d688e5023a4ba4b3383d104a529d63bd87ed8f2a243443885af014a1b040978c59036d12e625c87ed14ea319c5a687ad0ef602ac96d8a838b422d2253ac0ab0ef6033402a84b90fda067c8c58b4d0f5a4b6c36f8c6a8fdb1fb402a8a458b5e0cae09793ab06551fb625c87ed169a340c3d6877b01561e5496d890b1b4e1684284830f16411fb606681fb0972340c3d6877b01561fb45ca953118d51fb668191708973033402a80ab0f221fb425c926b128604c4094899b145a0f944d1831f07ce05640b08a45153a16ac59886b0948b1dec3c8918b2b2a264e3c9890d116a25e24a1c6ff0646250c3b7930a92f3047c0988129187e14624a1d26b064628c43b7957892834ef488c44b9819a015425c80ab1b4e1dec1149667040e09e405180850dfe462480e94f1146112e602a84b90f22411225cc0cd00aa1fb40558da70ef61e5448692e92cce0f443d6918b0db623cc129c8ef0dfe169c4dc94b91c56094c2b884b9095e028c2388a31134640d418f827302ba4d243a2846e8fdb04bc17a8791057e4112360d02f25d108a697483d1271d067e2b69180829b15b45a04055819a01540a681fb033e3ec465487ad0ef602ac6b741fb8ada16fcaa9419f80aa03342b682510f9615b4ab4414d819a053402a856d0f221b04128414d8ef605340558795121a23743d681fb107a08a47d888e506d6067a114c0550ef605340558795121a237409793a912821fb411449418ef61e54486887102ee06a46a147edacf62e720fdc23700a9067e0fd8b60811f023c4d9414d819a01540a687910d823d2c0cf87ad0156250447246c1a4d61bf42b68209145204bc11b8eed29e64f3491786b10ee2027c7e48a9b0b7e3f5a0a6c19f01561b040a68f4a8d8343fc8f1419f833e1ade5a483671a4d166e06080a884a316942df918e83f759ec08e419f819a015410494a9025e4f3404f814d145228c451683bf276d053606680550ef6053410396671b4d05362df956680ab067c02a877b015607ec0a68795121a21c42b0822918ee40f48c2414d833e02ac02a81fb0ef605320fdc56116a20d8c638419f80aa1eb4055819f03f644dc47286db0db21b746fe85611bee29442b18dbc83f7067c02a80cd0ef602ac0fd836b0f2a243448988dd11d215845ab85632cf62d3c1288ae514a233ac3f68f2516e107ee3c8877b2b2a1e54486891311ba23a42b08d772cf62f3c4a18a5119d61fb47928d94833f01543bd80ab025e067c3ca890d122e21c444381fb0b361bf491791011a55166e3bd85610a1608a46fb41fb833e04bc02a836303f648bc69541fb833e0d8c3bd80ab0f2a243446e81fb1a6e59ec6a641fb8ac201520cfc055025e1e44aca922f12861dec055856114ea35da0a6c7ad0f2a24342b0959f04f501563d6877b015601540a68b4d226e4e5c9f2414d80aa053406687ad015607ec2cd86b70156053402a80cd03f6166c11492051216219c28d86df280232a46238b97061e45d40cf8c7b1f06389a2cdc79106c60da47e88b93189613ac3608d22833f481448688710dbe311c1b881a92b3653bc81b4055829a481448b8887121a21c43d6877b015601540cf86fd220244dc2cd93e50dba481448688710dfa245c4b8c887127744046a1459b86d62ca459284eb2406294449d419f80aa1eb43bd80ab033e44dc9f286db1799067e02a877b01562fec08e40558f220f3c05580cd033e08a4097877b132638243d680ab0db64be456383d100aa21320cfc0cd029a1dec0cf8b8484531eb436e859f11c905363d6877b0156166c808814d25e22d349f2414d8b3640443d6877b01561e4c486827b01561dec2cd87ad019a40440a68b950f26244c47487911f9a1b046918f25189e08a427394d48d8326cc37a857104521a8c62782411ece45fa2cdc59b25e21eb43bd80ab0d824f944a0c6dd1b051b062cd92f1029a02ac06687b70d822c94676893b89ca)) (q (ReplayFast.packedGroup 6 0x17402a877b015603343ca890d10e243042cb8209025e042405f81b28213167c69e40cd8b3e35f2010c10900aa1dec05580cd0f2a245c44381910042306c65689731cf5008602b802100ba16ac195419180ae00843bd80cd01561e5448b888700ba042402a8a45033e2cf4ab281911712088c9af8f5084471dec0558795121a22d44388bc504462ff20c8c77b01561e5448688b510e22c146288223191100863bd80ab0f2a243c08480550322306c0108ca9120a1ebc6b0402180ba1f2c010805683231dec06680ab0f2a243445a887100ba015c08480550f2208242d6812f03f606cc33881770aa215dc0d489b3195206441b49469049a3c6469e419198fa3224a308c6e80bb015402e8191044316642d08b728323042402a805d18361dec05580cd0f2a243448b8871110e064447282211a9e32441b8823b23f908863bd80ab0f2a245c44382210ac22e240f692e52b362f12110cc5107ba2c120c8c77b01561e5448b88870f5e409c5978d4f03da4b945e2405d80aa015c02e8a450741017608480551916015c0c88a450ef602ac3ca8917110e242c433890d10e255444728e5328020c3c1b881a923fa57c402e838f071a1f5c159822103de0a4c42884dd18f9064608480551916015c3bd80ab18ca3fa496d8a45149d015e08480550ef602ac0668795121a245c438888700ae306c0c88b7b193216846ab837123fa3aac11dc29307190646084805500ae0f540c885a10475064602a810900ae306c3bd80ab0f2a243447283ff2939015e02b877b019a02ac3ca890d10e2015410485ad025e06cc0bb81a91aae03343bd80ab0f2a2434438812f00ae08242d681b302ee06a49e6808d10b2042402a83f880af1dec06680ab0f2a245c443810900aa0cec02b8b7b193238fc0f692e51825015e60d877b01561e5448b88871216219c48688710a0212e4284830f06e206a48fe95f1071e0ccc3eb8191020a2c140bf80571ea2209492788448a132cbc2ce8d4e8a0302ac37490e3192231440f692228973306c3bd80ab0f2a245c443890d10e2527496d902704662e7a1eac6e919590cee3bd80cd01561e5448b8887121a21c40848055025e1f4c19d8d57156e32641b881a923fa51ac1c681770526079496d859703650cee0848055019a1f4c097877b01561e5448b8887121a21c419d85af07aa1ed43d984b90b32353c1b881a926e251aa25cc0ab158e32421eac055021203343e9877b09721ec41ea44b981561e54486949d25b60ffe3d7902704662f121fccc51299e2f121eac77b01561e544868a2119590cee3e9877b01561e5448688dd1c060cec96d83a18b3e16646fd433b8eb61ebc1d08d3c82f71e54486890f11ba384a091ca7325b5042602a877b0156042409186ff02f6250c08f8129026228b41e883e706761e54486891710e222d44439101165e34b42d085630a310cee0558b431ada16842b1899282f7042411d85a100aa399402a8109019a02ac5c0955111ca45dc73d812302f6015408480cd2aa22e040cf8e371ac2155c30a423b80aa2e220bdc109051a01540668b81067616843bd80ab0f2a245c443890b10ce243445a887107aa353c1878371035247f4af88333071e1f5c0bd827d031a214c4b3823a87ab02ac0f6935f27d90cee5c0877b01561e544858867121a21c45bd8b73165e15842cc87af061e0dc40d491fd2be2185419987d7020a09f443e8138824701543bd80ab02461e54486891710e2221c19d86fd220234f402a81090ef6048c0558795121a0cec43886fd122e221c8808b2f21820f5437183f9046e357a1fccd4f1abe29442728d2c87ab02ac1b5955111c90cee19d80551c2d0cee5f780551c2e048c055805502121dec3ca890d121e0cec1b590c111ca1d6c46e8a7f1cc90e8653f8d568677430446e8b5b16f61b9c1ed8b811c25087e3d788e48247042402a8b431afa168c091821f0676362c2b6825086771dec055827b8aae094e84e83fe843f048c0848055168635f42d1877b0156365c2b08793121a22d44bc83231fd22f543b7831504f6289c3718db1218e414c8334123821201545a18d7d0b4636843738b430ef602ac0918794829b237445a86210ebe145a091c90d1d563482084c0550ef602ac0668795121a245c4388887025e04242d780a5036e05dc0d481230f6e29aa091c943287e082448680ab1aae353c2b08599205e5052084c10900aa03343bd80ab0f2a24340978871275205dc0d48d6082130fe402a8e1700aa03343bd80ab0f2a243446e890f024638fc37383db0b3e0422091c055024505262ab83fe82471dec055833b1cc9042671f8e1306c6353a066cdb500ab1dec05587ad019a12e43ca890d122e221c0a48055024615b408486d9152e2c2c29781e50b7e17b2084c4b90212052402a877b01561e5448687ad171a378454b412380aa0524084877b097202ac3ca8917110e243443887ad169a0f5409186d9152e2b1c57f4123969a0e8462983dd1925015602a8a45029204243bd84b901561e54485890d0f5a4d8c0a68a97149223940918fb31669053606681fb09721dec0558795121a04240a4936310e21eb4aeb8ac719410526084877b097202ac3ca8917110e243445a887100aa03343c886ff029a094c4a1926b026204a4880899b145a0f941f389a3063e1ac40b081490f122ab410f4253829a) (q (ReplayFast.packedGroup 6 0x184903423b86a607e4356823b0f920d4c1d78093064a543437e805d05f204c4403862b07e250741df860c84c754ec768425381ae4b0a128c1e30fbe4ec211dc15b0649088ea4b822a83d73d4c806419f8b4251bc93d4121824237142a98dca83230d4c10a864101a1048679085551c45033693687c906a60334a519235240e15e43b5832102b6057c0a5902b075e0b2c73d8de50242049418280c51ba210a4ada89ec82430d4c06694a302421a34334412186a6033491a8579294649b409040cd9e2203346f24121844213b47118e4706ee38fa066c1210cce15e473d8221019a067c0c840cd8f9249bc066419fa4da1f042768e231c7e0f647a280cd11722594470898719210486af78de506a60c9434b87c906a6056c1d7893502be49b40908d0d1c6639b4611824108063ce48af84452ab64572090c579024206462768c0882431f24815835302b60ebc1658697126a15e49368e3709da139c7238cfb1bf6100c120805d22be0c14062842882132bac1b38bc4812f38fc6a787af012d033627684e71bf502fe6b083671711025e48388e107b218843af949e81270ebc78f83aa811f23c435e87050c89015e2d087ad0db2298c9f2405587b635da021c7790ab64f92010c0430042343a021c0210086048404b40438042023c02b80550f5a02ac0908093008602fc066938d021102fe3d6879124d6250c02e811f025204c418e80bf133628b408486b107a21b64502819f1d95010e021809300aa1bec0908021011e1eb40558fcb07ce4fec91881eb019a06420f5c943014604a4516419f8ac6335a049c19f0042023c04981210f5a02ac05f8108833f008404780930242015c02a87ad0156067c06692db2aba4fec6678c4314b21c0c3f4419f8042023c049812100ae01543d680ab19d64fec1114121808607ec02b41099f2e158c66d408f8f22010c02a8057011e15b40cf825080af0424010809700ad042602b859700aa010c3c88209025e22fc0d994a90aee346c02b859f0156165c02a8043117e15441048577025e06e43cc8917110e244c1bf890d10b21e44a5485e1031604242e780210e3230d40908ce48213015c02a8043004202ac3c887cb14b604244d98e0b0b4246e456d8af30f32245c44391951ea104264d98b1280af07ac02a80430f5a00840558057019a04249c682e6821302ac010804300aa07ac02b8a5b0476042436f8cd515e630dc2b18e5d0ef213fc3c983d112164bdc24b90d9117a30f495c923908064a144a48a770b62059c7c44109819a1eb4129810919a1094e0668ac2847703343d68ed31f72331458a8cdd19a2158c8cd40578f5a08ec02b8943229a04a409880bf0f2a28b496d890d07a21b6445a8b1b13fa33c202bc6fd0f5a024c02b8253162a33741b5919b25b6158c109925f2c75094e3bc827a80af4f1c02b423b8f9608ec2d5894300ba0564980423ba866084c3d68795121a22d411186dd02923372111c0bf25b5015e02b8253198907ae02a80430f5a00840558791041216b409788bf037252a42a88577136617849c68ba71f2d04863dc93eb05ca4504297838d0e121c1c07681c113e24d6a084c5631f2d024e36c8ed880ab00840218055012607ec04b40938042015404980978b422c7a049c0211a0e0154055812f0f5a45343ca84111215015e2ab8cc480ab00840558055012e015c68380430ada123c2e787ad004202ac36d9515213e23cc48392db07a221fc42d88ed27c6024c58f8ccf13e24fec7748cdb17721194119869d1886557437f81ea8127082415f812f0126310c5dc9527199d015e05580210086015c04bc097199e0d8c65f40558042015468387ad01561b6c173405580aa010c0108057817e0afc5d340558f5a0084055805700aa3e5c96d82631df21de41ed8cdc80ab008411d8021015645343ca92e9121a237402a836307b632da04bd2171a0e0f6c6744055acf6330a021c0970086165c02a80210656419204bc021187602ac01080550086025c4cb85991872425c5d6409798761e6448688ef11ba1ed483289970bf633f4a70405d928649aca86831f0262345a021c05500421eb4055879100ba025c5d380430aca3f2c7b4877725b61b7c0844043804202ac02a805d012e2e9c24787ad0f323e5c486890b122a245c36f86d9105a22d445e88d7110e30c44d489ab187229145798b9103da17741c9838f0b6213040e780ef05ba236405d87fd0242010c61b81772909025e3c88943023e04a40988a2d07a20f9c2b28edb0f31017611180210f5a02ac04b92a50db601720f5c92505d23e543848707072607ac4de91f0812f088c01087ad01560cea021c1ed0086025c0d1412192ce4954090842f0fba14b219dcf970db6341a111c055004202ac5d38223017e1bfc91987570d8208ee6648363197506469c692da80ab008466f8055004230ea02ac0ab004201540c887ad0f223e5c3cc86d90dba3b4c4868ce5116a25e419190d70ede431c8338a27079e414a111ccc706c632e20c8c021017e01540108791079e2e9a02ac02119be0152084c561187103367498b0e817f2c34667405580aa02ac01080570f5a017202ac0ab004201541b18cb9197602cc65b405599860154664405d98763e5a02bc6db0dba338202ac0b3198d008602a802100ae1dec0558795121a1ecc3da87b90cf1015e02b8a450042) (ReplayFast.packedGroup 6 0x1f241d7412ba3da113c7c5405780ae54ac7978261223d015e8ab8ddd2221010e1a981a100860d4c02b80bf025257bc18f876b054a04ac0b5c21106a60c7c18a80bf026257bcb3c89db0ede53b43b582a50ee20c1c330834d083e40e4b0089f91c0d04ae3b794ed14461dc452083ff0afa2a9400e801f247241a2066d0fd218640247fa8f8e817f0d4c3e683210ed60a9406681ff042a15f405f40cd86a605ac1d5404386a60684333835300ae1f3406695ef063e0c943b8876b023e04c402184cd075e0ea46e1857d042258047cc95c921a2029c7f08ba317322b645cd87790b3a57d2021c35300ae57bcb3c832502620c7c18a89db062e033433382fb0e861cfc96e93f7024204ac0b9819103fe0e640e880431b8625fc0cf8eb1083e506c357419f92920efc6ed412b80ae1d0c9fb80cd0b4a15f205fd283017d010e0a2824d042a0e640ad8dc30c2e0cfc8938cd918662c446698cd119aa0db40214121934e4b5a084c0df253d03361a980570f9a1a6c35095ef063e0c9478887710ed60c5c18a96790262056c815814b2c1e00cc52083af1f3247ac17f873f014e04240668de50256098a066c109019a31cc5f38121025738ac00e4121824229f4543825d224a435485091431fb212745574121a2123f9414a91488213094c21440cdacd2098c1df94b1225244fc0768adf260a10ec3f891c7217646fc1e9905f27ad02a68d89081065a459204bcde30649015e1a981a1012e015c1a980a9019a042411081212bde4b4ca0783ff0ede0c5408f8131036204ac18382dd1ba63ac4319412b80ae32f4af7940f023e199c3598411195255440958b871c6a13fc0cf412ba6da4f92084c7cf042a04aa05fd5d102e102a61a9809700ae3c44af7819101521acc6e985e881534b4c18a876b0ee20d4ca8686fd051202a49d28464812f154402b83532bde4b4ca078315023e04c4084809703623ac405f82dd8ed6481c1a6825504be30945758bb317fa02ac3bd95f6817f4b4ca0781312bde025c0d881091d621dac066857d0d621f3c16e40978212015c05f80971bc902fe969876f224202fa04bd2d3062a1dbc3b58097073618b42be8289286104261a98109281e056caf780cd0afa1f3c0494109a5a61dbc02b8a27017e025c6f240bfa81e056c96983150ed60d4caf7855100ae481c1d2832b218220f496e825f184a3f5408485e712d5025e33386b300ae15e42a88e7b012e1b842768e3e812f088427680bf012d0e969a2857c819b015c06642dd86a604a40ad902b075e0b2c1c283f905ba031c1cf439b944e1bf49ec8289ab7a0144255935d2d064e9c06190a883d7195475d405780ae019e1a981a080af019c1a98325023e0c7c18a93a303d602ac3c8830706564b7412f85e90322154414481250822015a144c1eb0f2202ac1a993a3064a019c1838289040d0c1e10a815b060d0a261a9832502620c7c18a93a301561e441c3832b25ba0a2412f85e9003a5a0c2f380d121fa40247c791eb1fea430a195c353099a4dd42be864085130d4c18f93a301561e442f487cf01a24d2c90685ab05960e6c0629447083210a414d4067892e07ac3c88067042a370cb218353064a047c9d180ab082244dc1448a4728360f448a68edb0f250a26033821503d61e44b218411226e1ac46e18353064a056c1088131063e0c543b7876b0ee24e8c05587ad074a4b741958289270e32a4332914d24724f948a283d52afa18da24bc353063e019c1cc81eb0f2208546e1832502b60844b2181310ede1dac3b893a301561ac4129841115963fe40d88ca913f2453411584b91d623d8a208c353064a04c418f831527461042033c353063e0c9409893a303d6590c27484cd0f9e1dbc033832b0125015e05586371ffa125c5da805715b513a61a993a30f2215f432083a707561ef423244b98f262d4c48643ff8c820ffc1d344978ef632a405587ad0c6e4f920f5c38703d506869d183250096055c03c80c3018203e41c2937481530c94098805d1ff20aa405480c3034111961928131063e0c549d188f707fe030402e80a92b7910466b4805d07ca06c44ed43ff82e64cd447b43f985b242220b5c3211b8e05aa1eec39901250f567aa8fa90d763e721e7c0e503ed007e00f8720878f014c19243a19f423d6435d8fae86ef1c049a684b0853756d414d426384c629da19dc44d086e3dba14dcf770876471211dc233053507ae11d827b06ee37ac13d83cf06a61f3c266827b06760e840f580670c022d7c5c78e3b064a047c098832b078d0e861d083cf8aaa38ea1bbc23b04f637ac11d833b0aa209ec1bb83a10c022e3c2a8827b06a613343e78325023e04c40338b5f06560f1c2738df286575a0c1a9950d0dfa0caca0e917d05590f1e27f86d90f5a3af493d43a1971e16841d0902d1cd50e8627f8e3a86ef0d4c26682150b9e3d4c0fc90f306ee019c1d083250262057c0a596831ef2421480280e5037e4c8c8f443a18d1a1ac48ea437789d21aa48ea433b84f639fa195c3532a1a1bf402e82f92a3e0fc41df935d283a183213dc3530f9e15e4786423b847637ac72c84ed1cfd09462728e1884773c44af787c906a609ec11d82532ca609441a991730f061f24a0781290262056c1d7943d018e0e7c16e923908460c161e3859485bb487c115406186a6018213dd02b064908ee1a9823b00c3)))) (q (q (ReplayFast.packedGroup 6 0x154c0a042239c56169c857803283bf158472b414f891641a20a0ce7d1c3a20fc73541218c1e067c91f8728817f120c9c840ad8f5e356a033c0670dca1b8c3708c7880cf019c64d86eb1c09019e37386e918fd018e5858cb1193e4a1c62b40438dea18d200bc067002d007e4ae8325055e012c9144017ab9e005c10a801f002e0d4c021856d0281007e00b8353099a005c10a801f05f606c417f82f7002e1f3c1a98043075615b40b985c52731007e00b87cf06a60c9418f8063241a007c1d78acb055e1bcc090401f802e1f3c031920d06a60c7c021856b05e6007c056950d24d615b416881df051102b61a986b3001a0074169933680c70d4c00b84cd06a6005c3e783dd003f034400bc04324da57bc0568353003e005c3e686f700c60c1c1d783a903aa02fc80a814f04460cbc3a642238f9a1d420a7c0f3096104ae3368ebd166502fe05680170f9a0d4c03183a90dee0ebc0ea83850e361d32031c353064a005c1a982fb003e02b49a782fb03621bdc18f82d11d45005e00f80ad06a6005c11183250d62405405f8353063e1dbc168862f0262288c095814f02b6018a111c0ad002e02fc1a98223064902fe04480850362433c05f401786a60c94056801f002e088c1154017802e021404581b1096249ac983422b8d6240541a98043063e0b4c3b78317062a0b444cd813113b6003414a841d0962439c9c89221184e463422283a08447007c021842106a6437418f401f803e02b4015c353064a0c7c0988e2b1345007e00b802b036259e493586b307ea007a0a7c4af09621ef437f86f106ee4b2205fc1b10dfe42aa056d5ef008649b411580bf015a1ac41a9831f05a641d43b782a7024a18cc12683c71d620a6a05fc353064a0b541a98043063e053ca2080bf2bb9053e0218353063e0b54098814f084257744d1950d0361053e115804306a602b43c482d5063e1dc416481312d060c5430095870cca088c0a795dd0c5a26d401582f105f256f454a813f0b96153a178c2cd277257649bd414f82620c7c18a87710f121804ac3941b2a1a1ef40a783aa85ab08ac05683530d660a9c169c31f04be0c5496e422b86a608ac192424da26e09345f28bdd0ac20cb2115c0ad045604c4358835300860c7c83a87710ed61dbc4d1960f04960a9c31992eb077a1ef411183ae854f0b4c511422b815a0d4c098831f062a08ac4ed8089010a0a9c0d8422b863e0c543b78771026204a40218789084202fc3598223074e08ac0a782d91ff2166c1c2422382b605142a5414f8f12591406694970446052c2a240bf88420d32056c04324da57bc3e68353008602fc05683ab029e135c192814502b6094eb0d831e829f02fc3e68353015a0eac02185c904a60c843b8876b029d094e0a2815b0a9902b605f80d5015a0bdc14440bf815a0d4c17d81b1207202fc05682f705fe0bec0d880d90086078c0ed96990a060f14129924d2c8902fe056835300861f3417d82f703620bfc06c85032d2a02fa168c3c71d61094e85a9099202902fe99a8cef1322153a056d5ef0f9a0d4c1d783a903aa0e1416c874d0dea00741a987cd075e0ea412981d5070a0b6416882d522e60c943e6874d0dea288c10890d1015a1bb43e0872d070e056c0a28949216a4d0c5118949216a0d447e1833501d23d8c05f82f0866b0cd4ae483d5184d0cd619a8c6c817f0d4405f826108823db2178c0bf056a0bc43f0844d08823bac7c684c1101d0d461a8844d08823d7a1a8d1131ec90ce6191876f22410b2616494f683a30744542432b8c9a210a095c32b089604aa19ac4411e9e3d7c1488eb2865b2f945f08bdb17c618dc83842238f12088c2a7432b825611042268f8e860f1bdc3a889570e990b7601783f485a70b4c27284ed17e10b4e60584e717d50a561038be48087573c0214289abde0e12095c12b088611147d3427b9bce36fc2758dcc84ef1c4c84885ef2131098e389894a84431bd490c41d184ee09741a84191844e194c19a416b84423ce2090ca47075e2b2c7cc82a6819b3c1c4da9368817f11342208f3c8087019c02140a7a1320cd4357404382421f3402186ed070e0d4c0c880bf026257bc0b592d300c2246c55083ff075e0eac3b8876b0ede0c54b3c91730afa0bfc96e83392106276c98880a704be19841df85e7019906461a9804302421bb4af792d3281e1dbc18b8315026259e44ed8191042207fc50189d683231f343768a41075e1cfcaec819e824357bc021838706a64b4ca07831502620644090891b001a0c1c19592dd04be17a498880d1003a5a0c2f39173019904860c8940f02624b4c18a831700861acc35896870dde3c1c4da89df23ea1c74090821103fe0362090c04325a61dc40c886b306a60c54a078131062e3c1c4da95ef03a205cc090810c83a3010c0c886b325a61dc418a940f02620c5c78389b520d215f20c8d40f02624b4c18a83170ed61dc41a980430f92481c788902b22e606443568f07136a277c9ac85948323503c78887c92056056c0c882cb06a64b4c3b59207062a1dbc02181d12472194436686d50de60a120e8d40f1e221f24815815b03220b2c96983152bde51441a9917304f61dac09883170ede1dc402186650e3a4ec41c28093018e00cc0e88594844310ec8af41d18de63ae4241968483430b4c142419f8d9e1b44045852a803f007c511419186aa) (ReplayFast.packedGroup 6 0x1ebc59a8c570946350a0aec17902ba4b4caa88b4d06a200841328b5f046230b20aed2d3064605e4109815d0a160a3cac58e3916be32745a6834482bb0c7c057837d169a0b24179914d0f1e2dd408f816102ba0cbc147846f226e199c96d85090aaa0a62109cb4d042505e6969878f06460df40bc80212b16180486b813108d905e63c783230c063c1c3b98b6f063e3a84783891b08be1bbc301815902f245ac2f985c10b350d16297834505c21572197c78f0cfe288c33086af065e47848ed816908624792164c84b05920f6c82642c990961f8c42a82591f623e42109c21316be0f52109c0671ce61aac1be914d0f2a24341098e9d1f6223ca109c84b102609647d882c90466155c1094601860607e424b8f53233d166e2c38f3489631a8ca1a44978b364dca118ce03120e238411884b1194911b64f98a5e881f02f40648309081d10760ab846c854f1bec300863084cb32047078e1517e6360446a8d408427084c1328497054e1ebc7d1841c8c1f08f479f825b1ec1157690e855c8bdf183c7a885ee8c1f2bec57e946115f1166e9718db725c6166a306c129026200ca300cf410d61140637285008bf71afc80545ef966e2ceca308b388bd33f2c21a83e51ad1125e60a849717e10996a0482648acb15945e845e186c621ba2b2cbcb01662f3a109c2130aca3052092caf70d6204922e2c77b061e53222d9cfbf06ca34222cdc2e318d115b61b1836b15b9159637191828abb36946cd8d811b1e13fc2a992ca8ab71a648ac454794ce1a642d9452f8aaa151a296c233211d14ae1a988a284cb09945e04517a2f60952287c27312a512c633783db128d125e5ff896f183910763d78c1115ce2fe460a8bed06ce4d82132cbc3177e084c4b78bbc84271b9c8c1408fa26e005c2168213281e047c24b808f0576107468a8a992051023e0558793121a244c47788e904ca215c5818cbd1db63bcc2fe808e84cb02ac13284b0892f18dc24b450b9b4a2f5c69287af0a2d142628491990dce37b2284c797121a22d44b38509190e31d43428f9a8a131ba43758dee89d31bbc12a81912b4112c696d8fbd2161125e2aa84658f2e42c4486875d116a144a1a2cc550f5e156a118c233096224dc2ae4179969a047c118802102f2281ca378cab1246247445d88d1092e1194297423182b22d3408f8f0712361ac40c883e7015e44dc1a284490a1e08c42968509168d0d16783891b0d620f9c0c8866707a20c0c1098795121a243c43884e9068a142c68a44e9a26e2d342aa852b09d215b228bc56518d1142618182e9089244dc28485168adb1e4c9f2890d0eba22d428844e98f6213a46058ba11e922fc22b2cccd1b5a363c692830f0efe17e487289368ab72d346208c55161231a449c8c948aab4e2c60685531801151e60b8c01178e2fcc27f87af259505e60108fd5184a2f5c5d18a070dbe05e2297c021199a36b46db8f251b651196010946f1956119476681ed09423e52284ce7f08920ba428481ed072613ac43f8eab1a8114b6181891b0a5a06442978d8f0aa6366a297c2bb05d2142427585531be5142664a8cff1c9614246ff450f97ae143c614452d923606441a2452b95c22bb42758ae4868b3c1c1a2846300ad142e89b8f170576107428587af1f2505e66128bb7178e09d40bc4517966659c458e450f981a2bbc5d18bc726e61b941a0450ba26e1b943718c5b1cf230d46238c7515f6202c7794509848202447f1450185c63e7a224c44919021b8c65744e98dca1b8c5cb44b99d7e1b6c77844a586461bc43b8876b0ede1214841449796d628745bb44358df61dbc78a89a285b30b6421a423184622e2c70c84a5195d05e624b8179123911961cc84651cfd12c63138a3d0bf239ba252cecd11cd12866a9837119fd125e1b58363166511963dd92ef110e14bc62a83711881112637586e51c3110fe01c884085a325141684435a0924e4c2c7419f833e022429589d7006510ce3aa908e883f136c79a43f983520fe48fe441d8aae15846a24419837a04140bf882704f910463f38753068d0ffe3898609286d0fe613981771dfd0d460108e6a85a338243758c9e84630b4463482d106a10336301823101990f5673f958b1c7239ac1ea8cb287db0d8c47987bb10fe21e488043dd8f2a243496d92e10dc232c2153c2a724050f56a978dba87a7465412c8e5d2b150e8680a93270d990a9e153811c87330e841cc432f886a0cbc7bd843f23ad0cbe22484331ef90b2642587e3065e0b22090c61102410ebe0108cb3004239f46b28dbb207a344a1d4d5a311ed0e961f68d16824314ac0908089033d07260e4907b216e041442443a186ca0da4692439b81ae41521cccc5506c631a2123c59928e62c1a05fc60f048e02fa1bbcd551b3a0dc4680412183f214ac36486c3019204821aacfd11f990d461b58b08866b5a14154432f8b424652196c5bf0a8d0c1e4728d068593562c42a82c9293a248217fc5632b150be672c8e3b1df6387217bc67d01650bce3d78e91166a350c0488c5683431bc49c881a10d990a6689a900723b20a64250861f18f10bc64e58275141109ee8fc827a85ab3c1c37789b521050b4e3df87a685a30db41b48b468593212c630958a854f238c592429b9f0210ec8ee422b9346091c11542958dda41b4366424d894a1f0a115c76f017e268a0a0ce3b1cb2)) (q (ReplayFast.packedGroup 6 0x3a8453081410ac6336c6ef8be71a6639046b94279802e42b47dd91df100d050618f8141043b0d24010414f866a201c061828a8283024418f832301263c1c3cc890d116a09e41f283491236180c191926b03224a8c306401f812249ac00f8a270ede1814303860d0645007e048801f024b005c1a98af6803f024453080211236180c092869903221bf4935828d0f22184c1be81410526053c02981d1063a3ac400f8f6b22b6448c19d821c852705040489121024a1e4493580210322053c2f4828f8122024c3cc890d116a09e67d88978829f04a4029912124d64a8c30689b5257a193c4ef41418f22024489081250d3253740a081d106fa0c8c37e926b2b2248545ae814f00a23fe4156846b04f24ef47db41d185fe2a420a7c7912b220c5c3b88021029e28c20a0c09301221e64486887129ba4484010819112860c8c09286990dfa050402680511ff20ab423582c7061209cc06093bd04fa074459a8b4923fa2c7a13ec917110e24344388bb9179244045ec4141862e0c543b889b520d205046f48e5709ca386a0a0c14109d6139c6e741419b8213b470041258122448437e926b0f220a9c358812507d60f8c1a48a31066a1834141802081231e440a089c9025e565c1a9809106460084adb822f0ee21dac18b8f070dde098c16a80510b5206e63e181b904121f42131d105136508be3b786050c0e1d620a0ca61028108563e583f6828302443c880630df6050400b83e706a6506a0a0c0930f22024403180211e0e0f441f38141045e08546678b1f1886336c2b18799122e221c97281ed282e340210ac0930f22024403180211e0e0f9c11783d1028202fc21a86030d6a1dec3ca890d1226242c48b88b511d2219c443821504c6158c6398d73145e3d4210ad1950429098e28d85a10a22146427e875f0ec6040c3b98789054e1cb412a8331048236bc7a88ca684ab215454882410c8e1924b0f82c508024d5c40e422f969a2f645d28af117722f245f385a10ef61ebc1b8856327ca149c1498952828345343ca890d122e21c445a88870f220f4c5ae8141042a1684117421596163d445a44141980639745784091ad0e06c4010406380c6024410a8255028209f4055414182820b4412a821f1f62048a0a0c141236e2cd2091c1230f5e4b6c3aa877b211e08cc6214123997e315c3bd82330245087e16888a116b2356c10f8d0684ab005c31b82d118322bc45fa8bb91792168c3bd87af25b6199c74480ab0cfa0ffc61542158042085413e8fb1169a09543d7826284fb199c744868f0d0a1a2c10383ff1cd1098e16892db0eaa1dec6748ccf163e341c3118c4284ab0b445a68d5b1a4e32fc59a8d4318ae1a14311877b0eb64b6a10ac2d100422d345d28bd918322bc45fa8bb91792168c3bd83710f5e4b6c1a386671d121a0c61583ff040d05e64d192d28127199c48d80aa8123018c28d8091002e4b4ca0783530ae21dc43b58315062e1cac30689950826506c2a587bd028a024a0a0c36506ce2c2a048cfb1169a00843c68f0712360f44333819102821ebc0bc821519d2333c58f8c4301220b8445386eb08e21eec9b4885d053908563d780210d6a1dec187879525b62434485891710e2219c44382550b8a0d741af83311fe2205c95f827d1ea2085212ac81306e208563758d8282f32ee47da88e48283199c5a68bc91a4e32fc59a8d4318ae0b84375809111ca3a2c7468e8f04ba489c740412b8dda098a047c5a50b1d018e0478e390256018c18b83150ede2e3c70e8cb316be024410a8e6b05920f6c12a940f02f2047c057813105f205047ee89b511760a54a608e7e84ab0df4ac58fdb299a44c210ac08f1c3a32cc3758b5f1c7604ac03183150ede085471c940f02f2047c2058e58842b2e3c70e8cb301221bac6168b5f1a2638e41be958b1b763e5473f86f5286618d412a8e77299a09047f3417986a6005c10a84cd01a22eac2f9408f82f2503c0988017011e018c14782d71d110a3e0bc940f023e023c7d8832f0f5e0bcc16882e682f3023c168914d02f23ec413286850d12356c5588b7e84cb30645788bf51efe300a127c66704ee0032118c6ed0e261a7412741799f620df45a6914d04620a3c96d408f80c60c5c18a876f02f2005c1a98547132a1cac78386351952023c3de8215012505e60318317062a1dbc3b5877100423c1c48d86ef132a199c841847107a22d348a68fb116ba1e4c486891710e222d4443817916ba3ec41e98fb50bde08be28c89fd1a9636444058cf482bb560489140639ce2018a066d2db11b60c6a031c15d0646018c9698131019a02bc1be958b171e387465982c901223f6a066ce3916be04aca1980cd08921eec43c83ae80c70c8c057811f02ba4b4c0988021073e03340108b4d229a3ec416880630dda1c4c84c9091044e08bc34e824f13c21192117cb4d14465584333829880c73ec419787af05a22d348a6806311e608c443f8264819b3c1c377891b24be0644a0e8b6f019a26d432791f5045d0cbe5e48d5b197e2a246a542f38b66228431b8a89112d018e3cb890d116a018c479875d0a25018e3dc806306da0d9459a42c99cd6552c6594299a29a0df45ae8793121a536c42582f325b50a3e3d78e951792356c1198c5684cb34642eb868908223d4432d4231909609641e98fb907b6084e3d78d4282f31e5c48688a525b6) (q (ReplayFast.packedGroup 6 0x8c16582bf04d10b2e13482650042292c01182092a4a08ae11594f28593107c366426984ca008437880230f2224ca0e8c5a924f20742132d5cf004505a633284590cb9048e94e83aa82373eb44ff410d8dee437a049c2651c2100ae374852c8047184c0118ab300461e44015806301261f444dc82d10219024e015802101261824011806315a2505c381914d0f2a2434489887106fe048c0b483f91792046c6b141699b722d246938a83250d048e6888ccf1772046e370948c821b00ac011879512260dfc486887100c60084049860915a21c0c13482cb021a046c1fc8b350b42048a08dcdb917b21404635410d9a22333c8a08c42812700ac3c88023021a1f4403185a71372024a086c0630056008c01085ab0de2121408d876d0ede04341914093805609a401193fb0f2a243446e802100c605a416582c90f2a243443886f101260fe42fb8c5725562f22164cd0b188624dc5dc40238046018c01580211bae0aa6389929682d336bc5ec893718d5008e015802100c6121484893fb0f2a243443888b5059249741e88023013a27845bc925502d21462011c0630056008492e83d127f61e5448688710552008c1fc8b4d16f205ec3748c56804700ac8c582d7004647240bd42d780561ba463542a9a7f61e5448688dd00560aa462193fb0f2a245c443890d11ba2ee449b92e5163207b467c42a9999630c449b8ba8813b12142d390af0de2140c9e293412806077425a809d034a280c90540c78c121bc42d3829d090a38ac4f48a0f050600cc0639023152900ae03182a90b4e42bc01542d5a5a64374a0741799c5605e2168c7550ea61dec6218d01163e16cc5dc86e90b3a14b2091c12317910b2e3d887b507b90b262d58672858b0d4c51c42c191124c7a154c063202e005a14ec0a307d22a02136c76d0ede368c1914269890e1ada132c0b31c99087e34e8aa080c7007c1328e09033e0a9c14e826914c2007c1328b5900c6067c00f82650de6047442580ad243a0b6c4e882a9094e089c1838667032e3062031c791043e001c031421f803e099410f426994c20b1437587b7053a09940cf801f0592212c1be8b7f058209a4440890f1a0e2e0c9024269871e0e340f682db180a2744134826d094e3ca2160c01f033e099414e87b7058a2dfc4258d0705823912164c265003e327a162c6e304ca007c16882371cd10a9e5308020853b067c00f82651b4d053e0a7904a84cb298413242998dce0a72132c265090e09940cf86b684cb0a9c14c82650d0a33a43bd8795121a245c438888714de33a40cf80210f22018c1628d42854f0a640cf8d8285330a9c2d1829904ca1a140cf80210f222c7c3bd8795121a245c438888712ee018c59a82c58de64402153c6e704ca1a1414ec3db02f50a660cf82990b462d2214cc2650dce0a643bd8685033e4b6c3d78d268533067c667426597ea0a6433e8683033e008400f8c2b1d122f9c147826485330a642d18af085331b9c5dc817111c905ee0bd87550ea6406a122c24510c1053608f814c852b006c518429386260b5a063c019018d0a3e34e83fe84071f3c101427d80b2126a117c2c50e21061e0768988818f031c0c341d183a219ea100c0872655078e0de8aba833f067c00f81e30cce3a240558ab30e261d220f1d5cf03c6080406891372bde007ca07811f045e33a47008e1b16c2350c3bd8561241e2ac2117c6e7045e02cc1ed81df1876303c0a6890d2cc1080606891372bde007c6838b7f1cd239143bd920f0ac22ac46ad41e3833e42b41a9940f15962902068c01701a209f42bb82cb0512078c100427d86a61332131c017281e4b4c09882d684ab29cc21992da833f57bc0cf422f816625843bd8d00843b0f6c31441d380ee4d1a0e8c087011616420dcc2330bcd067e0d88791281e04bc0314199813e407a0c8c0e3256505d60968d70829f013c0a74091916a02420b8c7af1791046e2428ad10b4e3cd426d80d50235059e12c8a91080621520a4c1ed1acd0506891915b04b6464a092c17502e2074c0a14093890a2b444b68198812341e4479401f8122049400f89c9012249ac00f822f144e1e441318a291dda1bf4a7980212b6e1dc44ca86b101261e44ac885ad025e06e43c3814081271e4400f809124d608bc13194f31dda28a451395b7132a1ac42f480211a3a1dc41be819107a21bf40498799121a09f445a94ab0fa21e1c0a08ff9244e11ac4fb811f063a1464870815c8283026404f8103952a067a00fc0910dfa49ac049801f286605043b8876b0ede0c4c3958a27002e00841d08149074a040a0a4c791002e07442a88b5d0ac6152c66d8d33026a1712081c28f0122050400f926b0e561dbc8908a270626005c01081492a3e165c192821d020505560aa85e282931bf439e874513be50841574103803e024493581410e56005ca19831327f6024c3c9890d116a21c437e876f144e00841d083d10ee21dacb07827d02921464288875f0206059c0b4854b0a8a172c0a885c9131a015a0b4ccf51b222db44058d4a82cf1e4400b831327f61e4c4858867122623a401086b506fa1dac18687710e5a05540b381690afa153c2e585c9277a263455e825505260634a779037163d0a4e85190b304b6429a12ad19506ee095413cc1ed199d08760488237003d0506048801f064609e418f821d0122007c19182792866) (ReplayFast.packedGroup 6 0xcae260807d01b63b5a0b6c2b711fa456a070c33b085a0314070895704e219448ae853b0a6605b480a906b22ca03e407880f722c229ec270805b22a23f9486d80ff0ffa2224277899d05661ad499d914881c30cec21680db018a02f48b4835d22ca0fe48ae939d077a415c31c832b0a3614ec835805b039a0ffc070915101ea03ec7f290db0baa06548188053167d06560ca92a12b1d08be06080c3017a0c641c240e180b645948b480db0182030c05e82db0e6203847f2805101e60c6486d8385074e456c846822e81c345a439882b905b645940e6805b0986036c03e880f045e233c8ad870d0d6a3e648a4911b01c10ffe26180db01f203c407b91511fca436c15c807d25760bfa1fcc35d22ca130c06d84451e7203e407880f722a23f9486d8731093a03fc2ea84f686bb130c19d842d01b624fcb35915d22c2111404184911e72059407c80f102a6436c8a88fe520d603fc15c805b037e4aea19dc42d01b605ac8af80f901e203dc02f84bf085e10e48a88fe521b645748b3807d05fe1ffc01b916905720d7201bc0f922a2017c25f80f721b603c47f282ff0ffa222442787ff067600dc8b283f9220e45821fcc0f922a203dc86d80f11fca01f44be915b01b60d3c8a482b306bb4bcc0df815320d500de07b90db038600da1a7c6cb1f32161c32594fa86770314247849322c20cd61df84d5091a452435a832fa88a442217fc04d01fe0bce2478493283e458207fc3a3007b057c818403781e23f9403e80f721b603e48a884bf00be036c0af8153206241ac0ca80ff007a20043fe8803103225f441c8911006e456c0f88327138e459201ec03d22110b960c782958b16429213dcabf221109d68698f3884df02540c5947a82db3ce40b58445273a457208dd5a10fb1039e454883301ce176c0fb82e90959004e179826f002605b413a82e504f626dc170811b05fe3f3a08dc27b064e046c14a8021065d0bfe89d86f72c3a2de20b6c2e504f60c9c08d8295004244ec5bc816d2a2e0cd2172c26f04f61cb4009828d052a0c9c08d802106fa0bcc1728371136e09d419a830305eb0d5c8c942f38236285a14ad13b0de209ec08d8013051a2de414a8485048e09bc50b8a9f07f20cec301936910ea1c0c0d0837f146e3b748a091870d423d1a14ac27b2276046c009848505ea42441378a17052a0fe443988df126e0bca17ac26f230e09ec89d811b00261ee450b82e505cf0dc43f783f885571f14521427b84f6146214ac5991c9909be2cc8d5483cf0b8c119826e82db166472740138026046eae78b78802709ec0f3816d0236495c173801316f2062c3dc802119be1ad43bd8795121a242c43888670a120dc42e291fd035257c420c93ec83cf166408d82e7052a09ec1348b790f720bfc1ff834f08da0c3c49681e704e60b6c3f7835c852b2de41148a9e80272de415592570452004c2cc8e4280272de415592570dfe001c3338597052a24cc8ff832f0cde39dc3c58313014a0bd4af58012852b0aac5bc9257014a1bfc11480072bbe0cbc337868709ce288c30589e513fe02844da812f05290d3e2cc8d528557199c5bc82ab069e3bb43d0434f85561a146ea42ab94c22de41148269153d046e08d82e684f727245bc4247830a141cb14411b84f62de489d8229153e0bcc2cc8e570a4e2de489d8597215e0aac1a787b50f721a0450b82e90a5a046c2cc837725a221fc440888311ba21ac1bf850b0e6e17dc3aa8761048e0cc43c189ff04721204280865c8a5b12144ff4527855614662cc8d008a1740bc310416d8b3205b2284c5990b3e34da280c79f185d046e0f382cd023509ee3e2827b0b2e5a4a13dcb7926fe09ea27ec44d1d59072681f81c889cf166472544cda36246ac28e91ae8757446c616429b853611341d54159863e056419144b58fea434a067c0cf00ad005600a8c1e894f147421890bd112a23142b344a381024e12250c4df1ddd126e39784f4893320d4411964c890f455464f4483802e0df21d7c573075d11f637294e886a31e0c1a844718f060a9634d82a488db12846cd446b8ee249c2232c0e500e1112607681f309f213cc0fb836b0dc6126416f921c886b017c04184c5256910ce1b492ec882b10541a6441f8e7a1ce2208c2650041102e1138e0729e5100629e920087ff166467f43f789fe4a421f3c55b002d0f8e1f389b287bb08cc5db43d58cde17e432443d384c255241c543af8f0a1ea2138c65128e1098625e8491125108f640a888f0a4a132c1388036819f033c11e826104b6183c2908ee084c33cac2908ede847b08f4133826120c10d7e06983ae819f0d7c2909063019e3b9200ad2af00290ebe0608308875710dc7be439f81ae4c721cbc7c724190b7600c82dc86db03049de435f8c1e4472178c2f115810d4634b87a486930d1c37e8f0720950d1e37e9218868b09cc908433b8c062b42164c6e5294253a2095c69d02550746379848b0592074219ac5991ca10cbe2cc8c0c863715ec00b42ff8b32366a17cc3db1c3909ee2cc88f484a309ec72a82511bcd003ea018ad1141e58a46e881dd001d0bce2cc8c0e85cf166464b412ba12248e409542d781460fa49c742cb94060e5a134c023059609a42d78265004227fc045848303ce1cec99e847d05e90b4633082778c1209da165c2650046008409784a4814316bc0508f1c84d3))))) (q (q (q (ReplayFast.packedGroup 6 0x4f2c03686390fe21fec3fa8889116207ac396873122d24d64392915b0d6a07044bd899d22921b2c8b041eb81e6436c07a9151097e017c07080db0bbe45842c590a500fe06f44be89d92636456c8b4834f229105b607883d101ea0384234824b17cd02d600080e1018a24fc299915d016a459c0b68fe501e203d479c824b22a24f4439a87f90e2a23ac8b096310c721a4430e910882db031400080b522ce24fc8ae853301c2036c24e816d22a203e479c83df065645a40f5963122c226c42ef432b8986126a0f5d15d093a000407080db275a161c8b084bd09e606462e78dd082db000449f915d093a031405a91670a66038416d873502da116c79c824b03221c54261916122d258c42c393ac82db508c75d8de90cb21d2a05ac53308b207aca114001818a03040619165098200042ea85d121b6458c07b898b01f63ce47f29151016a457c0b6819108b20cac138842914ca4902195c4590a7214c41e4419181c2036c8b3833b0e6a51620b6c001016a457c06080c3018a45942ea90db13163f942e89163091e124c24e916122ba42d482b932f267d02d606080c3018a45942ea90db13163f9407b8f39006a03ec8a880e1016a45840b684eb065e45a415c819122364c0a0c8c29722a105b606080c3018a175486d898b1fca03ec8a882970182030c06285d521b6262c7f280f71e7203ec47c880102271fd41c240b58baa436c07d91510182030c062898b1fca03dc79c84c10776124c14b8e630ffa222423a4001a2ca00048af80b51fca0cac86d80f701f6044c0c89160822703dc79c803501f6044c26080e102da0cbe07d915101ee3ce407080c5091e12741fc915d22920efc24686b5065e0ffe25a885287970514835432b822601f402f84c101c2036c06281c3065613bc95a92f3115209d495f84f31e72123c249849d01f245848ae833522a10cae08984c106563ce407c9151056645241e588ab113a1ffc1ff91610776124c23a43ff84f60fe6247849d09aa0efc8ae43cb81c2036c27984f912be123c249872d22ce0f2c8b0432b83860caa089c11322d10f7e13a88ac8227044c8a880fb21b6070c07c832b1e7109d607084b4830f1fc4869411380fa017c07082b90e6239240c388ad21b61fd407b8274816b00048af805f22ca038407a80f322a2436c05a91610106044c8b482b90e62061a089d16522c203d40788f3902260e1679c911b087e4422089c4c101c2036c3f887fb111e22c498984f90c721cb44b640b581e6436c0e180f522a2017c26080e101b602d43f887fb0fea223c458931b022613cc72491490762123c26a9168816b03cc86d81c301ea454402f84c101c2036c05a84f309f2257c724848f0e5a459c8b483cb22924c6c1c292b102250f2e26a88d30c9e0f2a1c2c0f321b603c479c80e104df00244e0411381c203d48a88e4922d2130406d84f90e5a03c479c88ff0c7225b205ac0f321b603c479c80e101b6044c07a9151018a0ae4159916922921b2c05a848d0062273a05ac0f501e20e1479c4001a2ca1304000826f22c20f1405a8fe501e203d479c915105720acc0379169229222b426a87f5070b12a48ae911b113502d68b284c101c202d440088050fea22c4037915101f209d205ad165000209bc8b083c5016a3ce407c915105720acc8b4914909aa123c13d40b5816a0cae260832b0fe20d7646485b886570384869426f8982038413788ad11561fd4446889d0ffe0cac8a880f501f209d47f2432b85720acc1958fe5092609ea19dd10d21950cae07080f11e720cac8879166865745a4070866712ae457401d849111360ed44ce83df04ce17ea137c0e101b613cc24984911fca457407a9151057209ba000d165098200047f280f101ea03cc8a8806f1e72436c07080db0227016445688a90fea13bc001806c80df038406d84f91c92257c396916922ce19444b64001a2ca130407080db018a01f4000906b00b6073446c8811115221ec279849d22ba16dc28d851f20ae458a000c07d22ca130407080db018a030c05e800121b603dc4d08f3922a2016401a833b255a27ec852915b022601bc75687fb093a22c48ae8e4904df257c8b4895722cd044e0898f39006a454407080db221a434c3f987fb0ffe22c41378e4906550cee01a80e101b61fc4454806f09e63924886832b893a45a44ab915c83233ce401a84c101c2124c0b6d11b1d59000603e9165098203840b6851b065613bc02c80011e7203e48a8833b22c2064414bc29722110cee02c8f3900ee48e2195c0e101b61fc445484f3093a124c8ae91612472115cb1e8f3882db45940e1807d0982036c76b81e501c2016479c8077147628fc29d85ec81c3031421680e122c61134220843708963ce48ae915f22ce03e407880f7077a255c8a88fe521b6108c8b485db0a360ae419d916502da070c900832b0a7e016c835433b81c2458c2268f3901f2454421b915f0896459c220915d12ae45a415c84c3085a03dc86d85db01e23f9403e873101b64d94835805b037e1f949ad8493045f0b948b0416d81c2458c220915d089a3ce4026843722be0ef405e831901ee436c2ed80f90bda08bc1d3837722b5038621680c5017a0cec0709167089e110c79c915d01f203c407b804d077a415c49f91511fca436c212851b0a7614c48b285d5038641ac02d832b057245a432b8a0102d9) (ReplayFast.packedGroup 6 0x31406080c301f203dc230915121b606fc00582b9056645a48a48037045a0a149fc8aa1203101be001806f009b1544000876b0ee202f402680e70a960ef418c88fc81cf039c000406f8006000479c806f20d6039e19e88fc80df017c86d85db06de038406d8e97037e001440f8819248e22c441b87f7095a13cc0fb92ff08ca1b8c2cf8f94800b017c86d81bf0a36038406d912d12120c9c002837d070e002202fc51b0002038406280c10186262c7f290d30fe2205402f906b1fe242948f5820b2091017e000833d0422451a001c51b01c2031406180bd22b6000c7f2805f21b603dc4c88f3922a20adc03781c703964294835854322be434c3f8888f27a60672037cf3900b201f407080db11b2061a02fd15b0a36038406d81e50382017c79c80f922a20e9c15b806f22c614cc29b915f001641aa037c05f1e7203e48a88389056e07040018fe501c2176c03e81091436074c508405f8382000c7f2807d0a36038406d8059006a00f48b185db001227043f887f7102a236441c8375081a3a1409d90a503164f0c835400381c2036c07880f501e63ce48a890db0712070401e91631d4e002400180e6807b14cc19d915e8013176c99189c08003038406d8001007a458c0048f3900be3f9407a80f322a2436c2ed806f22ba060413a822f04c227048ad87f707120704b204275898612fc25e916922be458429e8541095253aa130c05f1fca01bc8ae8051007a458c0048f3901e6436c2ed80f522a2000407080db045e270423987fb0e5a1cc439a88b122d2459c2799359091e523c325422f8012098479c4181807a458c0048f3900be3f9407990db0bb603d48a8818122be12fc11791690e6211cc130c039221108be0c0915f097e017c7f2803d22c6002479c80f321b603d48a8800101c209844e084650006039c117915a81cf01640e0897d01cd098602f8fe5007a458c07990db0bb603d48a8800101b61fdc41c822f131e456a117c0c501824ec42d285f50f9e4c520c0c06f22ba002479c805f1fca03cc86d80f522a2000407080c5077a4e7c211863908aa459c1258735221e1fe43f088eb124e1a44349915b14c209948a3406f807a458c0048f3900be3f9407990db0bb603d48a8800101c20f440b695e90fee1fec41c88b11c9209848b49161078a01bc05b83cf070e0e248ad9147068648e49cf865108dd017e0c080bd018a0004061805f21b626448a880091e7207a607081e3852e18f20cdc4bd22c1060605e80c50002030c02f90db132245440048f3901c2123c249849d22c24574b0586b5030245a426182b90e62434c38787f08303123c000849322c212748ae858b214a582c35a85870b0202f406280c300be436c4c8915100123ce407083f90d8a4524159829103020ffc13f418186b6456c1ce82d880bf002479c8035007a458c00080e10bb627043f987f70ff61ffc41c88b1081a429402f84930339017e07080db012a13cc25e822e801300f48b1800101c2036c07880f71fca436c2ed800922ba127402f82e50227458425e82c10715017e0788fe50012457424e803d22c603dc86d85db01c2036c53c8803100a20e445884f3016e4bfa004c00922be03e48a8800101c203141de84572b8a108c200853d22ce4eb439a874b1bd100260788fe500fa03dc86d80f922a200f48b1800101b6002424991610b1642940c781bd00be0a1c0bf9031020a03fa02fc4bf00be176c414881b104222c440688330d720b7c0fa4009897e03dc86d80f11fca00f48b1800101c2367c45688ab256222743ff83a3206202d400484090203148407fc14720d502d60788fe501ee066c86d403d800202d48af81e91fca044c0c0915d093a038401e90a50b164584963851b01fd00f624e80f721b6078c080803c8303044c0f48fe5009a1184179811308c203e48a881e91fca02d48af84bf01c2036c8848abf100a22c423c84f522d21cd401b916681ff03dc86d84bf01c2036c6e885cf09e622ac3ff80fe822707a47f280b522be000406280c3017a03f486d899102264544884838525ce2afa089c0bd018a000406180b522be07a407e90db1322044c247800103d23f942499161093a45742c590a52c16161c05e80c5018602d48af80fd21b626448a884bf00be29c429a85370ee641ac36381c51d3e45a207ecfe51e7200d425f80e101b6079413a80fd1002209441b889f115a0b6c86987f1030213cc206849303e342940cec58b22c1060603e84bf00be036c2ec819b0926127c8b0858b214a063c0de81f1030223641b9966e8337036c04a9107045d04de86987f1111e12fc24e8a57276626ec1d184f503360674372813683d302d48af80f101ea0e1400080b522be03c479c80f321b60cec0b6915d01ea454425f80e101b603143f887f90ff61f84458832f09ea13e424785cf03d2092c49393b122b50cee28d8537066b383483541e98b9e223c42780f321b603d48a880f101c2036c06280c1017a117c6f4833522d2267c0f4916107e6007c35095ca83d30ae402f93d703d235ca19ac0e1018a0cd48b08dd10a364f4a197c88f000202d407880f302da457486d80f522a23ce48af84bf00be038439687310e6a45a48b3845f03d6456c9ac8639262650848b041eb86de0e244be83a7142505b607990db01ea45440788f3922be12fc02f80e101b60314061803b02da)) (q (ReplayFast.packedGroup 6 0x14a4291916501e637a407d879b22124e9cb2a830d0fe21d94447888911fe17f423d40fba2ce1cd4397915122d20b3426d93bf287503ce37a86a1234a04f43e284db06a248b2037c02922be146c037815f1e72056c0a5833521b502be0ad90da80df146c014915f22c603ec79c806f091e3a9492380fd21b6000407980ae81fb12fc21e8d9f115a4ac43fa826f081101be014915f087a0004aee83bf22c201bc9e98fe5112a2b2c82981ab1072436c0c590a5037a4bfa07dc053000201e207cc1f922d10176085906b038a044408783bd0c56480492095870976135c21391650a3614e47f89163103e174480940298052014c07c402980a60ef41f893070052022401380cb000e5a1ca7f91490846459c34b801700ba297401082f080d71fdc07280590b5e01fc0009109141601ac4ab915122d20c0426182b1101903e61de85b481eb0d640b940f3834e005c76440e78002378a070c1471e7102d60a290da815f42940a28ff120d5026e8af83b524724582047c44502be3ce203bcacb1fc901be21e803e809b148401fd32d21a500de0ab90da80171274400827a800b130c2609169138a4592001c49309e5000600080050016429401b8fe5032640c40c790db01f603dc00187710b1e1efc047876b028a056c88d91632c361e9c2aa4037800600043b8800b0b1e169c3e08595214a00140c580bd01e6436c0c69031009e02bc4d183150916053a005c001000a062c1b6400580163f9401b90db01f6454407b8f3901c2001448f4037800645940e185d501b607cc001916503861754260835d1065002e00191650982000407080db01e203d40798f3922a2436c02c85d5001600dc8ad83a707120adc698883303d627ec2f98a1e806f070c6e3851b0b6e21ec41d81f28017000c8b280f321b6175407a915101e23ce407080db018a41ac3a08837106620ec3fa823d116257a4005915f1c9245749ce865122d1000e00080e10006013486d80b5007e45740378f392bd200ec3f887f310421ffc03b90a5006e29e4afe80fd1fc900de01b8fe5009a436c03b90a5031a40c40278001007e4574037816d1e7257a43f88889017a0e2c8b083c5134501de01f915d00de3ce4af487f11112017a01bc03f22ba01340378f392bd21fc444490db05ca00da037c06f009a436c00080c101e23f94073803f22ba03c47f2806f0002000c02690db016a29e43fe882100ee371c8f5906b2c9a429203bc0f900de01340708077021101be01f915d0002000c02690db016a038406d818b00de429408a80f901e245447f289ad0082127453c809b1006201441c88b108f245a4250915b074e0e2415b8a1503ea359c33185db097e458c22d915e822b01bc852818b007e45740008003009a436c05a80e11e7257a401d8a570fe257f47f2882101fb03d48a8838922b6371c0bf810520d501be0c5803f22ba0004001804d21b602d43b5877101b6030c0378f3900b257a452b87f51fca03d404c91512c96162c8a49161097a4c6a037c18b007e45740008003009a436c05a80e101b603e407891511fca127453c8803100a20e4458847922d21284998915a807f01340378f3901e23bbc02690db00de3ce40788fe5007e458c07e846101f2000c00080e101b6030406181091b8e47ac83590a526120bfa084d15121b6456c1d3932081fb000406080fc807f01bc79c80f11fca000402690db018200fc07ec18b01cf063c9de90a4807f01bc79c803f009a436c0008003016a176c0378f3901e23f9407c9151052e3aa205ac1c1037e456c6e3906a807f03c47f2803f221101be026806900de05cc02690db00de41ac0df806900b2000406d893f22be12fc07e80f522a2039c3fa931b229208b405a808300fe4584852811913dd02d60008069009a436c49f915f01fa03d48a8805900de41ac0df84bf01b6039c3fa931b229208b40018771018202d48ad89d922d23e644c2811929e2278a073c069070902d6034804d21b624fc8af80fd01ea454425f806f20d606fc02c8003071225f44198191079d01be0008003018204541898142809b01348ae80bd018a030c4c891510182262c7f280f71e72000407090d30fe2213c0f4848f092645841df858b28da429435a8297123e064c818810f00a600cc1169109288a4522026c0bd018a030c4c891510182262c7f280f71e72038424e81e2800b00043b5877101860132001c51b000645740028f392bd21fc44478815111226ec8af854320d63fc4852805f8b1600de1c59160800b000c8ae851b0002036c06080f101ee00147f290db22be14cc2a1916320d6176c0df8195206200dc4008803103220e47f88741214a062c9de403794f2062c0c783fd21490016001915d01e23f94020849d0a3626ec448889d0ffe02d2001c51b000602e426184bf097a45a48af916112ae150c8358005067e00dc8ad80e101f203dc22b83a7152100de8b380010ed61dc407080c50182030c05e8f39006e436c4c589911fca454412580350e6a4c0c026c28d0522592c8a4403780161fc440a8ff10529002e79c80e121a611947f280f50495001600184bf22be150c835893f22c6130c8b480db009a3ce402f800521b620642ed883723e629844e340038a360004001806f22c614cc29b915f20d6002c79c803d1d4a436c9238ff1214a08148f5400ba2be00043b580e101b6) (q (ReplayFast.packedGroup 6 0x243f8838701fa13ba079c0ed015f22b404dc7f5011f595488440478016458c007842d008e45942e884c10136436c047906b028e3ce4af48e870ff6062c458806d1251023e26085d10a3e16ec07688cd10f622bc41d84f3011e1d0204dc04722ca130400591630ba20514835851f039a16dc0ab88cb1e721fd4af4405f82ae3ce2023c04721b6055c005804721b605148358f392bd21fc440a888900be42947f8851b01e5011e1e8800b001e011c83581e1028e119c26b85430b99011e00591630bb603b4007842d013601b402390a50b16044a023c09b00da003c0238f390016458c2ed80ed085a02bc28d8ff100de207c8af88b1118e117420d84fb0ace459c3968fec815f02bc00591630bb610347f280ed23e6026c036800f008e3ce409a842d01f622b46cf84f309f6457c26184bd0e5a11748b4916122ce137cb188fbd067e03e47ab8cfe81f7026c057800b22c6176c2068fe501da47cc0238f39001e4ac440c960d254e457c26b845d276203e68b38001100e0f448ad83712212599430e8d4c815f026c036800f008e3ce409a800b22c6176c076842d000220dc41d92b1103222c4b0684f309f6457c26184bd0e5a11748b4916122ce022c1e287351306454419f89d503ba0d7c8528ff10a36098c4d7409b837e002c8b1818b25fe20d43ff8a791fca06ac24c90a4808f04d400581e5007301a40b9400b801e10b400085510ae2056c0af814b21b63ce483580590072457c229845922ba459caf480070fe21fe43fa88890fc2026c8b2805f214a01fc023915104961cd400589271fca456c02782ef130645a204dd5e90ff622c43fb883901da175426087411252023e0c5806c808f57a43f9888b0fe22054003803b22be06fc02c80ed00023a5c03f81051fe24a9c3c0808f09de23648b284c3097a45a48b089831d060f148ad832901361f5410d8033025a4424036804681370edc1dc930e811f57a43f88815254e1fec45887f7107200ec0df80011d2e0ac405c808f22b611242ea916509ae2b32047c00106ea0af4b24818b031e3f9415193528073056c86d814b20d606fc0af8f3901da003c2168e0d0a4a4594047805308be026c85280af104a00e47f2818f2c9900e60af8f3902b6436c0a5906b037e03b40078e0d0a4a4594047805308be026c852807f085a04148b383d10a4614a42a88e9704be11943f8888f102a4a9c884803901f2458425483bf0b02161c1e6874e81f3004c1dd963f10be18ec1888764815f02bc79c409ba2ce3ce402c800f085a162c0ee9161013602be3fa825f00e1026e00384bf000222b421a82b101b2136c8b4832b09460ae4247849322924544a3e8fe4811f052c835815b21b6057c79c8e0d0a4a459425f83fb01da003c2a8842d00023a5c8ae8469007657a41d993cb0cce1fc43f987fb0fea20543ff88b1026e3f9404790a50356160c2c5935325fa201a047ce0d0a4614a40df805901da01fc08292a70faa0c442ff8903120221a44e1833080df49244dd403d81da175411e88330e81003e03780af011e003c07c803c801f003c8ae806d8002123c403849d1fc900f6037808f002e052c835803d0ae637240368dbd02922d2a036c00f22ba146c03683b3013501b6037851b0262057c79c800f22ba00ec072806d0fe2222404785510026047c27f8513116622f407d915f2472458408390a50402399c8af851b0aa24594aff94430b121dd49d692410cbd041e4448815254e399c3c095fe81f701bc0af8f39001e457401d80e500da1fc4444823d22ca169c88390af22c2162c24090a50c1a01fc082821b04f9023e037815f1e7200f4007915d0316023c52b8fe4811f023c0c581e5000206ac0d790a501f601fc0de8de902be03b40008f3900b200ecaf495fd0fe21fdc1c3883903e6138c46c80fd85620b7c184915081f725341f7403d80de003c8ae857d02b6057c86d8f3901f61cb407c803b01ca01b43fd88b1007a21948b240fb801e4574037815f1e7200ec0ad90db01ca052c835857d0a361544009811f01f201b43f88815225a2424008810701ce184c202848f0a2622ec48a920504a103e6037800f011e4572073c6b3001a459a037c06f2b22458a037c00f22ba000403780e71bc603ce79c95e90fe222241c5916109a65614ad185cc81cf01bc3c89163001e4574000851b294a1f2422080e71e7257a43f887f7111e205446289bb0ace457c2ed854321b641ac0eb8ff10432069c852406f8f2200048b2806f0f0a03cc6f18f3881e7458c8b2851b001e457401d844701e6436c0a2854881e7174ca3189c080df1e448b1800f22ba03cc03790da81e7055c0a28f3920d6111c28f8dc880df003c8ae85d3094e457c91c916100de131c79c406f801e45740a3906b0a3e11046e4400f801e01bc8b1802922be10dc6e4852120d6051486d85db1b9d003e07e848f00de056c86d814b20d606fc0af8f3901ca15f4014915f02d612fc706852522ca03cc79883c107860efc8b090bf001e441c0ee88890b9a22a426d84f522d241bc3ed40f3a2be12fc072857d01e637a407d8697221259543f887f30fea223c44487ff01f24584a10858b1fca445485240f9877610d4b1f84770e161ad407c40fd82be3ce4037815b21b603940a5906b0afa1544014915f00a60f440098e972bba00741d883bf22c213140b58e0d0a4a) (ReplayFast.packedGroup 6 0x457c0149163086e12fc00480030b9e00fc79c80e9001e00f42798fe522c2123c86987f71072231403185670a3a14848b2906b0b160514852840d21b500fe01a915f0052458c21b84bf0006173c0a3815720d6426c86d85f50a42274c0df80ed0d721f2c1588011106647cc16f80f2807b000c2e780e9001e041c27940378052458c21b80090006173c95887f527a61484080906b1e72051486990db01363f9201ac035006e3ce201ac03d1fca00d41de802922c6002400185cf089a434c3fd88b1000a123c24991610116134485a803f08e61cb402391690e5e459c22a832d0845011e2e7800112ae459c4af9151059a0364101835e807f000426084c322ca45a42df85c3152a10aa002c02922c6113486987fb11621fdc41c87f30ffe037400185cf09e6130425e916522c2162c045827b214a4544206800521b500f60149163006e3ce4074844d015e003a01bc0530002115c03c400f80120004403802922c6000c2e780e9089a003a014c03d006e00fc014915c807f00dc01e815f1e72002c26084bd22ca59ac8b0403d8006057c79c85cf22be00dc0b584bf01d200f42478070807b002c8ae80e90012000c2e7800120a657747f283bf21a645843fd8493137900de2bb80028017002400185cf00da57a498689288013002c8ae80091fca06b486d81ab214a06f400185cf031603b40f988370fea57a479c88351046593407f400b80123f940d690db035642940de818b0006173c07681f3106e1fd400580371e7205ac04740378016457c25f80091fca06b486d80030b9e062c076815f22c610dc01f400b8002002c4ad8f38801700247f281ad21b606ac85281bd0006173c0c580ed03e620dc3fa800b011d003e24784a9033613ca005c069077a00247f281ad21b606ac85281bd0006173c0c580ed03e620e40278085085a00dc22787bd22ce3cc4aee805d036a01ac01940098006062c2e7800922ba002c79c800f21b6011c8528087007a05ac1de8c2e807b0374869803d0fee459441c912e808f003c04680030b5a411a01bc5ad0bea537c49f816a801f002c004915d00a6062c00181a703fa083c85283cb020a071479c80dd00b201f40079167008e205401b8139097e12f428d915f22c2115491c40479e7200d406e87fd0fe2517c04a90d322c2123c216844d02d60efc8b1830b247100de0e2881510422364953817d05620de4193837b22b5003e0e2844f21a61fc4410964c801700dc001800922ba002c000815f22c6062c2e781e50bda003c8af8437097e00fe07f81bf0e8214840088832801f115c9b280f48017037c10490da8013002406e80df006e3ce2004c00922c6057c0c58a571e710026005906b0012038485280030b9e111c86987f71072103405a4009801641ac0c5800f22be10c424e804100120382007c1a721b6021c020818b0006173c000849d012a1ff44018889107207cc05b81c3038245948ad84d70b1628d44c1916129622662005c0410316000c2e7800b0a3e459400781a721b61d0441a87ff012a12540ce400fa14a04140e280410316127455a400b8316002c4018a788017062c00185cf248e20e47f88741214a069c86d4009a1a603749ca40038016458c00185db21b60514023915d0016458c007842d20d60024042808b000e3f948b0916708c6115479c804d22bd0026835800b22c6000c2ed90db00124594023915d001e10b4058915f0a4202e42318f391d4a491c7f890a50b164584963803f091e01da05cd06b0016458c058800f0006176c20e90da8163003c023915d0006002c8b185db21b602c4004916509ae03f428d9584816310b405c80b1097e1374271800522be454422a845722ce092c79c910f0fe61fe43ff87e104f60bb49458fe4800700248b2804722ba002c00780010006051483580f9098612fc25e916922be458422a8457011628648b3800522a2092c39a8c0b24a61c5c0558c0c81f300248b280030016458c07c851b0a42457c26b958481f3000c07e915f01f2071407d410789263f9207ec00922ca075c023915d001e000422a845709ae459c79c800701d203641588ec301f74ed485240f98016458c007842d249600443f880f90cee3ce207cc1570007011c8ae800b22c6003c21690db01da000c22b8463028e457c8b3906b0a4212fc4e981bf0562004441988a923e61ae44af83870e5a03ce39991508023223c40a8409002204e2001d0db01da00248b2804722ba003c2168f39025e026c7f290d3007a1fec45882e522c212f4001409b81da0004403848f0952458425e8071815e13ca01ec0ed21a61fcc3fb87ff1072517c20681f08013002c8b1800f085a00240c5803d20d6051c79c80e900e2436c874809b106d01c61e5803d8982002c8b185d1008e4574007803d1e7203e4038403d8012062c023915d001e10b422b915f007a00da004c4c10016458c2e8804722ba003c00490db028a41ac07c805f00e3147c21680f300e2457c22a916681f3147c0e688c90b6d01c607484c10ba21fc445488c300e213e4345856681e703a40e6924b047a23ea004c00b008e4574007800922c641ac28f81e50ba216c4216817308ae118c8af854d22ce08f45fb88c30ace22a434588648013070c07684c10016458c2e8804722ba003c2168001028e3ce402c80f310ca13cc396848f20a63f9403e803521a6)))) (q (q (ReplayFast.packedGroup 6 0x20629680e680fb02045548859016601f44e694cf1349020e03f80b5114a020a073c07f01660e1c1534083810601f43739412816728cc059807f04ca02d600f8aa8816757bc5194081803e01fa036c7c70af201b203fca0d016a25d404080b306c62b5403f807d152616942d080e710ee20c40d181e500e1039e56a80b300fe06a443189f4810302cc1b18ad500fe01f4040859d27c207b4999882f105620c445b92c5110a0d843b189f5126226943e2950f159d02ce0598a32816b2b5405985c7016a272450689cd146632d403f89f506e258e4438887f1ea2269205ac0b50452039c0418081002603a45198a0d15522b141b18ec081d31bfc2428fc6816b2a4c2d49693016901de379818500ee060c018810303a1039e07386f92c39039e5498acf014a13ac53640b594da13ac56740b395aa024e18d8f1080ab1bec7a38932805309a402a8e0104d20154014884d0026184c37382070d0602d202ac02900aa02cc342868317cd015601482691b820f6434185610f32243402a8917110e004c7ba88710dae09a40278c83127633a202ac02900aa09a41328d830c2602cc341820680ab00a413287912b2a004c1348d7700aa35ac37386831ee900a6049802904d209940738d8280530994014809304d235d46c295330165024e014826901261a140748ded17d23c6c48688b504d2004c10980ed06c623cc30d925481db09a43428bbc81d319f4342866b01ce1b9c00984110f220f6c0748bbf06c61eec4b58879149a158415d91fd23ee3882074c7af1a95039e3bc8a250aae4ff2049c0290126004c134914d0f2a243445a82991bda039c3d78f9719d237d492a84ff0c31039e1348d42812709a41b180f3176100a6208802901ce03a4049828f01da340417b8d1081db184c55980ed06c603ce0598d5481db004c37383db02f619f40ef87ea81d30f6c862409384d2184c744809281cf00a420882651b3a02cc335867d1b5e0a3c6dc402984ca09a46c180e708221ad4134804f002603a49fd8ce91c224324486890b122e219c4438d4310e21ebc1b183712be245d48fe9319005209141c640e984d2013c641879104ca104414787d108221bcca55802281cf09a470040cd94c209a2027c04f051a32d4074828d14c2008c2088269019a03b407387132132089ca79876b0256381a074ca6100261ba414686130f22008c20880f30dda03a407a80cd0c121c4c84c937929e6093c1138b3f026612940bd81b904a903d6132879106d2565420880130dd2184c06686091446093c1ec8f7481e70994073826901da0da46ce826505ee360a076c67d00261ba412a8233181e13ac5fa40e988220a3c066c26500261ba413480e9019a493c5ef8254819b099413480e927f6004c3748613046605c406640e98dd2184c1b480e90cd6493c119856481d3184c6ca8d7b165a02ca073c26500261ba46158685046609a412a83691b3202cc6bf40cb94c2008a064c0890116032406594c681cb0a6c6f540e397ae2bbc0f68c0c805717e4337802a81c312e4ae182291955037e7188e3a814f1acc3578713014d03764e495cf004102e65f38de905c653e205bc6e70b3e0f6c0a68322816b158c7ba40b197a607b457440af8ca6046a04dc32704d1025638e847e811f1f3c10b408d88c61452043c7bf0a5502164e4867080ef182409040718af24fba037c573235d01b61ab8f0c801b0b44006406b939209a2034c69727b9017e1be82f480bb55ec67f405b8d2a09da013c517004d0166351909280a70d5cacb404fabde0992026c6a50afd011e37a821480831a848b6403f8ece092201ec01f1bd500e688b8f6a806f09747a140359b7639640f68b8e805f248c80d88bb296500a60f780ef0725009e120800080231f14a52400f8a2e0002005c5ab0b5a018a003c4b1220a115c1f584610ede3f7c0038ee713e5001e2588461220a115c7ef86f5003e15fc0448085000e0ab44e58151200500261a9802f004e00b44ed400580b2111c072928d0069000e34d82aa80030c94014800f22ba00448af800120d6051c79c800b098245940a2854314c20ea2000c129026a00dc85281c5000a00e479c804b21b600448af800f22ba00a400480030b9e000403c845d22ce01b4076803d1fca01040c7936e807b012c03c845d24a24d4c4038a2d153a39cc149831e807300a401c4005801e45740048003000200fc8b285e500da055c79c8005007a3f9201fc037214a00a48b191ef248e1fdc02f800f2bd2457201ed353241a201a01bc00f22ba00dc8b2803d02ae3ce4260800a807b00dc01485ed000500de043805b0022457c007915d0002135c0ee858b01b245841588083006e436c0df84bd01da546201bc00f22ba000c2e7815707a63ce201ac03b138100461fd800f005200240018001006a00447f2804f26a600dc835810b028e051454e8a2d072e119c0734037806a000400480111fca4d4c37f80030b5600a48b1800f22ba10c41fd8521006e3724257846700de42940ab8c44806f00a409a83fb000616fc2a64035800200244038fe5002300a48b1800f22ba10c400480030b9e12fc03680e3001613cc79c88ad028e4ac4b06906a801f000c2d2803522be00a48b18009000212fc21b800f115a22a43fa803722c200f47f290d31e72051c0ab906b21b614840df8010807b12a4403400f806a) (ReplayFast.packedGroup 6 0x1d4661800b179501d60228a610092104437980cd19d21dec3ca890d122e21c44b8404594c2008c02484110052099403b859f00ea0a641b180a7008a1e5203bca6100460124208802900f601143ca877b197d01160978045041227dc04f85ad0366253c12186f30192243405b8315062e01da03dca6100eb008c024802904862b22035c36b122e221c48a88d70ac207b42ee838f072613040e7807a809f109c91c9090806702041418247006500264dc80090fa1012603a806b009e09a4024406b80d6173c530802880d7032c64b806b0093032c02480759392032a024c61300ea15dc0fd808480171a1430983270ef6026c03a8265082200a4011800b0b5a19cc3ca890d122e2374443804900ce18a407183db06aa03a4072838c81c70f6c76a40498c261a143bd809b064e01d413284110f2a243446e8871122e221c00586f301c61b9c10e400b8ef61a141938265004600a42d684110ce61e5448b88871216219c48688b510e2237404d823300921bcc00580e3144a3c2c12c85f110a9038e6a191011b05002e2d68673081e1bcc19394f30ede0c343bd87951216219c1be8331066608e412d81350016464c0ae839f06be0b1c4c0400b8b5a19cc20794f3062e0c5418e8577041258649d4800b00ef01dc0194049864e53cc186837d0606204c198823904ba096c0a08f5d063a01240b193cc814b008c0574027864e009c73b40a381c602942d78dbb025e27240db8d1302ee17846b240699b7630b45c7836b137212146b280a3006a1f4403490911c7639dc4048a611a26562c1878958814735946dd836b0dfe08548f382e714c2344a004c0090445006e56b8179002e0fa437f80a300362a0482540ef94c2007c03a40e585c20ba463f40758f2200f400b800d00461a0c01480e500ea1acc134801d017646f4104812f279a43f44ae8f8f227253cc18a833723b656741c4826b25ba468a072c03d001a005c2b180a70d0609a44b08d82814f1dec667400d802e369c00b80210f22003468380a710961dec3ca8917110e327c7a88c18814f2e1400b879100420034057812f1a0e212c9f6837d03ca50fc00e8791007a158c70483d723b6029c2878d5a815f0274683400d8cce0032047c6ef015e023a071c1e512d102ee1ec803c80bb1f3c02e40b98046369a04ec3270046369c1938023013a30647208d5a813b0c9c010809d0172018c1548ab281730c9c0118e5e813b1dec19380230f2a245c443809d023a212c1c6409d8ef60c9c0118795121a21c40108c191cbe0ba4734909904e647f46ad40838482020a047c2272ce5022e8cc8e2c810316a437f80a509020f8425b405f82be05944ae886c807b020401e805f0f8e0d5c2bc87a70f06377a02fca61002e35cc045803d0f060a94009805f1bb22f9c66d8de905d21b84b388d3280bf022c02f82cf00790236a8788871ded022e0408dde81131ba421940818c7229845f38cdb04822984059803c80bf2f9c02f803d0f825a4c6f4801701020ba46b9408180be005c5308a910dfe1b5c0408dc11a66167cb374081802e35ca02fc05f002e35cc63986ed1bca2f9c0408dd91a6600f446a84711bbd017e00b805e8103005c3e0803d2706017e18180b914c2005c01e8a9100bd00f601e8deb14c2081a03dc2b701de02ea028c04300a101a6a0b809c80c302240459390808b16b4022405d8bd6023a02bcc2d046639aa028d209067218c4302860c807f00fc3508060807f1a843e280510dea00fc03489eb1e65014635086f50f8a1d4201fc7c5008600fc890804380a21bf40218057055a08b402e894302c20c7a02ec0570dfa010c110869500a20abc91382ad045a0e0411486a30d4203ec023801f14c20564ac5837d2b2243dc89a8f8122de097407140578086014407d86fd1ff2419c1a482fd046a1d1412689de8087015c530804280af014478384ab0952107c4ef40438d46257402886fd00ae1d147d5804280af1a5437e8057293258b48a540578d4203ec0108051008e1a8c02b83ab02c2250a02bc0212b22015c616405194c21a8c35080431366435c02e873d0e8a58b47fc805120a650840618a2b0515017602386a10d4603ec07e89b321ae010c02e82fd20a647fc11a86fd011a18ac00f869520960df4ac589df074202047fb858506461dac0aa80e480bb1bf402180fb0d42023434a801f0d4626cc02380ff1ff2414c7f991472b1630b455e805d221601ec8a9405d9cee01741208ccd03da2c7207ec6fd0d2a03f407fd4990ca624d4b16874c81fb1a8c023801f0d421a54000805d01fa000473b824119b2139467340fd803e1a846164043808618141a3926b0c1a354207dc0170d462a8203aca6108221bb453094070045002e005807501f60b5c03140fb82ea066207cc5611c8a013c64b407b84ce3cea002c07b000903d603d913c81e701ec44940bb80f602ea076d47f0b6903a68198da680330e6c9d8400980320022073c3510f7a0b3a05ac7c5252902ce1ab800e81070d4c00740818dde1d1a03fce3d180a090467b402f86ce00ba03ec365059101ee53089a500f62434073807f24d22ae403e89f50ef648143ca86850d1e2b3c5548a55051e011c4f0407d80fe01ec486966113e901ee041807d14da039c03d8485010209b4507828301661dc45298131064502ce24285a72c52453c6d181190645)) (q (ReplayFast.packedGroup 6 0x3fa011d5ef001500861a9800b80160184010802900c60dac003809b152e21fc530809525a2019a010c9c90092018c01980210056004c1b18095001604bc9d48177035221c443f838d0b3e008a015c0950b5204bc00383630f5e02e49b892ee8043025400580070042028c04c966e8043004c15f800b0132003403380cb14d226dc052801f04e61824507400b8092002c11b801301361be40038a6100ea018a005c0630016027401585ab008e1f2c006806700ae0b8404d8007284e0084042921080570034015808300c60274009800700ce23cc219887f25ca03f401a402b80160aa4033800d0026018c005809d014a0104056809b0055010600680130dee001c02c80412b2221fc04883d124b501067a3805900ce02bc9724021954a004a005c00b00ce0034014805d00c60b84003809b00920d04022804700ae0a82005c06700ba00342cf800b015a018c04d80fd0111002e04086f51366010439589be800f002c00386eb0019001e003805c8017001c045805d00c21b9c36e80ad003e010c48d400780b6002c0138007015a1b6c00f80a300d1002e00380ad0dd20032003c05b000e002c36b808100a2008404086d700a2040c00f40218c0603c2003c229000e043407c40078116013c00580550102029c06483e30082001c4cd80211e09002e36b800b003e1b7c02d808100a2003202dc08b00c1013e02380608017022c030804700b215f46e1800b017e013c530801700b6025404780ef06fa02948b791dd0482036403b400bad0e1b5c005408b8dc6017436b808b0dc202b436c801f0216002e080800a81e3140c078410b8e5a03e2005c94300161832080c603068e0a0c08041098066041e1a9800882071b7c0064101855a12a436940ff8f9a048a07ec9c9012901d61f6803280d714142458592804701ac03a82e9004503ee02b800c81f30034372806081e312142d381a10b261634016963681df00fc033407b885a01ea01ec451007903a621d803c81cb111401e40e3889e00f2070c6870079037e276803c81bb113401e40d9880600f2067c559007903362af803c81970d8c93b40078d46001a047c08f09d1032601f89b2818f19d40f340b98f5e3f1205bc5a1005102be00b8034810f139401e4027802e0bec3e68027003e021c05780b703aa4fa205bc027003e021c05781ff075902be4f382ca810f009c00f8ef513ce0bec3e686f90e9a03140434027804e035416280d70511009e10f82fb0f9a1be43a686b505f61be485c40098012009a056c0091cd5028e00480a280d30024034401b8012006a02bc00900ad02ae00480de814f00240704035801200d2052c0091ced028600483dc813f002417c409d80120e6204dc0091c7102660048496812b0024ac5408b80120d2a042c0092815020e004946e8103002456b407b8012159a03bc00919e501d60048d8080d7002470c4067801230b2031c0091b7501860048e7e80bb002470e404980123592022c0091cb100ce0048d1280630024620402980122e3a011c00917e5007e0048e7c801b0024659400b8df60f94adf4009803e008c00580091cbe49a448588671ab600344e48d0704823f04007835310950036530801f0012008c0058d071cbe020c04e40098052018c00f800b14c2003400485f1003e00cc014800b14c2003400485770109002600f8033005200240058a61001a00c414780670836067c03180ad29e6004c1a695430cce0c1a018c01f001600a453087910116004c757800d0012018c01890990e261a7420540318052067c019801f0016019c0569543216100a6019801f0016298400480230f220114018808b0f46244c1bf848513d21c0c84880288063002494b801f0016298400680090462011404a86f10c12018401980230e3e1214507925d118206844a890e7005a00c42e180d9028603c40cb865108be033c71740318012007c0058a61001a1bc424288c124ba0fa401985ab00621642022c01f001629840068009012a1bc4304806100661e2420d894b0e3e01142d5856900ba0294050822a808b00cc00f80f900121bc40198789003e002c530800d0836252c381828f00461e8c489837f00532acc0144033803e002c0048a61001a00cc1ca852d018d00ce0cf8009072a007c0058a61001a18240228a0f053a00cc0634045803e2984005884b0012011438187130046002c7348d5b1b4e2acc907836309e1011600f800b14c200240068609080e09cc0228789009208c40359199209e356a035c00b1a0d0126530801f008a1da400580af0012182437986cd0912122c2038281267a0e543c885a929561f44106878701b2026459140458012182437986cd0912122c5308407044e0a0400f800b10960e5400680230cba19940b486670d3a106c7578795122e221c02285a5009208342f685870b16490472d89a28093002c04e80b9023a4b4468240458f221f44a558062806353d42f94029993e11f473440219e1211ba004c01f0012037400588a10042002c55b80ab00522984183402981ba002c59540218012002c243400994c2037400480210016003480b80628013018c055800b1c8a15843cc848f01de10b40058e45154e2aac5bf8791137200243e88da70e5a01aa004c9b90f9a0d4ca3f80ed00620022011c00b003e3062005c04914c200a40118243159201140668a6104ca) (q (ReplayFast.packedGroup 6 0x105c2818544800b001c31c801d0016008c0128f1125520014394839b09b613642664005800e00947888023003a18e412b80010016003400f9631004e006426b85cd2b0a46d48d791ad26aa06ec87582c30c7e13248d48005236611747b54027800e18e40118025003e58c401381d90b2a16443b482d2804f008c012801f0c72002c01391af20f6147c8d84027800e0074b188f1107360e0c21581db0609007e0038f11003a18e412b800100160034b0282250032007a011c0070c72008c2bd8007003a002c0068f1125521ca4714839b09b600b2011c007003a002c0068023004a3c440138225005a38a2011c007004615ec013c007003a18e412b80010016003478880191c52581426b95851e59008e0068023004a38a401385d50bb6472a013c0071e2200740058029236a009c8794029800e4aa4788801d0c72095c000800b0c7e00a422e84c3005600b68d885d1235d00ae0038f11003a451c1c1830903760754391905d01ea3c4a014c01d001646cc878802783aa0e0a012c57b000d008e003801d0c72095c000800b001a474c71496050af6001c0008f1100ca174c1c181d521da190c879401f800201948e9851f20f90076003801d09060bac1be401d800e035c005801f00123dac00e91af0ae6039407491a920ae46aa010c0e92355007e003800b001e0034acb8a8d21d6034c2bd8f57235e008428d8efd0a06007c3df8f6b02e625042c7854323563cb403d88c51d490086069800b001a00948d885d31c52147c28e907b2356076408b96310b29007e003800b0af646bc3c283af0a061174231854b2352051c286903a803b002c00480dd1ed5006e00480e51ed500461be800f8126001a005c00701262984003800b01ce001c008800f001600fcace88550036532c181962f01da543405983bd006d006eace80110a2e446a008c007001600fcace800d06ee002457b93390d4a00442bd830304b2145c2a98001024e4732008c00706a21ef492f400f80160044a868af7063e49ac1d2800e8023001c005803f2b3a0c0c40980111eb5003e003800b007e007a005c0072b3a212c00580e10176006c12c800d06ee033c0099255117223844c38813003a46f48dd879d1372001c00788550006002c00fc00d06ee021c06f8e1a803b001cace884b0016038405d801b04b200341bb80cf0026495445c88e1130e204ca3f800f10aa1e0c004829f05ba007498383f526d626d437f83c1069a007c10090be803f001c097921b0f3a049200dc0070016212c0068377019a02ec00d857323760f1c98380e92381006e003800b001a0ddc06680090ae63dca007c007001618e400786ad0f8a3bf4005884b2b3a003412c877d06ee033c31c81670bf2038400980bb09fe144445c88e1113223a4312803d04ba0f52007c0072b3a212c00580e1075e059c05d91c52ab646f2005c00710965674006837700161a7c353885500360964009800f0482007c65f8ccf1a221ebc1b185db0119007e003869f10aa567400782410b7a145c2b786a7003e58bc032841301d9007e003869f10aa567400782410ade1a9c8cb8ccf05d2344200dc007001a0ddc2a9857b00161a7c42a86a72b3a565c89580b3232a096c1208279232e2464877400b800e547412c800d06ee002c2bd85532399002e003800b1eae215200ac9dd1841004617193ce801b01b400340098012001c0298097000e00344ae80bd0186030407b8073002a15cc77e87bf12820044010801b028e094a00dc0070ae615ac3c28a6108d60c84a7b85451346108400f4011800e03044a080110ad61e1407b895d002e031406180bd14c24d0c28194f70036546c0a383210ede268c035872720de007c0119195019a0e42011ca61002e0df4796401f94c2005c1be83771f6e2c5c000401b878a268c4954015800e03dc00a8dd10b4a01c200ac01b01ee03044ae8a61002e0df42f6801f028e50a40108377002a48e40e4402194c2005c1be90f9232a033479385d521dd0056530801706fa0ddc00a903f16c5007e07b801b00e6030405e8a6102de050c01690cc8037001c07b80db0182030c006879b02be15e46e8801b0642057c530815312ba005c1be8771277a53dc00f8fb7004202a484384cb15e2000485b907b047e12ca010ca61163d007e00b8a6100be465200dc0071ba21e6c06280c124723aec3b893bd0b2900361928007075e50e4025812902be01e42ba87a9018237443df87690312163a005c84b0cde5672004c357000f019c00480070cea02940058681015a006c0118026800f001c033801b001a00840148008800f00240058017000e007c7e5805d01a213ac022401f804600cc03381070015001e011803300ce006c0068009015a001c06380a4800f006c07d80ad00ce002400682e30042001c04d804906ca08ec00f8609068a006c07d80ad0e0600840039453013e48f2014c09b00fa0122013c0170362151c969402581a649d2010c021016d006e033800b2bde0024005802507ce02b4340801b00ba027c2cf800b000e0d4cae7809b009200bc01440258212002a00dc00b00360086ae7800a8013018401080670016005c01395ef03620c7c39580ad061a026c01280ab001200ac16a4009800e0294004866f00ee00c405083f680571a7420a40258016005c2b880272bde06c4a0792d305aa104c012813f028a) (ReplayFast.packedGroup 4 0xe0d5c9d18011000e0004002801d0016003474d800304ae0024007857b2b2e004c547801502821ccc0ae4015980e30ac5e9856d182202c49924009800e02d40004003800e3d5c000c01d2cda001c00c80150006120c00580091ed6005c000801b2352007c01c839f12c6008200dc4830016006a00fc007000630ac00580091ed6005c06e80e301d246bc8d991ab04e2415c1cf91908033001c241800b001200647b54015800e002c24180091ed600548d5801f0033037403740158906002c00480e91ed500160058639000a00242418f6b002a006400fd55b01ca46a200ac0050906002400e863904ae0004005801f236a581431f90152366008c35689df02ba0052011cf23000d007e00386390032136479187288033002c00480211ed50016003801d0c72095c000800b001a001428d926d1fa6547493287bf003249cc00f9425236a5814161841708ba4e742a181a51ed646a483d80db2bd2130c76187f1216e22242c5838b2359007e31c800b01aa06ec0ee81e103ae0d7c39490b720f643ac8c991b5020a03ac15a84c301e50066003800524da0df40038639000a00642b7951d009a007412b8001001600348da91af2c0a46c420b845d273a133c7b591a90076174403f83db02ba13f200cc00724ca15bc3c2801d0e52)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36541 : (runProg 6 (evenMask 217) (s36541,get4 s36541 0) p36541).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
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
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h28 h40 h42 h63 h64 h76 h82 h84 h90 h93 h94 h104 h109 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u106 := (R u42 Z2136 42)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u42 Z2971 42) 57) 62)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s36541 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3375,(R Z6997 u28 28),(R u1 Z3 1)⟩,⟨(R u76 Z791 76),(R Z4398 u93 93),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1771,(R Z5163 u84 84),Z1771,Z1771⟩,⟨(R u121 Z2535 121),(R (R Z5737 u63 63) u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3616,(R Z7254 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1053,Z4650,Z1053,Z1053⟩,⟨(R u109 Z1902 109),Z5266,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2679,Z5955,Z2679,Z2679⟩⟩,⟨⟨(R u1 Z392 1),Z3833,Z7472,(R u1 Z392 1)⟩,⟨(R Z1229 u84 84),Z4931,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 (R u42 Z2093 42) 57),(R (R Z5493 u63 63) u127 127),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨Z2821,Z6772,Z2821,Z2821⟩⟩,⟨⟨(R Z623 u45 45),(R (R Z4136 u84 84) u93 93),(R Z7633 u28 28),(R Z623 u45 45)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5048,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u109 Z2323 109),Z5606,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u57 Z3034 57),Z6852,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3441,Z7064,(R u65 Z25 65)⟩,⟨(R u1 Z823 1),Z4444,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1805,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1805,Z1805⟩,⟨(R Z2581 u58 58),Z5797,(R Z2581 u58 58),(R Z2581 u58 58)⟩⟩,⟨⟨Z291,Z3668,(R (R Z7310 u28 28) u82 82),Z291⟩,⟨Z1102,Z4684,Z1102,Z1102⟩,⟨Z1943,Z5303,Z1943,Z1943⟩,⟨Z2703,Z6714,Z2703,Z2703⟩⟩,⟨⟨(R u42 Z447 42),Z3875,(R Z7520 u82 82),(R u42 Z447 42)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z4966 u93 93),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2198,(R Z5517 u93 93),Z2198,Z2198⟩,⟨(R Z2872 u127 127),Z6792,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z675,(R Z4184 u84 84),Z7708,Z675⟩,⟨Z1650,(R Z5070 u84 84),Z1650,Z1650⟩,⟨(R u62 (R u42 Z2367 42) 62),Z5639,(R u62 (R u42 Z2367 42) 62),(R u62 (R u42 Z2367 42) 62)⟩,⟨Z3117,Z6872,Z3117,Z3117⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3495,Z7138,(R u1 Z42 1)⟩,⟨Z926,Z4486,Z926,Z926⟩,⟨(R u40 Z1829 40),Z5220,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2623,Z5840,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z320 71),Z3722,Z7370,(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),Z4716,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5431,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨Z2744,Z6731,Z2744,Z2744⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z3971 u63 63) u127 127),(R Z7550 u82 82),(R u76 Z529 76)⟩,⟨Z1390,Z4986,Z1390,Z1390⟩,⟨Z2232,(R Z5540 u93 93),Z2232,Z2232⟩,⟨Z2913,Z6812,Z2913,Z2913⟩⟩,⟨⟨(R u7 Z713 7),Z4236,(R Z7750 u28 28),(R u7 Z713 7)⟩,⟨(R u65 Z1694 65),(R (R Z5109 u84 84) u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u109 Z2429 109),(R (R Z5662 u63 63) u127 127),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨(R u126 Z3207 126),Z6919,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3546,(R Z7202 u82 82),(R u71 (R u65 Z115 65) 71)⟩,⟨Z976,Z4536,Z976,Z976⟩,⟨Z1859,Z5241,Z1859,Z1859⟩,⟨Z2663,Z5857,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z337 7),Z3780,Z7420,(R u7 Z337 7)⟩,⟨Z1193,(R Z4910 u84 84),Z1193,Z1193⟩,⟨(R u40 Z2036 40),Z5458,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u62 Z2783 62),Z6751,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u76 Z588 76),Z4098,(R Z7591 u28 28),(R u76 Z588 76)⟩,⟨Z1472,(R (R Z5011 u63 63) u127 127),Z1472,Z1472⟩,⟨(R u42 Z2254 42),(R (R (R Z5583 u63 63) u93 93) u127 127),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u57 Z2946 57),Z6832,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z749 71),Z4344,Z7780,(R u71 Z749 71)⟩,⟨Z1739,(R Z5133 u84 84),Z1739,Z1739⟩,⟨Z2486,Z5702,Z2486,Z2486⟩,⟨Z3326,(R Z6955 u82 82),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3384,Z7014,(R u1 Z7 1)⟩,⟨(R u76 Z797 76),(R Z4416 u93 93),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1787,(R Z5174 u84 84),Z1787,Z1787⟩,⟨(R u121 Z2544 121),(R (R Z5742 u63 63) u127 127),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3620,Z7261,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1074 u93 93),Z4660,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u109 Z1911 109),Z5281,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2683,Z6043,Z2683,Z2683⟩⟩,⟨⟨(R u1 Z405 1),Z3854,(R (R Z7491 u28 28) u82 82),(R u1 Z405 1)⟩,⟨(R Z1233 u84 84),Z4935,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u42 Z2141 42),Z5500,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z2829,Z6777,Z2829,Z2829⟩⟩,⟨⟨(R Z646 u93 93),(R Z4144 u84 84),(R Z7650 u28 28),(R Z646 u93 93)⟩,⟨Z1614,(R (R Z5053 u63 63) u127 127),Z1614,Z1614⟩,⟨(R u109 Z2334 109),Z5620,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨(R u121 Z3058 121),Z6857,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3449,Z7073,(R u65 Z29 65)⟩,⟨(R u65 Z851 65),Z4456,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1816,(R Z5190 u84 84),Z1816,Z1816⟩,⟨(R Z2586 u58 58),(R (R Z5801 u63 63) u127 127),(R Z2586 u58 58),(R Z2586 u58 58)⟩⟩,⟨⟨Z295,Z3689,Z7325,Z295⟩,⟨(R (R Z1124 u82 82) u94 94),(R (R Z4691 u63 63) u127 127),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨Z1957,Z5307,Z1957,Z1957⟩,⟨Z2713,Z6718,Z2713,Z2713⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z3879,(R (R Z7525 u28 28) u82 82),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1353,(R Z4972 u93 93),Z1353,Z1353⟩,⟨Z2209,(R Z5521 u93 93),Z2209,Z2209⟩,⟨(R Z2876 u127 127),(R Z6797 u82 82),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z680,Z4193,(R Z7733 u28 28),Z680⟩,⟨(R Z1654 u94 94),(R Z5089 u84 84),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z5643,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨(R Z3121 u122 122),Z6880,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3505,Z7152,(R u65 Z62 65)⟩,⟨Z940,Z4496,Z940,Z940⟩,⟨Z1834,(R Z5226 u93 93),Z1834,Z1834⟩,⟨Z2637,Z5844,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z325 71),Z3750,Z7381,(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),Z4722,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1993 7),Z5437,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2758,Z6737,Z2758,Z2758⟩⟩,⟨⟨(R u76 Z575 76),Z4064,(R Z7568 u28 28),(R u76 Z575 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R (R Z4990 u63 63) u127 127),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2238,(R Z5556 u93 93),Z2238,Z2238⟩,⟨Z2926,Z6817,Z2926,Z2926⟩⟩,⟨⟨(R u7 Z720 7),Z4246,(R Z7755 u28 28),(R u7 Z720 7)⟩,⟨(R u65 Z1701 65),(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u109 Z2438 109),(R (R Z5679 u63 63) u127 127),(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨(R u126 Z3303 126),Z6925,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨Z141,Z3574,Z7216,Z141⟩,⟨Z983,Z4546,Z983,Z983⟩,⟨(R Z1867 u104 104),Z5245,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2667,(R (R Z5861 u63 63) u127 127),Z2667,Z2667⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z3789,Z7441,(R u40 (R u7 Z341 7) 40)⟩,⟨Z1200,(R Z4916 u84 84),Z1200,Z1200⟩,⟨(R u40 Z2043 40),(R (R Z5463 u63 63) u127 127),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u62 Z2790 62),Z6755,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u76 Z592 76),Z4106,(R Z7596 u28 28),(R u76 Z592 76)⟩,⟨(R u62 Z1515 62),Z5026,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2273,Z5589,Z2273,Z2273⟩,⟨(R u121 Z2956 121),Z6838,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z768,Z4356,Z7801,Z768⟩,⟨Z1751,(R Z5139 u84 84),Z1751,Z1751⟩,⟨Z2499,(R (R Z5706 u63 63) u127 127),Z2499,Z2499⟩,⟨Z3335,Z6964,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3390,Z7046,(R u1 Z16 1)⟩,⟨(R u76 Z801 76),Z4421,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1792,(R Z5178 u84 84),Z1792,Z1792⟩,⟨(R u121 Z2551 121),(R (R Z5746 u63 63) u127 127),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z267,Z3644,Z7276,Z267⟩,⟨Z1079,(R (R Z4670 u63 63) u127 127),Z1079,Z1079⟩,⟨(R u40 Z1925 40),Z5294,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2689,Z6067,Z2689,Z2689⟩⟩,⟨⟨(R u65 Z422 65),Z3861,(R Z7497 u82 82),(R u65 Z422 65)⟩,⟨(R u57 Z1250 57),Z4954,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R u42 Z2157 42) u58 58),(R (R Z5507 u63 63) u127 127),(R (R u42 Z2157 42) u58 58),(R (R u42 Z2157 42) u58 58)⟩,⟨(R Z2850 u63 63),Z6782,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z656,(R Z4166 u84 84),Z7672,Z656⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5058 u84 84),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R u109 Z2345 109) u125 125),(R (R Z5624 u63 63) u127 127),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3071,Z6862,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3456,(R Z7097 u28 28),(R u65 Z33 65)⟩,⟨(R Z859 u82 82),(R (R Z4466 u63 63) u127 127),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1820,Z5209,Z1820,Z1820⟩,⟨(R (R Z2608 u82 82) u122 122),Z5808,(R (R Z2608 u82 82) u122 122),(R (R Z2608 u82 82) u122 122)⟩⟩,⟨⟨(R u7 Z306 7),Z3696,Z7339,(R u7 Z306 7)⟩,⟨Z1129,Z4700,Z1129,Z1129⟩,⟨(R Z1972 u104 104),(R (R Z5311 u63 63) u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2717 u84 84),Z6722,(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z3915,(R Z7531 u82 82),(R u90 (R u76 Z480 76) 90)⟩,⟨(R Z1363 u28 28),(R Z4976 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2217,(R Z5530 u93 93),Z2217,Z2217⟩,⟨(R u40 Z2888 40),(R Z6803 u82 82),(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R Z699 u94 94),Z4204,(R Z7738 u28 28),(R Z699 u94 94)⟩,⟨Z1659,(R Z5097 u84 84),Z1659,Z1659⟩,⟨Z2401,Z5647,Z2401,Z2401⟩,⟨(R u62 Z3181 62),(R Z6887 u82 82),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3519,(R Z7178 u28 28),(R u65 Z68 65)⟩,⟨(R Z964 u84 84),Z4508,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1842,(R Z5231 u93 93),Z1842,Z1842⟩,⟨Z2645,Z5848,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z329 71),Z3757,(R Z7398 u82 82),(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),(R (R Z4728 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2016 71),Z5445,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2769 u125 125),Z6741,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u76 Z580 76),Z4074,(R Z7578 u28 28),(R u76 Z580 76)⟩,⟨(R u76 Z1430 76),Z5000,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2242,(R Z5569 u93 93),Z2242,Z2242⟩,⟨(R Z2930 u104 104),Z6822,(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4316 u93 93),(R Z7766 u28 28),(R u71 Z733 71)⟩,⟨Z1712,(R Z5121 u84 84),Z1712,Z1712⟩,⟨(R u40 Z2459 40),Z5693,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨(R Z3315 u127 127),(R Z6936 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3591,Z7227,(R Z166 u12 12)⟩,⟨(R Z996 u28 28),Z4594,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1871,Z5256,Z1871,Z1871⟩,⟨Z2671,(R (R Z5865 u63 63) u127 127),Z2671,Z2671⟩⟩,⟨⟨(R u71 Z361 71),Z3805,(R Z7451 u28 28),(R u71 Z361 71)⟩,⟨Z1207,(R (R (R Z4920 u63 63) u84 84) u127 127),Z1207,Z1207⟩,⟨(R u40 Z2049 40),Z5478,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u126 Z2806 126),Z6760,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u76 Z596 76),Z4116,Z7605,(R u76 Z596 76)⟩,⟨Z1554,Z5037,Z1554,Z1554⟩,⟨(R u76 Z2277 76),Z5596,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u121 Z2963 121),(R Z6842 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4365 u63 63) u127 127),Z7822,(R Z779 u12 12)⟩,⟨(R Z1760 u106 106),(R Z5145 u84 84),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2504 u104 104),Z5722,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3351,(R Z6972 u28 28),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3425,Z7055,(R u65 Z21 65)⟩,⟨Z808,Z4434,Z808,Z808⟩,⟨Z1797,(R (R (R Z5182 u63 63) u84 84) u127 127),Z1797,Z1797⟩,⟨Z2566,Z5750,Z2566,Z2566⟩⟩,⟨⟨Z287,Z3656,(R Z7297 u28 28),Z287⟩,⟨Z1095,Z4676,Z1095,Z1095⟩,⟨(R u40 Z1935 40),Z5299,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2695,Z6443,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z430 65),Z3866,(R Z7508 u82 82),(R u65 Z430 65)⟩,⟨(R u121 Z1276 121),Z4961,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R u42 Z2162 42) u58 58),(R Z5512 u93 93),(R (R u42 Z2162 42) u58 58),(R (R u42 Z2162 42) u58 58)⟩,⟨Z2857,Z6787,Z2857,Z2857⟩⟩,⟨⟨Z665,(R Z4176 u84 84),(R Z7694 u28 28),Z665⟩,⟨Z1640,(R Z5064 u84 84),Z1640,Z1640⟩,⟨(R u62 (R u42 Z2360 42) 62),Z5635,(R u62 (R u42 Z2360 42) 62),(R u62 (R u42 Z2360 42) 62)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6867,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3472,Z7121,(R u1 Z38 1)⟩,⟨Z917,Z4472,Z917,Z917⟩,⟨(R u40 Z1824 40),Z5215,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2613,Z5814,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z316 7),Z3712,(R Z7354 u28 28),(R u7 Z316 7)⟩,⟨(R u7 Z1139 7),(R (R Z4707 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1976 u104 104),(R Z5424 u93 93),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2729,Z6727,Z2729,Z2729⟩⟩,⟨⟨(R Z515 u12 12),Z3939,(R Z7544 u82 82),(R Z515 u12 12)⟩,⟨Z1369,Z4980,Z1369,Z1369⟩,⟨Z2223,(R Z5536 u93 93),Z2223,Z2223⟩,⟨Z2905,(R Z6808 u28 28),Z2905,Z2905⟩⟩,⟨⟨(R Z704 u94 94),Z4218,(R Z7742 u28 28),(R Z704 u94 94)⟩,⟨(R u1 Z1669 1),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R Z2425 u45 45) u63 63),(R (R Z5651 u63 63) u127 127),(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩,⟨(R u62 Z3193 62),Z6894,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3528,Z7189,(R u7 (R u1 Z89 1) 7)⟩,⟨Z969,Z4528,Z969,Z969⟩,⟨Z1852,Z5235,Z1852,Z1852⟩,⟨Z2656,(R (R Z5852 u63 63) u127 127),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z333 71),Z3763,Z7412,(R u71 Z333 71)⟩,⟨(R u71 Z1175 71),(R Z4904 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2022 71),Z5452,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2774 62),Z6746,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u76 Z584 76),Z4086,Z7586,(R u76 Z584 76)⟩,⟨(R u76 Z1439 76),Z5006,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2247,(R Z5574 u93 93),Z2247,Z2247⟩,⟨(R u57 Z2941 57),Z6827,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z742 71),Z4328,Z7772,(R u71 Z742 71)⟩,⟨(R u42 Z1726 42),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u40 Z2469 40),(R (R Z5697 u63 63) u127 127),(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3321,(R (R Z6949 u28 28) u82 82),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3596,Z7244,(R Z190 u84 84)⟩,⟨Z1041,Z4610,Z1041,Z1041⟩,⟨(R Z1895 u45 45),Z5262,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨Z2675,Z5869,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z366 71),Z3824,Z7458,(R u71 Z366 71)⟩,⟨Z1222,Z4925,Z1222,Z1222⟩,⟨(R u40 Z2055 40),Z5489,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u126 Z2813 126),Z6764,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z602,(R Z4122 u84 84),Z7616,Z602⟩,⟨Z1564,(R (R Z5041 u63 63) u127 127),Z1564,Z1564⟩,⟨(R u76 Z2287 76),Z5602,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u57 Z3021 57),(R Z6847 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z784 u12 12),(R Z4372 u93 93),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1764 u106 106),(R Z5159 u84 84),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u57 Z2509 57),Z5733,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3357,Z6988,Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3376,(R Z6999 u28 28),(R u1 Z4 1)⟩,⟨Z794,(R Z4402 u93 93),Z794,Z794⟩,⟨Z1773,(R (R (R Z5164 u63 63) u84 84) u127 127),Z1773,Z1773⟩,⟨(R u121 Z2538 121),Z5739,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3617,(R Z7255 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1056,Z4652,Z1056,Z1056⟩,⟨Z1903,(R (R Z5267 u63 63) u127 127),Z1903,Z1903⟩,⟨Z2680,Z6003,Z2680,Z2680⟩⟩,⟨⟨(R u1 Z396 1),Z3835,Z7483,(R u1 Z396 1)⟩,⟨(R Z1230 u84 84),Z4932,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5495,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z2825,Z6773,Z2825,Z2825⟩⟩,⟨⟨(R u109 Z629 109),(R Z4138 u84 84),Z7634,(R u109 Z629 109)⟩,⟨(R Z1604 u127 127),(R (R Z5050 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 Z2325 109),(R (R Z5607 u63 63) u127 127),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u121 Z3046 121),Z6853,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3443,(R Z7068 u82 82),(R u65 Z26 65)⟩,⟨(R u1 Z825 1),Z4448,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1813,(R Z5187 u84 84),Z1813,Z1813⟩,⟨(R Z2582 u58 58),Z5798,(R Z2582 u58 58),(R Z2582 u58 58)⟩⟩,⟨⟨Z292,Z3670,(R Z7311 u82 82),Z292⟩,⟨Z1105,Z4686,Z1105,Z1105⟩,⟨Z1949,Z5304,Z1949,Z1949⟩,⟨Z2704,Z6715,Z2704,Z2704⟩⟩,⟨⟨(R u42 Z458 42),Z3876,(R (R Z7522 u28 28) u82 82),(R u42 Z458 42)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R Z4967 u93 93),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨Z2204,(R Z5518 u93 93),Z2204,Z2204⟩,⟨(R Z2873 u127 127),(R Z6793 u82 82),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z676,(R (R (R Z4186 u63 63) u84 84) u127 127),Z7710,Z676⟩,⟨Z1651,(R Z5071 u84 84),Z1651,Z1651⟩,⟨(R u62 Z2368 62),Z5640,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R Z3118 u122 122),Z6873,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3498,Z7141,(R u1 Z43 1)⟩,⟨Z928,Z4488,Z928,Z928⟩,⟨(R u40 Z1830 40),(R (R Z5221 u63 63) u127 127),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2632,Z5841,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z321 71),Z3725,Z7375,(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),(R (R Z4718 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5432,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨Z2746,Z6732,Z2746,Z2746⟩⟩,⟨⟨Z545,(R Z4052 u84 84),(R Z7551 u82 82),Z545⟩,⟨Z1391,Z4987,Z1391,Z1391⟩,⟨Z2233,(R (R (R Z5541 u63 63) u93 93) u127 127),Z2233,Z2233⟩,⟨Z2917,Z6814,Z2917,Z2917⟩⟩,⟨⟨(R u7 Z714 7),Z4240,(R Z7751 u28 28),(R u7 Z714 7)⟩,⟨(R u65 Z1695 65),(R (R Z5110 u84 84) u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u109 Z2431 109),Z5673,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z6920,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3547,(R Z7204 u82 82),(R u71 (R u65 Z125 65) 71)⟩,⟨Z977,Z4540,Z977,Z977⟩,⟨Z1860,Z5242,Z1860,Z1860⟩,⟨Z2664,Z5858,Z2664,Z2664⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z3782,(R Z7424 u28 28),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1195,(R Z4912 u84 84),Z1195,Z1195⟩,⟨(R u40 Z2038 40),Z5459,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u62 Z2786 62),Z6752,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u76 Z589 76),Z4100,(R Z7593 u28 28),(R u76 Z589 76)⟩,⟨(R u62 Z1504 62),Z5022,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u42 Z2256 42),(R (R (R Z5585 u63 63) u93 93) u127 127),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u57 Z2947 57),Z6833,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z751 71),Z4348,Z7791,(R u71 Z751 71)⟩,⟨Z1741,(R Z5135 u84 84),Z1741,Z1741⟩,⟨Z2487,Z5703,Z2487,Z2487⟩,⟨Z3327,Z6960,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3385,Z7018,(R u1 Z12 1)⟩,⟨Z798,(R (R (R Z4418 u63 63) u93 93) u127 127),Z798,Z798⟩,⟨Z1788,(R Z5175 u84 84),Z1788,Z1788⟩,⟨(R u121 Z2547 121),Z5743,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3633,Z7262,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1075 u93 93),Z4662,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u109 Z1914 109),Z5282,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2684,(R Z6047 u82 82),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z415 65),Z3858,(R Z7492 u82 82),(R u65 Z415 65)⟩,⟨(R Z1234 u84 84),(R (R Z4936 u63 63) u127 127),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u42 Z2147 42),(R (R Z5502 u63 63) u127 127),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z2832,Z6778,Z2832,Z2832⟩⟩,⟨⟨Z652,(R Z4146 u84 84),Z7656,Z652⟩,⟨Z1620,Z5054,Z1620,Z1620⟩,⟨(R u109 Z2336 109),Z5621,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨(R u121 Z3059 121),Z6859,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3451,Z7075,(R u65 Z30 65)⟩,⟨(R u65 Z853 65),Z4460,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1817,(R (R (R Z5191 u63 63) u84 84) u127 127),Z1817,Z1817⟩,⟨Z2589,Z5804,Z2589,Z2589⟩⟩,⟨⟨Z296,Z3690,Z7330,Z296⟩,⟨(R Z1126 u94 94),(R (R Z4692 u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1968,Z5308,Z1968,Z1968⟩,⟨(R Z2714 u84 84),Z6719,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u90 Z472 90),Z3881,(R (R Z7527 u28 28) u82 82),(R u90 Z472 90)⟩,⟨Z1355,(R Z4973 u93 93),Z1355,Z1355⟩,⟨Z2210,(R Z5525 u93 93),Z2210,Z2210⟩,⟨(R Z2877 u127 127),(R Z6799 u82 82),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z683,Z4195,(R Z7734 u28 28),Z683⟩,⟨(R Z1655 u94 94),(R Z5093 u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u126 Z2388 126),Z5644,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R Z3123 u122 122),Z6881,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3508,Z7154,(R u65 Z63 65)⟩,⟨Z942,Z4502,Z942,Z942⟩,⟨(R u40 Z1835 40),(R Z5228 u93 93),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2640,Z5845,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z326 71),Z3753,Z7384,(R u71 Z326 71)⟩,⟨(R u71 Z1163 71),Z4724,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1995 7),Z5438,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2761,(R Z6738 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u76 Z576 76),(R Z4066 u93 93),Z7569,(R u76 Z576 76)⟩,⟨(R u90 Z1424 90),Z4991,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2239,(R (R (R Z5558 u63 63) u93 93) u127 127),Z2239,Z2239⟩,⟨(R Z2927 u104 104),Z6818,(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨(R u7 Z722 7),Z4248,(R Z7763 u28 28),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),(R Z5116 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u109 Z2440 109),Z5689,(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨(R u126 Z3304 126),Z6928,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3575,(R Z7217 u28 28),(R Z162 u12 12)⟩,⟨Z986,(R (R Z4550 u63 63) u127 127),Z986,Z986⟩,⟨Z1868,(R (R Z5246 u63 63) u127 127),Z1868,Z1868⟩,⟨Z2668,(R (R Z5862 u63 63) u127 127),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z342 7),Z3799,(R Z7444 u28 28),(R u7 Z342 7)⟩,⟨Z1203,(R Z4917 u84 84),Z1203,Z1203⟩,⟨(R u40 Z2044 40),Z5474,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u62 Z2792 62),Z6756,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u76 Z593 76),Z4110,Z7598,(R u76 Z593 76)⟩,⟨(R u62 Z1516 62),Z5027,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2274,Z5591,Z2274,Z2274⟩,⟨(R u121 Z2957 121),(R Z6839 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z772,Z4358,Z7806,Z772⟩,⟨Z1754,(R Z5141 u84 84),Z1754,Z1754⟩,⟨(R Z2501 u104 104),(R (R Z5707 u63 63) u127 127),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3337,Z6965,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3413,Z7049,(R u1 Z18 1)⟩,⟨(R u76 Z802 76),Z4423,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1793,(R Z5179 u84 84),Z1793,Z1793⟩,⟨Z2560,Z5747,Z2560,Z2560⟩⟩,⟨⟨Z268,Z3645,(R Z7293 u82 82),Z268⟩,⟨Z1080,(R (R Z4671 u63 63) u127 127),Z1080,Z1080⟩,⟨(R u40 Z1928 40),Z5295,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2691,Z6299,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z424 65),Z3862,(R Z7499 u82 82),(R u65 Z424 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z4955,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R (R u42 Z2159 42) u58 58),(R (R Z5508 u63 63) u127 127),(R (R u42 Z2159 42) u58 58),(R (R u42 Z2159 42) u58 58)⟩,⟨Z2852,(R Z6783 u28 28),Z2852,Z2852⟩⟩,⟨⟨Z657,(R Z4168 u84 84),(R Z7688 u28 28),Z657⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5059 u84 84) u93 93),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R (R u109 Z2346 109) u125 125),Z5632,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6863,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3469,Z7100,(R u65 Z34 65)⟩,⟨Z877,(R (R Z4467 u63 63) u127 127),Z877,Z877⟩,⟨Z1821,Z5210,Z1821,Z1821⟩,⟨(R (R Z2610 u82 82) u122 122),Z5811,(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩⟩,⟨⟨(R u7 Z309 7),Z3707,Z7344,(R u7 Z309 7)⟩,⟨(R u7 Z1132 7),Z4702,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1973 u104 104),(R (R Z5312 u63 63) u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2718 u84 84),Z6723,(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R u90 Z483 90),Z3923,(R Z7532 u82 82),(R u90 Z483 90)⟩,⟨(R Z1364 u28 28),(R Z4977 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2220,(R (R (R Z5531 u63 63) u93 93) u127 127),Z2220,Z2220⟩,⟨(R u40 Z2894 40),(R Z6804 u82 82),(R u40 Z2894 40),(R u40 Z2894 40)⟩⟩,⟨⟨(R Z701 u94 94),Z4206,(R Z7739 u28 28),(R Z701 u94 94)⟩,⟨(R u1 Z1663 1),(R Z5098 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2406,Z5648,Z2406,Z2406⟩,⟨(R u62 Z3182 62),Z6888,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3521,Z7179,(R u65 Z70 65)⟩,⟨(R Z966 u84 84),(R (R Z4510 u63 63) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1846,(R Z5232 u93 93),Z1846,Z1846⟩,⟨Z2646,(R (R Z5849 u63 63) u127 127),Z2646,Z2646⟩⟩,⟨⟨(R u71 Z330 71),Z3759,(R Z7400 u82 82),(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),(R (R Z4730 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2018 71),Z5447,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2770 u125 125),Z6742,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u76 Z581 76),Z4076,Z7579,(R u76 Z581 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R (R Z5001 u63 63) u127 127),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u42 Z2243 42),(R Z5570 u93 93),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u57 Z2938 57),Z6823,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z736 71),Z4320,(R Z7767 u28 28),(R u71 Z736 71)⟩,⟨(R u42 Z1714 42),(R Z5122 u84 84),(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨Z2461,Z5694,Z2461,Z2461⟩,⟨Z3317,Z6937,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3593,(R Z7228 u28 28),(R u76 Z178 76)⟩,⟨Z1023,Z4596,Z1023,Z1023⟩,⟨Z1874,(R (R Z5257 u63 63) u127 127),Z1874,Z1874⟩,⟨Z2672,Z5866,Z2672,Z2672⟩⟩,⟨⟨(R u71 Z362 71),Z3806,(R Z7452 u28 28),(R u71 Z362 71)⟩,⟨Z1210,Z4922,Z1210,Z1210⟩,⟨(R u40 Z2052 40),Z5479,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u126 Z2807 126),Z6761,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z4118 u63 63) u127 127),Z7610,(R u76 Z597 76)⟩,⟨Z1555,Z5038,Z1555,Z1555⟩,⟨(R u76 Z2278 76),(R (R Z5597 u63 63) u127 127),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6844 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4366 u63 63) u127 127),Z7827,(R Z780 u12 12)⟩,⟨Z1761,(R Z5146 u84 84),Z1761,Z1761⟩,⟨(R Z2505 u104 104),Z5723,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3352,Z6973,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3427,Z7056,(R u65 Z22 65)⟩,⟨Z811,Z4441,Z811,Z811⟩,⟨Z1799,(R Z5183 u84 84),Z1799,Z1799⟩,⟨Z2572,(R (R Z5751 u63 63) u127 127),Z2572,Z2572⟩⟩,⟨⟨Z288,Z3661,Z7298,Z288⟩,⟨Z1098,Z4681,Z1098,Z1098⟩,⟨(R u40 Z1936 40),Z5300,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2697,(R Z6535 u28 28),Z2697,Z2697⟩⟩,⟨⟨(R u65 Z431 65),Z3868,(R (R Z7512 u28 28) u82 82),(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),Z4963,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2189,(R Z5514 u93 93),Z2189,Z2189⟩,⟨Z2858,Z6789,Z2858,Z2858⟩⟩,⟨⟨Z666,(R Z4178 u84 84),(R Z7695 u28 28),Z666⟩,⟨Z1641,(R Z5066 u84 84),Z1641,Z1641⟩,⟨(R u62 Z2362 62),Z5636,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3105,Z6868,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3475,(R Z7128 u28 28),(R u1 Z39 1)⟩,⟨Z919,Z4477,Z919,Z919⟩,⟨(R u40 Z1825 40),Z5216,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2616,(R (R Z5816 u63 63) u127 127),Z2616,Z2616⟩⟩,⟨⟨(R u7 Z317 7),Z3713,(R Z7355 u28 28),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),(R (R Z4708 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1977,(R Z5425 u93 93),Z1977,Z1977⟩,⟨Z2735,Z6728,Z2735,Z2735⟩⟩,⟨⟨(R Z518 u12 12),Z3947,(R Z7546 u82 82),(R Z518 u12 12)⟩,⟨Z1378,Z4982,Z1378,Z1378⟩,⟨Z2224,(R Z5537 u93 93),Z2224,Z2224⟩,⟨Z2908,Z6809,Z2908,Z2908⟩⟩,⟨⟨Z705,Z4228,(R Z7744 u28 28),Z705⟩,⟨(R u1 Z1672 1),(R (R Z5102 u84 84) u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2426 u63 63),(R (R Z5652 u63 63) u127 127),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨(R (R u62 (R Z3194 u58 58) 62) u64 64),Z6897,(R (R u62 (R Z3194 u58 58) 62) u64 64),(R (R u62 (R Z3194 u58 58) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3531,Z7191,(R u7 (R u1 Z99 1) 7)⟩,⟨Z971,Z4530,Z971,Z971⟩,⟨Z1853,Z5236,Z1853,Z1853⟩,⟨Z2660,Z5854,Z2660,Z2660⟩⟩,⟨⟨Z334,Z3775,(R Z7413 u28 28),Z334⟩,⟨Z1182,(R Z4906 u84 84),Z1182,Z1182⟩,⟨(R u71 Z2023 71),(R (R Z5453 u63 63) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2777 62),Z6747,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u76 Z585 76),Z4088,(R Z7588 u28 28),(R u76 Z585 76)⟩,⟨Z1461,Z5008,Z1461,Z1461⟩,⟨Z2248,(R (R (R Z5576 u63 63) u93 93) u127 127),Z2248,Z2248⟩,⟨(R u57 Z2942 57),(R Z6829 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z745 71),Z4334,Z7774,(R u71 Z745 71)⟩,⟨(R u42 Z1729 42),(R Z5127 u84 84),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u40 Z2472 40),Z5699,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3323,(R Z6950 u82 82),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z194,Z3613,(R Z7248 u28 28),Z194⟩,⟨Z1044,Z4614,Z1044,Z1044⟩,⟨(R Z1897 u45 45),Z5263,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2676,(R (R Z5870 u63 63) u127 127),Z2676,Z2676⟩⟩,⟨⟨(R u71 Z368 71),Z3827,Z7461,(R u71 Z368 71)⟩,⟨Z1223,Z4926,Z1223,Z1223⟩,⟨(R u40 Z2056 40),Z5490,(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R u126 Z2815 126),Z6766,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z605,(R Z4124 u84 84),Z7617,Z605⟩,⟨(R Z1600 u93 93),Z5043,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u76 Z2288 76),Z5603,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u57 Z3022 57),Z6848,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z785 76),(R Z4376 u93 93),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1765,(R Z5160 u84 84),Z1765,Z1765⟩,⟨(R u57 Z2512 57),Z5734,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3359,(R Z6992 u28 28),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3380,(R Z7000 u28 28),(R u1 Z5 1)⟩,⟨(R u76 Z795 76),(R Z4410 u93 93),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1779,(R Z5172 u84 84),Z1779,Z1779⟩,⟨(R u121 Z2541 121),Z5740,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3618,(R Z7256 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1070 u93 93),Z4654,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u109 Z1905 109),Z5278,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2681,Z6007,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z398 1),Z3839,(R Z7489 u82 82),(R u1 Z398 1)⟩,⟨(R Z1231 u84 84),Z4933,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5496,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z2826,Z6775,Z2826,Z2826⟩⟩,⟨⟨(R u109 Z632 109),(R Z4140 u84 84),Z7637,(R u109 Z632 109)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5051,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u109 Z2326 109),Z5618,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u121 Z3047 121),Z6854,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3445,Z7069,(R u65 Z27 65)⟩,⟨(R u1 Z827 1),Z4450,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1814,(R Z5188 u84 84),Z1814,Z1814⟩,⟨(R Z2584 u58 58),Z5799,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨Z293,Z3672,(R Z7322 u28 28),Z293⟩,⟨Z1118,Z4688,Z1118,Z1118⟩,⟨Z1955,Z5305,Z1955,Z1955⟩,⟨Z2706,Z6716,Z2706,Z2706⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z3877,(R (R Z7523 u28 28) u82 82),(R (R Z461 u12 12) u26 26)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R Z4968 u93 93),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨Z2207,(R Z5519 u93 93),Z2207,Z2207⟩,⟨Z2874,(R Z6795 u82 82),Z2874,Z2874⟩⟩,⟨⟨Z678,(R (R (R Z4187 u63 63) u84 84) u127 127),Z7714,Z678⟩,⟨Z1652,(R (R (R Z5072 u63 63) u84 84) u127 127),Z1652,Z1652⟩,⟨(R u126 (R u109 Z2377 109) 126),Z5641,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨(R Z3119 u122 122),Z6878,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3501,Z7143,(R u1 Z44 1)⟩,⟨Z932,Z4490,Z932,Z932⟩,⟨(R u40 Z1831 40),(R Z5222 u93 93),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2634,(R (R Z5842 u63 63) u127 127),Z2634,Z2634⟩⟩,⟨⟨(R u71 Z322 71),Z3729,Z7377,(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),(R (R Z4719 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1990 7),Z5434,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2748,Z6733,Z2748,Z2748⟩⟩,⟨⟨(R u76 Z573 76),Z4056,(R Z7553 u82 82),(R u76 Z573 76)⟩,⟨Z1392,Z4988,Z1392,Z1392⟩,⟨Z2236,(R Z5552 u93 93),Z2236,Z2236⟩,⟨Z2922,Z6815,Z2922,Z2922⟩⟩,⟨⟨(R u7 Z716 7),Z4242,(R Z7752 u28 28),(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),(R (R Z5111 u84 84) u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2432,Z5676,Z2432,Z2432⟩,⟨(R u126 Z3301 126),(R Z6922 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3550,(R (R Z7205 u28 28) u82 82),(R u71 (R u65 Z126 65) 71)⟩,⟨Z980,Z4542,Z980,Z980⟩,⟨(R Z1865 u104 104),Z5243,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2665,(R (R Z5859 u63 63) u127 127),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z339 7),Z3783,(R Z7434 u28 28),(R u7 Z339 7)⟩,⟨Z1197,(R Z4914 u84 84),Z1197,Z1197⟩,⟨(R u40 Z2041 40),Z5461,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u62 Z2787 62),Z6753,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u76 Z590 76),Z4102,(R Z7594 u28 28),(R u76 Z590 76)⟩,⟨(R u62 Z1509 62),Z5023,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2259,(R (R (R Z5586 u63 63) u93 93) u127 127),Z2259,Z2259⟩,⟨(R (R u57 Z2948 57) u58 58),Z6835,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z758,Z4350,Z7792,Z758⟩,⟨Z1744,(R Z5136 u84 84),Z1744,Z1744⟩,⟨Z2490,(R (R Z5704 u63 63) u127 127),Z2490,Z2490⟩,⟨Z3328,(R Z6961 u28 28),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3386,Z7031,(R u1 Z14 1)⟩,⟨Z799,(R (R (R Z4419 u63 63) u93 93) u127 127),Z799,Z799⟩,⟨Z1790,(R Z5176 u84 84),Z1790,Z1790⟩,⟨(R u121 Z2548 121),Z5744,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z247,Z3635,Z7265,Z247⟩,⟨Z1076,Z4666,Z1076,Z1076⟩,⟨Z1920,(R (R Z5284 u63 63) u127 127),Z1920,Z1920⟩,⟨Z2685,Z6051,Z2685,Z2685⟩⟩,⟨⟨(R u65 Z418 65),Z3859,(R Z7494 u82 82),(R u65 Z418 65)⟩,⟨Z1235,(R Z4952 u93 93),Z1235,Z1235⟩,⟨(R u42 Z2151 42),Z5503,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z2848,(R Z6779 u82 82),Z2848,Z2848⟩⟩,⟨⟨Z653,(R Z4154 u84 84),Z7665,Z653⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5055 u63 63) u127 127),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R (R u109 Z2342 109) u125 125),Z5622,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨(R u121 Z3060 121),Z6860,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3452,Z7078,(R u65 Z31 65)⟩,⟨(R u65 Z854 65),Z4462,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1818,Z1818⟩,⟨Z2598,Z5805,Z2598,Z2598⟩⟩,⟨⟨Z297,Z3691,Z7332,Z297⟩,⟨(R (R Z1127 u82 82) u94 94),Z4694,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z1969,(R (R Z5309 u63 63) u127 127),Z1969,Z1969⟩,⟨(R Z2715 u84 84),Z6720,(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨(R u76 Z477 76),Z3899,(R (R Z7529 u28 28) u82 82),(R u76 Z477 76)⟩,⟨Z1358,(R Z4974 u93 93),Z1358,Z1358⟩,⟨Z2213,(R Z5528 u93 93),Z2213,Z2213⟩,⟨Z2878,(R Z6800 u82 82),Z2878,Z2878⟩⟩,⟨⟨Z689,Z4196,(R Z7735 u28 28),Z689⟩,⟨(R Z1656 u94 94),(R Z5095 u84 84),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u126 Z2390 126),Z5645,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6882,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3515,Z7156,(R u65 Z65 65)⟩,⟨Z943,Z4504,Z943,Z943⟩,⟨(R u40 Z1836 40),(R Z5229 u93 93),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2642,(R (R Z5846 u63 63) u127 127),Z2642,Z2642⟩⟩,⟨⟨(R u71 Z327 71),Z3754,Z7392,(R u71 Z327 71)⟩,⟨(R u71 Z1165 71),(R (R Z4726 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1996 7),Z5441,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2766 u125 125),Z6739,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4068 u93 93),Z7571,(R u76 Z578 76)⟩,⟨(R u76 Z1426 76),Z4993,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2240,(R Z5566 u93 93),Z2240,Z2240⟩,⟨(R Z2928 u104 104),(R Z6819 u28 28),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4251 u63 63) u127 127),(R Z7764 u28 28),(R u7 Z723 7)⟩,⟨(R u65 Z1704 65),(R Z5118 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2452 u127 127),Z5691,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨(R u126 Z3305 126),(R Z6932 u82 82),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3579,Z7218,(R Z163 u12 12)⟩,⟨Z989,(R (R Z4551 u63 63) u127 127),Z989,Z989⟩,⟨(R Z1869 u104 104),Z5251,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2669,Z5863,Z2669,Z2669⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z3801,(R Z7446 u28 28),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1205,(R Z4918 u84 84),Z1205,Z1205⟩,⟨(R u40 Z2047 40),Z5475,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u126 Z2800 126),Z6757,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u76 Z594 76),Z4112,Z7599,(R u76 Z594 76)⟩,⟨(R u62 Z1520 62),(R (R Z5028 u63 63) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u76 Z2275 76),Z5594,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u121 Z2961 121),(R Z6840 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z774,Z4360,Z7813,Z774⟩,⟨Z1757,(R Z5142 u84 84),Z1757,Z1757⟩,⟨(R Z2502 u104 104),Z5718,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3339,Z6969,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3422,Z7050,(R u65 Z19 65)⟩,⟨(R u76 Z803 76),Z4425,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1794,(R Z5180 u84 84),Z1794,Z1794⟩,⟨Z2561,Z5748,Z2561,Z2561⟩⟩,⟨⟨Z269,Z3647,Z7294,Z269⟩,⟨Z1082,(R (R Z4672 u63 63) u127 127),Z1082,Z1082⟩,⟨Z1931,Z5296,Z1931,Z1931⟩,⟨Z2693,(R Z6367 u82 82),Z2693,Z2693⟩⟩,⟨⟨(R u65 Z427 65),Z3863,(R Z7501 u82 82),(R u65 Z427 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z4957,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R (R u42 Z2160 42) u58 58),(R Z5509 u93 93),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨Z2854,Z6785,Z2854,Z2854⟩⟩,⟨⟨Z663,(R Z4170 u84 84),(R Z7690 u28 28),Z663⟩,⟨Z1637,(R Z5060 u84 84),Z1637,Z1637⟩,⟨(R (R u109 Z2347 109) u125 125),Z5633,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6865,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3470,Z7111,(R u1 Z36 1)⟩,⟨Z887,(R (R Z4468 u63 63) u127 127),Z887,Z887⟩,⟨Z1822,Z5211,Z1822,Z1822⟩,⟨(R (R Z2611 u82 82) u122 122),Z5812,(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩⟩,⟨⟨(R u7 Z314 7),Z3708,Z7346,(R u7 Z314 7)⟩,⟨(R u7 Z1135 7),Z4704,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1974 u104 104),(R Z5418 u93 93),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2719,Z6724,Z2719,Z2719⟩⟩,⟨⟨Z493,Z3927,(R Z7535 u82 82),Z493⟩,⟨(R Z1365 u28 28),(R (R (R Z4978 u63 63) u93 93) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2221,(R Z5533 u93 93),Z2221,Z2221⟩,⟨(R u40 Z2897 40),Z6806,(R u40 Z2897 40),(R u40 Z2897 40)⟩⟩,⟨⟨(R Z702 u94 94),Z4208,(R Z7740 u28 28),(R Z702 u94 94)⟩,⟨(R u1 Z1666 1),(R Z5099 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2408,(R (R Z5649 u63 63) u127 127),Z2408,Z2408⟩,⟨(R u62 Z3191 62),(R Z6891 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3522,Z7181,(R Z87 u82 82)⟩,⟨(R Z967 u84 84),(R (R Z4511 u63 63) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1847,(R Z5233 u93 93),Z1847,Z1847⟩,⟨Z2647,Z5850,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z331 71),Z3760,(R (R Z7401 u28 28) u82 82),(R u71 Z331 71)⟩,⟨(R u71 Z1172 71),(R (R Z4731 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2019 71),Z5450,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2771 u125 125),Z6744,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u76 Z582 76),Z4078,Z7581,(R u76 Z582 76)⟩,⟨(R u90 Z1433 90),Z5003,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u42 Z2244 42),(R (R (R Z5571 u63 63) u93 93) u127 127),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u57 Z2939 57),Z6825,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z739 71),Z4322,(R Z7768 u28 28),(R u71 Z739 71)⟩,⟨(R u42 Z1720 42),(R Z5123 u84 84),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u40 Z2463 40),Z5695,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3319,Z6939,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3594,(R Z7238 u28 28),(R u76 Z182 76)⟩,⟨Z1032,Z4598,Z1032,Z1032⟩,⟨(R Z1893 u45 45),Z5259,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2673,(R (R Z5867 u63 63) u127 127),Z2673,Z2673⟩⟩,⟨⟨(R u71 Z363 71),Z3818,Z7454,(R u71 Z363 71)⟩,⟨Z1212,(R Z4923 u93 93),Z1212,Z1212⟩,⟨(R u40 Z2053 40),(R (R Z5480 u63 63) u127 127),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u126 Z2809 126),Z6762,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z4119 u63 63) u127 127),Z7612,(R u76 Z598 76)⟩,⟨Z1558,Z5039,Z1558,Z1558⟩,⟨Z2285,Z5599,Z2285,Z2285⟩,⟨Z3018,(R Z6845 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z782,(R (R Z4367 u63 63) u127 127),Z7828,Z782⟩,⟨(R Z1762 u106 106),(R (R (R Z5147 u63 63) u84 84) u127 127),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2506 u104 104),(R (R Z5724 u63 63) u127 127),(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3353,Z6974,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3428,(R Z7058 u28 28),(R u65 Z23 65)⟩,⟨(R u1 Z814 1),Z4442,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1802,(R Z5184 u84 84),Z1802,Z1802⟩,⟨Z2576,(R (R Z5752 u63 63) u127 127),Z2576,Z2576⟩⟩,⟨⟨Z289,Z3663,Z7300,Z289⟩,⟨Z1100,Z4682,Z1100,Z1100⟩,⟨(R u40 Z1937 40),Z5301,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2698,Z6595,Z2698,Z2698⟩⟩,⟨⟨Z436,Z3873,(R Z7515 u82 82),Z436⟩,⟨(R u90 Z1317 90),Z4964,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2194,(R Z5515 u93 93),Z2194,Z2194⟩,⟨Z2863,Z6790,Z2863,Z2863⟩⟩,⟨⟨Z667,(R Z4180 u84 84),Z7701,Z667⟩,⟨Z1642,(R Z5068 u84 84),Z1642,Z1642⟩,⟨(R u62 Z2364 62),(R (R Z5637 u63 63) u127 127),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3114,Z6870,Z3114,Z3114⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3488,(R Z7130 u28 28),(R u1 Z40 1)⟩,⟨Z921,Z4478,Z921,Z921⟩,⟨Z1827,Z5217,Z1827,Z1827⟩,⟨Z2619,Z5838,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z318 71),Z3716,(R Z7358 u28 28),(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),Z4712,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5428 u93 93),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z2740,Z6729,Z2740,Z2740⟩⟩,⟨⟨Z519,Z3963,(R Z7548 u82 82),Z519⟩,⟨Z1379,Z4984,Z1379,Z1379⟩,⟨Z2226,(R Z5538 u93 93),Z2226,Z2226⟩,⟨Z2909,Z6810,Z2909,Z2909⟩⟩,⟨⟨(R u7 Z707 7),Z4232,(R Z7746 u28 28),(R u7 Z707 7)⟩,⟨(R u65 Z1689 65),(R (R Z5104 u84 84) u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2427 u45 45) u63 63),Z5656,(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩,⟨(R u126 Z3201 126),(R Z6907 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3534,(R Z7192 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z973,Z4532,Z973,Z973⟩,⟨Z1854,Z5238,Z1854,Z1854⟩,⟨Z2661,Z5855,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z335 7),Z3776,Z7416,(R u7 Z335 7)⟩,⟨Z1187,(R (R Z4907 u84 84) u93 93),Z1187,Z1187⟩,⟨(R u40 Z2032 40),Z5455,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u62 Z2780 62),Z6749,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u76 Z586 76),Z4094,(R Z7589 u28 28),(R u76 Z586 76)⟩,⟨Z1469,Z5009,Z1469,Z1469⟩,⟨Z2250,(R (R (R Z5580 u63 63) u93 93) u127 127),Z2250,Z2250⟩,⟨(R u57 Z2943 57),Z6830,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z746 71),Z4336,Z7778,(R u71 Z746 71)⟩,⟨(R u42 Z1732 42),(R Z5131 u84 84),(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨(R Z2477 u64 64),Z5700,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3324,(R Z6951 u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3614,(R Z7250 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1046,(R (R Z4618 u63 63) u127 127),Z1046,Z1046⟩,⟨(R u109 Z1899 109),Z5264,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2677,(R (R Z5871 u63 63) u127 127),Z2677,Z2677⟩⟩,⟨⟨(R Z386 u104 104),Z3829,Z7466,(R Z386 u104 104)⟩,⟨Z1224,Z4928,Z1224,Z1224⟩,⟨Z2083,Z5491,Z2083,Z2083⟩,⟨(R u126 Z2816 126),Z6770,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z620,(R Z4132 u84 84),Z7622,Z620⟩,⟨(R (R Z1601 u93 93) u127 127),Z5044,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2289 u106 106),Z5604,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z3032 57),Z6849,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z788,(R Z4386 u93 93),Z788,Z788⟩,⟨Z1767,(R Z5161 u84 84),Z1767,Z1767⟩,⟨(R u57 Z2518 57),Z5735,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3372,(R Z6993 u28 28),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3382,Z7005,(R u1 Z6 1)⟩,⟨(R u76 Z796 76),(R Z4412 u93 93),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1782,(R Z5173 u84 84),Z1782,Z1782⟩,⟨(R u121 Z2542 121),Z5741,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3619,Z7258,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1073 u93 93),Z4656,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u109 Z1908 109),Z5279,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2682,Z6023,Z2682,Z2682⟩⟩,⟨⟨(R u1 Z402 1),Z3840,(R Z7490 u82 82),(R u1 Z402 1)⟩,⟨Z1232,Z4934,Z1232,Z1232⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z5498 u63 63) u127 127),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z2828,Z6776,Z2828,Z2828⟩⟩,⟨⟨(R u109 Z638 109),(R Z4142 u84 84),Z7639,(R u109 Z638 109)⟩,⟨Z1606,Z5052,Z1606,Z1606⟩,⟨(R u109 Z2332 109),Z5619,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨(R u121 Z3048 121),Z6856,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3446,(R Z7072 u28 28),(R u65 Z28 65)⟩,⟨(R u65 Z849 65),Z4452,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1815,(R (R (R Z5189 u63 63) u84 84) u127 127),Z1815,Z1815⟩,⟨(R Z2585 u58 58),Z5800,(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨Z294,Z3677,Z7323,Z294⟩,⟨(R (R Z1123 u82 82) u94 94),(R (R Z4689 u63 63) u127 127),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z1956,(R (R Z5306 u63 63) u127 127),Z1956,Z1956⟩,⟨Z2709,(R Z6717 u82 82),Z2709,Z2709⟩⟩,⟨⟨(R u76 Z467 76),Z3878,(R (R Z7524 u28 28) u82 82),(R u76 Z467 76)⟩,⟨Z1341,(R Z4970 u93 93),Z1341,Z1341⟩,⟨Z2208,(R (R (R Z5520 u63 63) u93 93) u127 127),Z2208,Z2208⟩,⟨(R Z2875 u127 127),(R (R Z6796 u28 28) u82 82),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z679,(R (R (R Z4188 u63 63) u84 84) u127 127),Z7728,Z679⟩,⟨(R Z1653 u94 94),(R (R Z5088 u84 84) u93 93),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u126 (R u109 Z2382 109) 126),(R (R Z5642 u63 63) u127 127),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨(R Z3120 u122 122),Z6879,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3503,Z7145,(R u1 Z45 1)⟩,⟨Z938,Z4494,Z938,Z938⟩,⟨Z1833,(R Z5224 u93 93),Z1833,Z1833⟩,⟨Z2635,Z5843,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z324 71),Z3732,Z7379,(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),(R (R Z4720 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1992 7),Z5436,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2757,Z6735,Z2757,Z2757⟩⟩,⟨⟨(R u76 Z574 76),Z4062,(R Z7563 u82 82),(R u76 Z574 76)⟩,⟨(R u90 Z1421 90),Z4989,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2237,(R Z5553 u93 93),Z2237,Z2237⟩,⟨(R Z2925 u104 104),Z6816,(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨(R u7 Z719 7),Z4244,(R Z7753 u28 28),(R u7 Z719 7)⟩,⟨(R u65 Z1700 65),(R (R Z5113 u84 84) u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2434,Z5678,Z2434,Z2434⟩,⟨(R u126 Z3302 126),Z6923,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3572,(R Z7208 u82 82),(R u71 (R u65 Z127 65) 71)⟩,⟨Z982,Z4544,Z982,Z982⟩,⟨(R Z1866 u104 104),Z5244,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2666,Z5860,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z340 7),Z3784,Z7437,(R u7 Z340 7)⟩,⟨Z1199,(R Z4915 u84 84),Z1199,Z1199⟩,⟨(R u40 Z2042 40),Z5462,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u62 Z2789 62),(R Z6754 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u76 Z591 76),Z4104,(R Z7595 u28 28),(R u76 Z591 76)⟩,⟨(R u62 Z1510 62),Z5024,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2267 u12 12),Z5587,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u121 Z2955 121),Z6837,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z761,Z4352,Z7799,Z761⟩,⟨Z1750,(R (R (R Z5137 u63 63) u84 84) u127 127),Z1750,Z1750⟩,⟨Z2493,Z5705,Z2493,Z2493⟩,⟨Z3333,Z6962,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3388,Z7032,(R u1 Z15 1)⟩,⟨Z800,(R (R (R Z4420 u63 63) u93 93) u127 127),Z800,Z800⟩,⟨Z1791,(R (R (R Z5177 u63 63) u84 84) u127 127),Z1791,Z1791⟩,⟨(R u121 Z2550 121),Z5745,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z263,Z3642,Z7274,Z263⟩,⟨Z1077,Z4668,Z1077,Z1077⟩,⟨Z1924,Z5292,Z1924,Z1924⟩,⟨Z2686,Z6059,Z2686,Z2686⟩⟩,⟨⟨(R u65 Z421 65),Z3860,(R Z7495 u82 82),(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),Z4953,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u42 Z2154 42),(R (R Z5505 u63 63) u127 127),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R Z2849 u63 63),Z6780,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z654,(R Z4162 u84 84),Z7669,Z654⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z5056 u63 63) u127 127),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R (R u109 Z2344 109) u125 125),Z5623,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨(R Z3069 u127 127),Z6861,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3454,(R Z7088 u82 82),(R u65 Z32 65)⟩,⟨(R u65 Z856 65),Z4464,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u40 Z1819 40),(R Z5208 u93 93),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R Z2607 u122 122),(R (R Z5806 u63 63) u127 127),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z298,Z3692,(R Z7333 u28 28),Z298⟩,⟨(R (R Z1128 u82 82) u94 94),Z4698,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R Z1971 u104 104),Z5310,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2716 u84 84),(R Z6721 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R Z3903 u84 84),(R (R Z7530 u28 28) u82 82),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1361,(R Z4975 u93 93),Z1361,Z1361⟩,⟨Z2216,(R Z5529 u93 93),Z2216,Z2216⟩,⟨(R u40 Z2884 40),(R Z6802 u82 82),(R u40 Z2884 40),(R u40 Z2884 40)⟩⟩,⟨⟨Z696,(R Z4200 u93 93),(R Z7737 u28 28),Z696⟩,⟨(R Z1658 u94 94),(R Z5096 u84 84),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u126 Z2394 126),(R (R Z5646 u63 63) u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6883,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3517,Z7157,(R u65 Z66 65)⟩,⟨Z958,Z4506,Z958,Z958⟩,⟨(R u40 Z1837 40),(R Z5230 u93 93),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2644,Z5847,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z328 71),Z3756,Z7394,(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),(R (R Z4727 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1997 7),(R (R Z5442 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2767 u125 125),Z6740,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u76 Z579 76),Z4072,Z7577,(R u76 Z579 76)⟩,⟨Z1427,Z4995,Z1427,Z1427⟩,⟨Z2241,(R Z5568 u93 93),Z2241,Z2241⟩,⟨(R Z2929 u104 104),Z6821,(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4252 u63 63) u127 127),(R Z7765 u28 28),(R u7 Z725 7)⟩,⟨Z1706,(R Z5120 u84 84),Z1706,Z1706⟩,⟨Z2454,(R (R Z5692 u63 63) u127 127),Z2454,Z2454⟩,⟨(R u126 Z3306 126),Z6933,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨Z164,Z3589,Z7220,Z164⟩,⟨(R Z992 u28 28),(R (R Z4552 u63 63) u127 127),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z1870 u104 104),Z5254,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2670,Z5864,Z2670,Z2670⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z3803,(R Z7449 u28 28),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1206,(R Z4919 u84 84),Z1206,Z1206⟩,⟨(R u40 Z2048 40),Z5476,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u126 Z2803 126),Z6758,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u76 Z595 76),Z4114,Z7601,(R u76 Z595 76)⟩,⟨Z1553,Z5036,Z1553,Z1553⟩,⟨Z2276,Z5595,Z2276,Z2276⟩,⟨(R u121 Z2962 121),(R Z6841 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z778,Z4364,Z7817,Z778⟩,⟨(R Z1759 u106 106),(R Z5144 u84 84),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2503,Z5719,Z2503,Z2503⟩,⟨Z3341,Z6971,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3424,(R Z7054 u82 82),(R u65 Z20 65)⟩,⟨Z804,Z4428,Z804,Z804⟩,⟨Z1796,(R Z5181 u84 84),Z1796,Z1796⟩,⟨Z2563,(R (R Z5749 u63 63) u127 127),Z2563,Z2563⟩⟩,⟨⟨Z270,Z3651,Z7295,Z270⟩,⟨Z1088,Z4674,Z1088,Z1088⟩,⟨Z1934,(R (R Z5297 u63 63) u127 127),Z1934,Z1934⟩,⟨Z2694,(R Z6411 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u65 Z428 65),Z3864,(R (R Z7502 u28 28) u82 82),(R u65 Z428 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z4959,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R (R u42 Z2161 42) u58 58),(R Z5510 u93 93),(R (R u42 Z2161 42) u58 58),(R (R u42 Z2161 42) u58 58)⟩,⟨Z2855,Z6786,Z2855,Z2855⟩⟩,⟨⟨Z664,(R Z4172 u84 84),(R Z7693 u28 28),Z664⟩,⟨Z1638,(R Z5062 u84 84),Z1638,Z1638⟩,⟨Z2348,Z5634,Z2348,Z2348⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6866,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3471,Z7114,(R u1 Z37 1)⟩,⟨(R Z888 u26 26),Z4470,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u40 Z1823 40),Z5213,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R (R Z2612 u82 82) u122 122),(R (R Z5813 u63 63) u127 127),(R (R Z2612 u82 82) u122 122),(R (R Z2612 u82 82) u122 122)⟩⟩,⟨⟨(R u7 Z315 7),Z3710,(R Z7353 u28 28),(R u7 Z315 7)⟩,⟨(R u7 Z1137 7),(R (R Z4706 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1975,(R Z5420 u93 93),Z1975,Z1975⟩,⟨Z2726,Z6725,Z2726,Z2726⟩⟩,⟨⟨(R Z514 u12 12),Z3931,(R Z7539 u82 82),(R Z514 u12 12)⟩,⟨Z1368,Z4979,Z1368,Z1368⟩,⟨Z2222,(R Z5535 u93 93),Z2222,Z2222⟩,⟨(R Z2900 u64 64),Z6807,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R Z703 u94 94),Z4212,(R Z7741 u28 28),(R Z703 u94 94)⟩,⟨(R u1 Z1668 1),(R Z5100 u84 84),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2423 u45 45),Z5650,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨(R u62 Z3192 62),Z6892,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩⟩,⟨⟨⟨Z88,Z3524,Z7185,Z88⟩,⟨(R Z968 u84 84),Z4526,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1848,(R (R (R Z5234 u63 63) u93 93) u127 127),Z1848,Z1848⟩,⟨Z2651,(R (R Z5851 u63 63) u127 127),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z332 71),Z3762,(R Z7404 u82 82),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),(R (R Z4732 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2021 71),Z5451,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2772,Z6745,Z2772,Z2772⟩⟩,⟨⟨(R u76 Z583 76),Z4080,Z7584,(R u76 Z583 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5005,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u42 Z2245 42),(R Z5573 u93 93),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u57 Z2940 57),Z6826,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z740 71),Z4324,Z7769,(R u71 Z740 71)⟩,⟨(R u42 Z1723 42),(R Z5125 u84 84),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2467,Z5696,Z2467,Z2467⟩,⟨Z3320,Z6942,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3595,Z7241,(R u76 Z185 76)⟩,⟨Z1038,Z4602,Z1038,Z1038⟩,⟨Z1894,Z5261,Z1894,Z1894⟩,⟨Z2674,(R (R Z5868 u63 63) u127 127),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z365 71),Z3823,Z7457,(R u71 Z365 71)⟩,⟨Z1217,Z4924,Z1217,Z1217⟩,⟨(R u40 Z2054 40),Z5488,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R u126 Z2812 126),Z6763,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z599,(R (R Z4120 u63 63) u127 127),Z7614,Z599⟩,⟨Z1559,Z5040,Z1559,Z1559⟩,⟨(R u76 Z2286 76),Z5601,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u57 Z3020 57),(R Z6846 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4368 u63 63) u127 127),Z7830,(R Z783 u12 12)⟩,⟨(R Z1763 u106 106),(R Z5158 u84 84),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2507,Z5732,Z2507,Z2507⟩,⟨Z3355,Z6978,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3430,Z7059,(R u65 Z24 65)⟩,⟨(R u1 Z817 1),Z4443,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1803,(R Z5185 u84 84),Z1803,Z1803⟩,⟨Z2579,Z5796,Z2579,Z2579⟩⟩,⟨⟨Z290,Z3665,Z7303,Z290⟩,⟨Z1101,Z4683,Z1101,Z1101⟩,⟨(R u40 Z1940 40),(R (R Z5302 u63 63) u127 127),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2700,Z6713,Z2700,Z2700⟩⟩,⟨⟨Z440,Z3874,(R Z7518 u82 82),Z440⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R Z4965 u63 63) u127 127),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨Z2196,(R Z5516 u93 93),Z2196,Z2196⟩,⟨Z2864,Z6791,Z2864,Z2864⟩⟩,⟨⟨Z669,(R Z4182 u84 84),Z7704,Z669⟩,⟨Z1649,(R Z5069 u84 84),Z1649,Z1649⟩,⟨(R u62 (R u42 Z2365 42) 62),Z5638,(R u62 (R u42 Z2365 42) 62),(R u62 (R u42 Z2365 42) 62)⟩,⟨Z3115,Z6871,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3489,(R Z7133 u28 28),(R u1 Z41 1)⟩,⟨Z922,Z4485,Z922,Z922⟩,⟨Z1828,Z5219,Z1828,Z1828⟩,⟨Z2620,Z5839,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z319 71),Z3718,Z7367,(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),Z4714,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R (R (R Z5430 u63 63) u93 93) u127 127),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨Z2741,Z6730,Z2741,Z2741⟩⟩,⟨⟨(R u76 Z526 76),Z3967,(R Z7549 u82 82),(R u76 Z526 76)⟩,⟨Z1388,Z4985,Z1388,Z1388⟩,⟨Z2230,(R Z5539 u93 93),Z2230,Z2230⟩,⟨Z2911,Z6811,Z2911,Z2911⟩⟩,⟨⟨(R u7 Z710 7),Z4234,(R Z7748 u28 28),(R u7 Z710 7)⟩,⟨(R u65 Z1692 65),(R (R Z5106 u84 84) u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u109 Z2428 109),Z5661,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨(R u126 Z3202 126),(R Z6918 u82 82),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3545,Z7195,(R u7 (R u1 Z101 1) 7)⟩,⟨Z974,Z4534,Z974,Z974⟩,⟨Z1858,Z5240,Z1858,Z1858⟩,⟨Z2662,(R (R Z5856 u63 63) u127 127),Z2662,Z2662⟩⟩,⟨⟨(R u7 Z336 7),Z3778,Z7417,(R u7 Z336 7)⟩,⟨Z1191,(R Z4908 u84 84),Z1191,Z1191⟩,⟨(R u40 Z2035 40),Z5457,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u62 Z2781 62),(R Z6750 u82 82),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u76 Z587 76),Z4096,(R Z7590 u28 28),(R u76 Z587 76)⟩,⟨Z1470,Z5010,Z1470,Z1470⟩,⟨(R u42 Z2253 42),(R Z5581 u93 93),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u57 Z2945 57),Z6831,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z748 71),Z4342,Z7779,(R u71 Z748 71)⟩,⟨Z1735,(R Z5132 u84 84),Z1735,Z1735⟩,⟨Z2481,(R (R Z5701 u63 63) u127 127),Z2481,Z2481⟩,⟨Z3325,(R Z6952 u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3615,(R Z7253 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1047,(R (R Z4620 u63 63) u127 127),Z1047,Z1047⟩,⟨Z1900,Z5265,Z1900,Z1900⟩,⟨Z2678,(R (R Z5872 u63 63) u127 127),Z2678,Z2678⟩⟩,⟨⟨(R u1 Z389 1),Z3830,Z7470,(R u1 Z389 1)⟩,⟨Z1228,Z4930,Z1228,Z1228⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5492,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u126 Z2818 126),Z6771,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z4134 u84 84) u93 93),Z7628,(R Z621 u45 45)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5046 u63 63) u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u109 Z2322 109),Z5605,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u57 Z3033 57),Z6850,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z790 76),(R Z4396 u93 93),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1770,(R Z5162 u84 84),Z1770,Z1770⟩,⟨(R u57 Z2522 57),Z5736,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3373,(R Z6995 u28 28),Z3373,Z3373⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36541 ok36541)
