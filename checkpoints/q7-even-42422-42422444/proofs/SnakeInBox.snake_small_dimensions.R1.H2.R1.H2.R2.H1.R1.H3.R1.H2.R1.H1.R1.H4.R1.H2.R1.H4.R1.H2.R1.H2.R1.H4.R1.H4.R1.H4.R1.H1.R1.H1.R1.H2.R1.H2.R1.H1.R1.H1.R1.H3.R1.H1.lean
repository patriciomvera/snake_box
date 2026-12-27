import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s39254 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490145) (lf 7674755336560062316552) (lf 90117)) (node (lf 12819095707) (lf 1053965465221333003) (lf 7674701306558673305632) (lf 12819095707)) (node (lf 14161584323) (lf 981886979388424232) (lf 14161584323) (lf 14161584323)) (node (lf 6778806307) (lf 8855337980866691924032) (lf 6778806307) (lf 6778806307))) (node (node (lf 900799099506311300) (lf 1035911486239457304) (lf 936849886958714892) (lf 900799099506311300)) (node (lf 88858040197222780681601030) (lf 7379517368183718068248) (lf 12349472816) (lf 88858040197222780681601030)) (node (lf 1044949476249747652) (lf 8633895976193365557292) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 925741) (lf 8855419050058031251528) (lf 925741) (lf 925741))) (node (node (lf 14027202705) (lf 1008900883859898412) (lf 114359142055956) (lf 14027202705)) (node (lf 12819226795) (lf 9150666008041444212760) (lf 8191291228506517274698) (lf 12819226795)) (node (lf 53331750363153) (lf 7379535399074901999670) (lf 53331750363153) (lf 53331750363153)) (node (lf 15973728446) (lf 1035944469373681748) (lf 15973728446) (lf 15973728446))) (node (node (lf 88520954929301) (lf 954873081225707592) (lf 7231844337501482516506) (lf 88520954929301)) (node (lf 136901614297241) (lf 8633995046589074866204) (lf 136901614297241) (lf 136901614297241)) (node (lf 1794139) (lf 9150639002936354357302) (lf 1794139) (lf 1794139)) (node (lf 3309867) (lf 7674476113383164837896) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335431) (lf 3342703) (lf 7453151215494289850380) (lf 1335431)) (node (lf 87046201075363972919787536) (lf 1080990363466727526) (lf 15570567200) (lf 87046201075363972919787536)) (node (lf 55531042086981) (lf 981894675969933352) (lf 55531042086981) (lf 55531042086981)) (node (lf 13208400242012121219142) (lf 8265105220901695832128) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 81000834017453136398098442) (lf 900805696441352220) (lf 5903633724897170210836) (lf 81000834017453136398098442)) (node (lf 1333091880732491784) (lf 8855274908481676066840) (lf 909834889216999492) (lf 1333091880732491784)) (node (lf 1679437) (lf 8265006130714777223212) (lf 1679437) (lf 1679437)) (node (lf 132507192058031) (lf 7896161338824648720460) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46731190542357) (lf 981884783385329718) (lf 87970996813846) (lf 46731190542357)) (node (lf 91882494582086001678942224) (lf 8264916049926136627228) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 123709085524113) (lf 8633941017687197483062) (lf 123709085524113) (lf 123709085524113)) (node (lf 3293449) (lf 1035945568885309526) (lf 3293449) (lf 3293449))) (node (node (lf 50031738724379) (lf 1080973870792310856) (lf 91269800181786) (lf 50031738724379)) (node (lf 1564735) (lf 981870487385358364) (lf 1564735) (lf 1564735)) (node (lf 1794253) (lf 8855337977568157040698) (lf 1794253) (lf 1794253)) (node (lf 3162431) (lf 828744803935240200) (lf 3162431) (lf 3162431)))) (node (node (node (lf 4630618117) (lf 3187075) (lf 828747003226963980) (lf 4630618117)) (node (lf 8264866511433774596240) (lf 7379400274593406222360) (lf 7674737337554715590692) (lf 8264866511433774596240)) (node (lf 98530627489893313900199942) (lf 1117009263874179112) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1044962122311188646) (lf 1035933474257403968) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1302673) (lf 1080949679992307723) (lf 7010483405318030360596) (lf 1302673)) (node (lf 8633913990596238000266) (lf 8265060162915189489688) (lf 7305793463174249873470) (lf 8633913990596238000266)) (node (lf 114912724033677) (lf 8486421102795223040044) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507191877809) (lf 8486484170782192386124) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7822122132367603810436) (lf 1116992772475125814) (lf 1044931880639922198) (lf 7822122132367603810436)) (node (lf 3959873587) (lf 9150404801462079504412) (lf 3959873587) (lf 3959873587)) (node (lf 14295916739) (lf 8265060179407863906358) (lf 14295916739) (lf 14295916739)) (node (lf 3211543) (lf 1080983764853358682) (lf 3211543) (lf 3211543))) (node (node (lf 15944730714125) (lf 1117004866834595916) (lf 7453376403172240179226) (lf 15944730714125)) (node (lf 12953575599) (lf 8855491083462813499420) (lf 12953575599) (lf 12953575599)) (node (lf 12913153249393756520478) (lf 9150539925943575281722) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3260743) (lf 828750301493461000) (lf 3260743) (lf 3260743)))) (node (node (node (lf 581639) (lf 819738704125280280) (lf 6272631652368769122316) (lf 581639)) (node (lf 1017906985415508131) (lf 981868287690604568) (lf 111061815083046) (lf 1017906985415508131)) (node (lf 1646665) (lf 1117015860944044072) (lf 1646665) (lf 1646665)) (node (lf 61030076604459) (lf 9150503904843137646664) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3288473613) (lf 123154362794024) (lf 855785094202769428) (lf 3288473613)) (node (lf 96768634421388) (lf 8634058094784834912280) (lf 1044949475913236548) (lf 96768634421388)) (node (lf 14027448519) (lf 8855419034664868462636) (lf 14027448519) (lf 14027448519)) (node (lf 8121147479) (lf 9150639015030982262860) (lf 8121147479) (lf 8121147479))) (node (node (lf 118209782145171) (lf 963875882433953856) (lf 7674755344256643710998) (lf 118209782145171)) (node (lf 11437512780695877238806) (lf 864776897073512476) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14295802005) (lf 9150548930943806783542) (lf 14295802005) (lf 14295802005)) (node (lf 3522845) (lf 1053968763756265572) (lf 3522845) (lf 3522845))) (node (node (lf 1302559) (lf 1080981567373705302) (lf 6494001599448057430048) (lf 1302559)) (node (lf 106115691389105) (lf 837769590141796392) (lf 106115691389105) (lf 106115691389105)) (node (lf 8265145767599913156766) (lf 1035930175722520634) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3473749) (lf 8781397851398063046664) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 155659) (lf 3375461) (lf 1044949471886704648) (lf 155659)) (node (lf 14966841503) (lf 1117015862219309152) (lf 7674728328156437577760) (lf 14966841503)) (node (lf 15235342531) (lf 1080966172666970152) (lf 15235342531) (lf 15235342531)) (node (lf 7181459523) (lf 8486421113790339317824) (lf 7181459523) (lf 7181459523))) (node (node (lf 106507) (lf 1116976279532273688) (lf 7305793435686459179020) (lf 106507)) (node (lf 819750800901554310) (lf 8633895965198249279512) (lf 104465416306736) (lf 819750800901554310)) (node (lf 1044949476249731208) (lf 7527109346167288709164) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1957999) (lf 8634085142770878251080) (lf 1957999) (lf 1957999))) (node (node (lf 1812127763) (lf 1035922479140667403) (lf 1071984264596013076) (lf 1812127763)) (node (lf 16040583343) (lf 864776894657396764) (lf 1071984268219891786) (lf 16040583343)) (node (lf 114912858317001) (lf 8043618185729653817398) (lf 114912858317001) (lf 114912858317001)) (node (lf 3195139) (lf 8634112170965712289876) (lf 3195139) (lf 3195139))) (node (node (lf 101715094462601) (lf 981894678989979720) (lf 87971265249306) (lf 101715094462601)) (node (lf 1116998273120780440) (lf 8043735265026314502172) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1558295504352788506) (lf 8043645209526441345082) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244337) (lf 6124985639985762959368) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597579) (lf 3424627) (lf 5903633720499123699724) (lf 1597579)) (node (lf 123705863954585) (lf 1117019160754192486) (lf 828753601907441700) (lf 123705863954585)) (node (lf 117111747322053) (lf 963882476215304232) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407277777123) (lf 8855401031261475225664) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 112711552835717) (lf 954848891969896476) (lf 82473304375316) (lf 112711552835717)) (node (lf 90068884478223274941366282) (lf 7896071238244798824472) (lf 936857586492899398) (lf 90068884478223274941366282)) (node (lf 5167996997) (lf 7527172396562072010796) (lf 5167996997) (lf 5167996997)) (node (lf 16040943823) (lf 8486457149184428113996) (lf 16040943823) (lf 16040943823))) (node (node (lf 83418980732527781374738436) (lf 100062269456391) (lf 6272631657866327261206) (lf 83418980732527781374738436)) (node (lf 132503030849709) (lf 9150359765465805717532) (lf 132503030849709) (lf 132503030849709)) (node (lf 8265082710607389065360) (lf 7822320307239519846454) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3260685) (lf 8634112172065223917654) (lf 3260685) (lf 3260685))) (node (node (lf 102814874558611) (lf 954875280248963148) (lf 1044928582373425178) (lf 102814874558611)) (node (lf 35738356211759) (lf 9150566931048665137180) (lf 35738356211759) (lf 35738356211759)) (node (lf 1843357) (lf 8043699252721969889338) (lf 1843357) (lf 1843357)) (node (lf 3408193) (lf 1044917586049024008) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074084997) (lf 83571943604235) (lf 7453178237092054122508) (lf 11074084997)) (node (lf 8265006124671490523280) (lf 702645111464624152) (lf 15570599972) (lf 8265006124671490523280)) (node (lf 113812943986883) (lf 1053959967663112232) (lf 113812943986883) (lf 113812943986883)) (node (lf 132506789404873) (lf 8855473088855513284672) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1433739) (lf 94567328481320) (lf 87970862596116) (lf 1433739)) (node (lf 26941055131661) (lf 8855355973274968883224) (lf 7674755366246876266558) (lf 26941055131661)) (node (lf 1695823) (lf 7896161321232462676012) (lf 1695823) (lf 1695823)) (node (lf 132507124760752) (lf 8486511192379956658252) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 47832446984211) (lf 954865384644313146) (lf 1071957876451164182) (lf 47832446984211)) (node (lf 3959840787) (lf 7896044218846057807900) (lf 3959840787) (lf 3959840787)) (node (lf 14430134419) (lf 9150503894947532996662) (lf 14430134419) (lf 14430134419)) (node (lf 3326231) (lf 8855491117547673960538) (lf 3326231) (lf 3326231))) (node (node (lf 1279039888305586188) (lf 1008922874092453972) (lf 7674755346455666966554) (lf 1279039888305586188)) (node (lf 12819325103) (lf 837764092583575592) (lf 12819325103) (lf 12819325103)) (node (lf 15101321435) (lf 8634040099078023069754) (lf 15101321435) (lf 15101321435)) (node (lf 3424585) (lf 1044923083607244808) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1630343) (lf 864774700399067160) (lf 7231871351402665394188) (lf 1630343)) (node (lf 10773096719422698307588) (lf 1053925882802274328) (lf 15570616358) (lf 10773096719422698307588)) (node (lf 44535120437257) (lf 136347495727144) (lf 44535120437257) (lf 44535120437257)) (node (lf 129207851638955) (lf 954873078876897352) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 3288604689) (lf 131950455947304) (lf 7305793440084505690132) (lf 3288604689)) (node (lf 4228259887) (lf 8486511163792654336024) (lf 7674755370644922777670) (lf 4228259887)) (node (lf 14966972619) (lf 8855446056262632734764) (lf 14966972619) (lf 14966972619)) (node (lf 7986667575) (lf 8634040113371674230868) (lf 7986667575) (lf 7986667575))) (node (node (lf 7896026202252887867526) (lf 1008911878976176192) (lf 1044949472826228758) (lf 7896026202252887867526)) (node (lf 101717107859607) (lf 9150449837458353291292) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104422856248672326) (lf 9150566945342316298294) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3195173) (lf 1117021358502264932) (lf 3195173) (lf 3195173))) (node (node (lf 6375612447) (lf 119853479051275) (lf 91270202834976) (lf 6375612447)) (node (lf 869299194036617376) (lf 954863182198259752) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 193520556818464) (lf 8634112156672061128762) (lf 193520556818464) (lf 193520556818464)) (node (lf 3424599) (lf 8191147077034557440008) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548899) (lf 3408231) (lf 1044957168468213768) (lf 548899)) (node (lf 53330676293663) (lf 128652189450340) (lf 8191246169420499304480) (lf 53330676293663)) (node (lf 1613893) (lf 963875879145439272) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 7896161332227578953792) (lf 15504007331) (lf 15504007331))) (node (node (lf 1155211) (lf 774704907143184412) (lf 1044943974596919308) (lf 1155211)) (node (lf 8486322024707295297670) (lf 7379535382582227583000) (lf 111062486171696) (lf 8486322024707295297670)) (node (lf 129206509478091) (lf 8633913990591875072044) (lf 129206509478091) (lf 129206509478091)) (node (lf 13503521126143666798638) (lf 1053952271081832520) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 14161191059) (lf 837769595577647158) (lf 6493947550754970746902) (lf 14161191059)) (node (lf 26941055115281) (lf 1008892084880736284) (lf 15571075166) (lf 26941055115281)) (node (lf 132506252353743) (lf 8855274924974350483510) (lf 132506252353743) (lf 132506252353743)) (node (lf 3318163) (lf 9150639019429028773972) (lf 3318163) (lf 3318163))) (node (node (lf 101715631349897) (lf 109957874253831) (lf 6125057707475405668378) (lf 101715631349897)) (node (lf 1414164371814629402) (lf 8855392004271011168284) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14698504347) (lf 9150449853951027707962) (lf 14698504347) (lf 14698504347)) (node (lf 3424567) (lf 7305577260705321746440) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 7453160222693544607756) (lf 7158066364012550996100)) (node (lf 123705863938201) (lf 1117021359777448042) (lf 93469494558756) (lf 123705863938201)) (node (lf 918844288368394372) (lf 1035940071326973992) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407277777063) (lf 8634058116775067467840) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7527046280383705464964) (lf 85770967482396) (lf 828747003763834900) (lf 7527046280383705464964)) (node (lf 129204227498147) (lf 9150449835259330035736) (lf 127556906319946) (lf 129204227498147)) (node (lf 44535388872717) (lf 8265042159511796252716) (lf 44535388872717) (lf 44535388872717)) (node (lf 8855513644349823500462) (lf 8043744298613848326220) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10537312403) (lf 1053942375476805639) (lf 7453232285785140805654) (lf 10537312403)) (node (lf 132503030833297) (lf 7527091322972686172188) (lf 132503030833297) (lf 132503030833297)) (node (lf 8855446076609772716176) (lf 900819987743703094) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3244303) (lf 9150639020528540401750) (lf 3244303) (lf 3244303))) (node (node (lf 6862900449933387776138) (lf 112156897542151) (lf 855785094605422618) (lf 6862900449933387776138)) (node (lf 11732417495893935505438) (lf 8855446047466539712540) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1008926177527169180) (lf 8633995063081749282874) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 3547567) (lf 6125012661583527231496) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 117656804573195) (lf 6272613637970259607564) (lf 13221601413)) (node (lf 2886000675) (lf 9150287705672744402968) (lf 96768163708966) (lf 2886000675)) (node (lf 127007486189767) (lf 119853479051304) (lf 127007486189767) (lf 127007486189767)) (node (lf 131957033582792) (lf 9150666030031676768320) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 1695879) (lf 102263909990440) (lf 91269397528596) (lf 1695879)) (node (lf 97318390292645) (lf 954846690597830680) (lf 130854635290686) (lf 97318390292645)) (node (lf 7449747535) (lf 8486457131592242069548) (lf 7449747535) (lf 7449747535)) (node (lf 974899) (lf 1035940071327170636) (lf 974899) (lf 974899))) (node (node (lf 84023517546408279848181766) (lf 1035930175722176523) (lf 7453367393773962166294) (lf 84023517546408279848181766)) (node (lf 1343636) (lf 8486340029205837201436) (lf 1343636) (lf 1343636)) (node (lf 1744981) (lf 954863183272247350) (lf 1744981) (lf 1744981)) (node (lf 3522841) (lf 1053965465221365856) (lf 3522841) (lf 3522841))) (node (node (lf 86322065875085) (lf 1053958870097805396) (lf 15570518042) (lf 86322065875085)) (node (lf 7084410014100092207262) (lf 954857684640038952) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101321423) (lf 981886980059775034) (lf 15101321423) (lf 15101321423)) (node (lf 3293515) (lf 90169080578056) (lf 3293515) (lf 3293515)))) (node (node (node (lf 79790579942186610048679940) (lf 918817896196046872) (lf 1044928581433901068) (lf 79790579942186610048679940)) (node (lf 94569074278532) (lf 7379472332187444281368) (lf 909828291207708714) (lf 94569074278532)) (node (lf 110514274869385) (lf 1117021358502264872) (lf 110514274869385) (lf 110514274869385)) (node (lf 129207784521898) (lf 9150539933640156676168) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 10805715085) (lf 819749699509993516) (lf 1044942875622146068) (lf 10805715085)) (node (lf 4228243495) (lf 1053925882802765848) (lf 114362497499206) (lf 4228243495)) (node (lf 16040845519) (lf 1080958476085919788) (lf 16040845519) (lf 16040845519)) (node (lf 3080313) (lf 8634058127770183745620) (lf 3080313) (lf 3080313))) (node (node (lf 18143619768341) (lf 1035933476472012864) (lf 130851950936086) (lf 18143619768341)) (node (lf 101167352037526) (lf 900805694092541980) (lf 101167352037526) (lf 101167352037526)) (node (lf 122609976631447) (lf 9150593966940080570422) (lf 122609976631447) (lf 122609976631447)) (node (lf 3309863) (lf 9150666050922397696102) (lf 3309863) (lf 3309863))) (node (node (lf 4228112407) (lf 1053962168901124186) (lf 7305703374689027883040) (lf 4228112407)) (node (lf 106115221553312) (lf 100062269456424) (lf 106115221553312) (lf 106115221553312)) (node (lf 15101321377) (lf 9150639005135377612858) (lf 15101321377) (lf 15101321377)) (node (lf 3440987) (lf 127555697967112) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1204357) (lf 3211631) (lf 828743704692031500) (lf 1204357)) (node (lf 53330676293657) (lf 136348502524004) (lf 114359947362336) (lf 53330676293657)) (node (lf 55531042021443) (lf 1080969471201902632) (lf 55531042021443) (lf 55531042021443)) (node (lf 6778806341) (lf 8634031095177303195712) (lf 6778806341) (lf 6778806341))) (node (node (lf 1155085) (lf 837755301658050588) (lf 15570403340) (lf 1155085)) (node (lf 26940786647049) (lf 8264979098121896673304) (lf 15570698288) (lf 26940786647049)) (node (lf 8043708269824413548682) (lf 7527136367765052981292) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507192090831) (lf 8855473093253559795784) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 945840594210685075) (lf 900819990360948790) (lf 8781343815899115896854) (lf 945840594210685075)) (node (lf 35737416572945) (lf 1116978477548240924) (lf 35737416572945) (lf 35737416572945)) (node (lf 132506252353741) (lf 7896071254737473241142) (lf 132506252353741) (lf 132506252353741)) (node (lf 3178761) (lf 9150566962934502342742) (lf 3178761) (lf 3178761))) (node (node (lf 828750302635278472) (lf 1035937874518523976) (lf 1044925283838492698) (lf 828750302635278472)) (node (lf 12752216234) (lf 8486466129995403804700) (lf 12752216234) (lf 12752216234)) (node (lf 120410684874907) (lf 8265042167208377647162) (lf 120410684874907) (lf 120410684874907)) (node (lf 3391803) (lf 5682272789415183171592) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483101701) (lf 3449251) (lf 6051225687487578062860) (lf 2483101701)) (node (lf 123705863905425) (lf 6346382606463792283672) (lf 96768029491236) (lf 123705863905425)) (node (lf 47834058006599) (lf 1008922871206674472) (lf 47834058006599) (lf 47834058006599)) (node (lf 127008828350631) (lf 8486511185782886891584) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647215) (lf 1035913683047514123) (lf 84672327663636) (lf 647215)) (node (lf 129205167022243) (lf 8633977029991542095896) (lf 14899675230) (lf 129205167022243)) (node (lf 114912724082829) (lf 9150485875051465343020) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856716849) (lf 8855401037858544992332) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14295441557) (lf 1080963975187660854) (lf 1044928582104989718) (lf 14295441557)) (node (lf 1080961229026328720) (lf 8264961085922410414108) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6107619411) (lf 9150485880549023481910) (lf 6107619411) (lf 6107619411)) (node (lf 3195157) (lf 8855446081551400173658) (lf 3195157) (lf 3195157))) (node (node (lf 8043618172539877081226) (lf 1035940071326973963) (lf 7674701303260138422298) (lf 8043618172539877081226)) (node (lf 12953575611) (lf 1080949679992897564) (lf 12953575611) (lf 12953575611)) (node (lf 53332690034719) (lf 954865382295502906) (lf 53332690034719) (lf 53332690034719)) (node (lf 3293509) (lf 6051252706886319079432) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1105927) (lf 702645113813434392) (lf 7305631306099873546252) (lf 1105927)) (node (lf 15235063971) (lf 864774695634141208) (lf 107763280150566) (lf 15235063971)) (node (lf 8486430125394151096454) (lf 123152013983784) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925227) (lf 8265060189303468556360) (lf 1925227) (lf 1925227))) (node (node (lf 7600842271574581133446) (lf 116557292929064) (lf 7231916391796985692180) (lf 7600842271574581133446)) (node (lf 792728653582860428) (lf 9150539907251877609496) (lf 8781541999571487998020) (lf 792728653582860428)) (node (lf 6375989319) (lf 963864884968865836) (lf 6375989319) (lf 6375989319)) (node (lf 1666396739890462770) (lf 8634112166567665778764) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 100615985504407) (lf 900825487650652224) (lf 7453376400973216923670) (lf 100615985504407)) (node (lf 34638307581975) (lf 7379562406379015110684) (lf 34638307581975) (lf 34638307581975)) (node (lf 186922681532436) (lf 963870382527004726) (lf 186922681532436) (lf 186922681532436)) (node (lf 3277083) (lf 9150621011627589025888) (lf 3277083) (lf 3277083))) (node (node (lf 10805813397) (lf 981902375571374166) (lf 6493992592248802672672) (lf 10805813397)) (node (lf 175926223028256) (lf 94564711235624) (lf 175926223028256) (lf 175926223028256)) (node (lf 14967070927) (lf 8486511182484352008250) (lf 14967070927) (lf 14967070927)) (node (lf 3244369) (lf 7231871349203642138632) (lf 3244369) (lf 3244369)))) (node (node (node (lf 110510650499205) (lf 1008889888475185176) (lf 1044931879968833548) (lf 110510650499205)) (node (lf 56628003282983) (lf 8633850929201975492632) (lf 108863060230186) (lf 56628003282983)) (node (lf 128107132035269) (lf 7527091331768779194412) (lf 128107132035269) (lf 128107132035269)) (node (lf 876621) (lf 8265123239698251857992) (lf 876621) (lf 876621))) (node (node (lf 11879456905) (lf 918828891312324652) (lf 1044943975133790228) (lf 11879456905)) (node (lf 11879702695) (lf 8855473066865280729112) (lf 15570878534) (lf 11879702695)) (node (lf 62127843418185) (lf 8855491092258906521644) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040845503) (lf 8486511196778003169364) (lf 16040845503) (lf 16040845503))) (node (node (lf 1261025489527685140) (lf 1116998269764829248) (lf 6272613645666841002010) (lf 1261025489527685140)) (node (lf 12416639129) (lf 9150485866255372320796) (lf 12416639129) (lf 12416639129)) (node (lf 122060220809366) (lf 1116992771199893558) (lf 122060220809366) (lf 122060220809366)) (node (lf 3457321) (lf 5903588682303826657288) (lf 3457321) (lf 3457321))) (node (node (lf 10805829783) (lf 1035951068658057312) (lf 891813892027105312) (lf 10805829783)) (node (lf 6644342851) (lf 864793387331960872) (lf 6644342851) (lf 6644342851)) (node (lf 1859683) (lf 8043681241621995257920) (lf 1859683) (lf 1859683)) (node (lf 3342687) (lf 107761266884616) (lf 3342687) (lf 3342687)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 111059801817096) (lf 155653)) (node (lf 14966579355) (lf 1080987064931844192) (lf 104464342564896) (lf 14966579355)) (node (lf 15235326147) (lf 1008908577555300392) (lf 15235326147) (lf 15235326147)) (node (lf 7181492323) (lf 7896125303430559924288) (lf 7181492323) (lf 7181492323))) (node (node (lf 900803497552822404) (lf 1053925884748972056) (lf 12349177868) (lf 900803497552822404)) (node (lf 88859811084653856798556166) (lf 7527091320773662916632) (lf 127555698294832) (lf 88859811084653856798556166)) (node (lf 936859236700815496) (lf 8855256905078282829868) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 827469) (lf 9150566955237920948296) (lf 827469) (lf 827469))) (node (node (lf 7674638256168252833928) (lf 94564711235591) (lf 1044949472692011028) (lf 7674638256168252833928)) (node (lf 16040452267) (lf 774704900767809564) (lf 122059347443786) (lf 16040452267)) (node (lf 101553310987325458780586000) (lf 7527109351664846848054) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 15973728446) (lf 1053958868151599188) (lf 15973728446) (lf 15973728446))) (node (node (lf 84122774184073) (lf 954873081494143048) (lf 7305631313796454940698) (lf 84122774184073)) (node (lf 12953526425) (lf 8855355975473992138780) (lf 12953526425) (lf 12953526425)) (node (lf 52232909840411) (lf 9150666024534118629430) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326251) (lf 76974940848136) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597575) (lf 3482023) (lf 7674512144379207122956) (lf 1597575)) (node (lf 88521357631641) (lf 1080990361923141643) (lf 130852622024736) (lf 88521357631641)) (node (lf 55531042021381) (lf 109957874253864) (lf 55531042021381) (lf 55531042021381)) (node (lf 13208400242012121219110) (lf 963875880085143616) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 95117487743109) (lf 900805696709787676) (lf 6124994653782087483412) (lf 95117487743109)) (node (lf 1400875) (lf 9150422813661565763608) (lf 936856486981271620) (lf 1400875)) (node (lf 44535388921925) (lf 864785693166534700) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194319) (lf 8043735291414593568844) (lf 16175194319) (lf 16175194319))) (node (node (lf 46730922074117) (lf 981884783653765174) (lf 8191075027137100775446) (lf 46730922074117)) (node (lf 91882494649641645491191824) (lf 774704904525938716) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 132505178546321) (lf 8855301946572114755638) (lf 132505178546321) (lf 132505178546321)) (node (lf 3178765) (lf 1053959967663226966) (lf 3178765) (lf 3178765))) (node (node (lf 85231410240267290920763402) (lf 1080973869248479243) (lf 1044926383350136858) (lf 85231410240267290920763402)) (node (lf 35738356244535) (lf 8486484144393913319452) (lf 35738356244535) (lf 35738356244535)) (node (lf 1794205) (lf 9150485882748046737466) (lf 1794205) (lf 1794205)) (node (lf 3309887) (lf 7305586267904576503816) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 7010456379322219577356) (lf 4630683653)) (node (lf 8265006124671624773784) (lf 7526974227183351070744) (lf 108862657576996) (lf 8265006124671624773784)) (node (lf 98531217785703672605851654) (lf 981902372551442472) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071984270166769830) (lf 1053947873035321408) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 1433745) (lf 1080949681804935196) (lf 7231844334202947633172) (lf 1433745)) (node (lf 8633913991695749628042) (lf 918817893578801176) (lf 107764890763326) (lf 8633913991695749628042)) (node (lf 14027432077) (lf 8633995055385167888428) (lf 14027432077) (lf 14027432077)) (node (lf 132506789224625) (lf 8634058123372137234508) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1237015) (lf 864793392365174842) (lf 8781442895090918227990) (lf 1237015)) (node (lf 3691405347) (lf 7379535384781250838556) (lf 3691405347) (lf 3691405347)) (node (lf 14295916691) (lf 918834386253217846) (lf 14295916691) (lf 14295916691)) (node (lf 3227927) (lf 1117012562409193562) (lf 3227927) (lf 3227927))) (node (node (lf 18143888187405) (lf 1117004867103031372) (lf 7674737332057157451802) (lf 18143888187405)) (node (lf 12953575583) (lf 9150638988642703196188) (lf 12953575583) (lf 12953575583)) (node (lf 12913153249393488019486) (lf 8043744288718243676218) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3293511) (lf 7305631303900850290696) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1122439) (lf 819738704393715736) (lf 7010501415318493364236) (lf 1122439)) (node (lf 1351717) (lf 1008889885857480728) (lf 1044946175365038118) (lf 1351717)) (node (lf 44535120453701) (lf 126450683117608) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411962059) (lf 7896161336625625464904) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5435957261) (lf 9060515880) (lf 936849887495585812) (lf 5435957261)) (node (lf 1433647) (lf 8855419023669752184856) (lf 122058944790596) (lf 1433647)) (node (lf 14966989007) (lf 9150566939844758159404) (lf 14966989007) (lf 14966989007)) (node (lf 8121147447) (lf 9150666036628746534988) (lf 8121147447) (lf 8121147447))) (node (node (lf 118209782210711) (lf 981890280943468608) (lf 111060741341206) (lf 118209782210711)) (node (lf 11437512784544503480342) (lf 8486367050803601473564) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 117112082825364) (lf 981884781036519478) (lf 117112082825364) (lf 117112082825364)) (node (lf 3211553) (lf 1080990361923141732) (lf 3211553) (lf 3211553))) (node (node (lf 2214846491) (lf 1117010364392734806) (lf 828753601639006240) (lf 2214846491)) (node (lf 106115691389089) (lf 864791188308672552) (lf 106115691389089) (lf 106115691389089)) (node (lf 1843297) (lf 1053944574500438074) (lf 1843297) (lf 1843297)) (node (lf 3490133) (lf 93467615510536) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548875) (lf 3391845) (lf 122054918258696) (lf 548875)) (node (lf 8191210140627843104918) (lf 126450683117579) (lf 107762877497376) (lf 8191210140627843104918)) (node (lf 14161633475) (lf 1116994970222805032) (lf 14161633475) (lf 14161633475)) (node (lf 106993846205060452603936802) (lf 8633995066380284166208) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 221195) (lf 1116976279800709144) (lf 107761535320076) (lf 221195)) (node (lf 1035923583015338118) (lf 8855256894083166552088) (lf 107763951239216) (lf 1035923583015338118)) (node (lf 1663051) (lf 8264979109117012951084) (lf 1663051) (lf 1663051)) (node (lf 62129856929895) (lf 8855446071655795523656) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5570224147) (lf 1053936877918584839) (lf 5903651740395191353366) (lf 5570224147)) (node (lf 1450033) (lf 900805692213231644) (lf 122059750096976) (lf 1450033)) (node (lf 132505178595533) (lf 8264979114614571089974) (lf 132505178595533) (lf 132505178595533)) (node (lf 3227907) (lf 8855473099850629562452) (lf 3227907) (lf 3227907))) (node (node (lf 88520954912905) (lf 981894679258415176) (lf 8191075029336124031002) (lf 88520954912905)) (node (lf 1531963) (lf 954848889621086236) (lf 1531963) (lf 1531963)) (node (lf 14967070931) (lf 864793389747929146) (lf 14967070931) (lf 14967070931)) (node (lf 3309873) (lf 6493920521460625080328) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335443) (lf 3473779) (lf 828744804203675660) (lf 1335443)) (node (lf 123708011454623) (lf 1080992562489983082) (lf 91270471270436) (lf 123708011454623)) (node (lf 112713432342661) (lf 981896874993221672) (lf 112713432342661) (lf 112713432342661)) (node (lf 128108608643271) (lf 9150548936441364922432) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 112711552966797) (lf 963856091224653852) (lf 1044917586854330388) (lf 112711552966797)) (node (lf 102816082665643) (lf 864774698050256920) (lf 13289062470) (lf 102816082665643)) (node (lf 42336231399437) (lf 7822320301741961707564) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943791) (lf 8634031101774372962380) (lf 16040943791) (lf 16040943791))) (node (node (lf 10182981044251920580612) (lf 100064618643510) (lf 90170020102166) (lf 10182981044251920580612)) (node (lf 132504104607919) (lf 6863008536317934354460) (lf 132504104607919) (lf 132504104607919)) (node (lf 8855378520966094717072) (lf 7896107283534492270646) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3293453) (lf 8855473100950141190230) (lf 3293453) (lf 3293453))) (node (node (lf 120409073885339) (lf 963882479503720524) (lf 7674638252865355120666) (lf 120409073885339)) (node (lf 35738356211743) (lf 1008892085149630492) (lf 35738356211743) (lf 35738356211743)) (node (lf 1745101) (lf 8265060181606887161914) (lf 1745101) (lf 1745101)) (node (lf 3440961) (lf 8781325793804024987656) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221568645) (lf 85770966892555) (lf 7674539165976971395084) (lf 13221568645)) (node (lf 1335331) (lf 8486204919017992585240) (lf 1044928583178731558) (lf 1335331)) (node (lf 118210990497987) (lf 1080981565829988392) (lf 118210990497987) (lf 118210990497987)) (node (lf 136904835915977) (lf 9150620994035402981440) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1695883) (lf 100064618266664) (lf 1044923084412551188) (lf 1695883)) (node (lf 3288703019) (lf 9150503878454858579992) (lf 111063425695806) (lf 3288703019)) (node (lf 5436465227) (lf 8043735273822407524396) (lf 5436465227) (lf 5436465227)) (node (lf 1085498367650955440) (lf 8634085144969901506636) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 47832447049751) (lf 963872583899070522) (lf 104463671476246) (lf 47832447049751)) (node (lf 12416491669) (lf 8043618171436002656284) (lf 12416491669) (lf 12416491669)) (node (lf 14698569923) (lf 7896161326730020814902) (lf 14698569923) (lf 14698569923)) (node (lf 3408153) (lf 9150639022727563657306) (lf 3408153) (lf 3408153))) (node (node (lf 88521223397525) (lf 116557293060180) (lf 111061009776666) (lf 88521223397525)) (node (lf 12819325087) (lf 864785690750451752) (lf 12819325087) (lf 12819325087)) (node (lf 123710025162959) (lf 8855401027962940342330) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195211) (lf 8781370829800298774536) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1122313) (lf 900803497418096664) (lf 91268860657676) (lf 1122313)) (node (lf 10773348921001831055364) (lf 1080947480969150488) (lf 7305703380186586021930) (lf 10773348921001831055364)) (node (lf 1477224663142137864) (lf 1053968763756265512) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 130857656139978) (lf 8486457146985404858440) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 5436088337) (lf 131950724382760) (lf 7453367392674450538516) (lf 5436088337)) (node (lf 7449485359) (lf 8634085116382599184408) (lf 111063962566726) (lf 7449485359)) (node (lf 16040714443) (lf 9150593961442522431532) (lf 16040714443) (lf 16040714443)) (node (lf 2039929) (lf 8855401042256591503444) (lf 2039929) (lf 2039929))) (node (node (lf 7896026205551489900678) (lf 105562176782400) (lf 8781587010278994346006) (lf 7896026205551489900678)) (node (lf 105015642742935) (lf 7527172387765978988572) (lf 105015642742935) (lf 105015642742935)) (node (lf 12618104422856248672278) (lf 1008906378800791606) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3162407) (lf 1117024657037197412) (lf 3162407) (lf 3162407))) (node (node (lf 2080595991) (lf 119856096378970) (lf 1044926383752790048) (lf 2080595991)) (node (lf 106115624272048) (lf 963870381587218472) (lf 106115624272048) (lf 106115624272048)) (node (lf 1585320401457250336) (lf 8855473085556978401338) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3490135) (lf 1044931879700398088) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457383) (lf 5534689831825006821388) (lf 77978150488493595035746308)) (node (lf 35736342732825) (lf 131948912345095) (lf 1044943975939096608) (lf 35736342732825)) (node (lf 42336097181763) (lf 981890277923356712) (lf 42336097181763) (lf 42336097181763)) (node (lf 15772442819) (lf 8043735284817523802176) (lf 15772442819) (lf 15772442819))) (node (node (lf 1269899) (lf 819740903148535836) (lf 8781541968785162420236) (lf 1269899)) (node (lf 26940786663461) (lf 7527109335172172431384) (lf 1044946176036126768) (lf 26940786663461)) (node (lf 129206375243971) (lf 8855274919476792344620) (lf 129206375243971) (lf 129206375243971)) (node (lf 13503521126143398363182) (lf 1080973869248708680) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10403111059) (lf 864791193073483830) (lf 7010456384819777716246) (lf 10403111059)) (node (lf 62125695672361) (lf 85768618180636) (lf 130856782774366) (lf 62125695672361)) (node (lf 123709085556937) (lf 9150422830154240180278) (lf 123709085556937) (lf 123709085556937)) (node (lf 3449251) (lf 9150666041026793046100) (lf 3449251) (lf 3449251))) (node (node (lf 6789122479188201341064) (lf 109960223293512) (lf 6272631660065350516762) (lf 6789122479188201341064)) (node (lf 1414164371814563866) (lf 9150539909450900865052) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 122610245066955) (lf 7527172404258653405242) (lf 122610245066955) (lf 122610245066955)) (node (lf 3473719) (lf 81372987424776) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1089541) (lf 3375481) (lf 7674521151578461880332) (lf 1089541)) (node (lf 106113677893777) (lf 1117024658043895920) (lf 1044928583044513828) (lf 106113677893777)) (node (lf 954873085387358340) (lf 1053954470104891432) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 128108608413863) (lf 8855419045659984740416) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7527046286980976582794) (lf 85768618082315) (lf 7010456383720266088468) (lf 7527046286980976582794)) (node (lf 129205167038635) (lf 7527172385566955733016) (lf 13960151120) (lf 129205167038635)) (node (lf 5436448781) (lf 900814490185564204) (lf 5436448781) (lf 5436448781)) (node (lf 1974385) (lf 963882477154910284) (lf 1974385) (lf 1974385))) (node (node (lf 14295408787) (lf 1053942375476805643) (lf 91269531746326) (lf 14295408787)) (node (lf 132504104607889) (lf 7822239228152575868956) (lf 132504104607889) (lf 132504104607889)) (node (lf 1728595) (lf 8486403093894271664182) (lf 1728595) (lf 1728595)) (node (lf 3260687) (lf 9150666042126304673878) (lf 3260687) (lf 3260687))) (node (node (lf 8043492070650799079562) (lf 112156897542155) (lf 936849887898239002) (lf 8043492070650799079562)) (node (lf 106115691405495) (lf 9150593952646429409308) (lf 106115691405495) (lf 106115691405495)) (node (lf 1826911) (lf 8855355991966666555450) (lf 1826911) (lf 1826911)) (node (lf 3178821) (lf 6272586614173472079880) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074183301) (lf 123154362793995) (lf 828750301761896460) (lf 11074183301)) (node (lf 6644129827) (lf 774702701744554008) (lf 1044931881713664038) (lf 6644129827)) (node (lf 127008023060679) (lf 1053962166686400552) (lf 127008023060679) (lf 127008023060679)) (node (lf 136355080093896) (lf 7822338331533634011208) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1433759) (lf 105562176487464) (lf 1044926382947483668) (lf 1433759)) (node (lf 97318390292621) (lf 8486457120597125791768) (lf 7674737355146901635140) (lf 97318390292621)) (node (lf 5302214727) (lf 8634031084182186917932) (lf 5302214727) (lf 5302214727)) (node (lf 811091) (lf 1053954470105088076) (lf 811091) (lf 811091))) (node (node (lf 84023517546408279781031942) (lf 1080966172666970119) (lf 7674728322658879438870) (lf 84023517546408279781031942)) (node (lf 12349374612) (lf 8633913981795782049820) (lf 12349374612) (lf 12349374612)) (node (lf 186922681647172) (lf 8634031089679745056822) (lf 186922681647172) (lf 186922681647172)) (node (lf 3162395) (lf 1080987063388242016) (lf 3162395) (lf 3162395))) (node (node (lf 10537361557) (lf 1080980467862077524) (lf 130852219371546) (lf 10537361557)) (node (lf 1581121) (lf 963864884028997672) (lf 1581121) (lf 1581121)) (node (lf 15101321375) (lf 8634058113476532584506) (lf 15101321375) (lf 15101321375)) (node (lf 3342667) (lf 1044925282630533128) (lf 3342667) (lf 3342667)))) (node (node (node (lf 79791760533807327459983364) (lf 954846692946640920) (lf 7010555458514021908492) (lf 79791760533807327459983364)) (node (lf 1368103) (lf 7895981166252251250712) (lf 127555698245674) (lf 1368103)) (node (lf 128107132035271) (lf 1117024657037197352) (lf 128107132035271) (lf 128107132035271)) (node (lf 1071985919098699946) (lf 8265105225299742343240) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 11879456909) (lf 837764098019508268) (lf 8781532965983954173972) (lf 11879456909)) (node (lf 7449468967) (lf 1080947480969642008) (lf 8191291226307494019142) (lf 7449468967)) (node (lf 8781650092566125297862) (lf 1116987273641754668) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2040040) (lf 8855419056655101018196) (lf 2040040) (lf 2040040))) (node (node (lf 13745439023113) (lf 1035933474257109003) (lf 1044957169407737878) (lf 13745439023113)) (node (lf 855785096552431766) (lf 8486403079600620503068) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 118211661586583) (lf 1035927976699265078) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326247) (lf 9150666053121420951658) (lf 3326247) (lf 3326247))) (node (node (lf 6375596055) (lf 1117012563415990362) (lf 96767761055776) (lf 6375596055)) (node (lf 1597507) (lf 1053942375476805672) (lf 1597507) (lf 1597507)) (node (lf 123710025113761) (lf 9150666026733141884986) (lf 123710025113761) (lf 123710025113761)) (node (lf 3490139) (lf 104462731952136) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335429) (lf 3244399) (lf 7010429357724455305228) (lf 1335429)) (node (lf 53330676293649) (lf 136348770959460) (lf 8191291205416773091360) (lf 53330676293649)) (node (lf 46734412161093) (lf 1116998268757737512) (lf 46734412161093) (lf 46734412161093)) (node (lf 1603336999258325028) (lf 8855392024062220468288) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 80999653353768227677749252) (lf 837755296490422283) (lf 130851279847436) (lf 80999653353768227677749252)) (node (lf 10920688686960707141640) (lf 837753100285984792) (lf 130853695766576) (lf 10920688686960707141640)) (node (lf 8634004080183119200394) (lf 7822284272944942678060) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507192090799) (lf 8855491107652069310536) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1220629) (lf 918834388602028086) (lf 828750302432985110) (lf 1220629)) (node (lf 62126769446953) (lf 6715389547731715719196) (lf 62126769446953) (lf 62126769446953)) (node (lf 123709085556881) (lf 8043645207327418089526) (lf 123709085556881) (lf 123709085556881)) (node (lf 3211529) (lf 1008923970986836054) (lf 3211529) (lf 3211529))) (node (node (lf 828750302635262088) (lf 1053952273028038728) (lf 6272640667264605274138) (lf 828750302635262088)) (node (lf 12752216218) (lf 8634040082585348653084) (lf 12752216218) (lf 12752216218)) (node (lf 999919527894007962) (lf 900822186766958650) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3440955) (lf 5903633718300100444168) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630585349) (lf 3473785) (lf 6125012663782550487052) (lf 4630585349)) (node (lf 123708011454617) (lf 6715317487938654404632) (lf 1044931881579446308) (lf 123708011454617)) (node (lf 56630687899719) (lf 116554944118824) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143297191) (lf 8634085138372831739968) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81605370723245044590002182) (lf 1053928083772227612) (lf 6125039689778361270292) (lf 81605370723245044590002182)) (node (lf 6862972516324592599178) (lf 8855337958876459368472) (lf 1900728) (lf 6862972516324592599178)) (node (lf 13758980293) (lf 7822338316140471222316) (lf 13758980293) (lf 13758980293)) (node (lf 7583965233) (lf 9150548943038434689100) (lf 7583965233) (lf 7583965233))) (node (node (lf 10537312389) (lf 1080963973643681803) (lf 7305703369191469744150) (lf 10537312389)) (node (lf 8855301943827497320592) (lf 819740900799725596) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5839151123) (lf 7822338321638029361206) (lf 5839151123) (lf 5839151123)) (node (lf 3227925) (lf 9150593986731289870426) (lf 3227925) (lf 3227925))) (node (node (lf 1286173) (lf 1053954470104891399) (lf 7305793443383040573466) (lf 1286173)) (node (lf 106115691372719) (lf 1116978477548732444) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690001999) (lf 8486457139288823463994) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162439) (lf 6125039683181291503624) (lf 3162439) (lf 3162439)))) (node (node (node (lf 73735) (lf 702645114081869848) (lf 7453205258689818394636) (lf 73735)) (node (lf 11476983971) (lf 918817891967893528) (lf 7674737338654227218470) (lf 11476983971)) (node (lf 8486466154191170060422) (lf 1035951066443415592) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449960523) (lf 918844281857867848) (lf 7449960523) (lf 7449960523))) (node (node (lf 1187857) (lf 117656804573224) (lf 7305703368091958116372) (lf 1187857)) (node (lf 96768634470564) (lf 8043744270026546003992) (lf 111063828348996) (lf 96768634470564)) (node (lf 7449731143) (lf 8855401020266358947884) (lf 7449731143) (lf 7449731143)) (node (lf 1859795) (lf 8855473095452583051340) (lf 1859795) (lf 1859795))) (node (node (lf 118209782161559) (lf 918839886160166976) (lf 7674737329858134196246) (lf 118209782161559)) (node (lf 11437260579116744491030) (lf 7527136358968959959068) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14295916741) (lf 8486466144289054965814) (lf 14295916741) (lf 14295916741)) (node (lf 3375389) (lf 8855491120846208843872) (lf 3375389) (lf 3375389))) (node (node (lf 10805813389) (lf 1008923973335646294) (lf 7305649331493499338784) (lf 10805813389)) (node (lf 1441187619047604256) (lf 1053936877918584872) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14967070879) (lf 8634085135074296856634) (lf 14967070879) (lf 14967070879)) (node (lf 3375445) (lf 7453232278088559411208) (lf 3375445) (lf 3375445)))) (node (node (node (lf 110511187435657) (lf 1008889888743620632) (lf 855785093665898508) (lf 110511187435657)) (node (lf 56628540153895) (lf 8855211858086892765208) (lf 114360618450986) (lf 56628540153895)) (node (lf 114912455598217) (lf 7822239236948668891180) (lf 114912455598217) (lf 114912455598217)) (node (lf 876589) (lf 981894676641169480) (lf 876589) (lf 876589))) (node (node (lf 14026940553) (lf 954857688331354156) (lf 8781541973183208931348) (lf 14026940553)) (node (lf 12819243183) (lf 9150620972045170425880) (lf 130855172161606) (lf 12819243183)) (node (lf 44535388905489) (lf 9150638997438796218412) (lf 44535388905489) (lf 44535388905489)) (node (lf 1949918) (lf 8634085149367948017748) (lf 1949918) (lf 1949918))) (node (node (lf 1261021641035644936) (lf 1116998270033264704) (lf 6493974574551758274586) (lf 1261021641035644936)) (node (lf 16711622839) (lf 7896125283639350624284) (lf 16711622839) (lf 16711622839)) (node (lf 118211594469526) (lf 8855473083357955145782) (lf 118211594469526) (lf 118211594469526)) (node (lf 3162411) (lf 6124949611188743929864) (lf 3162411) (lf 3162411))) (node (node (lf 12819112095) (lf 1035951066443415563) (lf 12349341728) (lf 12819112095)) (node (lf 5033746499) (lf 918836583665713192) (lf 5033746499) (lf 5033746499)) (node (lf 6913040483) (lf 900825485301841984) (lf 6913040483) (lf 6913040483)) (node (lf 3375457) (lf 1044942874816839688) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 286725) (lf 3539297) (lf 114358336749576) (lf 286725)) (node (lf 12819095703) (lf 1080987063388209163) (lf 7305793446681575456800) (lf 12819095703)) (node (lf 13624729795) (lf 102261292744744) (lf 13624729795) (lf 13624729795)) (node (lf 6913024067) (lf 8043699256020504772672) (lf 6913024067) (lf 6913024067))) (node (node (lf 900803498022609030) (lf 1053925885017407512) (lf 104463000387596) (lf 900803498022609030)) (node (lf 127005875298467) (lf 8264961083723387158552) (lf 1071957878195994672) (lf 127005875298467)) (node (lf 1044945627757707400) (lf 7084387488397454164012) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 827437) (lf 1008916274405441608) (lf 827437) (lf 827437))) (node (node (lf 1543675923) (lf 94564711235595) (lf 122055723565076) (lf 1543675923)) (node (lf 12819226791) (lf 819740897712603164) (lf 15570911306) (lf 12819226791)) (node (lf 101553901283135817486237712) (lf 7822257256844736544822) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3162371) (lf 1080980466318475348) (lf 3162371) (lf 3162371))) (node (node (lf 101715094462613) (lf 963880280480464968) (lf 7453205266386399789082) (lf 101715094462613)) (node (lf 16711688377) (lf 9150503880653881835548) (lf 16711688377) (lf 16711688377)) (node (lf 1558297154224275530) (lf 7379562422871689527354) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178801) (lf 5682263782215928414216) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1204363) (lf 3359091) (lf 81373255860236) (lf 1204363)) (node (lf 106113677910173) (lf 1080990363735162982) (lf 1071984265401319456) (lf 106113677910173)) (node (lf 97926681079912863791333380) (lf 1053952271081603112) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13208400238163494748198) (lf 8486466149786613104704) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 95118293082253) (lf 918820094950866972) (lf 828744804740546580) (lf 95118293082253)) (node (lf 58827831877675) (lf 7527136356769936703512) (lf 13154844740) (lf 58827831877675)) (node (lf 5436448843) (lf 8633941012189639344172) (lf 5436448843) (lf 5436448843)) (node (lf 16175194287) (lf 8265096220299510841420) (lf 16175194287) (lf 16175194287))) (node (node (lf 46731190509573) (lf 1008906381149601846) (lf 1044923084546768918) (lf 46731190509573)) (node (lf 91882494649641645491159056) (lf 8633850931400998748188) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 132506252353681) (lf 9150449851752004452406) (lf 132506252353681) (lf 132506252353681)) (node (lf 3195149) (lf 1080981565830103126) (lf 3195149) (lf 3195149))) (node (node (lf 87421711769747) (lf 1080973871060746312) (lf 7305676349792728727578) (lf 87421711769747)) (node (lf 35738356244527) (lf 8634058096983858167836) (lf 35738356244527) (lf 35738356244527)) (node (lf 1843413) (lf 7822338323837052616762) (lf 1843413) (lf 1843413)) (node (lf 3350935) (lf 7453160220494521352200) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 3416479) (lf 7231817308207136849932) (lf 9463472261)) (node (lf 8265006124671624773776) (lf 7822122132363240767512) (lf 114360215797796) (lf 8265006124671624773776)) (node (lf 98531217821735768226848774) (lf 1008923970718318632) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1071983720075411622) (lf 1080969471202197568) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1695889) (lf 1116978478555529244) (lf 7305631310497920057364) (lf 1695889)) (node (lf 1417261) (lf 8486421091800106762264) (lf 7674737351848366751806) (lf 1417261)) (node (lf 13758931085) (lf 8855355984270085161004) (lf 13758931085) (lf 13758931085)) (node (lf 132507124957392) (lf 8855419052257054507084) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 30238650343447) (lf 900822189115768890) (lf 855785094336987158) (lf 30238650343447)) (node (lf 3691405331) (lf 7527109337371195686940) (lf 3691405331) (lf 3691405331)) (node (lf 14698602707) (lf 8633995060882726027318) (lf 14698602707) (lf 14698602707)) (node (lf 3277079) (lf 8855473103149164445786) (lf 3277079) (lf 3277079))) (node (node (lf 1279039888305635348) (lf 963886877550231636) (lf 108861986488346) (lf 1279039888305635348)) (node (lf 105015911309471) (lf 9150666010240467468316) (lf 105015911309471) (lf 105015911309471)) (node (lf 12913148743045081579550) (lf 8265105217603160948794) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3342663) (lf 7453205256490795139080) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1237127) (lf 837753102634795032) (lf 90169349013516) (lf 1237127)) (node (lf 55528357437477) (lf 83569594925080) (lf 114360350015526) (lf 55528357437477)) (node (lf 40136939708425) (lf 128649974808616) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411962027) (lf 8043735289215570313288) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 2214731785) (lf 9328951336) (lf 12349243412) (lf 2214731785)) (node (lf 3288719403) (lf 9150566928849641881624) (lf 15570862148) (lf 3288719403)) (node (lf 16040730831) (lf 1008900881242652716) (lf 16040730831) (lf 16040730831)) (node (lf 7986798679) (lf 8265105231896812109908) (lf 7986798679) (lf 7986798679))) (node (node (lf 6715326495144419672198) (lf 981890281211904064) (lf 1044946174291296278) (lf 6715326495144419672198)) (node (lf 105015777091751) (lf 8633941003393546321948) (lf 105015777091751) (lf 105015777091751)) (node (lf 1761367) (lf 8634058111277509328950) (lf 1761367) (lf 1761367)) (node (lf 3244321) (lf 1117019159478976612) (lf 3244321) (lf 3244321))) (node (node (lf 2214846487) (lf 1117010364661170262) (lf 7305658338692754096160) (lf 2214846487)) (node (lf 106115691323553) (lf 900819985864507432) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332689952801) (lf 1080966172667314234) (lf 53332689952801) (lf 53332689952801)) (node (lf 3539285) (lf 828759097586614280) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 286739) (lf 3539301) (lf 15570370568) (lf 286739)) (node (lf 1318945) (lf 126453166162020) (lf 7674737335355692335136) (lf 1318945)) (node (lf 15235375299) (lf 900825483422728232) (lf 15235375299) (lf 15235375299)) (node (lf 15772475619) (lf 8855355995265201438784) (lf 15772475619) (lf 15772475619))) (node (node (lf 352267) (lf 85770966990876) (lf 7674737324360576057356) (lf 352267)) (node (lf 1035927981061849222) (lf 9150404799263056248856) (lf 7674737344151785357360) (lf 1035927981061849222)) (node (lf 58829979623499) (lf 837764095402262572) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856897103) (lf 9150593976835685220424) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10134659219) (lf 1053936880133685292) (lf 6051225692985136201750) (lf 10134659219)) (node (lf 35737416622121) (lf 918820090991149084) (lf 15570960464) (lf 35737416622121)) (node (lf 123709085573321) (lf 837769592960401462) (lf 123709085573321) (lf 123709085573321)) (node (lf 3260675) (lf 9150621005030519259220) (lf 3260675) (lf 3260675))) (node (node (lf 101715631349909) (lf 1008916276754251848) (lf 1044923084815204378) (lf 101715631349909)) (node (lf 34638576050203) (lf 8486457122796149047324) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967070923) (lf 8633941019886220738618) (lf 14967070923) (lf 14967070923)) (node (lf 3359031) (lf 828743704423596040) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597587) (lf 3506547) (lf 7231799293808627335180) (lf 1597587)) (node (lf 88521223381137) (lf 1080992562758418538) (lf 1044926384021225508) (lf 88521223381137)) (node (lf 954875284611965122) (lf 1008918473160097832) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 128108608643239) (lf 8265123235300205346880) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 6346382602072256233604) (lf 981870489734168604) (lf 6125012668180596998164) (lf 6346382602072256233604)) (node (lf 129204361732267) (lf 8633941001194523066392) (lf 936859785516154954) (lf 129204361732267)) (node (lf 5167996941) (lf 7896107278036934131756) (lf 5167996941) (lf 5167996941)) (node (lf 16040911055) (lf 8855392030659290234956) (lf 16040911055) (lf 16040911055))) (node (node (lf 86321931657363) (lf 100062269456395) (lf 6494001593950499291158) (lf 86321931657363)) (node (lf 106114751766673) (lf 7084369465202851627036) (lf 106114751766673) (lf 106114751766673)) (node (lf 8855446076609906966672) (lf 8043681236124437119030) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3162383) (lf 9150621006130030886998) (lf 3162383) (lf 3162383))) (node (node (lf 120409073901723) (lf 981896878281670732) (lf 96767358402586) (lf 120409073901723)) (node (lf 34638576148527) (lf 8486511165991677591580) (lf 34638576148527) (lf 34638576148527)) (node (lf 1745053) (lf 918836585276473402) (lf 1745053) (lf 1745053)) (node (lf 3506497) (lf 5903651732698609958920) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000375941) (lf 9060024331) (lf 84671790792716) (lf 10000375941)) (node (lf 2617548835) (lf 8633778871607937433624) (lf 828759099599880230) (lf 2617548835)) (node (lf 127007083520195) (lf 1117010363385823272) (lf 127007083520195) (lf 127007083520195)) (node (lf 136905372803273) (lf 8855491103254022799424) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1302663) (lf 100064886702120) (lf 7231871355800711905300) (lf 1302663)) (node (lf 24741897609229) (lf 8043735262827291246616) (lf 114361960628286) (lf 24741897609229)) (node (lf 5436465223) (lf 8265096202707324796972) (lf 5436465223) (lf 5436465223)) (node (lf 132506722107568) (lf 8855446073854818779212) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 84022336846697872777953286) (lf 1008908580441292858) (lf 1044939577221431318) (lf 84022336846697872777953286)) (node (lf 1507492) (lf 8264979100320919928860) (lf 1507492) (lf 1507492)) (node (lf 14698569875) (lf 8043735279319965663286) (lf 14698569875) (lf 14698569875)) (node (lf 3424537) (lf 9150666044325327929434) (lf 3424537) (lf 3424537))) (node (node (lf 88521223397517) (lf 1035944471588290644) (lf 114359544709146) (lf 88521223397517)) (node (lf 12819292335) (lf 900814488306286632) (lf 12819292335) (lf 12819292335)) (node (lf 15101321431) (lf 9150548933142830039098) (lf 15101321431) (lf 15101321431)) (node (lf 3244363) (lf 828752500516749320) (lf 3244363) (lf 3244363)))) (node (node (node (lf 40133852274697) (lf 900803497686532120) (lf 7453250294686092181516) (lf 40133852274697)) (node (lf 11611185315) (lf 1116976278524985368) (lf 96768432144426) (lf 11611185315)) (node (lf 114912455614661) (lf 1117019159478976552) (lf 114912455614661) (lf 114912455614661)) (node (lf 130857656139946) (lf 8634031099575349706824) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 5436219409) (lf 136348502523944) (lf 7674728321559367811092) (lf 5436219409)) (node (lf 3154468903) (lf 8855446045267516456984) (lf 8191264204709729747014) (lf 3154468903)) (node (lf 14966972615) (lf 1035922479141126188) (lf 14966972615) (lf 14966972615)) (node (lf 25233924214) (lf 9150548947436481200212) (lf 25233924214) (lf 25233924214))) (node (node (lf 7896026205551422750854) (lf 105559827677195) (lf 122055857782806) (lf 7896026205551422750854)) (node (lf 104465954168998) (lf 7822320292945868685340) (lf 104465954168998) (lf 104465954168998)) (node (lf 12618104419007622332438) (lf 8634085132875273601078) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3211559) (lf 8855491124144743727206) (lf 3211559) (lf 3211559))) (node (node (lf 4228112411) (lf 1035947767908483083) (lf 7305676353091263610912) (lf 4228112411)) (node (lf 106115624272032) (lf 981884780365135912) (lf 106115624272032) (lf 106115624272032)) (node (lf 193520556703776) (lf 9150620990736868098106) (lf 193520556703776) (lf 193520556703776)) (node (lf 3359067) (lf 855785093397463048) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1106053) (lf 3539303) (lf 6124985642184786214924) (lf 1106053)) (node (lf 53328528777241) (lf 131950455947364) (lf 8781541979780278698016) (lf 53328528777241)) (node (lf 46734143692867) (lf 1008911876090232872) (lf 46734143692867) (lf 46734143692867)) (node (lf 15772442787) (lf 8265096213702441074752) (lf 15772442787) (lf 15772442787))) (node (node (lf 1400971) (lf 819740903416971292) (lf 114358605185036) (lf 1400971)) (node (lf 22542605918217) (lf 7822257240352062128152) (lf 114361021104176) (lf 22542605918217)) (node (lf 129207314784459) (lf 9150422824656682041388) (lf 129207314784459) (lf 129207314784459)) (node (lf 132507192090855) (lf 1117002666804543560) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14161207443) (lf 864791193341919286) (lf 7674539171474529533974) (lf 14161207443)) (node (lf 62126769446957) (lf 1053928081825529884) (lf 15973810286) (lf 62126769446957)) (node (lf 132505178579145) (lf 7379562420672666271798) (lf 132505178579145) (lf 132505178579145)) (node (lf 3514795) (lf 981902373222563926) (lf 3514795) (lf 3514795))) (node (node (lf 720660063086346376) (lf 109957874253835) (lf 6493992588950267789338) (lf 720660063086346376)) (node (lf 1414162721943142426) (lf 8043744272225569259548) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610245066907) (lf 7822320309438543102010) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522871) (lf 1044916486537379848) (lf 3522871) (lf 3522871)))) (node (node (node (lf 872488965) (lf 3408249) (lf 82472767504396) (lf 872488965)) (node (lf 123708011454621) (lf 1117024658312331376) (lf 828759099465662500) (lf 123708011454621)) (node (lf 954875284410613892) (lf 1080976068271767592) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407143526599) (lf 9150566950839874437184) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7527046286980775231620) (lf 85771235917852) (lf 7231817312605183361044) (lf 7527046286980775231620)) (node (lf 129204361715875) (lf 7822320290746845429784) (lf 127557308973136) (lf 129204361715875)) (node (lf 114912724082885) (lf 8633977040986658373676) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584211025) (lf 8486466156383682871372) (lf 7584211025) (lf 7584211025))) (node (node (lf 10537345173) (lf 1053942377691824182) (lf 1044926383081701398) (lf 10537345173)) (node (lf 864788446912544912) (lf 7896026204447548293148) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5839167571) (lf 8633977046484216512566) (lf 5839167571) (lf 5839167571)) (node (lf 3293455) (lf 1008926170010091610) (lf 3293455) (lf 3293455))) (node (node (lf 8043618172539944263818) (lf 112159514984524) (lf 12349292570) (lf 8043618172539944263818)) (node (lf 106115691405487) (lf 1035913683048103964) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332690034775) (lf 9150503897146556252218) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195205) (lf 7010456377123196321800) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221666949) (lf 126452897726475) (lf 7010483400919983849484) (lf 13221666949)) (node (lf 11208532131) (lf 819738698689347608) (lf 12349390886) (lf 11208532131)) (node (lf 127008023109831) (lf 1080983764853276712) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117024664621465800) (lf 7896125307828606435400) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1695903) (lf 109960223064104) (lf 7231889370199221420052) (lf 1695903)) (node (lf 95119232770189) (lf 8634031073187070640152) (lf 108864805060676) (lf 95119232770189)) (node (lf 6375989323) (lf 8855392013067104190508) (lf 6375989323) (lf 6375989323)) (node (lf 811059) (lf 1080976068271964236) (lf 811059) (lf 811059))) (node (node (lf 100615582834835) (lf 1116994971229945914) (lf 107762206408726) (lf 100615582834835)) (node (lf 1499191) (lf 8855274910680699322396) (lf 1499191) (lf 1499191)) (node (lf 186922681647124) (lf 8855392018564662329398) (lf 186922681647124) (lf 186922681647124)) (node (lf 3195163) (lf 1117015860944076896) (lf 3195163) (lf 3195163))) (node (node (lf 10537361549) (lf 1117009264881107028) (lf 6125057710773940551712) (lf 10537361549)) (node (lf 35738356162593) (lf 981879282806915112) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610245099727) (lf 8855419042361449857082) (lf 122610245099727) (lf 122610245099727)) (node (lf 3178833) (lf 6272640657369000624136) (lf 3178833) (lf 3178833)))) (node (node (node (lf 79791760605864921497911300) (lf 963853892201398296) (lf 7305703363693911605260) (lf 79791760605864921497911300)) (node (lf 30239321546787) (lf 8264916047727113371672) (lf 107763548586026) (lf 30239321546787)) (node (lf 114912455614601) (lf 6863008545114027376684) (lf 114912455614601) (lf 114912455614601)) (node (lf 925803) (lf 963880278131654728) (lf 925803) (lf 925803))) (node (node (lf 14026940557) (lf 864785695783780396) (lf 7674737328758622568468) (lf 14026940557)) (node (lf 7449600047) (lf 1116976278525476888) (lf 1044949476047454278) (lf 7449600047)) (node (lf 1712209) (lf 8634112148975479734316) (lf 1712209) (lf 1712209)) (node (lf 16712007864) (lf 9150566961834990714964) (lf 16712007864) (lf 16712007864))) (node (node (lf 18143619768329) (lf 1053947875249963072) (lf 1071984264730230806) (lf 18143619768329)) (node (lf 104465886920854) (lf 8633977032190565351452) (lf 104465886920854) (lf 104465886920854)) (node (lf 122609976533143) (lf 1053942375477182518) (lf 122609976533143) (lf 122609976533143)) (node (lf 3408169) (lf 5460866824533992112136) (lf 3408169) (lf 3408169))) (node (node (lf 6375858207) (lf 1117012563684425818) (lf 1044931881311010848) (lf 6375858207)) (node (lf 4765294659) (lf 1080963973643681832) (lf 4765294659) (lf 4765294659)) (node (lf 15101206689) (lf 7527172407557188288576) (lf 15101206689) (lf 15101206689)) (node (lf 3539291) (lf 7453367386077380771848) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 7231790286609372577804) (lf 1597573)) (node (lf 87045020344130017658339344) (lf 1053968765702455398) (lf 8781587015776552484896) (lf 87045020344130017658339344)) (node (lf 55530505183301) (lf 918844280247222312) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 9150539929242110165056) (lf 1892455) (lf 1892455))) (node (node (lf 81000833945388945089052676) (lf 837755301926486044) (lf 1071984264059142156) (lf 81000833945388945089052676)) (node (lf 1333091880732508196) (lf 8486340027006813945880) (lf 1044957171152568368) (lf 1333091880732508196)) (node (lf 8634058124478226456714) (lf 7896071249239915102252) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16175194343) (lf 9150639012831959007304) (lf 16175194343) (lf 16175194343))) (node (node (lf 46730922074131) (lf 954863185621057590) (lf 7305631311597431685142) (lf 46730922074131)) (node (lf 62125695639569) (lf 7084324429206577840156) (lf 62125695639569) (lf 62125695639569)) (node (lf 132505178579089) (lf 8265006136212335362102) (lf 132505178579089) (lf 132505178579089)) (node (lf 3227913) (lf 8634085150467459645526) (lf 3227913) (lf 3227913))) (node (node (lf 1269787) (lf 1053952273296474184) (lf 7231871359099246788634) (lf 1269787)) (node (lf 104466155389082) (lf 8855401011470265925660) (lf 104466155389082) (lf 104466155389082)) (node (lf 1843419) (lf 8486403096093294919738) (lf 1843419) (lf 1843419)) (node (lf 3506491) (lf 6272568599774962565128) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409392645) (lf 3506553) (lf 6272586616372495335436) (lf 1409392645)) (node (lf 123708011454609) (lf 6862891440528599253016) (lf 1044939578160955428) (lf 123708011454609)) (node (lf 56630687883331) (lf 1053958868151468072) (lf 56630687883331) (lf 56630687883331)) (node (lf 1071984270166999238) (lf 8855446067257749012544) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 1187979) (lf 1053928084040663068) (lf 6272613642368306118676) (lf 1187979)) (node (lf 8633859947400709554314) (lf 9150485864056349065240) (lf 15973417070) (lf 8633859947400709554314)) (node (lf 112713566560397) (lf 7896125292435443646508) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192074449) (lf 8265123241897275113548) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14295474325) (lf 1080963975456096310) (lf 7674638250666331865110) (lf 14295474325)) (node (lf 1080969475564880016) (lf 8633895967397272535068) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14430150867) (lf 7896125297933001785398) (lf 14430150867) (lf 14430150867)) (node (lf 3277077) (lf 1035947767908565082) (lf 3277077) (lf 3277077))) (node (node (lf 18143888236565) (lf 1053954470104891403) (lf 7674728324857902694426) (lf 18143888236565)) (node (lf 106115691372703) (lf 8855473069064303984668) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690001951) (lf 8634031091878768312378) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211591) (lf 6272613635771236352008) (lf 3211591) (lf 3211591)))) (node (node (node (lf 188423) (lf 83571943735320) (lf 7674566187574735667212) (lf 188423)) (node (lf 15235080355) (lf 954846689523728408) (lf 108862791794726) (lf 15235080355)) (node (lf 8486466157489772093574) (lf 1053965465221333032) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7181459531) (lf 8633995070778330677320) (lf 7181459531) (lf 7181459531))) (node (node (lf 1140957193) (lf 119855827861544) (lf 96766955749396) (lf 1140957193)) (node (lf 96768634470540) (lf 963853889852588056) (lf 1044946177378304068) (lf 96768634470540)) (node (lf 7449862223) (lf 981879283478380588) (lf 7449862223) (lf 7449862223)) (node (lf 1851602) (lf 9150621000632472748108) (lf 1851602) (lf 1851602))) (node (node (lf 100615985488019) (lf 918839886428602432) (lf 108861718052886) (lf 100615985488019)) (node (lf 11437512784544503578662) (lf 7822284264148849655836) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14295916693) (lf 8634040096878999814198) (lf 14295916693) (lf 14295916693)) (node (lf 3391773) (lf 9150639026026098540640) (lf 3391773) (lf 3391773))) (node (node (lf 10537312397) (lf 117656804687958) (lf 90170691190816) (lf 10537312397)) (node (lf 1441187619047604256) (lf 1080958476085461032) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14967038159) (lf 8855446063959214129210) (lf 14967038159) (lf 14967038159)) (node (lf 3391829) (lf 91268592222216) (lf 3391829) (lf 3391829)))) (node (node (node (lf 684626317392527492) (lf 83571944226840) (lf 882806691430170636) (lf 684626317392527492)) (node (lf 30239724199971) (lf 9150359763266782461976) (lf 15570649130) (lf 30239724199971)) (node (lf 128106595131529) (lf 8043600165833586163756) (lf 128106595131529) (lf 128106595131529)) (node (lf 925797) (lf 8486484168583169130568) (lf 925797) (lf 925797))) (node (node (lf 11879587985) (lf 981879286095626284) (lf 7674755343157132083220) (lf 11879587985)) (node (lf 16040468655) (lf 8855491081263790243864) (lf 1071984267951456326) (lf 16040468655)) (node (lf 62128917192781) (lf 9150666019036560490540) (lf 62128917192781) (lf 62128917192781)) (node (lf 1949886) (lf 8855446078252865290324) (lf 1949886) (lf 1949886))) (node (node (lf 1261025489527685128) (lf 918844284206678088) (lf 828750302701420570) (lf 1261025489527685128)) (node (lf 106115288719513) (lf 918820092602056732) (lf 106115288719513) (lf 106115288719513)) (node (lf 122060220711062) (lf 9150620988537844842550) (lf 122060220711062) (lf 122060220711062)) (node (lf 3195179) (lf 7231754255613330292744) (lf 3195179) (lf 3195179))) (node (node (lf 14966595743) (lf 1053965465221332999) (lf 127555698163744) (lf 14966595743)) (node (lf 13356277955) (lf 954865381221548072) (lf 13356277955) (lf 13356277955)) (node (lf 7181475939) (lf 8486403099391829803072) (lf 7181475939) (lf 7181475939)) (node (lf 3408225) (lf 108860778528776) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 548869) (lf 3309923) (lf 8191291192222633558024) (lf 548869)) (node (lf 14966579351) (lf 1117015861950873696) (lf 7453367399271520305184) (lf 14966579351)) (node (lf 14161600707) (lf 1053944574500093992) (lf 14161600707) (lf 14161600707)) (node (lf 6913024035) (lf 918839883811356736) (lf 6913024035) (lf 6913024035))) (node (node (lf 1138699) (lf 1080947482513244184) (lf 1044939576550342668) (lf 1138699)) (node (lf 127005875364007) (lf 819738701776470040) (lf 7305766433879904206896) (lf 127005875364007)) (node (lf 1044949476249747592) (lf 7379535393577343860780) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 630829) (lf 8486511190180933402696) (lf 630829) (lf 630829))) (node (node (lf 1812111379) (lf 94567328940076) (lf 15570468884) (lf 1812111379)) (node (lf 16040452263) (lf 837755296490520604) (lf 130855440597066) (lf 16040452263)) (node (lf 101553901350691461298454544) (lf 7896044233139708969014) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3187075) (lf 1117009263874310228) (lf 3187075) (lf 3187075))) (node (node (lf 101715631349911) (lf 963880280748900424) (lf 7674566195271317061658) (lf 101715631349911)) (node (lf 16711622809) (lf 7896161312436369653788) (lf 16711622809) (lf 16711622809)) (node (lf 1558297154224275482) (lf 7527136375461634375738) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211569) (lf 5903624711100845686792) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335435) (lf 3391859) (lf 5682272791614206427148) (lf 1335435)) (node (lf 106113677910169) (lf 1117019160485757030) (lf 6272640672762163413028) (lf 106113677910169)) (node (lf 112713432342723) (lf 954875276826345512) (lf 112713432342723) (lf 112713432342723)) (node (lf 13208400242012120989734) (lf 8634040102376557953088) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 112711552868493) (lf 918820095219302428) (lf 7231799298206673846292) (lf 112711552868493)) (node (lf 90067113590792198824411146) (lf 7822284261949826400280) (lf 127556503666756) (lf 90067113590792198824411146)) (node (lf 44535388921869) (lf 8855301941074556616748) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943847) (lf 954875277900152908) (lf 16040943847) (lf 16040943847))) (node (node (lf 10182728842672787832836) (lf 1008906381418037302) (lf 8781370837496880168982) (lf 10182728842672787832836)) (node (lf 106114751783085) (lf 8855211860285916020764) (lf 106114751783085) (lf 106114751783085)) (node (lf 8855446076609906966728) (lf 7527172402059630149686) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3244301) (lf 1117010363385938006) (lf 3244301) (lf 3244301))) (node (node (lf 102815008792731) (lf 1117002667811340360) (lf 93468823470106) (lf 102815008792731)) (node (lf 35738356244511) (lf 8855419025868775440412) (lf 35738356244511) (lf 35738356244511)) (node (lf 1843405) (lf 7896125300132025040954) (lf 1843405) (lf 1843405)) (node (lf 3375425) (lf 82472499068936) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000343173) (lf 3383707) (lf 7305604284502109274124) (lf 10000343173)) (node (lf 8265006124671624741008) (lf 7895909108658213191704) (lf 122056797306916) (lf 8265006124671624741008)) (node (lf 98531217821735768159698950) (lf 117654455762984) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905372803303) (lf 1116998268758032448) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1302667) (lf 1116978478823964700) (lf 7674566191972782178324) (lf 1302667)) (node (lf 26941055131685) (lf 8633995044390051610648) (lf 108864402407486) (lf 26941055131685)) (node (lf 936861435992506508) (lf 9150503889449974857772) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132507124957360) (lf 1008918473428697164) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 47832447000599) (lf 900822189384204346) (lf 12349259798) (lf 47832447000599)) (node (lf 3959840803) (lf 7822257242551085383708) (lf 3959840803) (lf 3959840803)) (node (lf 14430134467) (lf 8855355989767643299894) (lf 14430134467) (lf 14430134467)) (node (lf 3293463) (lf 9150621008329054142554) (lf 3293463) (lf 3293463))) (node (node (lf 1279039888305635340) (lf 1008922873824018516) (lf 8781541976481743814682) (lf 1279039888305635340)) (node (lf 12819325111) (lf 819749693805658152) (lf 12819325111) (lf 12819325111)) (node (lf 123710025195735) (lf 963872581550260282) (lf 123710025195735) (lf 123710025195735)) (node (lf 3408201) (lf 87970057289736) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1368199) (lf 837753102903230488) (lf 1044925282898968588) (lf 1368199)) (node (lf 55528088969221) (lf 1035911484024356888) (lf 122056931524646) (lf 55528088969221)) (node (lf 44535120453641) (lf 131948912345128) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407411765419) (lf 8265096218100487585864) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3288473609) (lf 126452897726504) (lf 104463537258516) (lf 3288473609)) (node (lf 3288719399) (lf 1008889886126374936) (lf 130855037943876) (lf 3288719399)) (node (lf 13893198023) (lf 8634085127377715462188) (lf 13893198023) (lf 13893198023)) (node (lf 7986798647) (lf 963886875201421396) (lf 7986798647) (lf 7986798647))) (node (node (lf 7895918115861830975622) (lf 1008911878707740736) (lf 114359276273686) (lf 7895918115861830975622)) (node (lf 105015777091735) (lf 8855301932278463594524) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232641372183) (lf 8855419040162426601526) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277089) (lf 1080992560946430052) (lf 3277089) (lf 3277089))) (node (node (lf 4228128799) (lf 119853479051271) (lf 7453232291282698944544) (lf 4228128799)) (node (lf 106115288670369) (lf 918834384642424872) (lf 106115288670369) (lf 106115288670369)) (node (lf 193520556818512) (lf 1116994970223149114) (lf 193520556818512) (lf 193520556818512)) (node (lf 3359063) (lf 96766150443016) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548883) (lf 3359079) (lf 130851011411976) (lf 548883)) (node (lf 18144022470681) (lf 128651921014884) (lf 108862389141536) (lf 18144022470681)) (node (lf 8338874188302428700867) (lf 918839882200645672) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007363) (lf 9150503900445091135552) (lf 15504007363) (lf 15504007363))) (node (node (lf 614411) (lf 774704906874748956) (lf 108861046964236) (lf 614411)) (node (lf 1035927981531652230) (lf 7084387477402337886232) (lf 108863462883376) (lf 1035927981531652230)) (node (lf 99740291179273090748661770) (lf 8486340038001930223660) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110620845065368920025317422) (lf 1035937872303915080) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10403094675) (lf 1116987274916986924) (lf 6125012669280108625942) (lf 10403094675)) (node (lf 35737416605737) (lf 981870486713860124) (lf 130855843250256) (lf 35737416605737)) (node (lf 132505178595529) (lf 8633913996089433210934) (lf 132505178595529) (lf 132505178595529)) (node (lf 3293443) (lf 8855491114249139077204) (lf 3293443) (lf 3293443))) (node (node (lf 101715094446217) (lf 1008916277022687304) (lf 8781370839695903424538) (lf 101715094446217)) (node (lf 1414164371814629418) (lf 8634031075386093895708) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14967070875) (lf 8855301948771138011194) (lf 14967070875) (lf 14967070875)) (node (lf 3408183) (lf 7231790284410349322248) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597603) (lf 3539315) (lf 7305586270103599759372) (lf 1597603)) (node (lf 106113677893785) (lf 1117021359509012586) (lf 7010528450110397169700) (lf 106113677893785)) (node (lf 7822338331541218279556) (lf 112156897542184) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407277777095) (lf 981890278594658368) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7526974222789667537028) (lf 981870490002604060) (lf 6272586620770541846548) (lf 7526974222789667537028)) (node (lf 102815948431523) (lf 8855301930079440338968) (lf 13557497930) (lf 102815948431523)) (node (lf 5436448837) (lf 8043681230626878980140) (lf 5436448837) (lf 5436448837)) (node (lf 16040911023) (lf 9150539935839179931724) (lf 16040911023) (lf 16040911023))) (node (node (lf 10268876947) (lf 100064887078966) (lf 828753600967917590) (lf 10268876947)) (node (lf 132504104607917) (lf 7379517370382741323804) (lf 132504104607917) (lf 132504104607917)) (node (lf 8855446076609906933904) (lf 8265042165009354391606) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3211535) (lf 8855491115348650704982) (lf 3211535) (lf 3211535))) (node (node (lf 120409073868947) (lf 1008918475777507404) (lf 1044931880908357658) (lf 120409073868947)) (node (lf 96111964126363120197550110) (lf 8634085118581622439964) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1679517) (lf 8486421110491804434490) (lf 1679517) (lf 1679517)) (node (lf 3522881) (lf 6051225685288554807304) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074117765) (lf 100064618266635) (lf 6125039685380314759180) (lf 11074117765)) (node (lf 2885984291) (lf 8855139800492854706200) (lf 7305703377987562766374) (lf 2885984291)) (node (lf 118211393167559) (lf 1008926169741606952) (lf 118211393167559) (lf 118211393167559)) (node (lf 136355549880550) (lf 9150639008433912496192) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 1433735) (lf 102263641554984) (lf 7305658332095684329492) (lf 1433735)) (node (lf 26941055082509) (lf 8265096191712208519192) (lf 15570812990) (lf 26941055082509)) (node (lf 6376005711) (lf 954857685714108460) (lf 6376005711) (lf 6376005711)) (node (lf 974931) (lf 9150593979034708475980) (lf 974931) (lf 974931))) (node (node (lf 84023517438318590189256710) (lf 102263910334522) (lf 7305793441184017317910) (lf 84023517438318590189256710)) (node (lf 1507476) (lf 837755299309240348) (lf 1507476) (lf 1507476)) (node (lf 8043744303020015894674) (lf 8265096208204882935862) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3490073) (lf 1035951066443448416) (lf 3490073) (lf 3490073))) (node (node (lf 10805813403) (lf 1035944469373550603) (lf 122056126218266) (lf 10805813403)) (node (lf 12819292319) (lf 918828887084204072) (lf 12819292319) (lf 12819292319)) (node (lf 123710025162911) (lf 8265123232001670463546) (lf 123710025162911) (lf 123710025162911)) (node (lf 3260747) (lf 7231862342004387381256) (lf 3260747) (lf 3260747)))) (node (node (node (lf 40134926082057) (lf 918817895927611416) (lf 93467883945996) (lf 40134926082057)) (node (lf 11611185285) (lf 7084324427007554584600) (lf 1044931881982099498) (lf 11611185285)) (node (lf 128106595147973) (lf 1080992560946429992) (lf 128106595147973) (lf 128106595147973)) (node (lf 130857655943338) (lf 8855392028460266979400) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 9731940489) (lf 136348770959400) (lf 107762072190996) (lf 9731940489)) (node (lf 7449468971) (lf 1035911484024848408) (lf 8781560015069509140550) (lf 7449468971)) (node (lf 16040714439) (lf 1053936877919043628) (lf 16040714439) (lf 16040714439)) (node (lf 25233924214) (lf 981901273710936148) (lf 25233924214) (lf 25233924214))) (node (node (lf 1253401) (lf 105562445217856) (lf 15570485270) (lf 1253401)) (node (lf 104465954168982) (lf 8043681221830785957916) (lf 104465954168982) (lf 104465954168982)) (node (lf 122609976631495) (lf 8855446061760190873654) (lf 122609976631495) (lf 122609976631495)) (node (lf 3227943) (lf 9150639029324633423974) (lf 3227943) (lf 3227943))) (node (node (lf 6375596059) (lf 1035947770391609434) (lf 93469226123296) (lf 6375596059)) (node (lf 106115624206496) (lf 1008906378532012072) (lf 106115624206496) (lf 106115624206496)) (node (lf 15101321425) (lf 8855491099955487916090) (lf 15101321425) (lf 15101321425)) (node (lf 3391835) (lf 12349145096) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138821) (lf 3162479) (lf 6272559594774731063308) (lf 1138821)) (node (lf 53330676293661) (lf 131950724382820) (lf 7674755349754201849888) (lf 53330676293661)) (node (lf 46734412128323) (lf 105559827677224) (lf 46734412128323) (lf 46734412128323)) (node (lf 1053968771877191842) (lf 954868680830386240) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 1663115) (lf 837755296490422279) (lf 122055186694156) (lf 1663115)) (node (lf 26940786663433) (lf 7896044216647034552344) (lf 122057602613296) (lf 26940786663433)) (node (lf 129207314768067) (lf 7379562415175108132908) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175194347) (lf 8634112164368642523208) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161240211) (lf 900819990092513334) (lf 1044919786011836438) (lf 14161240211)) (node (lf 62125695672337) (lf 1080949679992406044) (lf 62125695672337) (lf 62125695672337)) (node (lf 114912724066449) (lf 7527136373262611120182) (lf 114912724066449) (lf 114912724066449)) (node (lf 3547567) (lf 8855419057754612645974) (lf 3547567) (lf 3547567))) (node (node (lf 828746454143238280) (lf 109960491728968) (lf 7010501423015074758682) (lf 828746454143238280)) (node (lf 105015911211163) (lf 963856088875843612) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245001371) (lf 8043681238323460374586) (lf 122610245001371) (lf 122610245001371)) (node (lf 3359035) (lf 8781316786604770230280) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409359877) (lf 3424633) (lf 1044917586317459468) (lf 1409359877)) (node (lf 106113677861009) (lf 702645107438092312) (lf 7010555471708161441828) (lf 106113677861009)) (node (lf 954875284611965060) (lf 1117004865827602472) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 131407143526567) (lf 1008911876358930496) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 385041) (lf 1035913685262712860) (lf 7305604288900155785236) (lf 385041)) (node (lf 129205167055019) (lf 900803495069286424) (lf 1071971072872398928) (lf 129205167055019)) (node (lf 14027432139) (lf 8855337969871575646252) (lf 14027432139) (lf 14027432139)) (node (lf 7584210993) (lf 8634040108973627719756) (lf 7584210993) (lf 7584210993))) (node (node (lf 10268876933) (lf 1080963973643681799) (lf 828755799991205910) (lf 10268876933)) (node (lf 1080969475564880044) (lf 8043600157037493141532) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 6107603027) (lf 8855337975369133785142) (lf 6107603027) (lf 6107603027)) (node (lf 3326223) (lf 8486511200076538052698) (lf 3326223) (lf 3326223))) (node (node (lf 8043618171440365453450) (lf 1035940073541779532) (lf 127555698114586) (lf 8043618171440365453450)) (node (lf 106115691405471) (lf 1053928081826021404) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332690034767) (lf 8265096210403906191418) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227973) (lf 84671522357256) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221798021) (lf 128652189450247) (lf 7231844329804901122060) (lf 13221798021)) (node (lf 11476967587) (lf 837753097467265048) (lf 127555698212902) (lf 11476967587)) (node (lf 7896134315035445444742) (lf 1117012562409111592) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136355549880520) (lf 8043699260418551283784) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 1695919) (lf 112159246352424) (lf 93468420816916) (lf 1695919)) (node (lf 97318390243469) (lf 8855392002071987912728) (lf 1044943978355015748) (lf 97318390243469)) (node (lf 7449731147) (lf 9150539918246993887276) (lf 7449731147) (lf 7449731147)) (node (lf 679987) (lf 1117004865827799116) (lf 679987) (lf 679987))) (node (node (lf 118207768879251) (lf 1116994971498381370) (lf 1044942875756363798) (lf 118207768879251)) (node (lf 30239992635415) (lf 9150422815860589019164) (lf 30239992635415) (lf 30239992635415)) (node (lf 1531270608053633044) (lf 9150539923744552026166) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3244315) (lf 8634112177562782056544) (lf 3244315) (lf 3244315))) (node (node (lf 88521223348365) (lf 1117009265149542484) (lf 6272631663363885400096) (lf 88521223348365)) (node (lf 175926223028272) (lf 1008900880973791272) (lf 175926223028272) (lf 175926223028272)) (node (lf 14967070935) (lf 1008908577824047162) (lf 14967070935) (lf 14967070935)) (node (lf 3211601) (lf 828753600028393480) (lf 3211601) (lf 3211601)))) (node (node (node (lf 84122371432581) (lf 981868290710913048) (lf 96766418878476) (lf 84122371432581)) (node (lf 30239724216359) (lf 774702705502683160) (lf 7674737340853250474026) (lf 30239724216359)) (node (lf 128106595147913) (lf 7379517379178834346028) (lf 128106595147913) (lf 128106595147913)) (node (lf 876645) (lf 8634040106774604464200) (lf 876645) (lf 876645))) (node (node (lf 10805715081) (lf 900814492534374444) (lf 108861583835156) (lf 10805715081)) (node (lf 11879702699) (lf 8634112137980363456536) (lf 122059079008326) (lf 11879702699)) (node (lf 53331750395977) (lf 8855473077860397006892) (lf 53331750395977) (lf 53331750395977)) (node (lf 2039992) (lf 1008922871475208276) (lf 2039992) (lf 2039992))) (node (node (lf 18143619751945) (lf 1080969472745799744) (lf 6125039693076896153626) (lf 18143619751945)) (node (lf 12953526455) (lf 8855337961075482624028) (lf 12953526455) (lf 12953526455)) (node (lf 122060220809414) (lf 1080963973644058678) (lf 122060220809414) (lf 122060220809414)) (node (lf 3424553) (lf 5682227753418909384712) (lf 3424553) (lf 3424553))) (node (node (lf 10805829787) (lf 123154362826848) (lf 855785095008075808) (lf 10805829787)) (node (lf 5033730115) (lf 1116992771199516712) (lf 5033730115) (lf 5033730115)) (node (lf 123709957996704) (lf 7822320312737077985344) (lf 123709957996704) (lf 123709957996704)) (node (lf 3318163) (lf 7674728314962298044424) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3309935) (lf 7305577262904345001996) (lf 1204359)) (node (lf 87046200935750735069642768) (lf 1053968763756265483) (lf 122056528871456) (lf 87046200935750735069642768)) (node (lf 55531042054213) (lf 954873077803057192) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029808136231) (lf 8043744292016778559552) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81000834017446539126980612) (lf 864776899690758172) (lf 5682272796012252938260) (lf 81000834017446539126980612)) (node (lf 1333088032240467976) (lf 8633913979596758794264) (lf 12752191550) (lf 1333088032240467976)) (node (lf 8634058124478159274122) (lf 8043645201829859950636) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507192058063) (lf 9150666034429723279432) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 46731190509587) (lf 963870384875814966) (lf 7674566193072293806102) (lf 46731190509587)) (node (lf 91880723694654925561987088) (lf 7379472334386467536924) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 132506252353737) (lf 864791190724673590) (lf 132506252353737) (lf 132506252353737)) (node (lf 3260681) (lf 9150593984532266614870) (lf 3260681) (lf 3260681))) (node (node (lf 32437539397651) (lf 1080973869248479239) (lf 7674593216869081333786) (lf 32437539397651)) (node (lf 12550750362) (lf 9150548916650155622428) (lf 12550750362) (lf 12550750362)) (node (lf 1794261) (lf 8633977048683239768122) (lf 1794261) (lf 1794261)) (node (lf 3522875) (lf 6493929528659879837704) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483134469) (lf 3539321) (lf 6493947545257412608012) (lf 2483134469)) (node (lf 7084274890716363292816) (lf 7084252369413516525592) (lf 107763145932836) (lf 7084274890716363292816)) (node (lf 56630687948871) (lf 1080980466318344232) (lf 56630687948871) (lf 56630687948871)) (node (lf 1071984270166999206) (lf 9150593972437638709312) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1187975) (lf 1080949681536499740) (lf 828750302298767380) (lf 1187975)) (node (lf 8633913991695816810634) (lf 7822338305145354944536) (lf 130857454469230) (lf 8633913991695816810634)) (node (lf 14027432133) (lf 918828888695078956) (lf 14027432133) (lf 14027432133)) (node (lf 132507192074417) (lf 981896875664425036) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14295408773) (lf 1116992772206690358) (lf 96767089967126) (lf 14295408773)) (node (lf 1080969475564863632) (lf 8855256896282189807644) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14698586323) (lf 8043699250522946633782) (lf 14698586323) (lf 14698586323)) (node (lf 3162391) (lf 1053962166686482522) (lf 3162391) (lf 3162391))) (node (node (lf 18143888236557) (lf 1053954472319729740) (lf 107762474844186) (lf 18143888236557)) (node (lf 12953575607) (lf 9150620974244193681436) (lf 12953575607) (lf 12953575607)) (node (lf 105784551419033653416149022) (lf 8855392020763685584954) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227975) (lf 6493974564656153624584) (lf 3227975) (lf 3227975)))) (node (node (node (lf 319495) (lf 774702708119928856) (lf 87970325725196) (lf 319495)) (node (lf 15235113123) (lf 963853888912687128) (lf 7674755353052736733222) (lf 15235113123)) (node (lf 8486466157489704943750) (lf 1080987063388209192) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181459499) (lf 8855355999663247949896) (lf 7181459499) (lf 7181459499))) (node (node (lf 2214731789) (lf 119856096297000) (lf 1044931880505704468) (lf 2214731789)) (node (lf 95119165653132) (lf 981868288362102808) (lf 114362363281476) (lf 95119165653132)) (node (lf 14027448523) (lf 8634058105779951190060) (lf 14027448523) (lf 14027448523)) (node (lf 8121147495) (lf 8855491109851092566092) (lf 8121147495) (lf 8121147495))) (node (node (lf 118208171532435) (lf 954868683179196480) (lf 1044943975268007958) (lf 118208171532435)) (node (lf 11437512784544503578646) (lf 7896071240443822080028) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 117112149942421) (lf 8855401025763917086774) (lf 117112149942421) (lf 117112149942421)) (node (lf 3440925) (lf 9150666047623862812768) (lf 3440925) (lf 3440925))) (node (node (lf 720662262378037388) (lf 1035945571099918422) (lf 1044925284241145888) (lf 720662262378037388)) (node (lf 175926222913568) (lf 1116987273641295912) (lf 175926222913568) (lf 175926222913568)) (node (lf 14967038111) (lf 9150593969139103825978) (lf 14967038111) (lf 14967038111)) (node (lf 3424597) (lf 1044926382142177288) (lf 3424597) (lf 3424597)))) (node (node (node (lf 7379382255801213173892) (lf 83572212662296) (lf 909828289194442764) (lf 7379382255801213173892)) (node (lf 56628540137507) (lf 6863008534118911098904) (lf 936849889374634032) (lf 56628540137507)) (node (lf 128107132035209) (lf 819749696892747820) (lf 128107132035209) (lf 128107132035209)) (node (lf 925773) (lf 8634058121173113978952) (lf 925773) (lf 925773))) (node (node (lf 14027071633) (lf 1008900883591462956) (lf 111060607123476) (lf 14027071633)) (node (lf 11745452199) (lf 9150638986443679940632) (lf 114362765934666) (lf 11745452199)) (node (lf 62128917192777) (lf 7084387493895012302902) (lf 62128917192777) (lf 62128917192777)) (node (lf 1818814) (lf 9150593983432754987092) (lf 1818814) (lf 1818814))) (node (node (lf 1261025489527668744) (lf 918844284475113544) (lf 7010483408616565243930) (lf 1261025489527668744)) (node (lf 136902151184567) (lf 8486421093999130017820) (lf 136902151184567) (lf 136902151184567)) (node (lf 999917328870719638) (lf 8855491097756464660534) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3244331) (lf 7453115184498247565320) (lf 3244331) (lf 3244331))) (node (node (lf 10671579287) (lf 1053965467167572064) (lf 7305766425083811184672) (lf 10671579287)) (node (lf 13624713411) (lf 963872580610506792) (lf 13624713411) (lf 13624713411)) (node (lf 6778806339) (lf 8633977051981774651456) (lf 6778806339) (lf 6778806339)) (node (lf 3440993) (lf 1044943974328483848) (lf 3440993) (lf 3440993)))))))
set_option maxRecDepth 524288 in
private def p39254 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1249b7407d808e01f23a9c8410ea552060828171029951fe0168434a8fb0954138547b88a615ea99ac095266951e6031804901011cce324808081771ccc05d419180920642a3bc10128eb138c06c54738ace3ac23b5c76b013d01f60c1807c8e7b207439e540d8d7214123ddc7bb0e311f2e42187ca893b025c24e47bf86620362398c0fd04811cb605d940d029d001e05d872d0e62210441887190f7e01cc0038440893f025c24f547180ce0be406c542d83da022ca16400d86b20032a16c10906b250b2a37c0c5067951b601a809ea8d71c743bf54698faa141239bc7370175141e2f28506a8cf159ca1654658e5a02ea9f7d3ef0505209e42288270db1518e12b82e0a8c31b0c19e541980b60a5401c8070a7f31c743c4477182ea039414b82e700191c861bc836e801b016c39087f70ee20a04006800527f11c8602d87210e8e5062a2fc2c506694ffe00980bb27fe1c223c0c7f70f011ede41887b6a8bb1afc9a0545b821a50c23e2c7a50f894cfe35f833c8ed71dac05d472f8e5e02ea283c0bb0a0e4cfc3964739806e016c07281bd00e61ce40935459a88a0f7aa2bd42f0439501e12a9406a8ab1c7439354538a7216d42c353e380ce4f8aa28cf3d091a3b42153c08d054d513e3bc883aa89b0c3c1ef4799908a1e62a25c34b05bd51261bb836ea88f1e043fb872aa853024407982d72851511641b87aaa8870be4144477990461de2a08c0c1019a5042a20c53727ad1c5638a87e2a7c70be49f1543f8a6217a23f7c8450fdd50f6239852a8f4f1d0c3bf47978f2e211c3d34837907220da39ac735017550ee08d834e8fbb21143ee5439826a0d3a0ebc0f103ad50de0158019286b09c41a847398e72210c38d543389ca0362a18c065040a0d9c0b2477b90821dea3b7c8310edd50be3b2871d90621c72a15c05f052e50aaa16c05d017650340a95413908e1e5a3bec77d28260c829b1c04726c550ae01b80708e4b210c39253eba7d60c82a14c04f01595076046805f04a2507415494278eda5096421877ca7cf017ca0e47c383c606fc05d809d0ed71cb442087228e23038416783208e0f1dac3b887070e221c643e193e6a8471cc405d53e7a7ce01d2a10c0bb08861cc4a0fc8310f7d50761288282a8370424a05541980e2000c0a6534b80924d2aa04d4090175505e04d831f282b1c94a09c8430f0d5046023807ca81f025c26f80d8a817502c05d474390621d0aa06c74310621cc2a05c7330e8a0532a04c73506461e2e388878aa7cf001c22141d78122075c9f3473f90821cfa9f4c07101764fa438c5407860a019c1b282888eb320743ac540586ca0d32a01c1eb02995006031807c8eab210c3aa47bb90821eea9ffc8430e5d1f3e3ac881d0f9d06d604981b4a7fb030419a53fb821a05929fcc14d00e24fde39f88410e314fd610e93f3824e1d8c9f8c8430e714fb604a93eca7df1dc405d87110e694fb618082be8373024c08981b8a7d702ec3c293e990821cb29f3c04d01594f96033830527c70954144408380c6020a9f0c067060a0954145447b809611ea9efc09303711e5634e86fc8e2f1c5c3ca53dd84ba1b729edc14704f644ca9ecc64b0de54f5e2aa86ef8fc61bbc38ac71510794f5610a85e88f4f1e9c1ec53d382b60dc29e8c6df0dd94f3e0d081c4a79b04d40ca53a1a7421e5a389c8370e261eac1eb53cb86160f5a9e4c37b0ded4f1e40087150f5a0f629e2d35900614f0e18d8cf0a783095c0278270a77704d49dd53bf87b20d7c9dec7a70f1b211c3c653bb870e0d3a9dcc27b24c94ede32686c4a76b1f7442287fca7670e0c9d8c139069d4ebe0a3835ea75b09ec1ae482990521b629d5c51d0d914ea63af87df90721f7a9d3c0ff07e11d3e38a874ea74b1fcc401879c8fdb211c3f653a38fda4e864238832a73f191c379539d81fa0cd29cdc64d0de54e660d08b22a72f1c4c3c8835ea72b161c36c87f1107220a29c9c56927231f6c3f3c8470fcd4e3e9c586dca71b0ccc19580d8a71700ac0168616a713097c18182bca70f1ba40a3856aa70b0c0415d538385fe0af29c0c6ed26ff179c298c83710721ffa293c527018a14c29bec5350aa54dee00c802d085d4de684582cf25154dde12b839ea6eb0e6c1cf9373812a095c18082bca6e30ee41cd536f80c603e403e536d8b4e090c12081fb07d54cee202933aa6d7025c2738405093d4da606080c50af617829b3c4ed040e15d42f043b185d20c8c1d887850f4321043d05365818a0354120536380c603dc0c5807ea6c31f043a2c81d0e894d7e22c935d8c561b729adc0cb01a200c29acc2590db94d5e03484e708ad4d56088854ea6a71b6c2bc535183fa17820c8c0f700c6064403e534f83024d360868140849302fc0668244848709240608242a697018c23f8080a69317cc9a3c4e30a5d4d1619e80d304894d0e03180f901014d0607e83e706794cfe42087d4a67b04bc1368030a677025c2738498a67307f42f88240a66f025c1ff933688f7018c07d847b01014cde25a84df09314cd618182bea667096c15d480b908a202a998c1ff04020dba997c6ad0c794cb62468588a657143429080d8a6531b84377532787021bda992c11703654c8e36d86410c7a0c1c14453218dc61bba98fc5410a8600c298ec34107460e3a98dc5b50a72161298cc27b05394c5e27c84ff1d9d) (ReplayFast.packedGroup 6 0x26e23fac7f50b4e27ea42ac7f513f6215450f890890ab1fd44fd88551213169c4dc47bf86521efa42ad4450fea27ec2e885d310aa021c2f786c90dfa0bec06c83310d0e2422a22c7f513f6169c4dc86fb143f1a5c33c8a1ea8271a9406c4a0ba88a0f624f6c13d06a1273e18486b092e70cbc1c183f08feb1fd4505495187420f6245cc32f07dd1fd6045808f0d0619dc33e89b9143e288c2d085af0b561a5c4f688b9139e1bf4a9187f50ec21e7ca99895112e51d6ea09875aaa7b0acc3364951811602341d0839307722542a9dc2b3073154e619786c8aa6f095c15e553587721bfc37e8399060613c4358553381160224a98c217038d54bea29952daa521fc2a95c20d07d954a641b86ecaa4f138c29280d8aa4b13ac35855238a6e1622a90c08f09ae200aa8fc09101e20362403c623101e201a3b1c21d0ec6026aa8ec051015d546e2d3849ca98f03fca6355198e4a1ef23ddc4430f7601d2a8bc1fd01fe51d2a89c03d00ba037ca8988212a2b1cfc39155138386026aa88c2e907aa0ebaa87c60d0cd5543617483d50e6a1e8c1d7550b81c212ac020809eaa13038425580410ed5541e3dd8072aa0b4a3c903c4652515416e82d84b1240d540e17d83e128c1540602280aea9ff0bf436084e50d6153f604985d10b92036400f81b2a9f707fc08981b0a9f3165499254f783e20d640a654f581c60104258809e8ea71c94a128752a90b0b1c127877ca6031854a4252eda5da133c26c92e8a5db4c0426692eca9e718d436e54f18d820cf2a77c6170db953b620484070db953ae26181db015d53a6201842ea9cf138422c54e590261fc42c254e38d461beaa36c0f328d951860809460a9c313b422f54df88de1162a6ec5f3048d536e2e686fea9b3081c0b254d7a77a0f5aa36d42905ae013ca3654d58d521beaa69c0f92949534610282fb07c20d9c1e854cf8d2e19baa52c0472949533617e86bf0671532e2d380aea993035c29454c78be60912a62c20907a1530e1db80d8a9830bec1049476a97f183433854bd87ea1102a5dc69901b152e6086816ca9170814032948a8ec71c943b154b7880610caa2bc035037e515a9f7c0e9038600f49f754b58fda1fec2f353ef85924fbaa59c4e108ad1c363a2870ca963138429454af81ea077426180aea95b0ff421754ab805e10c2a54d35904e151a64019468a94f1e7c36c54a5831e50029f9d3f3043d1cf639e870ca94751b405650ffa1fe05cc8b154a183f60f8c9b6549f80925002a4ec3d106121bea423c367108d526e1fa8442a933138422f5497840a52560868164a927147c36654818a2a1b323bec2e50efa0aa2a36c5af01611d4e04d800505511ca608481e30e4e1c8c39487430ea61d9c0a681a3043a0d541c583d307a1519604d87270e76049aa16c3fd0861507638b86d8a82f0ff421953ef8136511c154536d847e4d7e2d48246a68b03fc120533d8b4e0912201c40308021b72423c16b073e21161e883091087173437d418b81ee062c023940090730b9c14980e1007e0b3c41c484181fe14a241cc089282d1dae044876a9063017c9f747c381be1f0a417c06926bd1c1e0308706905b04dc99e482b85e250b239cc1070e7120a62d7936c904703f49a2482183ca5202399c0630e651dc60f28770903f0224a36481785da507203ac05b00e901c602d807080e7016c03941a38116068a140c05f0501027e044809e85530234154444380c2110a04dc0890135123e047848e88830184220444780c2111a222c06108890a0e02f828282a701740a9414f80ba053a0a8c05d02a1053602e814c813b022404e40a18112028203ec06500f9204e41c88288fd320e43f447c990721f223c8c8390f211dde41c87768e9b20e43a6475d908a1d72385c8310e151cee418873a90072104a32470590821c123d8c841102d1ebe3d887ae8f3f1ec43cf47618f621d823a8c7b10ea1200640188008fe7200c3f947eb90061faa3f1c8030fc5203e41188128e1f211c38747f9908e203a3d2c7a510411fde3d287f88c171fdc305481d8fee207a3b3c81d0ecd1c2642187088f6b210c3da476990861da236cc82f0db1209641686d8900f20ac36c470f904a1b62305c8070c15004e38780128e1b1c34009470b8e16004a384c70900251c163828012a8af039402d9456a923016c0f180e702ee0a5c01b81bd28ad523e180869707720b0aa01c10900ba500aa43c1e3290d523607780452801510e0339442a71302549c45383812a4e0a9c2c09527094d2607f93488933025c24c40b5812202d2058c09101610a2603382888937025c24d429180ce0a42146c06705190a2e033828a851f019c14742c3812a0b0a15dc09505750af604a82bc857f025415f5333812a4cca160c09505811166034845882cb01940b2416b80ca05aa0b6c06502d901fe031807e810b018c04240af812202ba056c091015902ce04880b282d301940b4416780ca059a040c06301014c9604993248367024c0d941b1812606c20dbc093036d116e034845a88bb01a422e445780d2115aa2dc18528b54d5e2029356a68701249a1534b81f64d2aa45c30928651d963b2821ca91301940fc818702c9515ea2b8070a7f707e4032818127f5521e0458107037a068aa42c613006150ae073942a88bf01a422f54838d2e1c023d1c7f70f451f4e3d287d2a6df)) (q (ReplayFast.packedGroup 6 0x1e46064802705120e840dd89410122024c1a5879107ce22564578359213e442c0e190268f2323bc05e80172802222c063809307de0904a6d89e5028e443c7cc82972221182e05e8091002e0254049838311160b741f083e7222650048bf81751f690a46063802502ca22541c180c7128656ac1488791004a05b483d86f7118e25044fa834103420e443ce87f30c161b3c3738587145216cc37d86a70d3a28c433a8a348c17250c3c895ab0522031c012816d0dee231c4a0834120f6182c4fa48df806a01c244ac791052256ac4a18025018e05940b680c907a2237c44a8387118d23d631486dc91bf1bdc463809320f627d40d091b0912b061c0c2894c8f230a444a18025018e05943c89541112922be048809322ee42b40e1903a912b25041d1897a8f231e4401280c702ca0e84860834e8f230094063838302c90ceea688a30852356ac4a18025018e05940b687910742225487082910676068483d88af2182406a19dc0c7004a05b41d080c9017a024404a809329b6237c19d8245235a469c826918905920f5447a48df818e00941d08165019202f419c903c852343844a180c7004a56ac3c888950742059448a90c1207a0e84063802502da0254049907b0dfa534435f829111e224d449182a5034246a2148c0270192031c012816d07421e54148907b012a41541c681a111be492c4f7503d87d6061c1f7497584f6468a493c091012a024c81e9179038642ba48ad0e11286031c012816d2b561e4444a83a1017a41eca6d94d1115e091449381a1122a0e8c4ba867b11e9245604a809311e2245449a8217054a45e2870c091012a0b7487090d7018e00940b689432b561e4444a83a120f61bf445786bf0342024c8e855ad85ba0324ad655b181220b74ad6c0bd067943863c883a1012a024416e80c9017a0cf401280c702ca430444fc383069d225644a83a3113e438444890d71186569e33e88b4a1c34384ad34791ab56250c0a187912b59492e13d924aab5b570444a55a78d02230a870c67b29a222f286bc091012a0cbc16e4791804a031c0b28791030a4fecad849f1834227c283dc09701264382480c8fd0b3a24023c8c9430f2241ec0a195c121ad534604b9397812a533a86bc091012a56d447882dd29a20d3a83dc025018e059483d90c1830a4fec1f6507b804a2534a448091012641ea516d0c10cfa19dc51650c1942219d450b47918f22245404880952b6a23c416e830b21670f5c3d58965906e1bc23c8d5ab1286050c048809506821b8c4b2889f06be1e3c3c887990f564c741eb830b05960b744484965818e03241e895ab128600940b280bd01224304457859d048a25340c295ad012646c24a6c0910126259485948af929a22ba860c6e30682182e0a193968027182c0095055ab4e56e280dc091012a0e3483781c121ad259680d90c103824152457c9432b5622bc49186e30682050c06480c701220f444b283a32b660d7c80d83912b871e643c750b3a16645faad3c0252912569aadcc091012656e485c55c1868256fe371835f0dda56f638b883eab774d0c1f8539783420e449cb879aab7346240e1904cab6f1f8c41e9320ab6b1a14497494da7f600940638165030a56ac0b68923115e25344b25455806a01cca2a881eab57009406381652b5650e24b4c22f07d9249e4b483a3124d56ce371834107464efaad5c0910126061c0c281de9287250c44e8025018e059409a802512862274048809303be52241a74943928656acad8c091012646d484181bf23f556ae4a193fb2b4d56a634b86c8ab4f024404995a6928700940638165030a061c0b680c907060f444a195ab042e56a2859d0b30386410a80dc1bd037e406aad5c0912b564324ad7c1c120bd56ae0499188a1c315142eb859aa0f746c483d81c121c1253604895ab2b5a0e8c4a655ada0f606fc8fb494da9b6253410b91faab57024c8be91b1042e0e8cad4d4db1299569e87291b50382420aad2c2ff04b60a2aad1c2f92b2d02c602880b0ab4330ec613841d183d567e276882eab3b097c36e559b8dba097c1cf55998fde1ff42f4559784aa0a2aacac1010a59537e1fe94deab2703f41f38334ab23023c26a8802ab1f03840748f78ab1b15cc203845eab1708041cb81b0ab1303f4ac3c1fb01b1561607e81fd01b1560e952846925655606277845caaff0bdc168957d84ae0aeaabdc02d2ab24c7c0a0557981ee527aabbc04900fd55d62258030aadf0194ab7557380ae52daab8d56501b2024c1cf501d894e128c80e5507aa0e1102ab7c0690af90d8e27786fa86b70d6c3688362a88f0b24a23556d88d24552a23c09b288e0a9aab5c661091d068e0f58109034555a617d83d0aacf0bec19a5565812a0c0406c5563860a0a22ab0c7090e35557e3d483d88e5b0174396546ba8d60a9aaaec251054d556e02b8030aab3183c36e5557865a029c16e555581ae0314145801b0101554e0ff811302d95546276845c886f139c21b554f84020e5c18083d0aa9b0e5c9c2433f90aa179a19bc33f01860cdaaa5c1d907d9552629a8554aa8f043c0d8554586f60dba21bc40508b110b6216801d086d550e07a80b0aa830e1c37b553f87061bdaa22c53d0ac5288e159839e943f1f7c3cd49fb8a621bb24dcc83d0dd9242641a86ec90ab1ff43ff87dd106e155436786ec8feb215451187f50cfe) (q (ReplayFast.packedGroup 6 0x19ca7d9c6332b2d28968fa829723d520762ca93de8fa34f74144468f891e1a3c40e87d090630b94a23481783d604240a947a587c60e623c1c5470ee7103436e41818302059a39ac1f102a50c760778080862f018430f8311811e1984128831110620a0c40b8773062e1e94347431186220aa43c194250f4a1cbc18e868e86230c4c18887350d1d27c610c87f394161bc2367c6df0dc627c4a6d88430d9e169c3f983c7144a19e46a347f39bd636cc35386791bdd1b3e36f8fb30d9e16a45de46cf93e2536c36f8fb30b3a3d141d086d10d9e06841c8879b0f3a1f7c3f985890dbe1b3c2d285a71e163ed476d4fb393e2536c4218fb30b3a0e8436886cf0d4e3d242d48bc103420e443cd879d0fbe1fcc2c485a50b4e3c3c76f8fb58952154a7d9c5a71f6319e433b8ed4944b35ec3538d7e941b13ac331840d093527c637089f10b3a3c5a4f8c6df0dc23cac3718d5f0da21b3c51283a1078e372c50685b30df227c47d7c60d0da21b3ca87866d09160a8c2c293a5071d27c64f88dca941b283437d49f19e5e19e475c89f1072228d63ce87f30b0d289637086df1e561bf4506c6a71419285e2d481b2941b3cbc33c85a71d7127c60d085af173927ae033828b004e03624ebc34103424e524e1c5fd0c063b424d6c69d0df5253e29e86dc929b1214a4c8488927b011c041493586f20d3a497c3bf0dfd249e0fd9564922304cc1a8490f803251fa479c097012a52fa472c60b0dee0cec86b864f0192009c144833b21ae182c472893d11d6233451248e591e619f447248f391e619f450648f38192009c144860b1222233613d925686770cec46688f291fb08ec1f647918242552219dc79111fa243c19d868114690cee3c888fd121e19ec19d49238d621bea486c90d2066128c816490d894e12ac8a9490783c6515a480c6bd0a5d23f630586f691f708ec1f848f98d121c02478c421104b20943f185529187123498d489d8d0e3ec244ac5fb0c411e463c886810cf61a1450b94d114211e4630588f1120223ec1a086e30f21217e85f90b1037e40623c8c097012a1bb441a88c311f21e4441385f90ce2243432e865f24e11e4629b85a111f9182e14883850c161e4444e889511e2241c371885f11f624062d58891918623e242fc8910dde217c04b809302421554299853711fa24042cd82150b66245642a85e8920f23c437185ad11f61bb441a87dd120e07647d949078122024c0ef85a3023623bc47e48c38d06241a42fc38310bd225646888951186244633e892e9187234444a80c9004e0a241f383e1122a024404a82df06960e34ad348958192009c14490d7127a435c1f083e71246024404981df11860e36493894d071a2252468c091012a0b7244ec79111e624d414883850c16244448a889d0dc603240488095004e024c14488d10dda20ec3bc88af04c60b7418583e107ce0a744a6889506b2275c0de81c1205124d63c888f31247024404a944a922b22bc1a58091012a024c0ef83e705b91e463c888cd8d0a253a45ec4d7116b1a4c39ac81d0e691e463c882911f6a03240138289058a02f400b8095012609c434288e5116a24bc4668383280222f44f581a11245233604a80932326404c1f18fae917b031c05e859f0b3a270c12089268f230a447da80c9004e0a2416280bd012e024400b8095054a1e441f09593117a19bc13894cd119a0e3484382cd247923361628027002e09c406482890122024c48a88cd125e09948cc4915926a0b3448a9196926b409c81d8359208522f649a88bd13e222544e185ab207922560488093112a25323c8c027058a005c4d6901b04e21e424d6cfb5202e0fbc1528097012a024c4f8866f0ce21be436d859b0d0e26b42d582c513863eca4f8c9f10b4240f634389bea073051c09090a8a02f0b1404883e3207e0e3481c903d202d41462ce8240a07f0b1480d8791207b0d2c7d95039859a0b1c83949ad914e06844d6501b8122024c16682c7207d405e83182c9246d249e04a8927202e06fc0e090bca02f249c0488095202e06f482850138122025483081bf23ad25d60d0897493e327c445e4fb58d0e16bc7d84fb3802e009ca1a4fb18d0a26d27d7d22f22520d649134a29891a16124fac5b522d927be873835921a1275e84f9013037e42824a1c3a129b5231e37493ae8c170a4406380bd12ae182c4a188c7034227d42ce859f1412275c4e18383111609040908215219127963748147024215ac9c885549387009400b83830281250e4e18091012a024c4a1890f05ba0f9c1a581de938722bc48785af0d0e270a477c5370aa91e460488095012640e48c982c92329182e30588c71282032c06480bd01220254013809305121e4448785af0b52435c16e89c3141228d429683e109fa46e48cf8359222922be048809505bd1e4647788af1286024c48a879092870b1400b802704e11e461628017004e0e0c13889428c17005c013860b058a09c43c8860b0706250e47780bd0122005c04a8093111650044579039232e44348c98faf05920f841f1817522f5248e7d9829523351e4630589410192009c0498791051223bc48a88af84ca286a3c8c3830f21182e487860b070622ba48ad19106b24432457c90f1282032405e8091002e0254013809311161e4416c83e728020a2447788af22ee3ec40ba910e915f0d647cc82952219) (ReplayFast.packedGroup 6 0x18c7c950f9841a0652879c60d13ee429e33b89fe867f018c2f190a7067e3e4a004c7c1283e1d14a118009029d0cfe2f1833f214e43cc85390f580c63fba879c06306963f4219fd0a7067e3e1a85ec6db0af53f7e85e8fdea1ab007c00a90cf8b5e050219fc0d1017e118485390cf0a5e1b0c7bc814921aa019c0318fdd1fce0a4c19f50db918a085c4bc50d588c2034405f85ab0a51433e7bc806320091f0e175808b0f85429e7bc90d5214e466c7bc84610292034405f8067219e14bc932834b248a0a5447650cfa19e429c8cd8f790292436a878d2df12024b9a86dc067069623b486d8295053249943619250a1b748ac92282970d8648e2867d0cf00d24be2867c46525ca118406880bf1ef2436498650a79ef2118406880bf214e433c232910321e2436625f8528a19f429c03490f8a14f3de4230814901a202fc03490a721ea14bc0338069219e43d436190db052e23b486ad37f0de1429e7bc846108ca4404347c0d1017e14a429786c31202019c25f90cd21e6436407382970d1e12dc875468f80ce433430f82f309b6019485380d1017e14a4250852f0d66033c0668059003e008404783fb0d1e196433090d5057a0b149f5910d03d616bc0d990b4a3373de423080d1017e01a495592b308ca14a425f92a4a3330dfc4f1519780460054219433f91da0cfc46c5193811200d404e87270e461c743a1880300e209dc0a6517ba2f6460c0e09058a2f7070c0de90469ef345ec06880cd22f2464c2f084611ef201a423492d5232b16840118015086142a60ba90a8a32301a4032911d02e643128bfc4950cd545ee8bc84691ef211840348023002a4b541bf8432a2f33de4888c06300d23ff27c3c06320193de6231846700c63de47fc4f85819a007c2d781b29ef3008c00a846108660344066919306fe22d62cf85e08bd7019c0318fdd00b2403c2f582f311693dd67bb8f871eea06fc7c24f779eee3de40e08fac9eef070c0de8f76a1c3558403947bba76a1562008c011000a1eea3dac03b00e610943da871aa1630cbc1f8427f84fe2362821d519013905261c0814894430a5414b911107ce48e20a4d0b12a82052427a80cf019a02fc034806500c6091c8bc8a2110ba232c46a884d2182121c3269121243e0cf4474835923e61ae490186f9244528868bc80cd2a8202fc1238a212162019437b86f321c221ac857884d2242410c0b9834b2191438606780bf00ca1934325833d21c2213414b913f02ea47ca870c0bf019e0cf40338869213e45ec4434a21a162550406780cd017e019c0318fdd0dee1bcc1c282471f8e42bc326864b067a3f9c1bd909f21c2288486050b1aa82052437b838506f6033405f824708c201a4033806500c6008c00a91911f4e3ff47ee8fc708c63fe48bf817121623e4c0a38433027a0dfc4558961042e276a8c8c06900ce119c8c8925d22ff45fc9cf909ea32701a4031900b08ce4bda8c8c06900ca119c8ae8175241d45fe43c84ff110d45ee18d9250a087033c05f8295052e48e4821833ca2f30dec81f516d86360f7a894c96106362782821d39f2736410a510ca21063625c20a4c6f7070e0522889c293052a3f9a2f5c06900c6403c30f8ffc82974fe419041498702052437b85eb00ce0dec889814b24ca49a443c8869019a02fc123806723d2085c42c885d01a2033ca3092510636221c9cd85af0a51052e42e80cf017e427c14b939f067a4a640a59294a2272184034806700ca018c7d390051fba0d6484f8ff302961be432145eb819a0e0405f82470dee0194031837b109a17ac7d390051f8e05c486090b11f260d641a58ff322220a4c7f39503201917ae06680bf048e213403285eb02ea43040bb829521520d2c88845eb909a01a4032912102e643241a59111052a238483085eb0af60dfc3fe853311b21f742aa511180ca018c887d12b1fa205d48ee484d80ce01940318fdd226605d48f44381870a1bda1bfc06900ca14f42bd427f939a09ec48e414b81a202fc9cf864b0a5d052637b838500ca45b49859007019a02fc0a48247243e05d40339267019e444442e414980d24bdc033926700ca45b4985837f200e1bdc06780590702444442688cb0296052488786fb0de641cc3258479252e239c97182e701ce09fc21f843d00764ffa887c06925ee0dfc887939f11aa10ec4735111852e4c44a309296924b24944fc827b11c1427e42e909f10c1401e031900a86ff019c933806500d215f446d86f70dfe0dfc80386f30df6033c05f8297267e4a5a803c06500d215f41f088db1fd30a5c94b437f8de61bfc37d806500d215f437b8063200e240435e95030c9627847f488db13be0c6c13d896106fe247a887c0d1017e14bc9854fa182e23e82852d10f02ea05dc852510fa17e05cc88d510d81a202fc2d08528a1c342c413d90c191c2086446950bd85263faa858c9250432244a855c17502ee42aa857c98d10d608644ac50a180d2019c34e8642a13f09ec44050878b5a16bc2175073819e02fca784a25944a3f22831c2d10669418642e88db028e232a82ac297052a48d2821c91704f6266281fc06700ca0dc281ec7e70ff5240606880bf120140b60338065077e0dca813c1e72a211c1e383828283db07ac0f693bea0374ef41ec5019803a008c014802f263e158a3dbc7b70f99405e9ad8458a02713bc22c4fb58c1a)))) (q (q (ReplayFast.packedGroup 6 0x104e006911100d2104c1d7877b07c601a423080d1019a02fc2fa85290b5e09040b7950501ce01a4033806522ba4974963829705ce48d23bdc46101a202fc2fa8747825214a220ad2d708d24bd21d7c069075e4be41f380cf28c211840348023002a10c4209d2d508d24bc21d7c3e70253033405f85af26790036888822100d2019c20a91f923ca1dec8f8800d02520ebc16b91db052a02fc00a80af00d2118406888d70b5214a447084f724190ebe03484c3098a0eba094c0bf002a528a006c0690236464401b905901ba0034094872701360b140348065223a019c8f280cf017e0cd41c1837707c221841ac91fe825300340348065223a041403391e50236464401b84610e761d0c09494f70aa247fc90991972a060ebe902846924190036034905901ba019488e810500ce479408d9191006e033c06680bf003e06ec8bd81b1071641d48ff81f105e20d64a7b800d0e8e0a543d191db075e0f4c19a82c505a2104c8f65075803e03340d8838b019e02fc03483e12b1647b4a2f841380ce01a48f2825105da0374044846100b2008c00a82a70efe1e04385872b103e1284209843124091dee1109111082a01a408d806723ca0a5c8c8806300ca065442e4415882a3de4888877b044205dc0728037109604140f293f29ef3178c7bc484b80d201948ae4415882a01a497847eb8b5a10ba3bdc415222208840bb80e5019a02fc034806700ca007c00a81bb038606f43f5925b22b642348e181e5015a06c4162838b0ef650a4169924124ee506412682ed28d51dee00f80cd03620e2c032806922b6019c92d928d109650ac14b800d0e324b143bd958b2aba49da3f5c2210376444423487eb038601a484780bf002a02bc066801f137316840d9484b80d2007c17382f105da4a1cac5926a8fd706f40dd8069017e00548bd91bb098a02ba394c5690fd626e220ad111044205dc072803708c2034406680bf00d2007c8eb85290a5e12848d192270b5616bc2d084bf036645ec42588a90e5210548448727013a42443619075052e2232844c17701ca00dc034806500b21c74038942b2112457c361913aa1131d0c082882104ea1c2a394c0cf019a01a40329089229e46ec04e81050e521c9c960874329ed489e06880bf08c2130c29452038b5221628ebd111044205dc08d806500c616a48eb819510b1475e11091d7038601a484751d7837602fc00a94ca9ef317947bc409d838602728d8c08d04a21c2204ec0df013946a601180150b4a489a886c6a70c89440e04482e701c21cda87bc5af04814356167809e9f0b1fdc3a449ab80ca018c0f481f31f3509fe13f87368e3f1afc80045c38e2a1bc213fc7f70b850886110871f08c201a403190e51fde4aac8eb84652549088638f82210b6655bc23080d1017e01a40338023003e00547c2859d0b4e16a42d2852b085e43540a0838706f226ac87b89ad04fe273421d925ca1ef08842d9956f1f0a16742d385a50b5211840118015085e007c86a8141070e0de44d5834b00ce018c29a85550fc620f499489c111da106c7fc9259052a48fa4d5c9c513b2278c48f89ab0a6e4c8420d87150aa53e1638f846101a202fc29484bf1f0a435603480631f2643dc23290ee9f0b118438f80d1017e14a48868f85096e130c2d785ab097e128427a82210b6655bc0328063240643540b783870706440c8d485671f4e11948aa51a993b6271445589e312c221548c9c2170bd9440e034806700ca018c02c8ffd22ba4974907908f25d647140f980e509aa04248c9471f844216cc03490f5220646c4901871f2222468c978920f0bca46a238fc5b32362480c2d9956f00ce019438f846724ca459c1a58567248a0a5446d5203819a02fc0ec818d048146c600f80150bee16a42d2818d0281214626c805903e6159c428800381ce0a5c17388030e5a1c640018070a20701a488191b121ed43d603490f52556119c9594f878d1e3e1a4e3c46525c91c7e2d9956f00ca018c7e390051f4e17942b389da8d1f119c986422188c21a3c4e392030442119c232922f25c617bc96f42218d1e271c901822100d211849788469245e4b52110c06904424be219fc2ed27cd0886901806500d245744e3868f247a17cc907817501ca019c92e92ab067e0884a0c923684430194034915d0be6483c0f2817501ca019c92e80d1019e033405f805900461c6438f8767043e08840dd83d328c24a3c17383d5258e1be42e494fd25f64714a9081bf25d6423c25c8498a4970a8c98e523d80d24bda91bc34b248548d60f8800ca407271c347806900c6480c7fe806308c240142318ff9245f008c00a8561244f169c217521f8ed21e1a901c9c70bde401a8fac6a70df9475e0118015097e15842175001819e02fc19e4f81a00212ac7c050f383560e6a4e3d1d7067e01a403389c723ea27e487986450d3a1a9c501867513fd47d621d837f13b5271e19f8063138e47d49018ff9083e27da901c33f0292281c4e384110de220d43ee8558a3eb0cfc8eb8461232e46e6232846708c2034405f806725ca4b7c92c852f0d8646e490351d7867e1a3c8d1806900c63ff495591a9869646a492151a380d2019c92e468f80d243dc883910308ca11848d1868f236146e614b88e0a363119c88051a9852a23828d1d10308ce44142f79100a32706fc8c9519f8dda466e3878832a207) (q (ReplayFast.packedGroup 6 0x19dc7824a2ba19244042f29104942b3dcc33e8f68941f283c33a86771429283e507867d14550c5e17283169063038441851c3840653f28dcc2e527dd421e07e90868adb1b842b6441589ea1052140c1f70501435601f90d4a207017c88151b180be46c24e3c9c725f146a617d958893cb14d44f2473982ee1ce23b4c0570ed1027601e809ca3470bf4a2e418183f206028cbc0e72b1d46560fe94c6a32303c4a75482180ba208240fc0dd103d1ec610187b0863b04d449a4045808a0c728c4c20329f145e602694aea27719949c4511d85fe4cca008c61f00214446278830301b143de27e85e6a1eb0e5c1f747158e2a4ca2878c255051143661df86fc800f0be41474001800e00040059506a12300640168433211316ac218508787ce0912839c25505194166a7694e6a0a34fdc039504d82d652e40cd470789d60c0c33386b08023004438350078a8a175c2bb4fb1a5624afc33092729f0f3de47c3867f0cfa3b4a7c3cf791ece1a0c76f4f798cea3ec24edccd30d023c3a2b6c5350ad913ee27d95af231124065798ac908422b5a43cc10101fa17da20ac4670829213e07c833c90970e7c16893748d1f403434792f8903b15d41b847eb8842107c60e47b1822e20723b6c0ef2a011da6168876784ae09c23b1c6dd08061d1e30880308e3f0ff4a5946938c5e404a2f5c25b270516fe0899430896b184c249866a8503073c82881b284d703f49b6424d85660b6a110c2f90515087e126828104d61da43b6400d81a202fc0328461001a087c2df846508ce45548b390d9043e0034110846100ca16fc232915500c6119c8b384b5206a046c2f581952242070c0bb92028bd716fc03284670bea459a2dfc06500c63e9a280c1cd015d04ae0a7874127e204aa21cc5370aa510be3fe85ec8827070c06f876284fb153c36e421f801a118410f846508ce09f420991a925bd104e13e8221043e05cc0068063023601942098195085e17bc21c44fb838606f4826443988c2003423291a925c510be2d985672ade21d2209c5f504fb088410f8173001a104c13e842f0b66159cab7843910e910be006827d08c2087c232822102e6119c209811b00ca018c0a48889032a10bc96f84fb00ce49941f39295052e23b227dc0cd017e008c00a824502521faa217c14908c2119406880bf0a52019c09484bf07c60df492c92c306b224fa13ec461001a087c06880bf09f614a413e84bf237109f623080d1017e13ec29484a1001a087c110817308ce019c02c86f1107a200428089c724d210bc25a93052132134c1fd827d0bd9140606880bf08c213ec29786b30442087c0b9800d08ce119403386c30a02481c92c90f128560b9c26d861f0e321ec4349450188c2034405f90d909f7087c006846708ca118496f84fb06fe465a27dc00d043e119c23292df08c2034406684fb0ace4c2c8ca85e089f7088410f8173001a119c08d806500c6276c43a86f1032a20f410688010bd912e62e6857c88730e1c4f1421f84420414006811b08c20194031884b09f63f1c0ca81e5043e133421c84d3200a21d40a7900306fe1d0421788730e4a3fe420d804310de027425c8f82843f212c03182210236019427d819510923f1c0338fdd08260034230850106b23fcc2df821f201916fe0318221023601940ca8fc7001a118480284631ef23fe48d48878843f079403380631fba041406880bf00b2540c7f382e701d202ec39687670ace401c10f852f12021acc2f5421f819e033405f80630bc6087c0dd81bd29fa3eda280c84903ca018c0338fdd020a118406780bf00b220843a08501281603ac06f80e9200a3e0c7f384b51ff20fd402191b1201a3f8c36182d30671140603380631fba0b9c17882f31fce3fcc80783e120e61c7c7c344fb801a118403185bf200a118c7fc91a9082600342df8f8720b20884082884b00c64014266874701a2033c06680bf00b209140dd884f0a023fcc27d908706aa0f441c5908901761cb43ac85650ace401c0d1935103563eda844c0cd00c608842098105109600342df9005099a1d1c05f824503d6073c7db5087882600342df8f8700c640141108105109613343a384fb019a02fc122884f20b20164a0581f322f1416603380631fba033c17382f31fce5174807450180c6033405f8747048a213c0338fdd00b20bc41ac81f1281613ee28084fb025226ba427c08901163e0c0e68fb68e8f019c0318fdd00b20f9c1f18fe71fe60b9c076835903e2502c424837d109d16fe4258413001a088423085bf0e8e0e0c82c4747801a02fc110884b0b7e11840688746a0eb20043d645bf820a033405f8063003e00542f185f32ade402c0f984d90ace0ebc43a874904621fdc45585bf0b0206cc7db81c10b063e0c80184b9015d212e031800d044211840b781711f8e212c7fc8463200a17d482cc0d1019a02fc87b85289097018c11081711f8e05bc23080cd017e008c00a884b210e0902425c46123511e8e032914684fb00f4044810503ca027406f87270e461d0c385880304fa05323bdc743029d104e03184131fdd12d606880bf098246a42944413a1ea003423292a508c2008c00a84bf08610ebe0f98567029d003603492ab001a444403483af251e104c110877b222110be0118015096a4cdc2cf842e8ef7212c0828173006e11848d1942b0e364fc48cb85510255) (ReplayFast.packedGroup 6 0x1272873c6cd2d9e1b1a82ad14b21cd3f9601b80729f9b3f947e6905524515b4608a86dcad8704c40184fe5ad863f92b67c4e50a51493e2718528a25b493c2b3912cad9b3ea42b38ffead97003446a56c9860e0a2a188c2f30621000e02f8002ad8f0864b62c4f70bd95b0e14c82931fad49367f89283052e495a8a5d14b02e63fca7f2d24d20aa3f92000c06100015b060b1857e9b8714d46e156bf82221b72b5ec0c501aa091a111c22d04455aee12381dead7316bc2d18498ad6f0bf419e56b5814a0b72a61c3b529855ace052832d05b95ac600a802300c601a421a8482ad5f0054011806300d210d4242444b8896121ab56d53707315aae2bd94d90aed5aa624394a328015a9e32b92ba91ef003447b56a587fa116ab51c5110a4a55c2b50c3b907315a7e28f84869d77123475d569d8a6e14d478b4c438a6a310ab4dc147228d5a661e29570ad2f0e8491a566186a259841a64e1f8a6e14d470f568f88425a3ab4ac5cd13595a4e1dc94daa6f34de491f56918796069c1cd568f883e3982b44c4212d115a361e486a58d4a1bf2b45c5d10e015a2620f8e56999314dc66456878a6e14e4776568588221212b41d38d07e15a0636e87478c1e1d1ab3fc5b30e0159f602b84312cf700bc138565b8c92596ab3cc5472ab159de667867b1e0559d6679867b1ed159ce08d9548ace319dc7ae566f8d3a26b436394c10d8959b62d78d4499f71a1433b8cfaacd7177437d56698a461b2ab33c6a30bc15996342867719a5598e33b8efaacc304d41c4565f8d4a4e34b2ed5e501b1596e2298642acb31bfcb2bd6490bc1595627686faaca717ec4135599ab324c6ab28c05328f9593e0b9913eabbb577433a867b0cee33c2acdd59b2ba559363a888048d17180c373868b2c9709ec31156498dfa591e27886feac8b16bca8856438bba113c2be564189d21782a1ac4eb0ee6127a284c509286958fe017854eac7b113c358563b87921bf418183988fbf1f7cb02563982361562b1bc40308615446a839510ac6b354456881471dcd1fa629c85b50fd2514ab19d4ed08bd58c613d9250aa5f1b84a97562f81aa14a2b16c6892c1558ae4b287f0ac5304540b4562781fe091c06a852cac4b1a241d086fcac47113431e54b5a96a1612b10c3832871587e2a386dcac3b06741cd561b87420e6ab0cc37b069d1f7e3f887df0871585e29c85b5270d58562088438ac270954320561188364df23d9c6a30a1e1b12382c7050f661092b07c4530c7958362d986feac1716cc37d56078dc6581ab04c5b31359581e3778438ac0b14dc2c356038a6e4cb24edc9db0cea19ec66a519ba3364f42b00c30f07ad21ae006886a8bcb4c3491085e5262157fe24e95fd89d213ac37d439d812602541ce55fb818a1782afcc5b51e6557de2f29294abeb035c0628338abe70ee41f655f185ee0af2af7c3030df957b61cc913b0db9330e66186790cf619d4662541b80ba506aaf5d5eb1e9219ec67055eb8cea1a0466f4cf999f219ec33a8cfcabd357a433c867b198d57a667d86871dc1579e2468edcabcb08cc1f755e389de115aaf0c3c707353b7e1e3839899f33dcc3408cfa9987330c76f868719f1491692286ec8fd31fc43f49386998719fc3408cc2abbf14f42bb55ddabba1a0433e8ceeabbb3d9c3428cf8abb720fc99055d9976e1a1459255d78c221b72aeac06f02fd574636d95d0aba70e7c1cd8301057957461428644ab9f015421855cd8cee19ec59155a78cee569aae5cef70d0a3332ae4c6790cee3a9a664c5391991571e34495c586161b22adcc5351e3156d6210841f1cb956ce20f8552ab57137cad555af80ae10caad5c5190939569e33d8ca2ab271fe4419558f87424f2a2ccc5990db9026604c81c8ab13114c2bb55838a2a192436253b78a2a4edaab0c2132899557602780b48ee7102c3b955078cee541aa94c101066954861d9839aaa23544434286831985544667786871da5541e33d8679197d54062998554a9fb013c05754f98cf219dc70347618ec21ebc10b839f073206741d0953107b6026418582dca9ef19e433b8ec6a9e319e433b8ed6a9d703d405754cd8cf219dc5be54cb8c92190a206c40d0c2d49ae26f926aa98f137c24d54b9878e1bfaa57c40509ce126aa51c4810096121aa4cc5370a6a3c52a2ec0c128b951fe9d49548a8d7085c1098ae6a40f481c5b0545f842e29324fdc9fb0bd14e8e9d18588a8bb06cc062802d093d51661d19234a8af00344d34959801a25629d2d3a50729512e17b82c2a88f41d41ef54358a2e0362a12c54700615066a2c86ec8447088c06c53f3878e1c0a9f8c7bf0d914fbe30186df233d4fae2a48030a7cf1b6c2bb53bf86de4ebe0ff811303654e5607f852ea7230ee437f53898f06127a9c1c0610ed54dfe080833ca67f0f141b7533786362c52999c27b06c14bde9aa86dca5c700c4963c5490db94b162a481610afd4b060769468a563560c7f752878cee38da3fdc7ed0ff549ce0909440a4e3142c935c4eb0d9141368268198a4b719f46ee45318a621bc2922c5310bd9490620f937ca47b13d43645237842e48d65059320a45f07dc06c52278f324c72909c6751ed5481e10a8aaaa40b00344504981801a2602901c217038947b63709528a3cb096c17f82c2a3b7085c72851d78cea19dc5dc51058cea19dc7a951018cea))) (q (ReplayFast.packedGroup 6 0xa6418f921f04d15c16bc082992f0d4e4e37d94c10df9027637085b52701026e0e1803d01be026c343809c942f167450b47b787ee123c3db8424a3034df429a9392945314e451445998b320e7a8bec60d2e0941068c0917d2081591e34a950ea303070c820503b838606f481d50bb84aa0dacab1401189b6004285cd6470d610c0e18182c2a15b1b9c13d88fea0a7138422e5045a08a07040de9056a08b41140e19180a03f42b480f5015a0a6405285bd025217206fc86450ada18a06fc85b5053a15a06fc85d5041a0a606f4820517d838245f2bc0c0392f015e5e14b9132af2b3fbc0ba9146a25744ac7e85793a27e05d47f35791a7ba0a2abc7c02908615e36084814eaf17567415d421d83ca05d410e5789ab3a4e12bc3d3f9063d5e163758656af071be43225781853201c238fc1010a5511b6236871eaeff0fec2698442aefb1a0433e8cb2aef7030406a852aaeeb0064bba577986820e42bbbc20702d55dd6016843094972eb4525821916c55dce59c8b1104f62eb212dc25b05fe0a22bb8d0f10092030ca0056f581f20be419e411382265bd2bb7c0f7048d01fe0b581690182006403f440589ce101422f576da8fa2aa61bb8053069d291e5548219042e291a554caa9042a2d7abadc05d00be0d82386c3612eb60174386576b830a5da60868168aecf0c1c1475765840a05aab95c23b0b9a5cac2fb414b82b6066203ac0e7029601d2bb1c5b50bd15d8634e863caebf132c28256d3806204bc1a7534f86f24d3a7d0c3791f425b4a9a7d4392e9e5d441df93b300a60dbc9a783ecaebb147c244575b86ba0d840f8814eaeb313a424c57578c1a18fa935d26b0d3219aabaac5490af55d4e31d8484aea30ddc1a7574f86ee0d32b74c0572dd15b4e1bc96d2ae9b3da4ba5c6831dc15d2615b82ab2c895036076940c9193025404882d9119151d607d8063041251d2ba3c09505fe0362ba2c4d307f6110215fc2bf0576097c335574383f2061c1205741813a5454410437d86fa40b2b9ec6970d8d5b3634b866caa7b58342f447c78fba1f1a895c1752255520692a8359253d50be1d0960ca14f16cc2f4505180d201948908567241d40461f186fe940f0394410803720a1280e306953c93ff44fc2b3928e93f34df44b385ec93ef01a4032857d123d14ee082853b0ad526be006898493570684a29410b821604142aa498d86820d722b4c5350ad10876072821d285e01ca4b3c41109ea120a492c46525c123863cc838e90a701a4032827f8a8a175c2bf427982e605c47e4405991c2280c02c8a07001a4e6c4c64059ae7a27e4501805904f2259c13f830b0d7e1b7c376883f0f5e5d0213fca0310a61b24006898d04fe280a47fc34107460d72429c853140509e6501827910a727dc34b90a684f309e4501800d131a54e413fc51513ee1a0c4d74059801a2634501805904f20cbcb9f94810d2e26bc33c89fe84f323fc34289f680b35cf44fc86df0dda20fc3d7883b101e259c501885300d2019c032806300b25d0c344869713fe180c3118621124a09e41ba83a10df20f5c1ec8319052e083480889ab2d9a136413f574394065cf44fc86df0dda20fc3d789670d8e0c2cba0c6fd07420f5ab9fc32f0d8d5cf6501800d131a5cee32490a09407280c33e89f68f6b0fd43da57398822120ab9bc377205955ee31d96c8a5db16cc97650d581c243520c0c10d03015436017957a917b023c45e540b80ba502a0f6c1e303d927be0b989ee908f079ca864283840a211a004c05d00110016038800505055cd602493c4864f0cb419380d8a6f701549bd8140ae67084c9d457318df60c2437f572f8bde1beab96c6af0df95caea6d884307860f0427280d902020fc2b94d66f0f295c9e2d38d459a8a5c963418d74ae4708f4b8d54138d46504a377c6ef2a915c86b8d86fea75314dc090855527524f3ab8fd71b0dfa1bfc1f6971d87d6561617e9584ae370f0c1e080d8ae3308f41f7571789ca1beab8ac2170bd15c4eb898f730cfe3b82b89c6750cf23b8ab88d0e51fde05cc8a3570f8096020a4e3c9c72019205e0b090bc82ab05541b847538346159c3ab8743102d04b6018812d035215243a9570d89be14a2350c6950d420b0ab85c0bf01a214a2b84c03103520e6a3a9c15702311cbe3a9872eae0f4924806829524d1429616f82e106520b0a7d0c25527a53e368528fc11f423e32b82c6950cd95c0e0498095073d5ba604b96e8ae0308241cd5231a46249b483b82cd247148c691882c7059e41ba918d065059248c2b7fc0bd01920cd2b7ec0bf019e0cd2b7dc5450db95bce06b96f2adf30bdc15d56f786964aeab17c0c12c5d5bd60ff8166abef57dc8f953fd81a64ff2b79c0c506695bc612b82c0addf0f8c1cd56ed83fe044c0b256eb84024f7a7f4d00b1fd2499a75dcf191d763cc2930d26120060a5c94856e987fe00c2854d6e3219242a47c94ef9987209ec77c56e7820a053ab72c32f05c15b8ea488fa702ee4482a48c17102e63f1a8dfd20b24b23fe494590ef292246fa976c4d525d95b860f19408adbf0cbc16d83ef2dbb0c0416156db88161262b6cc065040a0454a12816cadaf0dc41b6820502cd5b567f79281052e4952b69c15b27a60dbcb67c30505155a1e27684588ee34884806929922de1dc493455b9a9ce404c3655229ad0e56e477a514ba4d6) (q (ReplayFast.packedGroup 6 0x15dc0b09574aad70fb41f595850df93fde26b956a9feb3fdc2538ff49f9f24348a847eb8fd65684617403f806a00fc0208fceb11353b422b5887803600ac0a05885860a5312ad0d5a10fd6106c6115883827604c43a3588180aa52da3f5c7eb2b414b2625884ab259102ce07880b2b0ff168424f84c6b0fb1a5c86c587b87060d32c3cc0f926de227c8315877a93a1bfac3ad33b30de120ac39c205060a0f42c38d76b030a516c9168164b0df137c24c586d88e652c2c35c0c307a161a605e80c7048950960889424b0cf172c2fb986589c215f2c31c383047642c240ac98d102a592ac30c10f0365485e02694eaa0bb485c255905cb0bf043c0fb81b2b0bb01340575729a9da116a8f0c24323f5476624a94cea3ab191cb944fb99f7247547df829523c1475614c82931f753ee68ec8fb9052e4752c2dc3970f616166015801904e1615e0248082b0ab08243ca585385660b7aae3c27b2c96571c14e58518d0619dc7615079827641e2c27c13b06a1613634b86fca67f0e8c109923482b3056499f584b8d2a280ac24c32f0d99513e376944f053d52ee34d94ba8ddf1ba437758478c1a191412d866c95532aa4ba75845869a0dbc13781610061610e08d90f8b083084c3f9583f8de205e43a7883cb07b0de41a6583b80a601240cb56c1806204bc49a53d386f24f4aaccd74f06ee5d44b28836ca0f309bc1a84239847217da838c5df2d81419e2da9598859b0b3483c9067058e41c2762cec50d063d02b20c2032c8160e619783eab06f60042348ffcb04f019cc13583582024d1ac19d79523f560c6934835922dd60be29a84210aa560b61598670ab0f1254338547384de04fc1a8526f899e07d4401523b8612561a919c58328e50b36919926f059a48ea919c2cf059248cac15c2f927c65d4419a556b87ee55aa9b5c4c70b424daa058c4bd016160a60618288b04f0954aad58258b1e06cac0dc2f73035418e17b9062b047096c9f182deaff75db49f156b78d7e5adaaaac0812aaa5feaa4dc4cd08c6526ac02c3fd30095d1629585a70a5d07a60f495908883040422053618c721b720a9c15326c25d12c10c6370db9574633286dca8675744aeb542389a20bd4a11444185fa50ca004c0090881607e12b82d1057952f623194bcaf03039cbc044458e921f14222581d8ace1112c0dc2d106716066277845eb02f08140b6448f89960fdc24743fb87f6110ac0ad4ed08b1604e00e95e2a5831ae4960431189ae0c42283c4cf0a0d604623b86332aaa1162c07c06301f20362aadc4032ab560361038166b01711fc042580989d6199c2c8849caf3f13a4bcf580782b20dba223c61f07ea136c223580588de1a4ac01c0d92826538c27186c8b00360047fc846725bd6006231846520095ffe1a6834f2b27014c0a050fd95862df475f8ea71c0e5ccc6d65041a7a2564c87e485fa082217abfec299249143f62fd8624a1db0ba4a345023afea06da810c4cf0ed540760b1857890af4074876472f8e5e43f425590228e5f12c42519020810f021c177866109ae215c39757fb803a1162bfcc5d129c55d7e02b8434a8ab0374a2a47d789465d7c33087d70f96123abafc4a32ebd06b60d6839aaeaf1a54bab472d8e5a00240078440afef001c12d917cafeb0e7c1008398845308a42fb57f38bea2102bf8c2030b1e06d260ac0f50986493a588d7f11622086410a8b08962330541098b10afe3298c52c8217146d437e86f8f95052e434a64bc685192d5fbe34d86c6afdb1a0c65454478432511c2f44ffb88ce118c7fd57eb81f20212bf4c6830cf22842bb0c6db2ec15f9e27e85eca74314dc0908554a16f4c849d0931c89f713ec85b4a2d91e628b2bf2c5f50d995f8e1bb83bf06dd5f862cf8025002e168c0a057df8a2a1b128fbc0c9018e0f443ca4fb5812e02547da5145a3ee05d48a2535f8122024c0ef80c7017a0e1c9af54abad3e09128bdc1c1209d407e8bd901e9fc30324063833b07a13f567ea86611fc1509e30694aa867f509c19f57dd8a8a166abedc2d305f60e7c10080d8a1eb43d416e57d985660934bebc2df01e602babeac5d70df55f4e1a6834f00a65edaabbc0f72aed5f4686b833aaf9f039c14b942b05ce5f369fc8324902b1c5c40a565d864e5972be5c87b15d15f26104956481df121424380ef09831304a8e504381c65d142539042af8f19f4be2c67f1d655f0e2ee94e2af83061c2bc57bf81ea1b32077c0f501de121abdec4550af95eee31f864508a6195abdcc60d0cd95ede15982b904e1592e373964aaf6b0e14b8e57b383fa4e42b8ec3b92c921bfcb8e86fcaf634624af6571dae3a57cabd7c60d2f5b1a9c336558f85b6563c1cc57ab814a0b82bd4c2090bc15e9e32297a586ca1bf2bd1c59b29f615fabd0d3e506995e7e2058593093d5e76b5f8030af370ee41f554ab8d4e18f2970c01b29552b0632b92e090f72b9c43d80590d0a1a0c33b867d14ea2b045758aed0c1a1a9cb2396cd135a1e5424882092aca1efc9d55799a7c60d32bc3c46925155c0631c8816ab0b13c4ac252538d4e1bea916c5df0dfd487e27884e92a1d45ce1019700a2471a9c31f4fdf8a8a5b6a4c6c27b13193f4e8918fdf1fa5448e8918297052a48ea891d22d0532494a0f7c1eb03de45ca7cdc1eb03c607bc891426983d6078c7cd424f81ce0b941278039058e) (ReplayFast.packedGroup 6 0x243424d9151096240c2333c0492802030cacb80bd04aa18e4226979d069d02c623e80b08b7f050c0f28f9b03e6462a265c2550c7a183cc5a447b8322062c1a74471899a134426592ee87f731cc5ef8315183502c605896f7069e64e48b740b1816248840c892ba85930b2414540b1adee11c4230847b01620d548a695a50b7e18dc88388210e921f1497c861d07f6607433386dd2f3e4c428a6c46108e211ec05896f7229a24d49b7514dae8e1184238847b01625bdc8a643fb899a0fea8a6c935291a0b722dfd6f70b7d0b260618935280102c607581e500ba095412d93e305124f9483980c305c60c1c30e929925f249f49679315099a02341ea86b928465024a0f82c505920fec058909888f711ec986510989a60fec3e08745280647421fdc3fb2609229e0df88a6a13b060c086941102cd16fe238909d0c7a183423d804928fa0b141aa993b126a0d3c9b7948d280e64e416e91e507164884884916922be45348a0903709a2018404485bea213441ca899098a13b0124a3e82c506aa4afc884993b126a0d3c912948d32724274a899174b27724d4abc593983120da4bb852bf86964afa03ec0f900fa0dbac9bd37f01ae646ac9ac55f26a964cea708482aa3b1314a8e5931a64a1b729f4c5250d91463e7008b77042e3a2a7d6c25105da0aa27ccc17527d109a61348fad03ca3e62893c615056219b288cd18f224e078c88c518f83d607948c7592f85660b72c08c1af0a9a0462aaac477302218cc017955501860a2aa5ed4bd2a335464a7a5111812a44429f4c0e700b60bac26d93e881bb0374008592d81820354297592b87d60fc411b923ab1e363c49a9513580ba017c89a5929b0520202bcec063008e5e72c93c7eb254d012e0258434b24b15142bc52c189a24b02c91c20503f20fb49fe5465840a05920e0c10703825192c90c1df0b465baac8fc6dd069e0444aad591d869e1b742af94b6b2370404297556b925e0efc1bb956aaceb59d476b868719e559d63428683198d33ee67d9674b233487c2f04261856209829ded3bd07b1209620f88248e1b181c302870cb22f08549d45915842e644e0d08796b2230684c7154d78746535c856590f8746406c85655c3b1c6570c856590d836e06d49d78117005a035422c857eaabf557c3cc87ef07221b5c2c3590b840606d23cbc3a30f2e638aa0ac3fd06c6116286acb310d062cea388d0d5282a1c42c84c6492c814f3e40085b32e291d7e10a93cf12ca1d7a3fdd6050ff65c5207bc0f728f1641e0188615129d5e3e00b978eb20b475c5e045c38b8656cac81c3a10fe56406301964ab1ff07ecc3b58fd874628d280ec2970fd5173e2e7901cb1f70ab433758f98db6058408c58f79b661a0c6f258f58cfa19fc6d658f381f65002c78d687217928d60d08537146a5de2c77d33b2db615eac76d1ad0d72474a46fc0dd11bd021e0df81e301be021ac75c4a709961daac05c0fb301563a69ea8ab0b1cf04643a350418dbe4102c72c33d05b1638e1d19778b1c3432cc6fc27922494e3e9c781b0b1bb30bc33e8c34b1b72adc33b8ab8acc7598c77b58d98a321b32c6bcc050cee301a943d2871c7563566bb86771afd62e672286771c992bae5758af30cee2bf2575c67d0cea2bc2564cac30cfa2b22556caad1c762ebc1098aea95db2bb45578217149d476e7af91db178961ce34b97d486c717741b15097a6064c2c84b900b30e3129ca2a47298dc214e42da8728b0bf03fcc5c5825821a61c2c0ec4d930394d7e1c2935eaf6b5c0cbda54dd83fa5372a06c4d128195906b208794891f128c24757578a4208e2a5ec4cd29790dae1b59872a7830b549e05747809251f260ac5ef18295cd63239756a2471834891566f865e0b6a0ffc0672e8d072e0e5985e837307fc0dc44c181ea1302a86c0292a19211e03197348b7f03a442342838b7e0a0ab20d0a12cdd57be1e095ee862f136c18b431180be0c42280c0f10a01165e2cb9640a78b014c9e2578d83d65e321ffc05107fe12f421848399fba3f447c188391fcd6006101810f03a660928a2d801228a4b529a5cfef26964acaa2fc305051d2ab6556821504322d92556d45f1559634e29893d4b1a304848644595a72216549b858cf8bf6181c382563d828e60faac4c6ff2b1215dc1e0963cb19b08cc1f858cb8dce2632c64c3a11319631e2d989faa87f1a7486c4765a87e4ca239dc5d929c514ee29a86e10dda27ec41a8833107a1f743f388012a924df42b5853b0bce010c0f28171024e03ac39d8764b18b01ec0528102b18708642f448c78682231a9dfd5e1078e4efac60c6570d1d62fe2089638b17b04849eb58bb8bf6592ac5cc4e5247560de0909890a28b60dc9784feda28a3fb2c5bc20506d65252652c6770d0a3292c5ac3792da604dc1a758b396c219f45b358b18bb61beac57c0d90bb25352c56c6a72a1d62ae7ef86dcb153183430882c2b14f03f412358a58af60434b5558a384f65e460a38360a25f0dbc1b883052f213f5e8f1912f02ea3f5ac50c37b06991d6e0d0821307464f3c3ad9778b13f0684bbc5599877e5662c4ed56b0dfd4ef69de835cb1373e841a6589987421c0ac4bd679006162561a08826b1274e341f758918a6a623e37093d6b11b05d47c146d98bf61b9436c588bae3648b4a0955a18c625d9a2e8c5d12b0b1ab437d55758af2))))) (q (q (q (ReplayFast.packedGroup 6 0x46ec1fb86a08e87024c998916930c11a8626891ad234a47048dd86b901da1f5a333c4d100ba022c0f581092582502c264c0eb23e10f1612a815904e618b434480870286018c12d8721205e19ac81941ff8f82507c3a287d9280650348d6414d85920954024815908ea09cc09a812f28fa0b1431686490c3a1a24aaa847f00f605bc0c58087028602c42308063029a0254c0d825b27825e741aa8721205e19ac1f9958b23ca0f140ff84c90b7e110c3e08745280647322dfcf6725a5135e8de91ab209654248e4414d8c3a1a2412a97b9029a024c8b490230365053698591cd03d6017404581090b7e49dc969920d0dba5e7c97484d71fee1f343e987430e6e0534074835527c64a322dfc4db25be49ec36e83f52f3e110c97f87bd0f963fda222c445029d11d612a96cf0d121bf20f1c0eb23e505661398087028609540f182c904e6063c05882550092018c097813528fa16fc23a80c701a600c4878844d0996056424086c10d4214543334475809251f42df82c904aa02c41398135025e01ec031847500621134240850f0a2a07fca3886678eda0b7223ac2730b7e18740b7808708c2024c04b80c911e643c41aa869d2fbe1b1423a87530cce4bf488493088ea7284434189be8ccf025c04a927d0cc24c122dfc273010e050c2df8721077e16fcb7a8273010e050c12a8721050e0124164812f00f6018c1e78667012a02447da46678e8e00c406c844d265d16fe02482730592095409780630512032418387472c4600c2139c2c906965dc402494010186565c07d80db018a02f41aa82c9282252349b7818b010e050c058846104aa018c33395550c5a134ca3e836f22d21b74bce840b07e654340dd85a90c6218b430e85e1098e0b7433591e507160e5c2df90370ea6023c8368273261e1d54978506da5ce4b543aac2eb00c11d4e97593030ea6472a139c05d09461d54bbf92fb05d609ca3aac7bd283e1d543ec81a3281a474a81bd28f25164a5c9489295235a128c91946678092500407d80b10cce1202819c3c723c93d9e02e928d211a4ba490682eb09ae0794a8444d3a17a22f2164c25509a641cc02482c882a7159c0a94e139ece3c947a08a291da9134e05884d32066384c27a8480a0670d3ca0382552af61bf2814c08d0112023c83640e381c603ac82f4fb585ba5d1a709c2551c260d3c1bc8289280e5cb27cdc3f500c1384e024940101f6134c98648bdac3e4b8a453d07723e6544c86e44d3869e18c48a640a180ba09cc2b3930b239e4c4c050929684e74bc48e292fb251e028604592c0810f0284043818332720d3a043c0a104aa021c0f1d0732d9e1c82030c06109b65082043c08703c61bf2043c1e304aa02c413980a10092018ca0393e5069e0c740c5808708ea1134b6980930122025c263890d206e44944539116810f132ca3e8093012a024404b8fb5058a45d481b912522ca44e4043911683c702c413981e3014201ec0248063060e43c41bc834f03161c8431d8481060e51f426983bf26fd134e24084e509a60f3c06c44d3858a024c04a8091012e445c8ab9141206e457c8b291390df23e6c03084d305ca54220f1c0a100f609cc709847504aa078c23dd6cf2d921bf20f1c6b300c618743ca97610d3a0c149f283c7079e1b74a07831d126a11ecc5495470d8e51b489c911722ea40dc892915f22ca0bbc0f180df00c222f2709c27301620954240957b0d8909ce709825504e65b3c83987210141384e13990730142140e0c18934881f14e47094273a44a427412a804901420de449a81390316046c18e828728fa18c4316864b00f61cccaaa847f0162098c139806b00c6140c814809105ae0b54c5a91612f722084207853321b2445489f98b320664cdc5e05115a066445489082171e3a3d748a88c5ca22b445433e8e4ca22b388c723988f1c2d40ce89b91490cc2458a814c255014248940319029205f025c41098b4a053489484e804901420de41b7828728fa18c403d87332a1e43641e3884f0f87479416e450386f20dbc18e807b08c217dc10486dd2312140c1df884e8a070b1446885028e4f024416e45038bc60c7430e8063316a03641f988210992169c3b6890d0a06447c8b5913d22b6454c88a903300c201043e145038a06038c07590288a071c9c28187d9283e110c947914f205e542c8ac522584aa462e14493e52e5945a636e915d8a9a45728b0d47b0a8e4faa8aec54b0061427612a80a12176060c49a972d051140ae6c18e51074637ca0e0c0e1007a0702050c0a132720124a0080c32b2e02f412a8063069e0434c4b909c9043102caac40a1a0560124a0080c32b2e03ec058882101414546370944e814302848a6d4070df940c636d98e6a0570284a0380492802030cacb8fcf8c621bf2486c90d1f9e453481840a181420124a0080c32b2e02f4031902b0e8e043c1a7502b8092500405e825500c61b741a78117263e074c0a040a180925004061959701f602c40508631104318ec24040a18cce0124a0080c32b2e187407d80db291a02c4230806328fa0b141a7882107e65564a86840b037640ac050890d1f9e45362589160814302848b384710e4f1c9ca0f844322b9208602494010186565c07d80db018a02f4a46936f2af20954bce862d0c1a455c8b49141206e449488b917522be208402081e309a20bac9c148218942) (ReplayFast.packedGroup 6 0x78e37086e3123d05360a69009124a4bd20dbc679186d056632b8640816f018c05b4151a49e1bea0a6c4151ff63ffa075cde70d0636d2074cd9b0d06364a05ccd030d06343205bc065032d02c6a0a857a81430f3c916408dad1a1bf436286c70df60f2ca3b4089b1165c6c37e408787462634ade93d080fb59141e3984c80c3024c917400f8b4a153a005c4e71fbe4d5a004c04904aa0024040992930ae002c05e806329da62d2005c25500920024c9480810186565c00786310c6e002c024808100c602f48b498570e421be436e931f06f2509ca1a991f00920204c2b831d01f603dc02284c70bee16c202ed2e525f2118c986400f8012615c03e800f031e4aaa007c07d0012011484780a100fa0184007804900120204061959700c6615c05e82553252132c316816f06aa036c07b808900ba431490a810509a2502c0f581f103e6460c8ff808d24210176050807d00c201740248009008a0954c9498570102030cacb8063017a132c3168087001e05bc1aa80db03ca02c487d90e909a212c4020876b058a5d1a058c1e501120414ba0940b09a20fda050c07d0092002404080fb25e101f6024800904aa64a4c2b83790092002404080c32b2e018cc2b80bd04aa64a4265804501f618b4043807d2102012400480810186565c0319857017a0954c9484cb01ee036c07d83550c5a003c043806100fa02840b780890162431c90e810509b6502c0f581f3029a461c046921a81630224004985702de0954024992906aa020407d80db0162136c98740b183ca502c08290e2814301ac0c7934a810f24d41a5991c80fb0124004985704aa64a4022807d126a063c841407d84aa0024024992930ae03dc04080db0186565c30e800f00c2022403e8086811b1b74c2d8edf0f61021e266816f06aa482c0f2940b020a43bc0c792a480fb526c3de872528fa0b14a7a40618016012400482553252615c49a818f228d003eba3800f0012615c0248255325224d40c792bc801f0bac00780630092002404080c32b2e615c05e82553252132c162862d06aa4d0c07b804500c2229c3aa83c703fd018617582f52511003e0049343001e0bd4175806121764a22030c009268644fa007c0092686003c8a199392509003e174917121764b42005c04900120954c94850330ad0026024825500c611840588087059209cc0b7807b031e056423f955500120b8cacb90f10c3a1924316863106aa51f409a800f0e86002c04882d705aa1db441684a1104202e405b80610cce4a3c172927880c31f04a0f87450fb2500cc7685048017018c0248255059209cc0c781592aaa0024171959721e218b43188135010e1d0c230816f00f611fc324800f28fa0b141aa861d0162002c03092fb25ce426ca8c866680c30bbc175806128061d243e28667251e606c93c4061a35a606c8d3400fa61e0bbc175927b30364a52005c27300120b8cacb90f104aa018c817400984e600249f282552d9e0564324800b269e5bd2005c00b04e60b2412a804902b20024b67813528fa18c4316818f0c3a4f941aa847f0316003c2d99555010e07cc0b780b108c2018c3aa87430e4e20b41f980610eda128405081510e821d243e587c5303a0234974847525a63fdc93b40618c6218741aa81f302de1184814807d078a0234071806080fb4bb4a3e82c50c3a07cc0b7805d08c211d426b85bf0212159c222400b85920954024815900125b3ca3e86310c5a19249f28305001e16ccaaa847f04e601ec03193c130361d540ff84f32d310026139808702860024390825a8013056400785b3001218c4381400984e60564aaa8087001e07cc23f82c9031e05bc0c5846104aa0884839828b2d920d54069800b00fa133c0468567001203b40f1408d811a03b4264408d899e07cc02e87d3238e46b48c191a50d720234283407d82de4adc93f92a909ba07cc2b3800901d24862007c273010e095400790732d9e03aa005c13500f90026396800b001105360f281f1240103ae0a1872080fb0e64aa3400f82b20b24139818f00920954031862d025e04d400780930e8645a412d93e5073206da007c07d0942053423080b1010e0b240c5827302de056423f95550c3a18b412a81350eda1a84268875303ca1f0c075800f06aa462a007c05d0fa6023c39b940b0f8a003c22191c1094e411a047c089011e41223e9c08b28351f0e164825502b218b43aa47538ea6416c3aac0970dba102cbce4753894e128c82b46a189421a84904921b0dba11c482e46a1a12a079406f92df011212842558f9b25e64ba42c9c6dd08e3164c27496da829b01f4250815908fe09cc16480b1029a18c409a876d261e4b9c258909a87ef4b642589092829b0b24139818f04aa11c203ec15908fe0b24139818f04aa01f41fb814d08ea5b2495b44758c624c3a1fbc1592b420fda0a6c07d029a0564aaa82c904e6063c0c580870092095403183c508e35b2495e43c586aa05bc0a1846104aa18743168631026a40bc3a1847122324a6c0769307011e017439b940b0f8a0424bbf91c683ff19ac3e1414d82b209ccad193e305f219249a7884e80fb0564aaa82c904e6063c0c580870162012403184750c9218b40a683c503fe4f8cb7a83bf00f907fe344846104aa07fc1fbd3e50df907fe09a861d02de0d54817874303fe0fdc333d77f29364b6a1fbc6672382)) (q (ReplayFast.packedGroup 6 0x1d1606780bf00ce23b419e96308e8728cc1398557863623b2217c129000610bc1c38a26885f10bc3258a330cfa2862217c55100d2018c243848509ea104421785132d5d10be001806500c601641248195023615641c387dd21b610ba094c4d10ea61d140c985570ea604a235cc5a70e8504a6034806500c64c8441a87dd0eaa19244db85150906104435c812903291d5603480630eaa62fc2424755819a02fc034806500c61ec23a9c55703261d4c3b587548f6352ac0ca476b84e6019c3b5851f0a2a016412488d7042e1aea3b5c551019a02fc034806500c65ac424184110d724cf40ca46b982361ae23aac75309a2155c0c9816f001a09cc05f806900ce018c4e08515143223b413d84830eaa169c02c82170d0a3eeca2a951d209d1d5606680bf26791d4e26888c500d2018c2ab88a5116217ec28a81930dce09cc9e88835107e202c3d784830822223433b86850c36021c45d888f04c62264159958e8aaf15442508743049201640c9800300ca018c2ab819502360e1c3aa876b0ea6289a3b5c6492d5d1d560348063118a22dc35c86492d091d4e1399321107a200410b86792e2a48d42d983a12e76520c50e47498d2a532a3a2d73b144d1d0e28f96b08e8327ec396d42f2469155e2ab81928e4f16cc38ac3a12905155e001838709421544034806700ca018cb58851f00b209240ca811b0696155c24284110d72436c47686bb84f647a235cd5b70ab1155e28f824900b2019c03186c30aae3ee42e3c68311c5155e13982170d0622c2298c71526f9064e0c9892b0d06169c48d44d1870e000a266c2312799110ea0c85ed07b203b435d84af21d9064e0c9806500c6065408d8443123a11d6031806502720652221c475000655243f1883d2652110a23ac19304e60164032806313ee16cc0ca8149023624fc09c891d10aa5c5409a889283270164106819313ee16cc0a4893f0a6217a20c9c003041a01640c98443870e24fa0c9c06900c64ca441a883d0fba2004bb189210b3e27e448e400389a2000c0c988730b4a1344001819310e60dfc0c984d1000621cc2d686f709a2064c444805910ea4ca441e88010dc209cc42c82170d725c520c9c06300ca066405b81930272000c81f891d08860834b4b82728327000c37b84c913a9000e26884750dee09cc034806500c6000c4448193099a02dc0cc811b041a155c29b853513e6278c2e3857c8aaf0f6403480630f521f742ab84110906144c4e084d988422862266c6f700061344444806500c6133409a8196899b1bdc00184d1111209242664193819a019c03283a106e624fc1d18955069e0e6c08d8135033a6184462885313c6064c02c947f2405064e066801f142d000e00181930aa2007c00a84d90e4305041a744d98b5201620c9c00300b202dc08d903f312202dc09a806300ca066413980cd00d2007c0c983a109b215f44fb83a31296199e50b839a89b30e8413980cf017e250c48f83a31296470c1cd419384e608341ec87ab106e1bb491a81e30b9a27da001d03f0bc6064c00184d903c6199ca1c86b989a209cc034806700ca018c124911b23f2478c7e088512831136603480650afa02dc2d9811b1229000e0c986a10bc609cc26880cd017e01a4033806500c621241238861223647e48f18fc10dc64c841ac89fb107e13640f987af00060f720c9c6a104e613441068217032613344309321106a1f74a1d84d111de214c43b419380ca018c43a88ab026a064a350d3290a6a20d43ee943b0aa9199e0f189fa8b7f16bc437450781ca039ca0c45038742282a26ed481228d134626e84d089e7214c4f944e787463fb226ec16f019a132e05f936c88eb132c23a44d786b248d2268c06500c660ca23ac06500c611d2266c06500c60662265c6f728ae09cc06680bf0996091c11f85ad041a00344c084d1099a245a268c06700ca640c1b944cba07e13244c0820d0dee515c0068273122e132c266c00d264248d441a83a10fba536c1a796731309132e06680bf048a04d405b44c9827202da23ac199306621aa222c8531311110e032914705cb4a7c033835924a909ce13982e512ed1056bdb839884e709cc4b8973b12b10b8e28a86c884e7105436f827305c6256c2d085ab12c6257c37688350fba50ec477441588862562139c95904e625dc20a8443a73625e220ac96b082a257c2d5868312b510564ac827312ee5cec4b893d1106a25ac3ee806900c61a0c4ad85150b42120cb0a896285c71a0c4b5427391a60b8c06786b3017e0cf413983c580ce018c7f442e385c6256413983c512f210544b086e10dda20d43ee88330fce17244b184430b4a257a221c5390dc201a4032806327ae4df42b5811b0822120c2f98195292221a2171c3c5082a09cc02c897912c21b84376883d100243dc4ad88350fba019403185ab12be0b8c29a93d7308627ea20ac3c512f209cc4ac806900c6214c4b1956f0b9a01641bf895f0de220d441e87dd100210e44b385e6878b09cc0a483c512c20fde2e6956e878b25649ec897100ce01941bd838712264f6c43442f580d2019c177c60d22190b9633e896a85c7258406685e3017e091c434806500c6257cb71954884e716cc139956f12c109ce171827300b10b8e33f85b512b616844b142c98c0a633a139c5a70cfe256a110c2991fb907fe8ae82b9073d07ae1dc839d2e39) (q (ReplayFast.packedGroup 6 0x2224b889833046a05048cc81470f4510be0ec90b085c7000c032806304760662139d737000509ae4ea937d087213cc4f14231918a24fc2b289d50292033c444414980060334031823b07064132067c065003e00540b78141207100862d993d48007033c001802106960524066806500c6132c85441c1ac9e4372067c1c100c608c47e88193019e3f9a118c23103820a5c06782e2846305240e08021019a019c426922b04d6064c92840cf84e611e411880cf28c211d2139c2730292016410c80cd004202fc12381c100ca018c217447982920704010800d019a02fc032806308f2091c857842f9f8e42a4426842f052a477223cc021001a033405f801f002a11e42d4826b1142169c2d28a17015e050427d44798042018c23c8149001a09cc06680bf0b5208fc45082131f8d11e60a481c100060f140b9847905c60d2c86e44798382000c0338193052e48ac1a590d0878b019c0329797227d0b8e0e0806724720a549284231829200841e281c1019a09ac11882e3085e432c032806331bd10be1a5800285c7019c03191df1f920a548f5423184e6052410c805904260b8c2d4823124090f16171814903820034139806700c60f14a4986cd0bea289410985a911410b8e0a481c10006003406780bf00d2019c031833d1fa60b8c4d0834b21be0f142178a250bea121a217c06500c605c40bb8fa8878b05240e0802104e6033405f806700c60164123821914490b8e13981c10636019c03180cf017e0cf47e9814900060d2c86f806500c63fac0b9914082930b8c010887d10d610bc43a83c500b205242da88770b421a0c43743c58042000c43582e3085e21d40e0827300d2019c03293d927360f148008887063644b41bd909e878b008443582e303824e6c80083c5004221ac2f784758b4e1694b58442faade0dfc2d981490bde169cb5842e380060704010838910fa2224139886b00ce01941ba83a1085e21d437086ed107e1ebc1eb830b0636221c33b8683110621bc34b82e2885f000c010838900ce01941ba83a104e621f444483f700b21fcc10b86830b7e216214cc7911125070614c81c1075f0bd450741c18382239a14cc1c10042003413980cd017e01a403280630532428437989991102289c243823109ea016412382192dc617b43ff8855106e2734994837f13bd0a6647386492d95070614c81c111da5b2c471864d0cfa23a214cc1c10de623b2124c67f11ad07060e088e2846301a4031969e83834f4441e88010cfa08c40e042458b6655ba118c23100d2018cb6588e9090613d428f8059218217b2118c5fb27a220d440587dd0822186c34182632d96235c21483512c7223620e0c02110b9064e033806305320a4c7ee40238c9e3f4a010c00306f2000c006802300420e1c4d34021801a008c48b86eb0dc6064c01096fd0462008c010800d0326245c37186ed10761de44c981c10616003446a80bf04c6418c98c8677133245f44cd41c1801a008c46a806700c65c1a010c00d0046064c48b81c1001a235413988f70dc6033c01086ed107e1ebcb0083a1074625141cc984d0579070600680230326245c37186eb038208c637688350f32003413989930ca619dc4cd984b22fa492c4a241c1801a264c33b973d1335064e0118129801a268433e89928047008c0018387025208c44ea4129802a008409482710046064c13980cd003e1b8c0e082311396236433b89d1048a27340438683129226a451185af1371091603480670e9107060e0823188ea16b42d282488383008c11841298252008c0e0823193a619f44e5412984e604a401181c11152064c26889d50dc6019c03188d90d72016412482171f720c2ca0c41c18252033405f806500c604e40ca85a5048904a609a8350804704a42d481290b5e064c09480230dc60164376883d100204d42a8806500c6065410685ed09ea5ac2011c231004607020edc0ab05c107060018273070e155c5194023825210bc2688231025215440c9816f000609cc0c688ed061e008c3248a2704f6133450c80670a2a11e44e081db039e1084834919d03824332011c06900c6008c00a8487090a145421a4231875e13440c98129046223b409a806500c60654b9d8a2706a2098c26b87ab0eee4c6226bc20d04e60f741d083a312aa073c1cd42318aa21b8c217820d04620164376883d100217b427a84cd8b5e5ac2217c13500ca018c0ca43af875e04a40c980cf017e0cf409a827300d2019c0328063032a08341188059251e494489f856706b217a483a83dc875f0ebc268842f144e286433b82f5145d10be1d784d10e8a064a1d7c19302520ebc4f0867d13b90ebe371806900ca018c2be84cd0b660194031805913f604d487c4129885e064c990883f0f5e0ebc094900104e6019c0329251227e0d641eb43af885e04a40c9827300ca018c3a184d700b20ebc106819502361bbc28343af832610bc13981290e86135c1d780588a0f01a403285070972236a283c06900ca12e489443af84e6000c371816f001a01a4033806500c648d41d183ab0ea6063433390d124ba3f748998125023e141c03987190e7e0ebc0a792670a6217ccb9c4667874203340328063003e0d647d382970cce233a3a9c06700ca47a41ac912089af09cc03380650bc6085c12491e909ae44823a1c88d063622fa217c1290326000c21783870e86) (ReplayFast.packedGroup 6 0x15e2066d3c70bd902fe01d80e521c102de32886f2815f0e5c0da40698ace52f2033c00302765b0a032c2850c7d018e086816680b35b440b3400d9fea3df2001c003001a0e1437b800c803f0bcc06e4015870623f2006c00d002a23b4033805909ea01940318069003e02bc42e8199041a4912057c05900ca018cbca924480d301640018377016e1bb441e880100d2167c46e809d0bce091446d406980060ddc05b86ed107a200441a87dd00b20e0c42e806500c6236405788db20c217b4aa481771f4d019e00680152d96147c47485130491005600688e3002a00342d380cc803f40fc05b401580c601a400a848300b2007c006800300ca019c0678383033202fc106857d075e16cc05b89fa819f003400a801f00d2018c241806711b21044057853111b502be05788d880cf10a403340cd8d06235a05fc0030706003446c86a111b502de37188ca815f214c13988cb10ba23743719441024222342d780678b8e235a00fc00d11d90056b65800d802a515c00a801f001a09cc48b806713024c8441a87dd015e01642d49205274216744c440af803e00540068273122e4c8441e8801001a019403180cd130a55bc2d985e9041a064cbca4067801a005403388f70b561a1c4be40678b4a000c00a80bf00ce0cbc2d590e72e16194c34e953880cf0054094401f80ce0054001806500c6007c0579329130220d429a87dd0aaa046c1c18196815f00544d7801f00ce0054001800d015e000c1c19321106a1f744c0800d287623bc222406780ce007a057c37d122d019e9d98002803f21ac00ac14900b202dc00a801f0dc24ca441a87ef00ce02bc2d5859f10de21dc2da931b094a4e02057c0b700ce007c00a814900b24ca441a87dd0dc2034405f806900c621cc9be84110906121427a9381013a16cc43b86fb0b4211d2033c01f002a052402c8273016e4ca441e8801106a1f7403380af019a248448e85a3053103360328147228e132c1e240af80b2033405f85ad0b3e0904456821520a24f52033d329107a200441987e700060f4c2da853927aa4e1c29d88930b5a247200fc0150aca09cc05b814900b203440668065111224fc0a3801f13e617844fa401f9112167c2d189d5019e231200ac01513c602dc444814900b20dfc42989d513e6007c46282f5322e255200fc01513c60dfc4ea885313e614dc05b888902920164139893f00ce019403185af1382007c3ed87dd0fda1e343fe84c9015e5cec513827b1fae09ac37385b303c509ae00185850bce1234517984d0d2e0f8491e41e380064e4437f98c912a902be4e0867f1465007e00a89c113c60dfc4ea84d904d5005613980b70292005443a886106fe214c4398877264220d43ee8439003e16bc437842110f9007e1bf887310a621dc02c87dd11de118421c80430fde1e6429b88610dc621642d882f5094221941a081a1312a1864b0283952a4616dc32f87b6802b02dc0a480590006034406680bf00ca018c00f801503c60eb42d585ad06fe02bc12081b313b217844559391042a252c3af81a11eee05cc88543ad875a16bc0a4805904e6133448d8683125513360328063264220f440084c9032660ca264c003041a07642f485b30dfe0f8c1a743ad829202dc06680bf00ca018c00f80150482050485441e384e602dc0a480cd017e214c2d1891f03c609040c941e3819a02fc03280630b460904c1940b784e6000c1c180b70236018c0328199041a13240a4805903c627541d689e32a921f743fe97630bda27cc27a85a12d610eb600183830992078c4ea893f016e046c0318065033208340a4805900d215f42d985e90ffa1f742aa853328f6289c13d83ac83c7000c1c180b70236018c0328199041a13240a4805900d2078c2be85b30bd21ffc41b932110aa24720f1c1e3041a000c034806700ca018cb6a92ab24aa451c1f2929f13f60d642b3891e88eb1af429643f78a6a62521d7c37d00050eb6033925485eb033400f885303664dc400141938996064a13bc34104ee0eb41ae4231a91e22e20a4c1490a3e11d20a4c00302920ddc11842e38dbe49ca118c003205a05260a489390cfa24aa0a4c00305c60e0c118814907ee221c444887526421b8c41a88330f1a0ebc2e488770a720bd434484d111021bf400183a107721332268c00300d2019c32286fd0bf20ee4c4a886485eb4c84419878d1076203c37182f506aa0334033801f1102427cb2586d506ba0e8450b85a90736468442c81a110c90ebe1aa8067075e427c933414987ee0d542d98149110e222443a93210dc620ec419880f0f1a1bec34484d105eb0bd433a888289a30d54440909f2c96189c36a856706c113364c68864829355bc0a4423582820d42118c23100060b8c0b780bf0996064c11a93388327019c032806321520d2c7dc9793032644aa265c00300ca018c1f383e1109a42a41a58a2108f33e9c1ac8ff284630d5417185a92ade11e44f185a504610f160328063078a3e9a23cd56f0006019c032806308f2051c7d39133078a28841f3834b215111e699088350fba16944e285a911564e842ce89d885cb048485142e388f2132c1fb82e3264220cc371835500d2019c03288750b4a21cc29a914724aa4aac1ab82e5213e159c38792b90bf25e0a265c2e300060194031801f002a5c44c1982350b4a050223cc2e300060194031801f002a)))) (q (q (ReplayFast.packedGroup 6 0x39e473e8c211a5a085cc87450384f64ef2252c537094a140c6fe8d15181a2d642fd83410dce09ec4eb962d100d140e28185c68e0b000c8fb91d48b8f3a1c699991516e5140e29b85fb0a0606842e38d2f322e550454045c786821b9c28cd4a731c5140e5858b2f06821b9ca0e90ac89e7366c6cb8d851b322d0c2799541152113ce10b93a10fca19dc3d78d9f07b20e84c2644438a32110c3828e688887146439386d10cce0e3c08385030a32171c2218cb916f23a34c8b8abd09e619ec74e44f380060e0cacc833b0d2e12d4c3d834f026e04bcb6981e304ae5b32221d599088613cc3428c768c431a1458f44438a6e12844cb8cb316e23a141d781a11a621b8c33d84428b8f18846cd45198a06041c1c787430a3239b433b8e688a330e3c08385030e8616bc39f85190b8e39ea28cc5190e891d0e00190d7065e1a5c364851d0a165c6cc2645198a321ae43a487430cee636cc8b8e888e9319dc5ba474596e2169c7429917156e1d0e1c1800321ae0cbcc1c90b1078608dcb8d94130a161b2239fc38f020e366c33b86b91b3d146628c95393092181e34e86528a07140c73486070e0b1a1465546078a060e3c0838e690cee1ae47364503820e181c33385030da21c14393ce7b0d0a32ba382c705192e1a143138b1f19621a5c0d0960b0ff51c166fd8cb31d0a2dc40d087fb0b661bec34b86d58cf63a42368c5af071d140e3338607020e140c1c746a185860c0c18086fc8a071a8435c85c70b5e19dc7448b751d3a37fc10b81a10ff616cc4d68e9727a2140c37f46b98d2e133435c86c9096e591c32946b980060cc432989ad0f2a591c8be84e92f911a8673d8e951bf63a142d78b710342645c10b87fb156e16cc2da89ad1cea1bfc1d092351a621a361bc989a8ccf169c1c746278d0a19dc65a4607871e041c6cd8da31b0a181c310c685190d181e6cb85a71b32000c4a385af1686085c3038a910cee367c34b9127096a62d468086e3246a1c9c4fd4607842e49cc09086df10aa3674b0485e8874b06849d08a1f2ef1041e08383f487234f246944107820e0e3c1c883a50b4e16bc252867d16ee3a2cc8b8605aa822aea252cb711d0a645c1a3d541156d041e1fa84a5078a041c25283470cfa3a044d283af1a6e13ce37185370dda20d43ee84cbb12a186421c44a5820e0e3c73d8d9b1d2a3a4c33a8537132e12841d785af0b4e34c45b88e850dc60684221d3d70dda049441a87dd0fde10e4b0295230b6e1eda083c10707eb39bc33e8e68874b0e9473d43c58cfa3a7a055c0ab05bd041e08383c507ea19dc74d43f5820e19f41e2ce930cea3a421c8c3471b35041e1c7810707220e9633e8e8087230e3c08383470cfa380433e8e9f0d0a32dc29b83911a6e0e9474c80030d4e449cc5684930c1a3a7c4d298b50dba195c2d38abb284e3a2c4f893570ade62621d2c67d133e268c29b86df27a220d441e883f0fba20043d785a71d16155421c811b069e0de455d89f10432630c1d385b708850e4627986e31d321bb435397b9106a0a8c91343498cfa38021a3c67d1b41041e73d8e951bf6041c74798ad091614dc92985b32c561612083ce7b1b363a4c74a8537132a264432c84a10dbe0d1c9eb86ed106a1a043ee87ef020e10e434680430f6e132a1a3ce951b3639ec4ca89910cb212843448681020f1b7c29b93d70dda20d441d87990fba203c21c8043068e1b543038605084a633c3dc81070f020e441ca83a505510d1e413862106920d1c1fa8704871f0a64252838f078a189c72e86771cb5189e2528299071e0f1434184d0878b1a5ca68984d0df60f0c1e081290a2654e42f985b109c60e141e2438f894a0a641c78e5b0aae000c6fa897f0d2e613437d83a1041204a418083d10a2617cc72c86272f864c9c3df8ab30d92086427a80cc8c4f000c4bf86970df6613410481290602144c2f985e1018a600cabf98a08be7000cbfc952727e1144e18082bf05ea5e221c7c4a505320e3c73485130bcf19dc736438f894a0a64341838e8b8f19dc73f45138d2e613437d82090252141e18093c907a10e3e1c7847509a10e3e2688e8f1b3637ec73d8697309a1bec1d082090b6604a4151850706021b4437283d1071e39d43ce93271086200455b98c31d09141e34b86fb0b66613410485372792141a094d4cf02525b32283c3a11b3634c41e883410602141c2fc96cc894b0a6425285128b7f194c26645139cb6144c23a85568a27396c28985578cee3972289c97f0d2e194cb9e84c90d89141e40994e50f36122c1c782a3299d13ce36f85fb0682466a26cc6771d39135e329973c894b12943418e7a894b1a0c25244cd80061a5c362973d29a21beca60984c894b129414c8e69099a134633c8e90899b3a5429b8697099a3a3c4d696470f2a16cc24583a10b0a3ebca9644cd8d2e14dc9e888350fba1fbc21c84a90997582c2c244c980064e4a252c2991b36368c6ca8421094a19dc6cf44a59b2e365421c87e3107a4f446ce84758c1a591c222c2f50db90f16001989d07865c7c19398cc875f000cab543ada64234c21bfc02b2c7d0df699d98ac85eb5b6c23894d4853309cc72f867d1cb509ce33f86831d2509ae0ab9810849339c4b478e94848b1b740f1c0032601065e3538a0283274ed4b8a41498d561bf2094c6132eb1037600197b481a3429ca4140cf8bae) (q (ReplayFast.packedGroup 6 0x213600196a29093000cb2f45098006142241bc0032d051d8e0018762905b000c4934813800654323fdc0032ac91f8e00195708f9f000c8d447bf80061efa3e5c0032a3d1d9600195168e83000ca6046b980064e32302c0031059036600180d88b8f000c9954031800600c22c8c003263d1366001932287b71a5c2e343ad80065a3434b984d07420f2cab883db0a3a57120eac1d504e603a42d083470b5e0eb42c887270d7213622c8c0e904e60d1c2c881d50b5e16841d686050d0a189c58f8cb1309a085c1d083c7246a31da302c0e90b5e16841d69703058a1ae430287cb0fba19dc3b28e7f042e4e8447798db02360d3c1bc8d350dc61d023e5c0032d1a5f0c3fe883526424f443f185b30bbe5c5406c87bf1d0e147434e86c88c0b19dc37743ad9d2a3a145b88e7b042e18142d997150ff61ffc0ce88372bc20eb20eac3470b2209cc07481d50f961f3c3ce47e3935a52e469947cf80065c0cb4697c30b62175c2a297d5135a1bfc36e83cb2ae228343df859b072e0b7432997be8f9703a474a8e8516e2085c30287c18bae16c2302c9ad29723a3c69886df0e81075630285910f3a03a4b8181d50aad181672d87550006164407485a31cf614dc72d8e9504e65f0cb81968d2d22036483c87bf014a07548a582e11d2212343028223063a04d40ef8d31033a4e8c990460598462adc04192af24c2400c1c4834b06d243fa2cbc6970566533c1cf85970df5164630282730b221f043428677195a1ae473b47c18b2203a42d083470b5e18143e08e8d16f23a0c2da87fb0d0a19dc0ce8cb914463a723e0c34704e616442d0860523da1ffc34286770dde1d9410b9763195e1ae473f476599621ae474446ef8b5e2c7c35c8b748c0b16441a385af0b421f022c8c605068e10b413980e90eca1bbc3e586831cc239645b591ed042e1ffc2ab879d2ec60acc5118e570b22533a377c31d0f9603a41c585350d06398472c8d2723da4ca437787f10ffe20d433b87dd26fa168c72b952f2ec616d42c2809d290e1f3c24747658eca090c3f18e73148e3954210920a8fc71a0c7308b6b306e2aca3b2d6910fc61d943e547e3878e52e487996670df91d96b48816b0d06398472c8ab31a4e47b410c81470ffe5d8c8aa85a32d1118161a382731d2a3a1473a8e5b23da1ffc3028b712e2a16cc33c87531d2118168f687f10c0a2adc3708535063a168c6988e7b2c0e16d42c284a32701181610c98370eca2dc42da85a31cf50d1e2d3834701d209cc3028dfa868f1f8c1a3439184f649621a3c0e904e60e442d48b712a82169c55b8e5b0242084c1a38e7510861a5c2684347aa921f943a881790286051c1a38d308473000c11c439187221f8e139866701d11f663418e608e4f1a1465c46678b4e18162ab879d0d2e16742e3c2b302521bea283c3c729b50fd63418ab287230e4413942398b9a536c42183cb2826149411c43918006265c07485a71cb61a1c33c8cb31d221674c2586970566194c36381292fea538c3df434980065f0c2e694db2d1a0f2cb5182392ae109ce13983f4868f0f1caa2427384e61c9c700427384e6199c1a480e9068e3a4c5bb8e8b0c0a171c1c885070b420acc74087610fca4e821a3c67d068d0e3e1e591730dfd0d1e1398667069203a47428b71071e0d1c090977d0cea16847488e7b056623bc3b087e48faf084c1ef47d38c26587a222d0792e060acc51185a30352078c22286708f971a0c72a43c5abc2044c1b743498f960d243e583c50f9609cc33380e90fa6463c3eb8d371dbe0e4415985068faf48d41d083912a76141a3e9c67d0f9709cc33380e91d2a3a4c6fd8e8516e25df433a8e9105663b7c3b095db1a611f0e2528dfa83ab000c83c82b314463b7c0ea81d30352614c1a781e304da587c09683888f833a546fd8e751d0a2dc473d87bd842e1edebb191ed0ffd199e2d3829884e716bc2e382728bb7149c216866684e709cc2d78e5a8a0f19dc33e8e9a87231a1433e8cb6820f52bc24d857f005a0592074c107070203a2083c107072203a42ed85a10a0e155a2edc1070b42396c268839101d2041c283c697309a1bec2ed858d0a0e533a074c1070b4203a23d1c0030d2e53448ec87a3092a62c415687bf275662ba24ac697092a476415f87458602613239fc6831ca503a607484438aae1d12074c443072203a408394d10f46167439f879d000661cca6886972a725cfcb1788410a5203d4c2696832dca1ec6a0386530f5762b43068777a6ae191239fd4d10f4661ccc3e8e951cb639d469886e106821cfc3aac68719651cfe34b832f2a7214a407a984d05ba1bb41d082a311c220d2221c391020e1cfc22187550aae041c3bb83908f47000c06b80c501aa62ba3cec6852fd91dde34b86fb0b1a591c2df47559d2a396c6fd8e8516e21d5473a876bb0e613423aac6e1042e1344c6387538d2e1bea2abc6830aad1d162688e5a8e7f168c08347278cfa37ea382c3672ec90e4608385a107211b4637085350dda20d43ee98950c324df2333ce611d3e092474684fd15810e461c885c78cfa09cc72f44a58d0637d2221c59d020d0e4608385a1071f09cc72d40e9820e1684074410788860e04221838f020e12947328d951bee000c2d78b6d0342260c8ea8e6b183e570c1c844f38b6a1fea252c6d10cce110c08384f327921c142528df916de) (ReplayFast.packedGroup 6 0x1e5c698427380fa09cc55b85ab07e912961bc93b084e70a6403e8273094a3a542688726894b01f425288db9bf61a0c2d58df4894b09cc14c807d094a1d7c268c6770d06167c2d583db1cb912963778213053201f42d58e5b094a1342139c2730fb33a5403e85ab0fb11296c81984c84e701f413984a50ebf16ac3ce44a584e601f42d584a500fa0a642d5859f04e61bbc455875f0aae5f0c34b94d1309a11d437d82090f7e135a3afc2130d06396472a87b71cad09ce37781bb02de22ac1218dfb1d0a084c46d8d3104e632cc3af830f18451d7e14c9419288e1b7c2d989ad1d1d09ce6cd8e85132e06ec03e94730b3e39ec3af81a1023609cc29e80a10dba06d4c7c88870ca6463246dcdfb1d2a3a146cd88d984325162377c07d0b5a2dc414c86850cee1a0c3778b6a8a27144c09448d783421fa246ac997075e34c2469d0b90df9231e29e888685330a6403e48ab8b4a01f214cc5ab05311f0e35387028f8307e40b5476b818a035411f47558bba03623a4c7490eaa129c251907c8eab4a84258907e801b00347c084a309623dfa3a4d081255a12ac951473f877e3f8443046d58d621c02313c5d30dfd179e2ee95848bb75bac91693de873b04f41a74227af2647ca0f9c3cd2e5907561d182192036231a0a9c0f3067903a602c837481bb07cc082815280fb03a403e80dd03a907ae2e982272e3221520eac0e900fa07542ed80e900fa179c0eac0e900fa07ac1c1807d01d20e749c885b303aa5a4c7338e71156a634c3788b6d107a16bc4008626873b01f407481ff03aa0e7473146279cce39bc03e80e91ca643dc2d99390873b075455a80e900fa0ee41ce8657075e0e6c69481472dda45ba0eac0e900fa075431385db8bb60ee43ca96a1073607fc329873f01a645cc0fb948311721b5239fc3b907365a841ce873f06660cbc35c88550c421764380473f87de5cf412080ff0186612436ad537057a199ec4383508c4f03a403e85e703a9089e19982268bcf16742ed83b90f2a0e6c32985e70c4208ac2e983ef0bee1b04380462183666184a1b45e7917217d4c2445db877216a41d6832f309a59121d6c3b9073a57941d68089af8602221d6c5a307720fbc112821c84e73a1473a952f1cf5089e35c88552d150756074807d03fe075210ec3b92cae4e420eac1d504e603a403e83b9073a16bc10e93910dfa48b42ee85d72c7603641dc839b275e06cc8c497b126d200ac01686dd2a7653cc30b421d81d201f40ea85af07720e741d796a107365bb432b825b22de4b3c93483591a722cbc54098371a5507560ea80e900fa07fe1dc839d2d420e6c1c1987b2f3657cc1a782d104ae0bdc1138237039622ac15e41d583fe09cc074807d03aa1f049c841ff81d201f41dc81ff070625a20ffc273085a03a403e83b90bb607549c886fd245a168c2d981ff037603a403e83b9073a0f4c1d796a10736234cb7686570466579407c92e522de48848068423043907fe7498e851cb639ec27e8537296a4e0424686df1d2247d474741d583aa03a403e83b9073a0ebcb50839b0226195c12d92cf0d0645bc0ff926883ab03a403e83b9073a0ebc1cd811303a90d1e11e80d884e7169c03e80e92d260ee41ce83af002a0e6cb7681d52d4210b432b825b25ca49a4967916f084207fe1ac8d2683ab39d46988ab7028e195c8b7407d80fa07fc734827301d21cfc3428cab03aa179a0ffc0e904e601f43338e6880fb0d1c03e8dfb04e603a40ff86771bfe325c0eac5a1071e5a340ea984d2f861d243f141ff80fa1f0a0ead68d0d2e53442cb984d0df60f2c0ff407d84e60d1c03e81d52f8603a41c785a12e065a3406c87490daa189c2d78755075a18823aac68519611b56074838f0b425c0cb4680d90e9216bc7428b7119661b541d6c2170d2e0eb437d93cf0f591d2628e97030f7e029c36482e1325e50d413794b7098d07fe3a485e083ab0d1c13980e900fa16bc2d0838f2cb20e840ff97032d1a07543a485e10df61a5c3134749818a5bcc43941d581d216bc2d0838f2cb20e840ff85970e9219dc73b8e8903aa39fa0ffce851cea2dc473d81d5842e4f1cbb1407d868e09cc0ea80e903fe1d5403e879d2f860e3cb8187bf111216c42eb98730a8a5f5437f86dd141a5f741cb82db04da185c222d4ed200d01f6be197032776168c222964500fa1a5c3e986fb11125ae4b4381290cd60ae436d80672d560d4400c8766888b11142ab47559cb61d543b585b08eab396c3aa8e5b01d2111426841ff868e09cc07481ff0f3a165c2ab41ff868e09cc0748e5b0d0e19e465985971d21000e00181fe91a7000c888406180060182269c00309a5233e001971e9197000c8b448c580064572046c003011922fe001903083d7000c0f548bd800622f245dc003205d22de001992a9163000cc8348ad80064f12455c003315d22a6001985e914f000cc5a48a580066272450c0032d81226600198449127000ca12474780061d1a447c0033105223600195749113000c8ea488780065a02441c0033125220600194ba8113000c044487d8006556a43bc0032dd11106001844090eb000c91d48738006600a437c0032fb521ae001965c90d3000c971486580065c82193c003064d2186001971a90bb000cb91485980065caa42ac0032825214e0019708825b000c09642238006088a428c0032985))) (q (ReplayFast.packedGroup 6 0x364e79f86831d851d5690b86c88adb177c3aa43578a6a1b8c30193ef087618941ab856c80ff45bc0b5976b00fe07e4883900d02ee48826c2cd2923f5356e2d58cc29a731a241d0967e947728ec5964d37837a516269acac31d66585c75f4bb196ce08645d84d299a5251ac9038e368e7f0ee439f40878dbe021a699c32f2ff501963088064815f08040574401880264d2047c0ff29b9022e045808e902b1b9c40a4d3185d64b02437c09110dd34be073970480230bcc0084d2db1aa19f433a8d749a572ab433b8d2928d6481c9434d2996c2292410c8baa9a4f2cb410a8d1c94772ce410c8a3a9a2b5da41a74b7795ba3c6c5bb8d589a033864aa48e2699eb2e3caa48b9a9983106cb0884391e2932e63418b80996f100c65ac055086932c6a399636995f107c20e8da4995b1d1c4b14cab8a72625239cd1d1220e488439c900c994b0e6c37f97b10df9325e1e583c90fc5321e774814715a931de71385311c31103e2078e10984763fc37f4c21890a63cc2404c1f8dfa17744304c1daa021b72606c53517b7625441a4b7784322dda5bcce232a92385a5bbc179028e168c7738b7591de3c525b9c53d08a662941a74b718b563e1a5b7c4530a8a179c2eb85a10afe5f740b2802d093502663769419106a0c2c3ae809905c12db60cc8b09302d2dae2e694db07c617da58fd1890db914362868b1f139d2d665c59549172d2d0e2719716965f3d4c8c98bb8939f536c4e78842963f148422994db0b9a210ca45857c96171b843718d5e9613066c086819880eb0b9c03a4ae987360e640d3974901b12b0610286fe957b177c37d4abb8dc61b7c6b94ab79ba216d46e340a384de028c1704ab5890e122422684349567180c5da4a918d063aaa4c8c9912cdd2a06137813706a12386470834e906f5f0c04480c1046620da398d5f32f365ecc3984a47b0c24dd2519d015207645ec8bb4a2fa45a215437e4a27879648b2512c2570ccd07ae37c81ea93bf1b7c4ef4235805e00b400e8271046928861009547069d287e01685472d55287644998a49433019c1a74a17841208142be4a11942231fc33b8c80942319ec3428d74941f3294ad38e42941b0d34505c34f14076164ac949f9ab9a5762492c3c112c21b2c1f086b92f4224924fbc0d3057a27da26cd61309b127de1db839893e711442f049e3acca59da4f0cd350cf631da4efc6e10dc6356a4eec99105b5276607a82dc93ab0d441a681390711274e07a94fc89a30d04268446d8d8a11b432149d181a60edcb5649cd87060edc42889cb846e20da4e2c76b0bed2706c0c94e10df526e61e79806936f1aa424c42f9ab4a0be248ac3c71dbe569448a49afad7e05024d4c3272e31269e5848bf90342304a4d0c6a30d89267e36f89a1133d26961b386fe8d4b0f3435249a38d0219fc66049a18cea1a0467a42f985160be416d499f9eda19ec67b499b8186035c29647498e9230724ccd595274e14b24cbc55902422e524caca4b0426085c5744993842e5b124c8d4fd05b922a6b9f9849115260e2285c51d0a1603624c6d38b2d7d189e1e78626931300242424985a8a23d824c1c6830cee3b624c0d38b258d25fe3df86cc92fb00bc00e827092f35694acb82da92ef3c84aa48f0092e314f42bf42bf857e19ba105c67717b5058e0b1820a8097151c025496b879e0f344b049698aba1b724b3c53f0db9258e2c886dc92c3143c29180d892bf088c06c87bf3189256e226854f26c1255600d895492b361642a7495584de0d4402690a490270074409494b82260e6a4a4c68f00f925162f786c492874b8443e491b827e246a49fc13704e124e6051826f05bd24ae31d857c924f1b6c31c857e924b1a7c228864292431384c44491faffe621c0b084d2923b53b4242491b826600c248ac9150735245eaf083c7122b044c1ba4913878e43ca47ec8c5110d23dea76864091db4b143a348e9834213ca473cbb91bca3c943938f4091c724d41bc88e18c0a0d3246ec547110d236e087814091ab4034b8397fd28864a62265c53709951dde1d080148ebf1e9cbc64497892e19aa2c4c25b0c7d155e2d3977a8a271ddca8744d1854a16220e3c5b513ad01f603e8381038d01f6268807c85331a5c289984c80fb01f414c81c70ebe167c2ab48ab8bc261da2abc5ab2792155c3ecc697309a1bec10483d1060204a23afc75f1d2237ec03e82990b5a2dc44558e85042e071c4cb88891b3616ac2cf8e5b1cf657fc0d0848d0f2e34c4993824320ce461473a97f132191d7e14c86970df616ccc2683a11bf601f42d68b7111563a1410b8d9b0b3e39ec0d0955e8b030ccc9d544d78b6a14e44eb41c78fb213440e34273891a051c13d9130838f01f40e3868304e6167c2d58e5684e7071c03e875f0b020a6413981c700fa0cbc2d584d70aad1e762fd919a838f071c6cd44d788ea135a0e3c8ab1d0a09cc03e93b311aa167c2d58ab70b5a39ec72d932116e2068441a883d042a1d7440085ed0966071a2c4c48d0a7206849d285888ddf13b4c44427384e6134614c807d0b56167c268879d07b6155a268c29900fa167c2d58e5b0d0e19e465983db1d210fd64d69855323109ce03e88db04e61bbc45583f509a201f2393c1a12a5d134609c89350b3e16ac3418e571cb2364cc8a8d2687eb09cc37788ab1d0a366c10b807d0272167c73d81a1126a) (q (ReplayFast.packedGroup 6 0x31644f3807d06ae3d3c4d6869d071e178427484e30d920b5c26349e78a2a64247a786032b8d1d8635984a10dc61bb441e8801106a1fbc41f86eb0916279c5d089e918a2085c3b097150fe650642f682d10b6616ec2de83a9063213d436689ad1b35122ea97931b013a067424584f5073e0b542634b599dce3bdc5c582172ec6168477740998dc61bb441a87dd06a2046c33b8b590132085cb3195491e352d962d783f2964b085cb8a942f0fe526c685b865f8cbe62521f9d51107e61ed423186771f0e1b8c376883d100220cc3f3883b101e1acc33c94f7299a57244d989b11d6630bc10b97150fe650642f685b30b7616f41d48319135a51a41ab8ed087e71ed437184630dda20d41f98677109642dcae486790cbe0fdc759484b8cf236b21f9c39d0f6a1bacb3083f31ef11cf63418daa87e75c0c83c826d0b4619dc09a816f2d220fcc1cd839f10960f2416a81df045a21ca1f9c1bb0dc61bb441a87ef0fba06740d48b2500620fcc5b28eef1d7e1cf4660990900f92d96a978ee72c063aca39ec6e30dda20d43ee8eef13ce3c544f48f3d0a6a55249be860327de010c0938345868a0d0c39e4b259dee3b1cb018f348f6b16943da4ae1842e51623dac5ab0b5a118c33b867929ee533475982170f6e167c75f41278fba1b8c29a9549104e0d14093446388c6169ca7c46d7880a120a207ce1f081d15a6136835088c71ed46ce8ae10dc61b5c37688330fce20ec40788350fba19dc9438dfb1c2e4df41ab8e412c1215a4231938095c319dc33c85ab1c0d1b5e36b8d9c8f6b19dc71146d788c21b8c1ce86ed106a1f7436b86790cee25bc7118b791c2e046c29887b5321239023dac6e30dda20ec407877902de180c1a88263182e09ec14f829d0c4a039c3da4ad584f64102461c6c3242e0b8236bc6ed106a1fbc2cf85ab0cee1b5a40fc2af0faf0e7cbfa98608daf381c71b8e23118638ba1eec6770cf22b0a1cec6d7073a2fcc6908a890de220fc3d783dd1902513410c97271ad90f7636b839d15122fcc69086f1107e1ebc41e8801126224cc3758389103e343c1ee8b3d042661043eb83a105d20e9c18d83191afe5c9c3ca8d6d048635d4c6991fd0d0617b432984cf08c251a240fc6d7073a2a2469086eb07120f7459e984107420d341a7839b04de31bc46d43dd8dae0e746ba86832cd90e7636b83dd0dd60e2437186ed106a1f7440f8ad5069e0e7408d88ef0b3a2b8240fc5a5073b1bac1c486d707ba2ddc37186ed106a1f741ce8ad5069e046c47785a315c10f7637186ed107e1ebc36b881f07ba2d9459283a10746337c63e8b532ac2324266fc6eb07120d341a7839919a7014c3b34b25b0820f5c58a830f16490f7640f86d716ca0f746cb8cd319be4cfc2d38cb899bf1a0c2d38db099a71b5c3758b7698fb301c99f8b1487bb2d9440f86e30dae1bac1c4834d069e09bc08d83dd0282043c1cd83a130822e3c65c94410b422e925bbc38916ed0f7637583890dae207c5b2834f02360d3469c85a50dc61bb441f87af107a1d3c55682431b4260fc0bf91e3052e0d641ee4b65903e1b8c37688350fba1b5c5b28cd31c324e847188e430d0631f2669ce430d0616ac7054c7d8b42382a637c5a516ef2ab48f04b2d99a6510466f4b1b8b5e3e1a4f8cc650cfa31ba40fc6d7103e1bac1c485a913e21a0c2d78b2c93e33d4410c89f128b20e8458d8de2965b3b2c10c89f128b20e846d88b1b8736074c1a74a9195223c0a51dce4d0cfa390a40fc6d71c861b5c34187358b5e382a36bc6d70e6a19dc54347358cf61b5c39a881f0de220d43ee8b1b0cf231e42d58c7b0242168463e481f8e6a1b5c33d86790b5e31e239ac6d71bf22cb4378883d0e9e20d43ee875d058a28ec33b8679167635441099841024260dcc1f817f0392042c39a9515103d28ee5968df90dae1bac1c485a5048647ec1098a3a965b1b5c68f8b2d0d06169c68b4b2d8dae1bac1c48df9165a34741218b769bf31b5c33b86790b5e350a502c215194123065029533118137dea79857e9beb084c5d84cdb861e336a64ec313193936160378fee8daf361436b85a71ef136ce3418a5a9b470b7ca2582e09b43090c58891fa9b3f1a0c6d94d9d8cee19d47224b77842a47ea36bc6d71b0a169ca8346d78dae1b8c37586770dda20d43ee838916ee36142d28d9d0b3a169c33c90fc9b3b0d341a785a704de046c2ce8141021e0e6c1d095c911de2e84c208ade9b0b19dc36b86eb0712090c6c24d9ba8d211843294d39a7ca096c1cc4b778dc61bb441a87dd16c22aac5bb85a51c2e4e842ce8e2e96ef2aac37186eb0dda20f43a78389048634a48fe8c17069a0d3c08d95d51bf61924720907311b309ec8f146d7ac8a16a42d786770dd6366c2d68389069e1b8c37686d7106a1f7408d85a32b9223bc6e88f3511b22b7a36bd0790dd60e24b81966104da28641a78131023616a437186ed107a20043a788330f1a20ec40788350fba2ddc2a388870b4641cc6ce88ef0aaa3cd456f8c511e7a1b4c36b98c304f6592c69c835c9b3b16a41a78ad118763bdc780821904f607648f14b77869e04c408d8169228e58d4aa48b769b3719dc37583890dc61bb441a87dd0b5a385c1a7811b11de168c7174d379a6e638a63ecc7b11de31f26cbcbb715e24cfc6f14cb999722eda4c6c98d028136566f186831b61) (ReplayFast.packedGroup 6 0xd4413181c50cfa27f450086e30dda20d43ee85350a62490420c86191d12209c1a1870b10363d6c37186ed1076203c3bc99091eae2b54b259319087e0bac34843219eb63bec37186ed106a1f74aa481c58cba3c7204fc6e30dda20fc3d788350eba085ca9983df246a0e841d4839b033a0714a98811b007a0d44131809f0d660c6c4f8409f89420b14070809f0e561e2c39186ed107a200441d8779064217b44fd926f00be016c14f448b95021b8c37688350fde1f745db8b8f175e19f45e0865d173633d42d0937d02362e94208848b06a1132e2d5800086af026400086e31c860d5c6c685ab1c321bb441a84230b4238c2211c7dd09950d5e1ce80990002390c71d86e315021bb441a87dd0fde16ac33e8e4d06ae046c21183508967186441344238cba16847138c771c6210442454357873a2a0432e8d00800302640938357073a000465c8a911f0e108c2568ecb0966046c1a882630132049c1ab86e30dda20d41ce800119722a447c384231da612b4765859d1d8614dc259811f024a30cc4dd89bf137a1acc41d880f0ef21ed475b8531083256d430c9909104e3b641a18ad52632592c384843f061a206434844b38dc61bb441a87dd01320e74aa483491d6d12b637186ed107a200439644238132049c1ab86e30dda20d465c87990d06108c7a8859d1e7e12b4c888de2895b026409383570dc61bb441a839d000232e454887dd0d06108c7a8859d1e7e23bc08d83511a720264341839d024e3e1c1ab86e30dda20d40008cb91522108c7a88c652fd21f743da8f230a62584425784433212147c9dc8f6088471a0c37186ed107a200441a875d042e17b491a945909660e846f1961d2a610d160c280cf8a8a033a000ccb90b4a04e437186ed107e1ebc41d880f0ef220d4405816f1f0e0d147658ed31866085c1ef9235061a0c641d083ab0f2a167c76c835130a217ec56a827b04c61edcb25861b053e136c2328000868b3e1c37186ed107e1ebc41a875d0d063d44632821707be48d418583a107461e546f1859f1ec20d441cd914b04f634e40ce9531096612b437e925f0d7a498a093c5af0b520e7409385650132197c37186ed106a20cc3c68799058a05bc1a28f870b7a108c6d845bd8b5a3aac4df8ed30b46364cb0395b52d225f0c2de4345873a049c2b286e30cbe1bb4419878d106a1e64162809902de1a0c1a28de308470d041d198e3263a23fcadf875f1f590d162d68a911f0e5fa42d18d932c0e106cb4897c30b7a110a093c7350dc61bb441a87dd037602641ce816f109626f47698eb7137614d49be8423083218640938345104d212e37186ed106a1f7439a809910961a0c791937d095e02742d18d9290973c74c178f508e6b02642d68a9086af02641ab8e0a8cbf026439a809906af1a0c7214099813257741ab80990cbe212c48185a70cee279a481c84b06ae026432f89030b4e0b1437186ed107e1ebc41e8801106a1d7425086770cea44148eb88c11426085cb8a8b2f07b20f7c07683a1075249bc1cd8723033a257e9019531024a027a481c357013216ac88040998cbe0d5c04c86e30dda20f440096450b4e19dc33d95cd0e5a339204cc3570b4e02641ab865f0b5e16ac37186ed107a200441a87990b42240c33b895f0e5a375cc888f348e5b085c396971492bf19dc5d08b4f0a6e26c2481c6e30dda20d43cc8677171636e4c888eee81330e7404c83570b562a0432ed7032f86289c48194b70f7e109c26299090cba0b72482c53717b5197e32f8a0e909716bc1ab465f9b3a02641ab85af10961b8c37688350fba1e642d0867712de2d847178537087210444818d8b0682068432f839492071684be18a272d1a4e2406c850b014e131a425c5ab0cee385a3dac6e30dda20fc3d785cd29b60e841eb92350616083446887b50bed0d5e7c38099073a0d5c1a4c5cd0692031c11487b58a3e1ed21a4c5cd069261da3dad7f92d2a536c2e68239293a605450b4761adb215f232ec2af0cb7185c4344357aa220d5ca7c9321107a200433b867916fa2c9476343579f0e0e7404c85ad29f24c8441d880f106a1bac33c95c90b4619dc4da8c2f1d7e14dc4d8835715025984136812d2f86289cb46961f005a23742dd85f91da2194cb258689011916f6b4685bb92c2257a2c3d64b2c4a632a231c8af0f7e5eac06c43f38b4e544204cc0990b4e0fcc04c87b508c63e1c37186ed106a1e642ce95c90b0e19dc33c94cd06ae644475f45878b3a1b8c37688350fba161c0ce839b0742533433c92350cee06f4aa48eb28b0f1b8c376883b101e20d43f786790cee3afc7598c2f0a72548c2c3865b0cba16ccb2589ad13090fce2d4809886af19dc42540998f6a118c1f98b650942026437186ed107a200441987e71076203c33b86750cf6278caee95cd19b233944828903042e5c543f994190bda16cc2dd85bd075203b44d6946906ae33b204cc0990ec1279e33a91d7220a2b846f247618dc61bb441e8801106a19dc3b089e71b8e2e5c5708f1a93cf14d44d88b4f1bae5c542d08ab693631b8c4d847619b72598c5708b8a81331b8c376883d1002026433b867523ae441479282172ec616847a04099ae061b8c376883d1002026433b8b590dc619dc376883d100216843b08b97164a3c6a3b0c6e304c619dc37688330fce20ec4078779106a1f749be84110ec2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc7c32b801507a61bac01048f987025a9a46fcaf10d062b1a425d67b08651f1e9f193e507d500563e387230029206e972900d138e11a4829930c8edf05cc03f4015802a1f1c3b7807d11be5d3c4258411069a1bc441a87dd0cee206a46fc07d1096015c216843307fa12fc347484ba01a4b944e3846912424c32412c02d003a050240dc35102365dac2ac963522dd206623494b32619200e1a895d300aa236a3ffc11b18391fde27d91bf1482291420d8a428fab541414b87c9a4b2119492e478b8186034c1204789870603da3b7d78500291c76b8188ca87d34d3c5b6878b07d10c7e1c192ba800b039c173831f0f121c743b780048f8f0e0c00a978525751ed60a6807c81f3115c8a2408186a6011c9b1808101f20fc23d3d4ed26b662223c5c1993246413207bc0f72b751dfe21684c505b900de01b8035204919867f1900f0cc2400a3bdc45d22891d7e7ea8fda8e9b015402b8352807700ec845473787c21c0239ac3772e06182a26cc6db09b11cc695a8ff108d24a9a395c6fb0dfa0f0c395472d927a615c1a9472b89da22d2391c93d30ae0d42384c0fb01091b4634786918b56149a32fc60f0c22171648d834e802b00541c085c50cea3a7a32ec1471af1171633a85c48bd35d942e7d7770dfd07b60f692a48b8b0e045808bc51e663c4c09087910fca1d442e783770b89173e7898b01178a04848728c73127a36122e2cd8318e6051c037817a87e759340be401587e60e0c47d934f002a4d0c07c8353026e0202267cbbb1bce35e451a8f4287e754fc1c181ff06ae4acc1f98e8d176628246ef8f5f262e229451091b50b42068479d43f387e613fc03e435796860d5a1f9d34f03fe3a7c6c18f331e2637cc29a86e906823dac2fe8824874b4af47f7928124aa420c17980e72f9a237a1abd91b272a0fc21a3d7990c89067e7758dbf13563bca0bcc4ed0b421782010ca3b033e0e0401085ab2e2500861f98381068e0ddc1ab8a310042133c7ae402187023c441f9838115fe2f0c10a8121068e0ddc1ab83a5028660940bc90c90ea20f8c40280210dfd0e965e180cf1e96645c6f8939126e254d48c4947a868f0e0451883af068e16941a383f306ae0e0451883a5114a0f0ca4a834e8a1b03fc29643a59ee616ac7708f5d09fa14f45e187310b3e590c2bc8df12fe23d2c4cc81a123650d1e1ab83f307022bfc51883a50a1a5d3cba88aa9310e224c2de83712892173c2bc8009060a172c1a398328b7b0d341a78053269914361f9838114620d5c26783a48a0b114c2bd834d069e1524ac944cf90861734a6d850d2b120f0c2fb854902ca12b6b21885c874b0e0451883af0749122e31c8370874b0fcc1c08f1106ae360425683a486af0fcc1c08aff1e6228c41d78d8117860d5c78885a507e60e0457f8bc31e6228c41d78d8106ae3c442458f7286af051c090879113ca1f942d9875102f208541ab8f5c89970bf435843a597862bfc5188731114a37c41d083c114420e947a585d72faa5494bee44ad9b022f0c57f8a310e6222946f883a1078628841d28b6f1e95122e57f8bc31eba085479885ab0b3e3b847a597e7207a585a235c3a111f2592a1abd39106ae1bfa1f9d53f14290ea66a98c3d04f63c220cfca3b073a067a00ac38304762db400a439daa7e0e0cb5341ed9fde1194955419f94760e045e1839d06ee36046388e9d15fe3dcc0cf8f1103da16947ae41ed80de13fc10a85ed0ffe1d343e4817d2baa11ac0a3811b08225114798419f80de067c77081ed0b4e3d720cfc4f9033d0e761d485a507522f0c57f8f11024243941ce97ff021e46d4a908df1034216747a5439d87522bfc6c0839d1e623454b4d43a99d3a2f0c57f8f731eba13fc10a92b3064247ea1cecf1117862bfc2e694db27220d5e1d08df10b3a0e947a54321a6ca4e520f6c4ff042a01bc09085ed2c9a05fa0e2c5272565067e20d812108d61f1c2ac40ed977206847a040e196c2068471740998dbe1b84712400180020264b9380011422000404c8d6d1a42027c59e80e11aea16ac6a984a1058a085c49889330de21fcc41a883d107e0e843ae87dd10021ebc2f685e907be133c0fa82e901da49bc39b87230faa1fdc4af819d0736343c33e81a10a0a49042e240e1800202646a2409f81320004b3680012e4a026604f85a70131027e0008a11058a027c04c84a100021bc441a883d107e19dc3ae88010f5e347c494892d1ad635442d78b3b042e5c542f683df07b2133c07683a105d207d4401872312be06741cd85a11a1a06846b1409f8b560266000803d8cee19e46a1400180020fcc371809f0dda20fc3d780010132067c01e8bb719de3d4410b944d18c900f601e868513f2339c5708c90807b1b8c376883f0f5e20f440088350eba1a144fc86831216339c10b83df246a0ba41d083ab07360674a98920313f617b401e80e12041067e0009644813f283c000c0010b4e027a093c095012256b204fc001024e0b1404c839d02de0d5c04f85ab038a1b8c376883f0f5e20cc3c688350fba1e642568efb1bb60d041d198e3263a23fc1af83d903da067c7d681bd0efe55243bd41c58dc61bb4419878d106a1e645db8b8f16a60d041d198e3263a23fc368835f03da04247d687a7029d027e1ab80990002049c1ce84cb09162a04b81809f1ea23bec62e867d1eb60c8408d8125023e) (ReplayFast.packedGroup 6 0x59bc181973e8657020403f803b0cce5d3c00a873f08da0d341a8877f2ba60cac08783ef1fa605041cb804d24620e923bfd84922f25b92236c01500fe5d3c04086670e7e00ecb6f83fd0d9a020403f87e30102005403f803b0cce5b7c4d843fd80fe00ec0408015066601f4b8381f70d1e1dfc1fe96a52bc611b23bfc68f26ae4b943f584c70d8a604c05641f7864a014649989c68077020403f866703ee00ec028834d06a2574c3d2828183960af42ce878a80a300ec0fb808100fe199cba782c105020f9c3bf822100fa0e9491880f1016602b42d384c3003a01449b280f88eff0a34144863301a61e2c03e83b70b4e22a2195c32b07c20af41cc473fa886558c1f742218442444c7e88297247108869288221245500ee01d8281070a07dc00a865300fa1dfc1f78875085a1b24262869f02061cfa43ac01510734514414c62f0d91200e85487f68eff0a041c286530efe005211ac055046a10ca3f1c4bf26f60d421dacc0d0dd900ee03f974f0102199c00a86c307de558c1408705070a1cd40fb83d30ca618743f183511006574c4fb83b5126608d48bc83970a1648c401d8ca90d0632ca3f1c08103ee24cc140838500fe5d3c03e81f70102199c16086530c3a005436183ef2ac61c141e98351046a45e401d820f80aa10ca01dc6c32462240c35e803b0f920e940378fb910ea083c41c43a584162f62140c07f069907de040807f0cce0054b3796e503ee03c41a683e3074a54e418183510736043c14043a5876e17d43f141f7802a01fc04086672dbe0ee445c407f8102615c00a807f074a20a41f381f70d9924b6af1894883ef02041d2807f03ee24b44d8c93312df271c03e4933846a52ca496c3b70bea12fcb174829874a4aea0fbc3a500fe020400a832f309209b413781f6874b0e041d286528383181c14b81c08c0f43440b99132874b005430383a50d920204414862f11ea616411a854f0b42248603e88a9885a4512303c07f0c0e0f8c04080150d7a03fc125487580de49847f38fe3201e0c5c7fe4607802a020403f8381074a0fac0fd83b70c0e1b22414c3a500fe020400a826d04de0e0432981f72a7218bc321d4b707cb451403e41f78bea464407f83b726ca1e2c16e852903ee0b0cb778828876f17d49a243a580fe020400a833307ca1afc125d3390e0101fe00a824b00fe1b3400a80811152248439a824b00fe0fbca03870521520edc43a90530c86271c02b8643074a271a43ac9210e6a092c43a4831a20e49f4910900d213249a494c8251038600dc4184875ac8200521dbc3ef309209b4137973f061213941db96dd12be0b721dbc3d3076e214428580f512dd1f8e261962e830319dc526407f8496020449088a92ea201fc0c08015065e092c04087e30d8a560434786428fc70054490877f87c21e520c0c92107c2005419788a9066660ac12580812ea21b040c0877f0bde1c023bfd0530d820f84199832f0efe271c321807f80fe050c854477f897e493c380424b925a0fbc1dc824a80e300dc18882e700e10c46bc392948497005449683ef010222a449083850e6a501c38290a90e3a4dcc1e9824b0032007402b804f0ca601f430e803b228a4d5c22b84c701aa06c43fb403b8d661af4a5989030f9200ec7e38fe71f4e3f8c807900303ca0c42125c015010222a449083850e6a24b41f794070e0a42a438e884b04961dfc364958110e91dfe425893300fa02b405a91450c5e1602125c015010222a449083850e6a24b41f794070e0a42a438e8643002a0204490838512be1af44548735125a0fbca03870521521c7442593730d660f4c1388235049652cc48187c900763f1c7f38f831fc619848dc8f928e3b0fbc136826f0ca61dfc1da83ef076e09bc13689b12a721a7c31488f50fc61c74992810305aa0e7a4d8c3ef076e0f4c4af850b12df43d421687f68eff01f4b6e877f05ba257c8a2862f2a71257e26194ea925b0204490838511525d4400a832f07c250a419586bf0d86607c1cc895f0032007402b81690ca601f485491450c56115c49686dc92bf24cc85497770e0124ce425807d04e261648a2988926b224b606a8533036213ec5288a450b862922490c34f11530054040834b2162283243ad1450c872ae433d8a7087d3206c03e40818706020495d43b3a1ae22a21d2c4bf29d1060636089210c8503de25b970c81030e0c0c080f701010dce4998fdc864b12fc216418187060d341c1834f00a60054a9f818107060fac1f88237064a0dcc42581d72daa0e94612867b17990e961c1816f07a64ac4b6a86b30d7a0e9201dd50505ce01c401a803a86e704bc029838307e208dc1f590d704da21d430286530d3e183c3d38644864b09549f283052d9e0ecc1618631064a09c20c0c383069e0054197838306e606041f444dd80a652a21b9c015065e24b4699838303320f941b984dd13c124b600a86c3065e014c425892c926749642349264895712ac5c0492d87064ac2481c4b7298d1f263e48fdc90eb435c197882d10ea0c9616e89dd098654e2038c0e7052e0c949fc8070802b240c39180148f130e1432b402187061e240404015802a0f4c481892d2e9e199c485900d2576008446a8a6917e6312403f81750ede58f2498c055135d24b600a89031216403495d83770696441c3b78afd0cfa2bc2494c76f220d242e1c086569207)) (q (ReplayFast.packedGroup 6 0xb4219407f87060e1403f81750642072e32b872c82eb0ddc03f93fb07061e2c1f1838509ee199c3e08221045e1cd400a85a1039601f418f877f0d9a075c15d8765246215e45e88bd917be14cc2e1407f870a0e0c27b83770cce1f0411083ef28b601fc32b807d25ca4884806916f02ea0ffa03fc3ef28b60e141c184f706ee199c3e08221045e1cd400a83d309fe1b1c366830922f2142c100807e89ff194c03e883909f3147404444f78b5608ba1acc35909ee13fc61a435998be13e4616422f86a208bc1c1837727f60f8c40c866726f61f0411087eb2586455492c835910eb2f9c3418bf0903308bc1c1936510820ddc9fd813f1222005429e8735070a231c32980b10e5908be1f7945b07060ddc1e9822f0cce4dec3e082211032013405a82c50fd61e968aa8ff924b24a2c3d2920a90330e0c110937b28b60f4c3f587e3a2aa3fe492c928b24164de43d2d23f05ce05d469743538442194c3f5861d22aa3fe492c928b24164de40ba8004845f04fc48880150a7a1cd41c288870ca608bc293807d0ac20ff2117c3ef28b614f436386f90af101fe806916f244242648e88175120d005603f8015045e04d449e422f8f4a01fc00a835326860fc411795768f4b01fc1c1872280ff0e0403f4763a2ce55b47d3407f802a054403f44c1a06a623482f446dacaa62221cec5af0a4d01fe00a85af002a16a403f85270e5a195c03fc07f002a05462d685af085901fe0a8846d07660e7403f446d88da05460a8834f02a201fc00a85a30b5a04c409d81d921620eb64be82710a9e4d620a8c07f002a168c2d683850ca6054403e91450c5618bc36e94ed2a7225620a8c0150b5e16a436186bd070a01fc2d184c12c8a09b413783ad02a257941f785292322035c16182dc82a316a42d796dd2d6605421d6c5a907591cae1f1879489830fd4329407f869a01fc236c7350ec501fe1a88381002a0774b7286530b52168c1fa9644802b00549d9872300fd08c6382811880ff1e9400a807f0e5611b42d592e12cfa5cfcc24832f09ca130416e97f304611f0639f878b05111e9600a87c100fd09e613c8fa880ff01fc39a846d0e561d8eb2083e88b131a542c4917c8e5701fc3d28735070a005439580570ca616ac2ad97750ec51cae03f83850ca601fc3d2834b002a16942b1846d0db61caa3d8c4fb14a11cae3ca869d0e56501c32241cb87de072c1cd47a5802a1f043d2801500fe0d441c2855d2bae194a3d2c07f070a005439a86530f6224443d285628f134b3cc1887708da34b944e38819201911b603e801500fe11b43c487e300ae16942d5942d0da11f8e00a846d0f8315841a8446d80fa00542d5846c8f63150448d835088db01fc1c280150b4a149c23647a5827e32b2396c3fd00f901fe00a93b30e5a01fa3b7c65307d10ece1d990b086730ce41e083ec8d235c0c19d407f80fe0d32339c07d0a4e6302236c65707fb4b94806846926190e764be839d125a1b121ced4b312dd01fe03f8015069e04fc138855d26b107de37b96a680ff0d3400a85a504da00549d9807f065e42c4c1c81fb0f164d9412087cb01fe0b74a4786c880ff01fc00a865107d25a94368807c80ff09bc1368015276601fc0fb90d7216260e42c883b30b4a07ec12080ff043f23d436441f783ee087c00a42e99f6226720fbc0150b4a07dc37b824f8cae1cc403e41f78d22005203fc26f04da0054197807f0b4a07da10fc561069d07de00a85ab069e149c03e868f02661e9a03fc32f00fd03de7fc8f8309624012010c0210e45005600a87230042005600a821f01ee5cf407b824f002a087c19786970d8a07dc03e40f7849e005410f82e9073a0ff41c280f685d3087c00a8697049e005410f82e90cce0d341ce83ef070a1b24183835122f25b941dc9384873b093c00a821f05d2199c1a68385065e0f8418396f906a20e6cc00948285d3087c00a82e9073a0e141f380f78d2e1b2407f85f501ed0e761a782e9049e087c00a839d07fb0fac0fd83b72b510e761978a0285d3087c00a8697049e005410f82e9070a0e743d883ee873b093c10f82e9070a0f8418fc7950ca50c1e8be865285d342c4505424f863e005410f987b2a7e0e0c174823704760d3c029812f049e03de329869501ee591a127c32f049d0ba61c1889f21620fc4029812f049f1afc3b3808081ef03dc364421f87a60c1cba7839d0cce0e04485900d11aa492401c83fd244223e41f183e7259e4a64174824f24fa096c934821f06b21f048b7421f843e2f945fb8be917d6107c29843ff94ba107c53243fd873a0e044858307201a199cba788d507fe0d4c1fe83a487ff046cbb4916f02ea297c52e989114d90ff6494900c86571c144a54307921623e41c1832b07ce0d2c1bb801500fa403494c91070ede0e9414b926920e6096c878860d060e1e2c33985a726ae10b44e343a594d619f4532432b9216005447c837707060d2c03e900d2442441c3b783250386426402793c1065619c430694b710350cae9ab83ff138d0c9652782818cfa2922040c66d0cde025c0f1407f8dee195a028c27b1465005603f8081002a00ee49e8350802b020403f8667002a00ec1958051069a0d443d296ef0efe0a02028c03b002a0ff4366807d064a00ec00a808100fe199c1d2805087fb0054040807f2e9e199c01d83a507fa0a34ab18794874b) (q (ReplayFast.packedGroup 6 0x1f2cbd096d5006901fe9fd834e806b033cc7792b10e91001600285af000a16a401a8385002a00142d6831100e3195c0594035800a054400285ad006a11e41c28657006a194c41483e4806b00142d480050e6a0e141bb8015006a57941f794b1249e4f9c2be9489005600643f1807d0ca6271a01ac527006a01c439a94ed2c8256e2038c96f006b0f8c01a8527000a0e1400a86530d7a591c038863330da18ac07a807f06964b1c0ef992121ea591203fc0050b5a0e141c1962f06ee0f4c1a8949506a501c6293964707c600141c18377002a01c41a593e50c8a42f49f396ed182a077a038c00506a245e41709644806b00541bb8383000a137c7ef85a309324cec01696aa800b001403f80e7097612fc03883e107ce0ddc11a82c5065a5474c11930d24424b3c806909924d24c1407181e700b600d417898ea846b039c03f823500ae16ac425423580fe039c1c1823506a10c4639a8118846b16ac11a421fa1521ec2073c0710e5a01c44b784e1000a040439a801501125d1203fc071000a0054073834b00fe10b4b3e80570a7a1694197852707fe01f2073c0e706a10466199808881cf01fc2b0842c80ff01c43968071000a0f8400a810112de536ca584071800a0f841c286530f2a195a030d35d3149002e09f88c6800b01840028071001601fc1c180150b5601f418f83212ae60ff2030c00507c601c4005807f0e6a0e0c1bb80150aca6364366878b26ca147425b90f10eca5d0c030900d25324b3c9349305262245bc8e880e709aa20aa002c00507dd017e85598e0800b0ddc03f93e500e2002c1a583d30b56017c00c802d30b210cc162807d201a4a64883926924420ff44e3829702ee539c30e800480bf0e0c00a807f06960ddc9f280710aca50c4854900d2532441c934922122de50ac0f2805e80e30e1432b86530e560e1432b83830ca600541f780710d92087c31786f90a9250c42be4071870a195c005873509f20052019c68f295a0ff2005c00b00660c7c00a405fa7ee5b9a019c00b0b4a10b4019807d07fa01fc4e9837707060d2c00a800b07de4f94019873500e20c5c136805f07a6167408c96ed0b4a10b48839221201a05dc3fb4119aef6619c29580f50622152408c969303690c462d283d32d260c4202fc05f30910c5e1c1800b07de01fcc2c94312aba01c41bb93e5069616941e9859d06224dd44e88620862310b4b75880280e300cc03f801500161694216837707de1cd41c1807104da09bc03e83fd05e617bc18894312db200b4a7393e70db90c469a9857d2c3e539a179c60d0fc501c6019807f002a002c1bb83ef27ca0e0cc2c897d286201c207bcdb314c901c6c33912308b212e202fc5250a22264442896dc8067002c00a838509ee195a005c07f06960e0c1bb800b00661e9402f936510821e2c05986b3309201c202fc7a5006601fc1a5837707a6017c83980b324424034883929924d21acc0bb97ce80bf0e0c3d28033001601fc1a583770166017c34e973e8167149c23c405faaba616421683d307de4f949b9943121521fdc10081b1071620c2019c00b070600cc3c59365108201fc02f834b0e6a0e0c1c28377002a194c32b86b300e209b413795390c521f8a038c42d21e20f8c1e9985912fa02cca44849b01ee01f41b98071052e0c4202fc0150a7a0e14329821f0cad00ce005807f06961cd41c1838506ee00541e986530cae1acc1f793e5006610b418b82c504da09bc38e87e3215216c4314862b27ce5bb4364858d182a493c8df808b01b61fac22187c90faa017c8078fb71fce3ff47e382f309b65b8218bc42d27ca61644be9431215255743fb820103661514c92959f2d5500ce03f8735006609a6bba89428067005429e837700fe0e1432b83ef27ca194c005834b070615941e9859f2296253c47a862b0d9258bc25180190066013c137943103664dcc4b8924f00fa036c0df826909b201bc5248683148509a61348447062e3f647ed8f7b0ebe12aa18bc589020a0c5c0b893f4862f3efc7e18fc51f960c5c7de45899f463e7c7d28fab062e3e7226ccb130d062c32251c6570a7a194c47a86c926b20fbc138895f05ba0ee4b6e41bfa03e3dd42329045204a1f040df90b480170e0c3d2800b26ca21043e28479885a1cb207bcfdd01ee3e4c23c8b311506048469d40718ec60dcc251807113de05cc3978be6894703dc23c8be680171e9403f8377002a1f14216800b20e649a48069299203a4b92005c60d0dba162426c85270ade002c98292e50bca4c341fe84a31cb11f161c287c500291f8e96388dd00611f1632986572c8e183493598aa82570414095472f8e5e215c87544479f1640947c48f971f1e3e4426d84470f8a440a3e0d0c308ca43123d2c07f002a0d2c27fc4ff0eff32c4a2244ffacfa511206fc0df27e90ffe2b1942d0d1d02d6306894e80ff01fc2d380b4863f0f8ca6d40b586a20e141ff865700fe0e0c1bb8015063e199c21680b5047a4fec03e83fd2692619429540b5885a195c1e983ef0e7e516c05a43ff80fe169c1ff835089ef5a5432943ff87fe01fc27b97e507dd13de1ff831f085a0e0c333837707a60f8ca2d9563016b3f4c3f580b487ff00541c286532d2a01fa05ac7e30f4a013416280b4863f169403fc07f06a108be25f86cd300a1b220ebc6770cea319a03fc38300fe015427b814102eb) (ReplayFast.packedGroup 6 0x1fbc3d785a109f20dcc398874d0ebe1e9659d879d9ac61d8e4d58d588ebf0e8c98e945907ae085c1658b228e9b32343408de48e93175c0678ac130ed1cc67a9868119c91cbe1d18d6a8e57375c5a797151b151c7629e8133027e091234fcc7f0d0235da348c9df0cfa348c7198e491c521a3e1a085390f390a6634b82990df519ce2fd84f68bcb17ecc4a43738cfa1a141b98c9328b2320a2eac6df0dc635cc36f86e30cfa35ea2e5ce450cfe381a2c4c6a70c1a210c97b437389a6085c1b941f784262c82058c0b103ed13e627c86810d0a391227ccca70cfa328a27bc537233d13c610c80cc89df53c4ba5425f8fae097c272d5d309be6182008cfc723e6488c8f4920f2416465c232801088872ac42218b6889bf034c15e97f4898306847a2449b847e17da167d05509350036397800d02e6243213ccaf51e0e3d0c6f38bbb2e66391a113cb551b7e048455041198982443c1678226807f046467e867d19e500e601f906500723e0a02fc05f04f23e52234d20b243211a47e344dbab02414c36244d9904a083a1b9c6850cfa33a21abc03506e60d5a058c0b10cfa29da269c67d0d0a2c9a267d4ed26b658ca25fcaab0d062a92255c1d3073508f621b823c8947077416f4229a2e608a223cc4790d061a1465d449ba10a4b3496598711fe5122e33e86831dc5111ebeb82da883b10742238f0688f3333c3438ea688ab227444844478836107c76b441d883a107c7574443842a084c71f44378cfe19f476b442f959219fc3418af287ff5bb4a4b839a87db2bfc33c8aca87d7117c24143bd8d5259aa1ddc4cf1e0d0ece2eb97d5118a5f7433186dc86e71a0433e8a77191a333c66e8ce5322e2c8a01ac03501610d5e53d8b27192633546748353b22e3382190c3211ee50cb67898d83178a3d3451a8df2864319dc7b5431f8082410a18bc44d080626243204311b0de4cec240424f9e0a23bc7a0423d9dc61a0c7b5423b924e1f8a117c52d156908ae11586810cfe19f465f422b845633c43438ed484571a0c3428cc483ef02c453d41e7978a3c4c7a68df31602645c7af41198d021a147b540b18d021a1457940358d021a145dc8f531bca3c14c8b8f4080436064a7f8482800b00840024015a9da15ea002c0152ea200d400280b1085e566200ac035000a005408c80b121ae20da0acc34d04da286208cc0b1002a1a4401a8005106d02c600281f6806b00d4002801501625d44554811911f61694bff85bd0a9215ec174912e823300540588035000a056411d822b0b4a04620acc0b1006a001400a83ed077a16940a5811995525d44ba797ff135e16f401283712b46249c08c85cb064d02c601a8005002a079c058815907e208f404440b18162079e01a80050dee079c2d387c70cae08bc92685a5085a649a117c005002a00d437b824f0cae169c19685a5085a08ba179c5a51419093e01a8005002a16943488859141908be03e87310a5613944214035800a1bdc01a41cb952a08545a340e797da2c145f78be914aa645c5f040718c5e1bea01ac035000a0054073974f2ea22aa40e5826d00e2435c1d985ab049e194a038c0e72e9e072c1368035002a2aa4ba8800500e252dc1178893049e3e842de912e845f0244117424facf22284174891e846b23cc179422f812e02f40659745098d072eacc80e6823351f49e98a0c81cf00d408c81cb02b20054073822f000a0fc411a84370112147407884c6846b005401a8119000a072c1f58159049e26b20e5c0b10233001408c834e82b30254048970305ba0cea08cc0e700e200140f38053282e0d5c0e540e780e200d40028015046a056408c83f107d6039c127c6f90b02307a08cc071046a056408c801482b300141a78071046a056432a988112dd08d600b8029017a032cb8197d12e8a195c21987b482b30054038800502b20d3c1a680530f8e08d4015988704b2038c32086bf0d3e22da0acc015000a0d341a78053046a096412a8158846b224c443812f314901c62d58035800a1bdc00a807115525d44ba780350a4e001411a94ed049e0c447d09687135e16f49a94311802a001401a852700e25d3cba88aa9046a093c9a782e9935e16f4245424fa9da14f40999359115a405c04a80972f1e195c05a94f307fa0ba211ac0350ce501c600286f700e102ce29387eb06b24b7a038c071000a0d3c01a80b3027e04cc11a8005069a093c188826d29da405a188d5f512fa1162127c035046a1954120c527129108d6002834f000a005401a8527027e04cc463978f049d079e002834c816702cc038c03500e1054637c946512e102ce002834f026604fc9d980350a4e001400a834d0cae02cc4639073249a01f41ac930c816702f4063824107e100d600286f7006a0cbcacc80b281cf0d3c9fd857c81c71d1c32240b3806a02c61998015065e1a440444035800a00541f5803501665d3cba88aa927a6056c1dd80b111a25db2059c00507e200d411b801501665f4404440b387e208dc1f581fb002a5c0c4e6834f069a4fec05980e308aa13bc32986ca81c715f485e84f10baa49aca9c8a46816752c4927857c806b00141f583f103f6090405e83af006902c61b8825509a6224c7d994ed26c256e201ac00507d60fc40fd8241017a005403f80350e9a0d3c9bd853d0266221c0584035802a00141f583f103f61e2c03f93651082)))) (q (q (ReplayFast.packedGroup 6 0x14544f28a0319f51fa63f48f431bce06845dd4a0393be1bb441a87dd14061a1451ac6771659280e3e389e293cb1a5c36483e130991e2e2d8813f12b20d2c48880050e6a544434b81e30cd619b42b095ef057600bc24c987529a649aa182c041141225641a5987b0456168418244d1a4d24924b83829329a64a62182c5ab06ad001e003828f060a13421f3c3e70f160a3c7e9495992b20dcc2d089e492b325641158a032ce928ce7aa8bbb042e391a501ca03000125664ac822a941327dc2d3859d141128c633f8abe9443309c33f8c3e937b0004af4404180820d3a1b9c373007d23a64748d689347268c340867f18f232240438c988f6326f45ee868718691d363a68c1a89a731c433b8c68808301041c1885f00820e0c26987b11407280c50cc6970b192856146825b04ba5b32509cc0f0d06305a38ad715042e16cc38a83d8941731643418c2c94071074a674a019ae23d64ae18dde8f630104269859d007e08ac1c187b090971e34c6544d380820e0c269884b13fb25644f2c9bb10bd27462fd81c693771a5c3fb86530a2a1b24b7993fd132f178437d47f78d2e5cf436296f327fa0404ab387f692b30a6442f484b80820e0c269884b10bf000467d484b8b4e0a6240acc5718c231342da874c8fdb0e8c40a469f8d3e37c23a6cc5718822c645fb98fd18151a7e7a580ad1edd134e01f89df00820e0c3a684f905971bb441a883f0d3e1e643d782cb0d0a134cc718c8285970b2c6bb474d89f21bb441a87990d3e19f43a6868131c631fa196cf4d065a57e47af4765800233e2172c5a710b1037e77a8d571e1a31046e080ad8342570a020c34f05ca02b41a880410b420e2406f951087c70f9c1f1878b0d921d9438047378cee2f0a06fc59d0d2e037c2c694ce81bf55f4abf83c109a1010617280ad07120d442cf800507a661644be864f02d245bc88385a1020a5574baf9099129a4b940208191244205c40f281c301bd13463c583ee85cb024c00b8091017a031c14888e5047e50041c48f8d10be216a056c34f06a20e24839800513a227f439b985912fa05a42a784d11376282428a8a0b10960b944ac80ad0fd925664cb8ad88fdb10e433b87db1bce1fb44ac49979dfe37046ab8eed11ae2e4a172c2e515c9212e7ae89e515fd13462d3829909a219dcba584d08e6f0e2400289df30b225f42a789bb1412145450586ed106a1f744cb80ad882202b4c3f84c724e21a8c2748736815b5234027884b0159265e4cb843913c5265e5018a0126fa265a505c515299e101425d88470905282614c951094073bc433b8eee94032b6c9be8acc93fb27444fb835693df1f744f787ef0fba4e840cfc19f1df927de2d3822a85cb3bd462b8d691e8e3c645d4827b028e0b9242cc859198e19fc67e49ef9e2e3bcc3c88ba693a327444f3c5ab2a2127966f88f311b022f0c46b8f4a93c33b1c78d8f511e6a375c4f08baa81ab06d4bf880d301aa0f0c36a49e1834214e499649d18b560a641a8834f071216ac00289bb30b225f432789cd0092015c4a649cd83c6218a4dfc3e326a21bfa4dec6810cfe2f3a4ddd5ef2af926de18d9418936b210c2e68df6835b0f2c0d644078c1a1a9c36e8645080e153a46ac6a72f72494c37e82ad11a926c63989122933b34a45558e2f16c2362c9d48e1693232d9c71999171c7926266bb8af3028e3c92397c72f1bad25c615987d68e2f285433b92128db31c5c36c4803904a621c40149239246391a3cfc67d0f3d231e7a18f27118e16d47aa495f977e3cb47a389ab1eb125665dd8f431e4e26ac7aa494b9e0e252633b8f1092872e4caa48b9e92673bb477a89ab1dfd24b66e095491b991e7e7b88f331be63c4c7b58d83125a14d43cf492d978a37cc8158d83313e3d32463ce4712460eea0b1c0d90ada0f3c0b147459c9e2f0c6f88f4b1e225ccc57f441d918e1d1441c4249883a092241cc69710726132494cd8b1bae085c5a749239bce0e8c6bc44d19dae3da46f38bbb1af23d0c67984d11e4d247e72386831c1d243633e8bc492170bd4338490786de219ec0686fe90c702044db8670871b218c42d838d10cd097e12f894f310e1392481c6db1086536c2e68665050615e247dd63b077a036247cc07d08b2271a3cfc3410f3e1b62478c5fb0a6a23c232ec65d1e4d23760ee82e091ab174c1e845cfa9b2173a463d33527da1bf2454d6711ea922865b48ab11b2238d470e99171c7d1fa67aa8f431e4e2bd43f48d7882930aec9c28148913f4e1489d86fc865b40ac196489d8cda19bc3098498912315242b885cfa8621bfa101c7050b9d08060da820104061bfa42cc6870d023b8a42bc031112604342bc41d186a2288c0e8985290a35f640269852909703141f548418dfa20e6a6286fa906f3d4c3418ecc90573e0c81a8173204909f6201827c905301340a04819890a25ba401c61725ed125e040809503c6125c018458d8b1a1bea3fdc3cb0ff51fde2f094828f8f55245ba47c5aeb21bea3e0cedb1e5660bc78547b58bc2248a0fbc21903ed1d7e9df95e1035e5ffa311c5fb0c451d3607686810e99134e269867d0d0a068467042cba16e0e8cc7183d705961d369cc8cdc8e631a9c92998850df91a7e3a6867d0d0a324a1b9c7b50baa1bb441a883f09f21e641b987af0e621d7c34f47b589f20dcc3a647b193be1bb441a883f0f32) (q (ReplayFast.packedGroup 6 0xbac2d380ea85d701042d3809d13be0bac00288e51412135c3bb875706821bb441a87dd0f7a19f43e0969d2ca51ef633e87a58fba1f0477989a71dd51dde47280051412169c36c88e509ae169c0028a090eed1df6633867f185d1dde4ef89f70dda20d441987dd0f1a1df46178b7d1d4e3b449d098cb0eee2b0a3bec9df0dda20cc3c688350fba0d043be87c702360d3c1c183050f2e4e8433f8af28f2f2ed45cb98a314911df633f8f0489af23940028a090b4e135c47280051412169c10d42eb8b4e12a417587598db21d5e341867d1a8d1b666bb85bf8cfe350a175c4a905d6169c04e86d90b7d12a625480408e031a0c33e82111c1a021c76d46d98682277c3768691106a20cc33e83a30fba1e343e093ad042116fe17580410b4e1b64254c4a90b7d1b664ef86ed106a20fc3cc87af0b9627dc1d198e307ae03b40d0831b16250bae2d382eb017113f610d84d79b5a19fc6f242eb8082169c04e82eb043612a403e8653085a32bc97244a98d2e147c245c6c9065220e221fc6831b510bae6dc8dd11b16371c6d68b4f0a6e47b4c48867f0a6212a43f88de50b0a548c34b85b3037a5a5c380429b8dd22fdc27e8c56815b3d0c6348bbb1eca35e40568e4681770bac6ef409d8b3e01042d2809d01760a6c00288e5141216ac245429b853610fc34185ab1a9110fe17586e9068210fc27e84d716d22e7c5df85390db242b226bc6e905d610fc0d087291c96135c7154729842e1e5a347c217088513f66368c4d1632135e2fd84d6887f0d047a38ba91c6a315c13d83a3087b085c9de42eb9c7e3cec6308bb30342280214dc6830b5636d205dcf4318d2379c5dd8f651af21fa40d093b32b86391a04ec0410b4a277c3d280bb000a23949d98a090b560a6c21e843f09fa02741758908813b2cfc59a809d166113f66b3867f1a7d10fe6848d111a0e340c04ec4fd013910f633e8d6e853716ac4ef85a503461bb441a88330fce086c14d82eb0686585c5ce867f16f50d0e527867f14850bae3f7867d13561a0c75c429b8cfa3b1210dc67d1b3d084634198dc834719f441b40bb8b4a0b1405d81a313be1bb441a883d107e1fbc40087af042219f414d821b1a3226ac67f421b84ce086a14dc5ab21a9099e4d587151abd086e47f8b2a8423346c59b87150cfa359a0d1c6830b56350205dc9df0cb21a3c4ef877d0dda20d43f780bb0682068c108821b16be2d8c29c9652843726ac34185ab1c050846a2c8087042e1a0c2d58b7e8347068c34185ab1c09068ea2c8087042e2e8a05dc9df0efa1bb441f87af107a20043de80bb0d0616ac6c340bb93be1bb441f87af107a200441987e71076203c3bc883511fe226c44b8b4916a214e42da87b72a5e1ca4b0b85fb04f6209c2b5820d0436084408481a3087e10f451e964b0686050c3ab87590272065438580bb00d6099c175829a91ff085c38a867d0f6e372a3decd891696085c38a89b71ba91df64ef86ed106a20cc3cc878d0efa1ef447f8e391c42269e2fd8caa91ff638c85681a117591ef671690ad1e6d1df634185ab1b551a3e347877d18022fe45ff87bd160d1df64fe86ed106620fc3c687af134e0e8c85b945911fe0f5c33e825104361df24d3c9a72a5e30424fecc1315c22c3a347cc4f180631143478c5a8f4b277c02085a501c2001447293b30b5628244ac86ed106a1fbc4fe87a51a192826c26869714070f041e189612a7127f6378883510661fbc3f3895913b627dc4fe97c71e4927f6b0b89ab149127de75f867f1e81276e6e88dc72c2e2a6a4accec70cfe3d4a395cc51162630146238bf118b2235c53240e193be1c9c070872b12b20d046c5892924691cae68f872b1ad525664ac86ed10661e341ae827b1c8248dc5da49599c6e3d3c0438dd681c3277c4ac80e11a3e1cae59d8d630f7a3562070c6ed10661e344ed80e11c460e8c6e340e1907a200441a87ef0b6a514c39583a301c1276e79e8dd1215a38ba4acc72f1c6d1c9e6288b13180a311c3938c588dd31ba46b086e51af91ba637386e91e590eee7aa8f271e8616d41dd48618e4e3d42343c9e313f219dc0908a78860b0c1453243ad8f8e0eb429b870f09764e84578860315dd12ee5598bb6875b2b7c0908ba0860b30ec62893a116250bce000885880830104182834d00a60bcc2d583398b4261641d641c798c231b45fb8c0b189a310458c8c7118ae180c29a81c685e70bcc1828041069a014c3b3827104b21e2a179c041060a0bcc1a6847906721a1c02982710c9e1d9c12c8005097633e2343c05304e2096432787670d0e561caee468784b2001408d8687097719c425d8405096e1202343c9df092b57aca2089da867311e418282f3069a00140208a0d12fa193c65a894d031601ec19c83f088f316ac11542f385e6218423c849510bd11e64ac804102360bcc4309675000212544ef84790dda20d43ee95490d0e33643418cbc8d0f1a143438eb293cb1a1c70649598b3e0bce17989fd10c11a7e0008d811c9e1a7c5e1486185e60dca39ac64f25750bce02082f3026e1cd43b3827104b227dc2d3878bad9a5442179c30505e51cd6182834c81bf037c5c943e3994e324c67b90ad19050c16020834b1412256439a800530f60c143c585a12a221a5c2cf83e3104a32d44f2850f0a46117c43094a507de1b0c242478b92b2001408d878b0b56) (ReplayFast.packedGroup 6 0x6f428189df000a11841e982c507ee12842d0819f04a5140e781867d1e1d06f64ef86790a0616840de45038a0602e233ccde30cfa37ba235c60308d6632a32cc0130c33169c7c343a98752321c1b045038dda20ec40785031bc21a0c6d745038d1663da21ec01303af075c4f8435f8a6e310a0dbc09d0026000428181b71aae35846898d71168234941af85a111d10d7e000843c836f004c04e8503036e00041af85a10d3e19dc1ca435f800214641af83a3124619dc72745199be219dc6f341b7800231c460d88150b4206da281c0010dd2167491484af09671a7c33b80ac895f00046388c6d17ee302c58c8c1b18ae180c1a081a10a310a6e000871684e70004b89409d802602742d585a50b3e09cc9d984ef0fd109ce2cf85a50b56027400980bb04e653c434f40ad815a379a139cc0b053631a20fcd0730699027602080130002277c47293b30b561694003809d0b3e0cbc8a581f904961a2413984af0966140c30c867701c32a246b28b3d01c2357230cd4f71ad9140e376883b101e62ec4c144b393be12cc01e8d7489670d043768835107620cc3f7880f0f1a27843cb84b30cf2270cb258ed089673c8c4d58f3e895f1cac33b83bb8d0630ca139c0eb077609cc6858d07165629fc0708d0884e709cc99088330cee1f9c6e98dc92c2e2a7a125c0052a7214c4291824b117109ce6e78ddb153237646e282731b5507e6bb2816b03f222e21ddcc0317fe2c1c52b80e1180103ae6eb8dc7169e2a6c6e880e1842a1eda04ecb710027010404e80e10b3a0eeca6886970f4661341d08531002603ac1af843d9af21a0c6a4435f8dd20d041af86e9068212a43418ecf170a3b74707827b087912a66368c4d188223c461b435f98d23d9451985031c8d004e02083bb29a21a5c070984d013a1e8c2ce8a150cb212a4009835f096612ba298ca03000912ce4ef83a10dda1a0c41a8d411a7a2cc43ee924100fa280c68b82170fe512be3418d3a884b1a0c5f3435f9a8635ac59d8d731ab235449e88835107a1f74400937d2c2212bc03e85ed1406085c68f401387420d044ef801306be105c34186ed106a20cc3c698cb1d6a14d42598530882f1a0c3768c29186220d429a965286bf0d7c37688330f1a632c3418ea886bf1a0c613401393be10942669321068220d441987dd0f1a0d74c65835f2eb609d43fa8bb51da23c844bb810b0a6a14c40928827082e004a266cb130dda20d441e87990fba20046178c4718b21e449be954914ca12bc69b85ed182e08344b944258682277c61d8ee71e024ca4043827b1066385c3c68361084a58d2254c09d077603843d1859d095213343418b45095202e44ef8a150dda1a0c41a883d107e36ac5fd8da71b5e1f7440087af04f61e4417584250e2a361a266c09d01c216741dd87a309521a0c6d244a9817228546dc8dd7180a371c6f08b4f265209ecc48883d107e048440087af05d6109438a8d8a884b0e0c92a43bb877603842d0823c877703841dd84248917354433e8d54884b16843ac43bb8776277c04e80e10b3a10942d083f78dda20d424583f709522ee21fbc68316f60fdc5bf44a98cfe2df2245c6ed106a1f7424584a90d061f0475c83f78bf60fda254c6ed107a2004419878d106a1f744ac877d1daa3c947b185310f2242b4c658901095e39141d085ed070654aa245c3410dda20cc3c6975b106a19f43be867f2f8e3b444d985350a6262448569895024a047c70382c908c20012212c5a1084a3c143418eac884b19f433f8ea6877703841dd8de50b42367a1ddc0e10b4263d2175ca9b0d062a4a070c09d05d6122c07082a9872a0aa41dd9229121a10943c78811095219f46c144a98dd212a426686190cfa3cca30cc6e9095206842da89d70c321f7a266c34118c23d6478f827b0bf618941b0856713ad12a633e8f4c884b1ba43f7895f0bf662546b08d69135635c21ddc6e924523c3477f8b931aae3bb44e88ef4872b286c46387e907760e0c1d088a48553379c33e8df281c3010404e82eb091612a407082a907a6067e4ef86ed106a067c1ca83f90bf61094c4a8b39166e1fc459a44258a6e14d45ca43f9975a2e643f88ba2872b277c37688350fde1f7433e969d0aa61864c4a8d6f1ace26ac6af419f833e2e245998b87134e2e320cfc7ef0cfa067a154c5b10942001423083d30cb20b14129c9df0dda1c9c41a88330fba1fbc3c682670f8e094c5d08bab0fe22e5a129c7dd2932154c02187ef023e094c3ce8d6a84a70d0413b975b06821f743cc8553312a0fe421287b90f0213340d0839504a60aa2266cf3d13d20b22133cef71dde2e2c4d58ee681c303844ef86ed106a20f441f88010f5e1fbc3ee89df099a19f4b4e86910aa61864c4a8d6f1ace099c59f44cd8cfa067c5c8448b85d6027402086970b621d0c26686530a2a122a254c2eb013a277c3bb81bd8f3e0f4c37688350fba12a43de8555106e19f46ea8ddd1b9606f43db483796962d345a487f18b6a14ea3dec5371b851e7e6dc8dd71ba2371c5a78535156e27ec9eb81bd837a54ba3bbc2eb13be0384376883d107e20043d7867d1baa37745aa88ff1b1d12a633e8dbe85d701042d382eb0952197600288e5141208f226bc6e91e0e31a45dd8f651e4e35e457a827b06821e4432e87db0f1a0d82254c2eb013a135c254879f0159037e06f8e1c89af))) (q (ReplayFast.packedGroup 6 0x2e0a102c59f040219fc33e98f516fa3afc0d091d083d730143428bc8810f15142eb97d50dfe0c24358836309d65e8a01fc013007e021c14d411f9c9e19dc72340878c1a1a9c39897ba807f00fc043902b1ee2360c6f98bc518e6394413d86e72b860d040d08f4d0b3a476c9de4087810e00fc2d0867d0159021e21b803f807e047c0f584a10b4e16842d580871c92348c6c78e451c66386c36f93d10bf62412043c0871af6344449b8b3f127635bc6bb8d671aaa1b7c9e882170a6e170ca0c87f3107a27ec18c830d074e20042db94690bd9021e37186ed106a20cc3cc878d010e081485698e309822ef2102c6e30dda20d43ae88c1107e1ebc41e88011076203c3ee8ddd1bd62d544a98dbf1baa085cc5d85372b6648d41ef85ed075634c2043cf63010e37920f5c11f007e06f40f0cd231b1e1c0472241bd824a1b8c37695bd31ee42b43808f62824b1d5c6bb411f807e30646048bf5162e047c2d385a118be645462a411f807e01061088c66807f004c2b28041007e06f42d085ab0cfa62cc55d8d8b1c5e347c4b68e411c2e49cc1a086ed04f614dc9eb88351066209c092811f0f1a1c320dec14f007f010401f831b0cfa2aec376883f0f5e0f5c1ef872f1252085c1d18b3a821319fc33e98f51da2021c6a14041808219f460b4041807e01042d0867d180a2fc46288c59322a2c4a01fc03f0002004c2b285e31086536c2e6859d0b4e1aaca4e820101820784102864f067a277438380410212053e33f867d1c0d042618d928322824a748d79293071204242c1816f0b823e140a740418cfe637201fc37305ca004ca6d83a100821b3c01f85a70dda20cc41f878d0f5e0f8cb0089e4808300fc2d389a2807f169c3d84013802600fc02089ad0f2a1a7410481b707a25f4412541b781860ca418089dd05ba130c3644041837a010400987170c1a1a9c8bf823c8083004c0de81b7008207ac38b42538cee3d2a0f5c6a7315a494c37e84e907861782020c1bd036e0104196867d072906f60f581bd0b423e1a0f5c013037a071e353858d315906f60db81bd038e07ac5858253320a1bb441a86770fde3d6c7a489ab1e5d094e33b8dee83d7239c7a941c78cfa19d479f8bb71e4621846f141bd836e004c30686a70cda096c289864508a21becbd486fc836f004c30c80eb8b4e18349298593315901060098b710c1a1a9cc56866d04b619142cf85ab267500fe009803f000a0cec02089ad0f2a1a7432482091249010602095dc81ab3d0457993a11e09010601f80410026183435392530dfa082406a921f0bc245fc11540e7857655f433340d58d4e1bf4929860d067600142e8885d0b920354017844d0e7e191201fc013007e10748be885e81c3192436340b9854a49b201fc013017200fa06ac60d2f5a052415a978b0056153a05cc0010d4e1cc44d880b9066e1a9c30686450cda144c0a4825708ee088205cc0010c1a02e48bf87b08173027427c8b0b05950276340867d17b101060098041135a1e5434e8fe1041202e400283c10c92027205cc04100261e544d6820907a2035c2d288b4813b258436583e10d72197c22883468083577400985a50d4e010437d86fd0786167cc8c40418026010420e917c8083004c353860d0e6219144d885a5066e195c23b97ad0292095c1a8813900820e247e6404182720e246d040138082004c04e81b711ca0354197824b0d121a8c21280b901ce03ac28c84d70dd2038433b8d8081c30d0433b8f111e623dbc29a80e081d71ba463481c717ee302c2d083410951039e05c8013013a01040db80d511ca0cbc12586a3084a169c28c84ef09ad038613d85fb100d02e60db88e500820354197824b0d461094344800508c20f4c04e801313be07ac07380b90dda20d43f780eb0b4206f407086771ac635ac3b18b3a81c303846b641bd81d612844ef86ed10661e3441d880f106a1fbc3ee82c5068206f433b83ad04cd06f61a089df0752094cc5d83f91e521e4457b40eb81d600f601e8d4481d7277c1a086ed106a20ec41987dd101e1e3407586770f2e5724c808aef0f223c82075c9df0dda20cc3c6883b101e20d43ee8cb90752140c791879115e102e64ef88e5065e092c35184250d12001415480b90b4219dc07540b9837a02e2125c53104960e0cc1c42a99bc637a468786830dda36c441d8515101e54e434498ba81cf07ac00989df008206dc06a832f11ca001404e82a9087a635c1da84170b4214541af95390d4610941fb834101cd10961c188b6882f277c23584250682105a235c4cd17e10ed633b8c3a8553277c61e8c65180e31ac6248bf30bf60ed20f5c01313be010406a81b711ca02742d3859d30c6092c34481eb055212ec32c803d06821bb441a883308d61f7433b83ac88d720ec419880f0cee1e342358f008cb3277cb9383410dda20d441d88330fba203c3c683a9075a140ec5d86831db112ee4ef83bb2b920d7c21e83f7068200f221ec5fd0c06318a1fbc70f0fb619dc18243bb87763192154c9df033e06f4b9386771a1906f6376883b101e365433b99011bc1067e602868317f5035604e80d50cb208f42d082a881ab004c696809d087a004c32c81b7037a140c880864f13be0f4c1a083f70dda168441a8833033e0354a4c87dd075a62541c18603097646dc0d08f3c8a07004c6968013013a10f432c8041036e) (q (ReplayFast.packedGroup 6 0x1e3441a87dd0dc613f41a0975b12b207e4102867f049e2bcc7b1827b31960d841d081712a79081676889b31d7e0b2456141f99e0a3c0475398cb285e43da0f5c683186219cc61540e1813e001cb10808501c6004c04f800703760f4c07084fc83cf1a0c69e87f11a7d07863418d4081c3277c376883510661e3407041c786821a0c0e38eb50ce63ac20e3c5350a7662542da85fb1d8106f60de86831d9219cc75e41bd959e3b9477c979082a314ec2da8f3d31462b7a084cf1b1e9e628c57340e18eb2277c1a081090cfa0a9407086731d8904264ef895902120a944c49332821319fcbe38ebf0fe23a9a083c9db1bad038e2d6800681c3277c78287a51aa903566678ccb19a233242f240ad8df6583c37e863d041227ca04fc0070b5e02b404f80de815b02b406a8006815b001c2d7823d000e16bc00080ad0c1a1a9c398837d0c8902b60708085015a0782070c085015a06f206fd4f12e9903562d787d8815b04240a7408584221df201fc7730cd5004e2d480078026001c04280ad0e9200fa056d7c32fa202241c180c1139500fe0038013007e000405689ad0f2a1a742ef83d1036e33ea05dc001129102b601f800101c616ac06f84b3000231b45fb8c570dce14dc257403f800e20e4c26803f060245f2042c00700265f0c04285450bae61cc4d686ff015a16841e1938f020e5f72056c0130e92021600980072f8602b44d6869d2d2a177c0a88085000a022435c86492cd102160098007015a26b42ef85b30d3a1e54070838907a2621406182fb060245f4000874d0176560c04296d48177004c00380ad2d2a03842d840ad800e02b4be880ad000a03840038013011201fc19985232b52072405d95570b021a2406a81e70552071c2fd832d03d61a1453e8cd7322e338a0f5c68519d5079e64a86851bcd03564fc80d503ce284437186850d0e28d20f3cabb0dda20ec4f18a11101e079c33d990119d9079e79f927315e1068655d8ef71e9e3cd46b58f510c060d0427b40d581aa0b9433b867b17b103560f582e30de220ec407867b18ea323cc5d8c8c817702b400980e1040902b60708389007e000406f81e70b4e090c05d81a1055207e4056873704860e2406a868f11b20ad20d0c3891b222a8c5ab81a1042e04841469887217d079e07085b1007e004c00380e11086536c2e68845184603044de81c913ba1b042fb41c9944a1a8201fc0071072613434b803f05f65cf436485150ca5038600385a502a2167c0704151802e02f406380c905225344be89869280200041c483d112f6255c4a084e71115038600380130b4a5f0c0a889ad0f2a1a742ef80e107120f445b980c305f61b242d5924e81c3001435c80e082a3001c009853d039200142d581cb00d2544404483330a7a092c49c966f05ba09b407886dd130200c41f7840902a1072e5048298839316ac07141a19b2237b46058d1316ae085c46c40e3800e00fc00084ef015901a6ace86a0807f0a6441c984d0d2e06da003c007145a004c01f8005000e114c0d080690706179c45288cf0786145c03d82372f42120c1f88b0908560c9c07186a72bb901a601f81a10b5601a400b80250c161c8206ac329188101a6009803f000a001c22981a1006a179c18685df0ada035403495dc81ab114c353984680d30c9caab80a728c61a8201ac3c12e59001e01f800707061cd2003c03f0026239403f80070342168410085ab0396079c3788835106620f43ee878d1002089c3278035177a2e4459f8ba717721b7c21140358fba089c06a85d5050200d40348d6f1ace645c54540698fba1d741a084231e8a3ce462a8ae304f6634c10a812120820d842f6855900d20722140cef31e1630fc4ba8d54839706842d0864f002600fc0d085ab11ca01fc00381cb05010c162fe84f685030a0433e81c6850337b46058d1316ae377c6e08aa304f60854090925721a647ac1a5818b07cd072e009803f11ca01fc00281a10b5608043278007094211840e5832f060a0a0433e8b3a85030a0437186f110661e341a0975b106a1f7433e8bb5174222cc164c8ef087213dc021811d05910c1619786f10cfa175441a883b107a1f744078801060a0cec6b19273150d0cee19d8aef12ea2b7a19dd273317a3cf479a86d3042a592c35a85ec865f122c197867d17150cbe33e8f01187625d477741cb800e072c197867d169d0cbe33e8abb153649cc6e841cb97fa36ec5a38db7152a072c68288cd04f6634c8f585b32021089e6ea8dbf044e23ba196cba916322d045c9853706821b9c13d8806856b0ad46b8432998c229b4c8b8c5685cb30f458a8c5314d2645c62e42e3953e374c6de8de905c62d4a0e3c1c717750b2e65a975f06a1071e7aa8f431e0e645c57a41a1807e06841658013000a114c1728f87038e16c218cd0070b610c3637f93e70afa0f0c963816485cb173403f82910af90b2e00981a1016a3e1a15acd69322e2a32154cf4715f63c345df99171eb10a9676d86831ec50686009803f11ca193c0d0804b054a175c04386ff0786033ca7d8165005600641d9404b80fe00141c182a9077a17741b18b430df65624240804b090d0aa64cc88cf00f608dc244844b196a066a152c03f0026193c0d088e5040b16c403fc0051086536c2e683090786171c5b585f700fe12b20d0c59f04020814c7b8ec523a203b40d082678d06) (ReplayFast.packedGroup 6 0xf2c28586c90d9a1be442a865303c250d403d8461212e49842c182531e85079e2cb839b033a07864a581bd0cee3d545dd8f27038f13cc7a141bd97863d2c79884f31eb9067e01f8007023a169c1a897030172095c9e087670212015c024984d0fee0adc1e586530a161b5c263411d823a0a6a091c31b06410476003803f037a169c327835104de5c0c1598a23082a5fd4091819d07420f242fc86130216071c08e819f03c2098c20881e70eea1ea40fc82dd03d60c2c72593191a4907e605384bd006a19ba0f5d3cb05b9067e0cf8c1a83cf202c3f7861b1eaa3c9ca298f42838f042c1d0864f04c616ac0e3841103c3072c28484808217101408541cb80fa116c1f4805d01f651e20e3c9df0dda20d43ee880b0c36071c0e581e1081e154c70b41e186361c4a0e5cf2526fa3c120e3cc3b087231420dec00706a202e4327897d0ece015c024894d07d1067e6208b1918ae31342798c6082475fd4c98411d8b5600fa056d70328e604cc656403f800e00fc056819702a102b601f8007015a00be3eb8cd3000e1f5c12d9703069a27541c4812f026e1d1c36e9355005e53b488684e4815b00fc1a880070172095c05681098246574a056c6a706fa611a01fc0072e0602b401f8a8102121f5c09c812f103e0acc0188001033e16c465b81bd0ca601f426d824925ae047496e95ab1342546a0dec7d70556147c114986107360684bab85f701b2062c224848283431be42f9419f821200fc00387d7056609ca084c03f0212001c1ed81518002037a08ecebb08763d1caf38f6e8213042408e85b0829b0cf44ee411d8212001c01f864f015a09cc1a88a812e060acc51184152fea06cc1e4802d121e047403e845b02a264bc427937f029905463b689d3029904762e384810622042ec0c866e8213001c01f80ad04e60d4454085a50566288c20a93af07920424411884f0329042616e81078eda14040ca403f815a041c09c85b1015a041c09c80070fae08ac01f84e5005e095c1a6818d031e32d4084865300fa116c4e341098a3e64cc2fb403f800e041c3eb80ad026e04bc11597030d2e0ae40f1803f0061041e083811d0b61041e084822b2bd2001c08396f306a21a5c08580b8820f041c05c835126ea095c091411d800e02e411585a5023a4ff4b7985e106a2095c3a995f0823b001c05c800704560d4412b811d26ea048e26f8620823b001cb818697309a5cf415b86c907960382084c00706a208ac0008697017204242d881072de6042e83198790a4a1b143b4897d07d6194a084c007000208ac34b80b9056e5c0c2d2984d0fee0f2c071c0e101c5041e34b973d0d924fa4288851f0bde0c1c3fd948281c71b24b79899681c3258432940b9873e5fd431040ad800e0e241a787d7015a0acc000834f0fae0acc06f40ad800e0e241a6834f19a61f5a04fc27b1509012e9ac94ee807b0cdc6388bdf18160fec05c40358d561aa406c401384da09bc4654007800e168c003809f2c42001c2d7803501be004c01e809f009600d432e404b806a57a414c803510b100f607080d0806b001c2d7809f000a001c009803d006a588402597d10f2a1a7432483c3015a258444786cb07c20d3a025c03d00963e1c070c09f000a114c2f398ad143e1262025c013000e027c01e85ad0376034402580e10cee3512070c6f110661f9c1e980e101c61a0c08386771d6d041e34181bb0cee14ec2da8ec281c7038c518867f1d42585c75140e39dd62b5cb0b8ef281c31a0c06ac6771d95012e06886f110661f9c41a87ef07a61b64083804b023a03541d095c1131219fc69a40d58dfe16cc29d97c51c25034635392530dfa487cbd4404b8dc621ec78d8dd71e6a1bb40a38539106657043f383a12c1a15aa01ec09f000a239402581cb007a001c04f804b11ca034404483332bca0e84061828f000a072c11997c32c42038407180d50212042c37186ed10661e341a098cb02461a0c76083051db1048e33b8f08821719dc6ca41098dc61bb4419878d106a1fbc3ee849d02120d04c6595c104ee5d6c1ae87f51e023cf44c28f61021609d429b84f711de10e42c28609008608da084ca9b1bc236b46e88db91bc609ec477848d06b605c48f340d5800e027c02588e501a2022419995e5074200140e580e101c6004c06a86e30dda1cf4108884b106503560d08dd681a3001c04f804b01c2038c00989df000a239437688350fde0f4c0dd80d101aa042434281e718f6353469d8d4b141216d45148d44821335646a887f11ac503560f08d6a81a3277cb10800511ca1bb441e880110661f9c3c6883507a606ec08480d102460d0434281c701aa282433b83a8824710fc17586832c2e369a068c7dd020e0d0408e87c729320544c4a8add1e42180c13d98cb1e460d841d0817101a104765688eef2c2e3b9a084c1090e7a0d040de4109820e0d0408440e181c621d4371819f0682027c00288e50096072c07081eb0cee30f2070cc3b18a2319421e84f68097038c04f80130c9e0384042875911ca012c37188e5000a11843768835107620cc3ee87ef101e1e340fc821b068209dcbad82050fea08441138683158a3b0427b88ef087214dc2fe86010bfe048c08e8ed90e160ef43e682372702123c2c242378b6616e42db886501b64ffa113cf0b0cfe3aa2108c6831d910816c659625317507e641e88011066))))) (q (q (q (ReplayFast.packedGroup 6 0x7fc14d407b80ee001c1a782b3005e0e240029371077248b4b7681b3264a51ec4c04077800e038c0ff807710bd01d60d9802d275e01d4c78807b0ad901de003807707320f241cf80e303fe00bcb81838b0fa602e42a281af0b421f4436e811f03c604dc1a78351108e5574c3985d70a8a0cdc3278579291220c203bc00700ee038c0ff885e80ef001c017816d144e5c0cb4697c301b2054412d80e300e60ae4c2686970fa6023437d811d06a26164138887d00ee067c306811f037b15bc322419f8d2e1bec0708653210e1d040ca8575090505b6017800702da0e5c0cf85450bae166c36e86692b35067e00380e303fe1d940b6819f0df2096c071802f000e5c0c15c87d3023a06f430697ba837b001c01787d305725c0c0b683c9033e15b407181ff00e60d44c2c827110fa01dc0c3864f091212148ca93670329061e32a8186833f001c07181ff0eca096c017819f035b183435397ba833f001c01787d3057205b40719703033e1b6c2a48869026e0d44327887d0092061c2448485089e563464b80ff0329061e03e8187138d067e0039703005e038c0a8816d0fa60e5c36e85790aee055c0c294890312193c0f1835100ae061c2308738830f539c396416d994a001a071c00701c65a841cf8389069a0d3c02987d711b614fc26e40e3800e0544071838882a30d34095ccd3069d01ce01780072e06536c2e683cb00e604ac540859d00ea08e41cf85cd29b6210c15982af028a0d8ca7689cf0c6a21a20a2c7610aed04ae039802f000e5c0c03f85a5071216f41a6834f04da09bc44988db028226d406eca23130101ce01780072e0601fc421859d00e60d2434b838904be0d3a039c007005e536c1e585cd00e60e7c03ad325275e15e2039c007005e536c1e5963b2e0601fc2d285cd072e05b403997570b8e23ec64b85f726ea590c0c3834c80e700bc003970300fe210c89d85a72c3e01cc35382f280e700bc00397030b4e16942e694db10861954809857d00fa0b2c02e89c701f6522a017c007005e01cc1dc90f32d2208742d48073800e00bc03980e30b42063c2d396a10b4207fc1dc834f06a20b441f79365137d01ce003802f26e2554cb50825b000a11840ff83b907a65c0c1c58151058a0acc0cf826f05aa0b44bcd83ef06965ecc0c883b7035a1acc12586a3301221544d480db01ba16c42c782cf0256016c01b807500e603dc84b871924c207d4ac883b105e2494203ac1c100e904ae7f38fa703e20ec203ac3bb00ea19dc61740dd800e5c0c0178151033e09bcb5082d12f360ee41f78191035a5ecc125885501b61a8c4d481ff076e4dc4002990930121acc1a582d5058a554c0ce825b08c20f4c1c585510b3e06cc9a8802d30320374167909703ea0ec47f3913f21ba4a3c01b85670255037616780dd00ea06f461b40dda4c207047c98ffd1fce3e9c80580dd028a0ec20dec1bd00eb20ac03a9005094e400a03ac03721fe181c25380752529035606a8ec6837b30ac616952f185106b60ff96a105560acc1dc93712e0606b40de85b126ca16540d7858f110e1b520dec5f1272106b6bd985a50b3e08720cfc00706a200bc0a8937103fe5c0c0c781ad0b3e236c02693910bb20c9c170418fa6e20e3cc304151800e00bc071c3b9194900be01785a3005e16840718150831b0b6c16f80a70679008e19b802282db0e2450641238d7a040c42a40e3805e001c0718a23035e16840b6826f024505b6428835081c700bc2d08007005e06b4071985902da34e4b81812300a601241a78389045661341e4818d01c24e740ca418d8d2e64243d540e18d2e5cf407086c88247001cb8197b703c6048a071c0072e060d441a68389026e04bc0f1802f01c6048e2cc867081c7001c1a88137025e5c0c15c88c52ba2125a01fc61f149500be017803f0b5e59840a8826d000e41e4b818a23035200c40f18773305900fe01f8007005e048cb2296912e061a5cc2687f707ea0f240714123805e16bc003802f2cc26164b22897d1a7216b42a782cb023e52a402480ba823f1834353912326ba191205dc64f129a072a01fc5a9005f001cb81803f01761f5c01785a70b56048c155811f135a1a741c799093102142c2f086c909d20b4c263411f8176001c01f802f0b561f5c08f800109a6048c40f9703031a0d2c9e088030c0a063c28a84270ee6131a0c7c6532575063612d9703069a0e240c7812f026e00c411082d3031a1454213936b090506363299706824700fc003802f01761f5c42f811f800e5c0c34b82b92fa612d41c4811d825e04dc01841098246110a017c007021204740848007005e02ea084c007017604243eb82b30535042600380bb0fae00fcaee83370c9e096c003970305725f4c1c4834b030a06340c7816f025e04dc89a8031096a124c9249221253240343c49269260a0394bc086f905ce1c640f49310817700fc003970306a234e405d81090b4e26b434e85ab2d1a0e3c2f084ed2b06142c062864500fa51e430795af2289042605d8007007e042408ec197053504260038351017261644be82570212183436e85ab0a9d02ee003803f023a169c2d5819f0b2e00040f0839f033a047c00081c7017619dc0de41c79eaa2eec79381c71e0d07860038351033e0b4416a82ab007e04742d38597000234e41a7838909a6047c2d585a70b2e0b140b7970303ce) (ReplayFast.packedGroup 6 0xdd203ac0b900021b74003975106a24d6405d834f04de169c09a81c70b4201d49c5804b099e100c0b681cb8a2a120a03ac61329a21a5c03a8030838f090c3279221201a441c6948177038719f457640bb92fa09c430b804900ae169c0ca80ba825b090c1108b11025a47748f782c723e506563d189ba830b193c19b814da49249f494c9269058e0a4c09640b980021b74003975101720d440a68243032a26b43ca8185069e09bc38297f1026a22fc0cfd0a9012213ec42d41958dba02e43068f86831f01f432b86d0829b000405c955906a2001c0a6975f0dba18342e881851f0e26b434e8945026a17bc32480f981f201f20c2c0b90dba1834a88414daab2575cba8834f0b3e16942b18057086209c4075813511ea1abca79869d01de121c0a6810105b9055e08385e1066a032c43940b980021b74003975102ae0d449ac80b9030a09bc0c485b1026a1cecb19810b0096006c014816d090a120c35e896b0df90626121864f244234a421786830cfa37d4706418592fa09c40a2975f0c2e012405d810b9432533a05cc00106a24d640ab86dd000e5d442cf85630806015c218861704e2042c09a80b90c9e03bc24380e905b904d6a46813482db020c3b7401b880610d400d861682af000436e80070b3a189c2d2835126b205140ab938b0096059c0148f870d4a5fe43df897901b20b741ba852501e206842fb415784de184cbaf810b01720546327808d090a061a0a2c97d04e25d7c30b80490532193c4a68186826b4dbc16e412d97a22c0c5e98a53306e2f7a084c4030595041e06095fa81d71bec37e8075079e4d6c2f040e993364dfa05cc6130d2e1f14a6740adb0425b22046d857007f500406280fb007d01fe588922080f75b3c37e403fac661202003c001012a0d3c1a88257000e24541e395e106560dd4004803f2312045c9f9887d0c6218ec40c403f878e0dd448a98210df9001e1a882570d42001c000835104de095c9e080952ea200fc36d88c500f603ac1fa86a7315a090c4108031022e045427d832521520024041912308ee191203dc007055a00041a882d1012a01ecc2683cf01c101ee000800706a2095c156828b04de00fc36d82d127820b14ba883550c9e01ec121922124d2441c84c92991622544c14b916f201a0164060940080f70004003864f06a2095c156828b012a09bc01f88c50db60b449e083550c4e169c100805905ea022c1ba866b0df21aa401a963301b649a48839299260a47448b7931125f2041417384d503de519a01fc007055a00041a882d104de095c9e0834f012a5d4436e98a90cca184c0f1828b00ea1674c58824301c21bec32794e1244249a48839099262a4be40e1803e80eb1bf41008230800f00040038915078e578408983750bd600be3068b1f0f85001e88e8001000e1b6c1a882572afa4e1406980e8800f1b74ace889e8003001cb81802f000201d40ff94392cc201ec1cf839903520f2403f907904da21f409696790a8e53b400a8145031215b405282dd06624dfc3279145089601f203fc07b0002168cb22807f0db616bc485407f800e5c0c017800100ea04d4a1c96450fa601ec1cc83c9073e06a40ff96611a72168c1c586dd26b2047c42381e310fa023402794890b5e0ef424c94cf066e193c418407b805e000403a8007287207fcb3081352d225c0c12b974900f641e415982d105aa04b401696790a8e53b420180150aee52240c485dd00ee1ac409185bb12dd01ee0008007005e01d4a1c974903fe598412b81352e0601ec36d85470a9221a443e93c1009202342b8948900fd02360ca822d044615b4be196432f7a061a03fc1df072e1bfa03dd439026a5c0c36e913b2e924f0403b822d0ada5f0203bc1df072e1bf203ac007000201dc03a81d3073d01de03b8001000e5c0c017807502760abc449806729da04c4b55407780ea0004003815107120ee42554075805e001c00096912e060d3c1a88389000a01fcb50937107724e44af785af04ae06a437e85dd0ada21f443588492bca57b4aca980f00e715bc2414001805e001cb818077000215142eb939100e60e7c0d7807b00ea0d142bb94ed11c101d6540835104da01d203dd70307125bb41a6834f0afe53b44564073800e00bc00085d72722151403b9703055e01cc54080750aee53b408e4075ae0609ac222803080e71b741c4834f07fe4d4a000c077005e001cb8180012d420e7c1cc97f50fae4ebc1e481b3069e00641c480732f861efc06c82dd014e041a039c00700025a8414d800700025a843eb834f07120e7c03b97f5005e4c9436e839907924ebc0399703032e01d42bc81950ada208c078992e800301dc039802f000e5c0c12d82b3055e0aac03d808d03fe2a0409c812f023a000444988870f0653b4201857722e615b4c30839b015a0d3416a82d10b62131c28e94750c9e493426940ad830a0052046c07b000e01dc15582af056600bcb8183ff011a289cbe198610f7e03649b880a30712224c1a680ad00c25902056c01500950236003807b07fe01dc15782b300e600bc0c7838900020d34168808d015a1414b53408d8486193c94184d3021247f203dc00700ee0aac15782b300e600bcb81835104de0b5403d808d144e5f0c9c4816d080621f42a48157130251ec05c843282db51142d880e38a16131a05cc5ab0efd023600380770566)) (q (ReplayFast.packedGroup 6 0x2661a580530d4a04ccb6b89072b2e09541e7859f135a204c9ad85a50bc1017600080230d4a001c05d988700ba0a2c031d4050f29017600380bb310e000401186a5024601744d687950d3a062430698a9079e018c8528149291a029c8bc951d2b0601f40bc914480c7001c0008795079e018c1b889ad2e9e1a9404c80bd018a041c2d08825196a6424b20893d01f21b0c0964099866a5294096405d8176048c00380012e9e008c352811b00ba05342d0880329a2613434b83a1079e1bec07085b3061602640b387a90ffa0f5c5b498e91c7d059e91487dd0fde250c4968555126502668598099081e1bb441a883d0fba20042aa8aa716ba4f5470a414d80021a942d8873b2fc20524c2683cf0f7e03820a4c1c912aa111a02ec123000e02ec000974f004601740ca85a11005017600080070176621c0a481230046042c0038825196a0004ba786a5131a200c023873b025a58cc19a810109060172085c10b0531048e00380bb104a008c00086272ff2018c1b885a7024632d434e89ad0bde2514364864929a603e2091c001004602ec00386270b4e1674bfc86a510065344070829906620362086d733165102ee2d58023021a1e5400380a901750436003800100461a94086828b0aba4f7208fc6bf024504360008007004602a409981f10177544409f84470aba5674b6e40a9827e04cca6881e312d1008e003800102ce209401180a900a60d2c0a089af05d216f4012836f06e20f3c1e680090c5a02ec086820f031d0436284848681772094baf8485031d02a60118167000e0004ba7814d01520a1c05d91e5031a001c0a681670046577405dc8250c1a168497b40a9829a0004ba78023000e059cc43811f03ce05dc16d82df0152029c0a0833d021a02ea0bbc00702ce008c0a695dd023f20942d09355023d05360008023029a0d341b28f870c1a62b42c987c2829b3e1c000814d2e9e008c00381670c1a1a9c08f89af2a1e013423882e10f860c2c1d08167000e08f408d86f1216620d43ee87ff16f219f470d414d8002008c0038167310e05246618177023d052615d9385030d008e0b380070002008c029834b028216f4088912e8047001c0b3988700025d3c0118149069a0be42d3807f8486193c268807e8293001c0b3988708f60004ba7800702ce621c0a482c103090526000974f000e059cc4381490309008e01181670299079eb6e82c3030f079c1ba414d80020d34ba78007104a061c17082df05ee534c9bf814d0679061e0038825291a485cc2e814d818a58cc65a864f09120172011c00702ce621c23d8001000e008c088810d06ea5e24ba7833702ce193c0a64023800e0004ba781670282011c011808482cf16ac0008007030e204c23c813303f20d2c13696d70b8a002405e80c711e6059cbf1823f306621fc33b888483f30004003818708f204fc099974f03de1d1c4b1828503eb09847c341f190ce0dd20f7c095012202f406498e4830f16ac00381330002061c0f7800708f2061c36e813f026607c4034844683e3078c04a844683df0d2cb6b912f2b2e079e0698062838f5234a6982d8830f193c09f85410abe00fc49e8186807f00fc4a6407580462322010c2cd1fa62322009c0270052185a003c001000e3b7c00380012ea201d436d802103e20d3c1a881350b4e090c00981f50b5616840f48201215207bc352959706ea0e841e7805905ba13ec1858a51216628fa02cc2d7014e21ca009c0012ea207c401085a704860d44136826f000e04d41a780750db6071cbd6801300b242a457540598db6016408a8369018e1904a7680308027001c03a86db00420004ba881f106a204d42d381c72f5a2bac00081f10cae001c03a86db00425d441a78351026a169c13685ab038e5eb412190a900b20454c068367018e1c0c009887d0c5e120c27a81ff0de207e441e880103ce19dc55685ed175d07fe13c86770e8907e63788835107a27bc4008d2b0cea19f42f68f5083e301d401081f106a225f4c2c85a10a9d07d602c8207134907c62d5802083d30094014854e804301d436d800100420d3c0f481ef8f2a0d940c441e9800e01d401081771f0d06060c08a4883131a744d6863f0c8a19243774151b0ae063a010c0750db6001c000975103d20d44137826d03de00840c485b1026a004c2a6854b0b16234426784350df61b04241816c804309b413786db0a8214fc2a18591099e4d6c05e80c70bc250040a896cd11a21bec2ad96b700420fa20a8c26f0c9e054429696a9196107be0f4835100ea1b6c003859d01de169405c8f872ff258cc09a805d03d7147c24141e980ea1b6c003878b045507864a6808d8092023202ec65300fa0174384881a80bb10b4329805d00f905de9298471297d03be36d859d121503ae1ee88de8173243c13e4075800202e403a95d72ab20d442d381e1069e09bc077869d0b4203aa077c00706a2078405c8135000201d436e95590b4e07ac077818f090a18d40f440ef83d6001c1a881e1017204d416285ab000201d4aac85a72ea2090c25083552b5e118439c817729f60b5c07793610ee105de84c9221220e40340bb945483d7000405c807506a2169c0f088f503d31684137834f2ab2575c075415d879e05741ba41e7a3ae2eda0f0c001017201d42d3975103c21a944d68795079e16840ab41e18dba1834aee40bb879a) (q (ReplayFast.packedGroup 6 0x1ec1a58087135e05041748816810f0a1414396792b62246a03fc0750002001c011805d00f60a14b3c974f03de0d3448d836500fe021c4d786370df901fe000834d06ca0a1414391f5058501ee000802300ba0a140038075069e0d441b4826f00fe08ec2eb807a80ff017400080072ea20d441a7836529b6090c00483690126067a03dc285047622f445f85df036901d6011805d223a5ebcaee405d800e0004011967900ba01d4136826f00f65a544d6869d2cb6615c03e807f06960dc440e81610b7a00c42d58561017a493c8a2407f80ba01d4003802300f61a74b2d9857135a5fc400085d7287e5a54121879504de09b4b3c834f01760d9c0cf407b80ba000403d807f069616f41b8407f80ba01d41378023000e000403f845301325bec2eb907b11d90266003802300025d4403a805d04da09bcb3c811280ff0004ba88007004601d402e826d04de06b403d807f0486195c695922080ff5d44b3c81f303921674ad880ba80f7001c011805d00ea09b4b3c807b145a246a03dc001000e008c02e807504de09b4b3c9751024e167c05d407580ba001c00080232b3201d405086a52d2a26b434e957d0486175c039917d036a1b6ca54804f00a613ec4fc405d8046001c000805d00f6199c04c80a10d4a5f0c4d6869d00e61834c5482db00fe429204cc00100f60d34ba7835100ba199c011800703de06b404c80a908a61a840e382db016a1b6c40b80ad20e205043148441294502d600384532f7624c4357937f090502b636d947b28b61bf2054c243127a195c910970716210266ba781ef069a199ca6d81c928b626d44498087809a0b7a03dc05d0046001c1a880750d3a596c0008007135a1a7403986db2e9e5a5412187950d4a0d5403e893d09b201eca2d90bd26ba0ff4a94877080f720740f640758046001c0d695dc80e706f436e405d80025d3c0118007129e02d4308805d28e624446568091214a07ba02ec007004602d44f34059a4622322010c0910041008e00380010046016402e82552b2e4f84b6480c90d4a536c38185d706ae01cc1a58825113101ce011805d2b2e032412a80070002016435293e129b65b2438185d701a606d41ab826f117a1b6c1a798f906d20054018405d80b2008c1a8988708f501660118007129e14f412e80ad00f5008e00380010046016405086a52f8601741a5836d06e216f44a7853d0b56096405482c309ba185c00994ed0f7e4f9c16e86f90ea9017600380592f86000435280a10046017403a9887058601cc16f82db00ff02443df4073804601d4c43882500ba0004ba78059000e263430b8017008e015402686dd025a01cc2d3807e80e75f0c121807311f225ac24440738142194c08f896b00e61bea03fc05d2a210046588801080eb017401180070a7a04fc03480750b56111a03ac9e700bb0004ba7800700b25f0c35280a100461f4ca68984d0d2e61cc06c83a110861bec2d9805d01c20c2c198810d01dd01764a786151235016601180070002016403a8053069609b41b683710c9e0efc1e681610b7a253c2d2805d0c2e00a4a768403010e16ac03f40878a7a2234242848101f615b203fc93d0481017602e81e280eb0164011807500fe621c4c6804d1b4501fe2d58f8700eb0004ba7802300b207bc1a6807f000e1c740008627108617344818035135e21e405140598046001c000805900a60d2c1b885bd0a7a52a202cc00700ea021c03a80990046046c02c8cf881c75234c0584c68133356c03ac0012b32008c00387d300ea621c04c807f069902663e9959929b6169c2ce83bd270a0d3424c89030ce101d63278337026604fc4588095012202f4166940100e901664cf84948047001c0009751004602641a7835104de09b4088812301421a94be1814d039204d407385b12712059c014840300b2038a0b3c0a1029a26040d88243009602ec448819e829b1f4ca6898730175048e04c800106a209bc003864f024653b42018c210293615c4b7412381ce0d44136826f2ea2044e09380bb806202ec45e405d817a0172088c09900020d44136826f069e5d44003862729b617341b381112f8615f49a994ed117a116405e851f09350446000834f000e536c1b385a70b9a0d44136826f0afa4d4c1b188bd139e025433880e72675026601180012ea2001c04c835101ce25f40898123009604b41d0811103fd04b61b6889106e9048e000800701ce044cba8824330b202840da86a52afa5344c268697010203841d086fb0092013c18585b3069e0d9c086821e8227001c42185a70d2e5442088ca0f1a561fca077c27911421a140778ce2821b42cc4ce868514de2c74c698ca081df325466b810d14f902660008023000e039c04c85a706ad0266000800701ce02641ab40e78bae033c4d2834e8133536c2e683cd069e039c1b385790afa03bc1b189ce8047001c000894f0b3e14f4011835104b202ec04c9445080621dc43e9397009502660008099000d02eec7c8161036a0f3c1ba409986a251cc29e859f129e5d44a22840300960804c7c81271161017619e88d08047001c4a7835104b209c402b9444800f000400380232e06245440983c72bc2044c1ba8285021e00c402a80470f2a063c02e93f323121b749b0862d0909017631897528047001c000802300ba014c1a58099028226bc2de802502220dc4897862d2c81) (ReplayFast.packedGroup 6 0x18e2678063296e2062009c001000e0c74010805d004600fc13686a1026a09bc2d685a32ea216a435295970ca6018c05085db00261b6c45e801b812202f4b5d40138dba012c009801b29da2584241406383e2133c03286dd04fa07a403140658026006c031c96b0905017e4b0848880bb008ca88403f9f0e008e0108001000e0c7401197032bc23b7c48a82b3057256943e980672782073c76f83c700ee04b4af640238042001c00080230d4a16bcc2694d10d2e168c1e786fb01c255fc0944023800e16bc00385a30042008c1a580070002017401f8127077e552a01fc02100ba09b40038023027604f4098864f03c600fa02ec0070042008c09d813112fa1d9c13880271399008e00385af000e168c00380012ea208ac093802104da09bc2d4864f063a00f401f861303c60b2c02e98f902c2069411e819d004604d400482a306ea0e8427e839312ca1e6a02ec0210002001c18e81e102d9008e0dc864f085e017c10696bd048e073407f849901860034acb83750742008c3f9867d1c1900fe0108001000e0c7445e80b902da00fc046891c807b16b400340238fe6172a010c001000e0d4401081d32bc10086003800106a227b40118021007a1a9446e88af09460cc42d181d303b21a84034837f2f86058a01ec0211636001a010c023000e0d4409d8131004216bc45786970b46078c33586dd08161f12010c0070b46001c0008351026204ec011974f03de078c32780210fa622f415880ab10c5008e0119645000d008e00380230b5e168c14c4023800e16bc115400b818e002a010c001000e0c744f68351027604c41a686dd04fa153c0b694ed090a120407d94a4801f16a4003400b812a02f406480cb13d6500401040078002001c1bc800b2e060f1caf0834d069e4efc76f836d035e095409b88fd2b49002e000800706f24d3c005800f27a6056c01196952cf200f4471834d30d200240cc403da7a6056c1bc983d307651f2011c00700021a34007c0010016001c1bc934f001e1e541d08023126a04bc09b834d04da22ecb23803d0b4223f4468830b01be5fa4859895c807b000400383791372002c352800f004624d409c8137007a0d3434e89ad0b62041c2f0958302f251e42718642807b1a744d687950ba2169c0d085ef128a32dc01480bd0c921ccc07c40238016003c34e800700021a941bc89b9004625f401e873b0b3e0174324807d2b5e115ca198271002e04dc02480d9033603fc8a2405d8d3a0de4032893f069d00f60058007001e008c4be869d135a00041bc89b9007a178406584ed2866229a01ec00f000e008c4be800130b216942a795d7007a52a2007c00100161a9400383791372003c49a8139025e04dc1a6959704da0db41b884cf0306017403180750b4232dc40c8653090625ac36188d080eb001c00083790d4a565c1b88183027216c403a88190396194a03ac4010806012a031c5a7196e20640f5865280bb534434b80e12afe0202007c0230002018c003934f0016003c1bc86a52b2e16741b683a100ba33ea031c001000e4d3c005800f00461a942ce957d032a042a02eca0f13f201743f9821700c60c3c859406399ce19dc672405d80ba1a14105405d97b219ec632400f80160004003934f004661644be800f00ba153c36e9359009626ec0a2405d800e1294000400f92fa61642d38299001e012a02cc9c70d7a4512017c09104420162005c001000e0de49a7802f00164f4c0ad967900ba018c471834d30d200240a54063800e00bc005800127a6056c1428379004660ec138405d90861734495400b805e0004003934f00460174005893504da09bc097812711f900f600b88a680170004003802f004601742cf934f0b3a0de4005811b026e51f4a54876706da0dc429997af0742060c19b807f2daa00f202ec023005e0004003934f00ba24d4136826f027204bc45d806300ea0a1c00498ad0586021c40c95b1304d021e4ad87a680eb000449a812f04de09b41bc934f06da448c1e696dd2b621d1c47b811c80c7001c000805d126a04e4011802f04da22ec09783791372195c0318287001262b47d9862d00ea1b7203fc07f320a62e43f98217220a3d6a03fc67d0cea3c8cc478f0280c7001c000805d126a04bc09c802304de09b40178379269e0db41e684072dba01fcad8806280ff001c000893502720de41b6812f005e0dc42038183079a195c4dc862911ea18bc03ac27d03d2120c2848f8680c704bc3a3811d29da191202ec00700460174005813728f901760178001000e0de41b88155001604e4203818302364d3c19b96d519f212543708c4b0cea3122017c0070c9e00041bc92ba80470004c1e80068017000449a800780460004b8195e1000e00bc087806300161d7c02e8369071e06ccb7d85d7124d017601180012bc2001c1e3805c80c73b7caf083c72b4a017602e8374805f00040119703000e578476f83c706a2095c03183752b4a0bfcb3c802f057a09bc43497010061018eaf0805da75e175ca5c4023800e0004011805d00f601d43ca836b06ca01fc031834d04de021c4d781410c5a0094b204087929e14f42b086390c5a51ec0a4406380ba01fcb2880230002001c02e807b00c601d203fc001000e008c02e807b00ea1e541b2834e80f7436449797e30ae2608203ac05d0002001c011828500ea01fc137823523ca)))) (q (q (ReplayFast.packedGroup 6 0xd2c03a859f015216acc2b90190b4a116c03e80d5014101d60089573017e0cac008834b30ae41cc054800500ea090c854807d0142206c82986bd0d861f240668b111a521f547fc8ffd201e107c30f8ad2819b482c90784651f8d02fe00880bf2ae616ac13440bf8022615c00280bf0b56167c2d2807d019a028205fc01130ae0014054807500fa028440d86bd0df61bf427182090bc2168405f40758022615c00280a900ea01f2073cbd717a62f1c5e581d51791004601d801081a31b04264401180220d42066d62f01a261da008c0110ac2039c00880a90b560334829807d0b3e035602c80d481cf004403e835101c304fc05080df8b5658da066c5a5002301f405480110b5e00ec21680cd0142414c02c80db8b46035637d80d1820e493a066c5a9002300441a840bf885a16c4b94873b228a0164b178529017761ac37e407580ea02fc8a24075aaa2117482989c4802301f40548005127a1364412988708b60a3405d80cd0486271c050805900ea45e41108010819b02a403e84d9104a116c49e80a1017f0164b9740bb904a116c49e89c7014202fc26180ba817f271c46180a081771b0c17040b98cca185a053d8a701a6029a05ac01902e902b63b9849881572fbc0a38c448153194400286f30711029e07e833c814b030ca6440a1ae52451204dc221011902663408a3881230c6c66d408d94a61a045354087a8be5d9c37e40819622298c0668a5880ff2f8c0a38c1080f7305c5328b13180a5ccc628407780ee0c3c9e1407797b20c546334075ade61b0c3bd40738a1a120a034c96111021b12033cc3f18aa2c5c60c97331811019633e868517b9017620f843b0dca4df48c087e10b66203c02e86fa803f3f1c91191e920be007c907406389220afa02ec6891129016e30d85fb0cfa0a9201fc2b330a6029c04883992fea325c01a84910cdd00f634b984d157a06dc1e840338d2e210a014c19711a9008e9e4800080435504000401b80b602fa009c3d31329003e079886e8017005c0054003b09e06ac00182448013373c21c8db6800f1bac000c001000e0c74009800f00365c0c1e395e11dbe06a40109079055e214c3a387e329da100c48b802300120f1c18e83c512260d44a5281072971008e1e38fcf103100861e391f52c89006e00385af000e168c010800f00260004003831d004659e401486a5287e1e54be189ad0d3a16b423a80a108c60b2c13686a1026a00cc05e801b048e0d2c01e9833316e4d9cb2d807d0a52451201ec8710d0621fa019d7c30ada1efcb5a40298046008400980010052049c1bb83bf00f60db200dc0c701260c74ba8801a8053008c00980070052223c00080212cf2019c1428159069607d2014c001000e004c01080230b5a59e4007831d06a209bc13680310fc615240b0881728f64d74c2b807d0a4e00ca011c021001e004c0008007063a008c3ca89ad0b5a11d41e781070bc22554a0080cb09da138cc84807d29d24512011c00f00260004003831d0046005c01480bd019616b40f482cb280214b436e818f156a18ac24140238042004c003802304da00f40338821315a3e1a01ec001000e004c0078021004600f418e803f121e00b40a8805d069e5e9400080070026003c0108023007a0c7401f890f005a054402e826d02ba018c37d86a10bc2138c09a84ed0905018e00780d1002501761a7826d04de0ebc18e86ad0d5e1a9c181805d00c60304a00822e80c709bc06c80a505ba04d40748ab480bb1abc35688f50c62045c0ae80d9014a077c9a082dc807f001c000834f004209b413783af001e004c18e8747006221f4a76805d2f4e1ab435786a7060600fa02ed4ed062e052201fc657026a120ca3089d90a59008e00083af0042003c0098007063a0d344f68351026204ec447888704fa0dfc2a794ed2f4e1ab435786a70606071c40c86570906518429680f505b1008600385a308aa004c0038001004259e411589ad0d3a008c4478067050a01ca011c013004208ac34e89ad2f861e540009679069e0d9c1b280732cb6590436d882f0af500860009599001e004c01086a50f2a26b41e781568043001c2d68013004204c409d888f110e0dfc2a78271000253b4009834d2f4e004c3538cc2804350dc0009599000e0c741a885ad001e004c4be975f0a9e0544a548847009e008437d86fd020e0f3c1239920804323d4a79848480270004003831d06aa0084131802300260e2cb8183c72bc25a4476f8915075e06a4ad282570a0e0dd443e96452e924f040a1907905a222f4018840d29da16bc01f86fd0dfe28bc2d980db039e017436689610291017635986bd023e01ac02e83ed1152247cc61821907e5017607586f1107620f43bc874f02fa05ec02e829f05420b14173806306461e1c3c287250f42026c813908480c708641ea80d5210a4b24961405d94260864505403f878e234a009c0130b5e001a009c02300420004003831d007e1a94acb8013026204f41a5836d06e25b5c1e797c3196e017413686a103ba04d416e87bf0052012c2b885730df61afc40c40138002001c0108023007e1a94acb831d002600ac0128019005a2604c2c815d0d4216b409a890f02da258424194e129c6117a009c0012ea2001c0108023007e16a43529597063a168c2d6805d04de09b435081350026018c05097c30bb6006c3df96b501b1) (q (ReplayFast.packedGroup 6 0x20b4574405f80325d243b38053009e012402b800b012a017a035c0192e921d9c029804f0092015c0058095025601ac02fc1df034e017a035c3890446143c244401d8ade20ba005c00b0001006612b82bb2afe5fbcb78400b8ece013c02980190016030ca9b957d2b5203f4035400b80a6586412d8005003a095c04a906300160aecb78869b0d91002eb0c964527760d3cb9a800b0d921a648098881142e2ba200cc76700e616a4029961904b60064b0c96450b5e4eec1a797352962493cb17800b02ca15f2039c76700a6013c06180ff2a6e55f4035c1df072e6132026c0c301820f4201cc37f26b100a60fd81fd0dfd007e0698090800700bc326864b070a118408d834b2ed600e4b81801f00d6534ca52948d08fe11dc23e818b008e030c147804d037604c42d482e10b5e59140018245020e0bd4014808d014201cc3a587dd2a922882039c17f02f602ac10c807e805300a404084bf00e6022cafb912d013e5f2a045c31b061e29ea040cadd0d0a29ca014c02900e627fc03a95490fca1d440bd856724ba0a4c921402980524a2c948929520ee0c7c947404d808e2094c4388db135e0e7c30b824d0cd2013203ac07506360c4c64d407599aa0c3c70d4073a48e4a5c1499266803f00e4b81976b069600bc326864b070a021cb1d838f0152023c03a801f027616bc65b807309060204aa1809b044204645ec8683179d02061a588dc803f007c11083a4803f02a40478243310e209423082211622022c28484831262131430b8103006a007a03ac0a9071e58ec19b8075010200fc2d087b4811f171c24185a7196d022e11080a12242051c43a4039870a00e404594a5282216a4c3b85a3020d022e01c976b069600bc3268385011e02641d2864b0c9a022c043822080e75af403940998c96193404580870442076404581dd013102a6a7689c0814330a43418c46811f16a401c408b80ea16bcb198081996e03a42414073996e01ca01cc34b005e19343258385104a621c00b803929a65294a46941108fa5e74061861707a20b8437e8663009b038c1154039805e192c41289c1310e0a34bb5834b0c9a0e1423080390116120c27a808f0742540c02682210101013612188251382621c14682211622028430b86a1009a26ba050c221014245e400f408fb10e0a34b2486fd011e02a426586a105b6026a054c6ab28c245e4170809a811f090cc43828d104a028430b84cb0d4226bc110804d809a0b6c04740a18d565184110917901330b84047c11901cd022e1219887051a046c65b85a1098a023c0458093aad20bec048c0c10679023e12196590dfa0304b5b808a807300bc32588251382005cc43828d2ed60d2c08d864d070a16749aa86dd0c2e169c65b84830a4217d490b80392a06022e170809b044204645818bd517962f243ad8bc680731bfc37e85d30069005e00b8025028100be00885ad000a0e2401795730de600141c4800b005e0044323985700fa022c01c407b873a4512013c07b1875004600283890de600bc00283890016009c008807d30ae023c02b80de811f4e7c2d5852701164512008c005004e090c1c4800b005e615c9cf801100fa023c854816902d658a405a992d26ba4512047d39f016200141219857273e09bca5b808b019a070c694408b8c5e11b2013c5a5004d00a60488c9d1c51009e0028389001600bcc2b80110c3a01f4101859d0ba26224013809304020e2c69c963b071e0bbc31081b301b24c9416285a7016a517447a808b228a1bf426490a92a9e1f2446f802905da094433082a70faa0cfa014cfe324f2119493a40278ba262242ce807d30ae4e7c002802930b225f4ad7854f228a23d4a5486fb009e023c27d90a9004d00a69cf80050b4e00a47c3408b8ed617d4c449144805f00441a840278132293a008c00507121bcc002838900164e7c008813d127a0d2cc40802700fa00bc3198039a28a16a41ce402f80fa04f4c40939f127a16a411085af0165009e008813d000a0e240059881273e24f403a85af311201f438f9144802324f41a5800b000a0e24008802701920a2405e8095273e0cf40174011800a0e24379800b06960044488813f0e8e25a2008c0050712002c9cf893d0696199c4129881002200e4121807d014252cc0668b11326e088412d9563073100e6002838900160d2cbb5801131022094333893d00fa1674b1d838f0ba24d542c49861093e0a2406c845701f223d407a80ff0202146c0458221007203343f591551ff24b5494592e703ca3e62008d881104a199c9cf893d000a0044121807d014252ccc9680cd162261dcc1a934730520882050c243228a11a431984571622088403ac0d728dd00469cf85a73102209449e80050b3a17449aa80f911ea5dec05d852a801700141c4801100ea4d7c1a580a90142002a054c8af2dfd02863288011000a0e2403a935f0696031c06480170106009c14680cb012a118cb7f802e80eb00440639703000a03241e8802502d2005c0418027051a02f411f807500220014b818027051a005c04180a10b4a00140089703004e0a3400b8083014216ac2cf80cb017a14a4070891910da261c4c58947131e235c45140a1817a031c11f80c907a200940b48017028201d6854838c802301d42d680a9002201d42d7842d30ae01f4050881b0b521af406d4075802201d42d582690022) (ReplayFast.packedGroup 6 0x28e4537821714e9015e0fb8a05163900fe027827b1a4e084ca239772802b002c1a880010de616bc03980010b5a32dc09d837b304a00541c3864d00060174041807d143e42f4be180592d7219acb2240158b5e002c03980010b5a22bc00a88dd01a2534c045864d00ba248200ac35100170004039837b070e00141a5803f26be015c04c802f30ae0174444800b00ee005402c807c8017026401f800100e60dec1c3802f2f86002c4be96b9299e591202bc057000100fe000803f00af100c9cd8057011d00fe040803f00de130c4e9406f800201cc1c38081007e523404c806e810301cc0008387000a0644014823f01fe4e6c037c07d00ba451201fc001007e4e6c0008073070e0decb76802f00ba09fc100838f2eaa06ca01fc073069600041bd8387007e5a341c7970307360264017805d00de21342859445063101be0398001070e026402e985707c900fe000939b007d018e0468aa6807f01cc1a5800106f60e1c002802f30ae00fc02e807d228a06fc3a48059288a16c437e8841096e0c0405594cf30b250c4854818080bb0004039837b070e00bcbe194ed273e1162019c403310216acae7400980c600240378aa10066169454a403380c60024000939b00fa2a6c33b8a9f273e00cc54e805d152d01be03180090cfe169c5494063953601bc1758063153e19dc54d40638122178c2d08697309a1bec1d082090b66025404087430782018c2f04095947a2a3c10b83d90f5a2004b8a40918b5e0baa037c67d154100fe37b85cd10860dec04d8010802b1bf437d8209002a2104ab4806f06021b24326803e802b58ec37e86fb0412024401789812f8615b42e787bf01461b2400a8c15006209b417040918c9a25843d9897e80ef4e6cbe18697309a1bec55e87bf0d92305416e992f060220e2033c53d00ed019603285af01ed001600283850c9a1bd2032c3a500ca4e7c00040658002299c033807d000a29641d286b300ca297451b8a650122298c04a805d14bd0246532867700ba29a452f98730d2e298437d85370b660242033d39b0749019653286830b56296a020d5df300a1bea003c04118be032c60c806500fa027c58b821701a629ac121800700ce634461f40678b560d642939218800f032c60c80c901a6019404f8b1711d6019c099813f01420ffc0038c55018e312c29e894f110e0054c78400780ce04fc099800718e6019447589670e8e02da050c11b019630640648bf501a629ac032807d0082317c04f8b1718120e8c3ad84f118aa16841ac40678236032c60c809f162e019403e804118be30fc0508c350b4230fc0658c1901a629ac0208c5f013e2c5c10b8c5500ce4e841c787e530c21ebc4a8839a8143264c20d87ba813f16b40038c73013e29ac1c3806500fa01042d783590389027e032807d0082317c61f80cb183216bc61a96c708361ff43ee84390b463152032c00718e602842d7804118be034c53580d5000e31cc06480cb183202842d58c3f0de61bdc04f8c6704322c5c1218067024243240eb897100c90356020800718e6032c0698c1918be29ac10c80c917ea17a4625814703aa302406a838f22421bcc12196bd048e5dbc32585af2c6603fc084848281ab032c60c80c917ea034c535804118be312c0ea8c09071e051c2f4821922425af42cf85e113ea3152069c0072a8231ca065c007070231ca064c007279231ca063c04118be085cbb187fd100a1fbc3d7945313560f640ce961b181101062d38040812b536c42186f70de6169c2e680a1012a004205fc173140d0206a68808081771384a1e40b580a6038a059d7b1321502ae18481b6802b151c00a40a1a736010204fca6b0b3a175c2d1859f324a401c62f8243162e30fcc128473024228aa045c6f3000101be37c82092ad21b1a01fcc1505b900f60d189588047076c41482e08013008c6eb925b0e7a300c0458d0b0b5e001c6ef806f1bb21b9c13d85fb0012204431286230d124edc6cc80050876371401f8265007a322a004c0071bbe4e6c004408b8cee376a037c6470d2a5cd4bfb86c68013375c6cc86831b561f742d085ab0116107c004403f9a1637642fd806f10161a0c30d8dab083e16ac01f406f84f61dd441a829f27a201bc6ef95411531026e37986fb30ee1af42ab4095812a50c408a802d0d2615da04ac57d0c5e4162048c1932b65023e84495ae811700049e4803f8116272404a8efd0002222477b8091199a023c01f40958cfa3bda047c00100e60e1c6a790731df20244666826f1dee02540478099a736000204acc39159e399c041806f1fb9024616295ca807f00fc047c67d1df900fe00098a100e60e1cb318683273600fc752802f0b5e00f201fc351007e0744428408d959e085c522408b87020002044c01915d9020604486970b0100462d485f72792008437986f7002202042bb857d0a925222040d4ed0d2501fe9078fc708ce486203bc07300d70dec03540738dee0002035c387005d01a603b8e45182e0c4c651405f85be0b8417b884e80a711f4b87404f82de292c00982151c7100665d882151bea38f2005c00b0032193400040198ece012402b800b2eba1d9c029804f0032095c00596452e9201a49cd805e80d3025403481df2a9a069c44189610d321b12034c225046601a202fc01900d6017c3b3804900ae002c18e96bd00e6148c2444073812a))) (q (ReplayFast.packedGroup 6 0x4f24379800b0c96021c37b8385000a006c13d91e9014e494200dc67d1da1006600780010dee0e140a740138b9e17a42ba815f30ed004600780050455003e004800100164f2437b800f304a173ca1b80010de6192c9e485e90dee173c4c085490dba057c01296ed304a0e14511835130ee15d40088483096e145c284803531f5004605a86690269003e00580010dee0e143798005001e523423b80b5012e009c00882dd05c2095c024801f0ee65d540184011803a000400286f7070a003c01386f3279216bc0058477016a025c2d58011291a090c00c801f05c2008c00d8012804f523419b936f00bd008e8f9913f02e2437200dc01900021bdc00586f3001e52341c285af04864f243258087000a0c2c00f82e1003647a414991dc803f000437b86f3016a57f42d5948d070a4f2402487732802030419c85a105ba127c15988aa8033000437986f7279216bc007800b08ee02d404b85ab002252341c282430c96021c00280cf0afa287c2bd97550b6646241a8804926de00c413693770026006403a801f00a2008c1878990804733a41a98b26803f0c4c18d8b1d1942327cc8b8c84803702241898056803347cc01f92508027090c58891f3000e19f40344011808e621c50e8002801f16ac00086f7070a16bc121801100ca42a41a58b1100121bcc005864b2792005c0019643001e47cc00086f7070a001400386f32792000c1a5830b013a008c16d96bf13020acc15686651081004600086f7070a16bc12193c90de6002c3258087000a004c00890a90036000437b8385063619f4555401180260c2c00086f727921bcc005864b010e0042009c0010dee0e142d7800927921bcc005864b010e0064009401b8112009a009c001001616ac37b83850b5e090c85484a100124f24379864b010e118400f82c5003600cc694806300760b14250801328aa00dc835908b204a106402040139fba3fe47c98fa71f06010c0f29513082609ec0094041858a12840729455052a3f9438d803b206a419408282d1236241ba01dd42906a100ce7e391e928aa0a5482f942923b9006e12191f3048642a46948063227e43749288fe7251602fc082841904f609d43fa801a803f000437b8385048642a400ec005016100661a585ab002e000cb218221001f16840028337003e003c4b880930dfa0bf42208153098e1c1c16f400f800a0cdc26593890dfa1324263800f012500461a58220801300049e486f300161bdc2378009304a0154008842900065d5486740118012158465b4009803a00049e480090bd21bcc00580530c96021c37b8385000a090c85480650022006433e802795161aec57c401995de1aec543401180021bdc1c28005002100261a8800100161bcc2379007003a4f2450f84110c96021c37b8385000a098c0138201003214f42d58041129e012c2bd85dd0bf2050c0048033000e0a94c7b800500762ee46bb8f531c8a03b4394403b800a016c404878d0ff2161c3ab4033806600ec33e8b1317e2305c62c991518a100ee33e8c04806763d4019804f0076011402d8bb51c82644c79e4045901a1ebc8b6867f1c1100ee33e8d72806700cc33e85be80670d0413d86e706c21e4c3bc880f053a1adcb25400984c60194004803327822274344803b0cfa19fc561403b95162abc3f68af8804f000437b900727920e3cb8180272eaa06cc9bb887c804f173cb7680dd30b1006600086f70de6002c237810904c60e14803801d048610449e4864b010e00141008027258e17e4262803300760064003403b848600ec33e84fb1625006600c805109f601145b340519a2237ac0288b54808b13ec59f990f177900ee121867d09f62cec5b08bb5169e0c6ca6b40338486019400480330c3620243c6867d15162abc8568af880672bbc5248051150d009e00086f70de60e1400e82432792014c00285cf215202c4093856910f900762d685af0211002e00086f3000a194400093c90dee00bc00585ad0e461bcc002807d004e0d44ab9801c804f0004379807d27921bdc017800b0e460014019801d80f60056b3c85e70c5e007437d400b80021bcc00286510016000437b838504864f2401786f3000a179c03e801506a224f4019806100ce199c0088469326e14bcc148fb8802b090c017834b30ae0054ab9801108d264dc29780c321e23f1c8f9829723d100460088088802b16ac27f40118cfa34a2005c0010dee0e1412193c9005e1bcc0328b1100fa002c0088351127a00cc03080cd0ade01c2008c0010de64f2437b802f0696615c85485cf0a9242449ae80cc801700043798651000b0004359800500e60e1c1bd800b002a022c3268647005e01f404397c30022090c01d8b1100b2009c90c91dd23e647a4173805d008a5c3c82f920b09621c4202ec07f29be11a2013c00100e60e1c002801501160dec326802f0022090c01d8b1100b2019403e800b0d66602c35e86fd2faa017442080a5060216ac7e391dd23e6009c8f7806d0cee521202ec00100e60dec1c3808b0c9a00bc35e8abd2faa004400a800b2d1a5c0c1a8805d0a16629403385b0802319342e688430d7a004201dc0010116193403e800b007601bc361835100ba00cc8a2406f800201cc1bd808b0c8e021c005822100770004039838701161934005803a80b30004045864d00fa01cc1c386c32fd6017403f405780ae) (q (ReplayFast.packedGroup 5 0x84379837b27b200bc00a84b880070004003859d00e6000c00b80c5017a0084379834b0036007c00980050ca2007400480250b4a002ca46819100f217dc2e6803904e20b7405784fa8017006400d807300060d2c00086f3001e008c00b801b00e6000c1a58001000e008437990a901e20014328859d018a02b400f8019070a0424241800d015217344e79353305a01a4008800b1c1900969b787cf215100760028001000e008403986f3002e19442ce80030696006c00f8013070a0dec100804d29b602a400e8483291a064427d401d800e000c20185a52ebd004e00380130039008e0e08fe6803b00840028343003601cc001834b0002001c01086f30b3a005c06280ad003e0074a4680f12151007ec0580ff21510076039800306960004010801900360e14002801d003e00345c1867d16f9007e0c8936f0045007600e801f0636099a00fc68316b500765dc831b16c1006e0398001000e0084379838506f617a42e7811529b6210c015802d0dba23d405c82828033001c00285a70109004e20185a50025005e03980030696000400380210de60dec2d485a5003201ac2f4864b002e02a4a4f90a9090600a41db4019800e169c03980030696000401086f306f600142e694db294217dcc0580bb215215dc08a85ce802f100c009c5a70595000e00385a500021bcc000807306f6001c010859d000a000c2d485cd29b6210cb988351304a621c412801726a615f442b85a70c5e0d8c349933b0d6211cc33885f7105a468c051822a80230c6c18786831989000e039800106f600840018350801f0004039837b000e008404395a127b2210c017400780025504003400b86263262004d63b000a1bfc37e839b11a654ec0594007800a003c01e800f00024f240028019024a003c002842f0032003c00086f30016192c00282a5000a000437b838500320024009800704f60042009c089043216b470d4009800a0064003800f001200049e486f30016192c04386f7070a004c7228d231c1a392421083908027006400780050aa2001c004800127921bcc005864b010e004c10c890115f20e4454540138032003c0028001279204940078005085e00640078005000e0004379800b0c96004413d82a480230044007800900024f24379800b0c96021c37b8385000a47a401480a72ede589c1108fdd024e120c1a581c1003e004a00cc00f000a021400780190036086400e401fac760e3c008800f001200049e486f30016192c04386f7070a0014053976f04865af4b1387cb044241e4241992f04da02a4a76865a803b0014217401b8cfe003c00093c9003619f46a1401b80320c6c33f800f0002) (ReplayFast.packedGroup 0 0x70b4e001c2d4802100020014001842e8003006c0398001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39254 : (runProg 6 (evenMask 217) (s39254,get4 s39254 0) p39254).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3958 := (m.poolC true [52] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h44 h52 h54 h64 h84 h89 h90 h94 h108 h114 h123 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u110 := (R (R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126) u128 128)
  have good : Claims4 f s39254 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3762,Z6869,(R u1 Z4 1)⟩,⟨(R u71 Z745 71),Z4659,Z7456,(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),(R Z5107 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2516 57),Z5595,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R Z190 u84 84),Z4030,(R Z6996 u28 28),(R Z190 u84 84)⟩,⟨Z938,Z4801,(R (R (R Z7693 u28 28) u44 44) u108 108),Z938⟩,⟨(R Z1865 u108 108),Z5218,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u62 (R u54 Z2787 54) 62),Z5684,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨(R u71 Z370 71),Z4228,(R (R Z7163 u44 44) u108 108),(R u71 Z370 71)⟩,⟨(R u71 Z1169 71),Z4901,Z7834,(R u71 Z1169 71)⟩,⟨Z2048,Z5419,Z2048,Z2048⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z5774 u114 114),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z573,Z4474,Z7299,Z573⟩,⟨Z1430,Z5008,Z1430,Z1430⟩,⟨Z2295,Z5504,Z2295,Z2295⟩,⟨Z3524,Z6726,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3825,Z6895,(R u65 Z26 65)⟩,⟨Z783,Z4698,(R (R (R Z7484 u44 44) u52 52) u108 108),Z783⟩,⟨Z1729,(R Z5130 u84 84),Z1729,Z1729⟩,⟨(R Z2634 u52 52),Z5618,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z271,Z4074,Z7038,Z271⟩,⟨(R (R Z996 u28 28) u52 52),Z4823,(R Z7742 u28 28),(R (R Z996 u28 28) u52 52)⟩,⟨Z1924,Z5240,Z1924,Z1924⟩,⟨Z2858,Z5708,Z2858,Z2858⟩⟩,⟨⟨Z453,Z4338,(R (R Z7198 u44 44) u108 108),Z453⟩,⟨Z1205,Z4930,Z1205,Z1205⟩,⟨Z2074,Z5439,Z2074,Z2074⟩,⟨Z3357,(R Z5802 u114 114),Z3357,Z3357⟩⟩,⟨⟨Z609,Z4502,(R (R Z7328 u44 44) u108 108),Z609⟩,⟨Z1553,(R Z5030 u114 114),Z1553,Z1553⟩,⟨(R u126 (R u110 Z2382 110) 126),Z5529,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3606,(R Z6754 u28 28),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R Z6922 u28 28),(R u1 Z42 1)⟩,⟨Z806,Z4739,Z7547,Z806⟩,⟨Z1787,(R Z5155 u84 84),Z1787,Z1787⟩,⟨(R Z2663 u123 123),(R Z5638 u114 114),(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u71 Z320 71),Z4111,Z7073,(R u71 Z320 71)⟩,⟨Z1074,Z4852,Z7769,Z1074⟩,⟨Z1963,Z5263,Z1963,Z1963⟩,⟨Z2914,Z5727,Z2914,Z2914⟩⟩,⟨⟨Z488,Z4364,(R Z7246 u52 52),Z488⟩,⟨(R u57 Z1248 57),Z4964,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2117 121),Z5457,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3424,(R Z5825 u114 114),Z3424,Z3424⟩⟩,⟨⟨Z657,Z4546,Z7377,Z657⟩,⟨(R u127 Z1588 127),Z5051,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2424 u63 63),Z5549,(R Z2424 u63 63),(R Z2424 u63 63)⟩,⟨Z3647,(R Z6783 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3990,Z6947,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z859 u89 89),(R Z4760 u84 84),(R (R Z7619 u44 44) u108 108),(R Z859 u89 89)⟩,⟨Z1818,(R Z5176 u84 84),Z1818,Z1818⟩,⟨Z2735,Z5661,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z337 7),(R Z4162 u84 84),(R Z7128 u28 28),(R u7 Z337 7)⟩,⟨(R (R Z1128 u94 94) u118 118),Z4879,(R Z7810 u52 52),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u71 Z2010 71),Z5289,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3021 57),Z5748,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z535,Z4434,Z7278,Z535⟩,⟨(R Z1365 u28 28),(R Z4985 u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u110 Z2180 110),Z5479,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3458,(R Z5853 u114 114),Z3458,Z3458⟩⟩,⟨⟨Z705,Z4610,Z7412,Z705⟩,⟨Z1637,(R Z5088 u84 84),Z1637,Z1637⟩,⟨Z2449,(R Z5572 u114 114),Z2449,Z2449⟩,⟨Z3712,Z6817,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3775,(R Z6876 u52 52),(R u1 Z12 1)⟩,⟨(R u71 Z751 71),Z4668,Z7463,(R u71 Z751 71)⟩,⟨(R u65 Z1701 65),(R Z5112 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2524 57),Z5603,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4042,Z7009,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z964 u84 84),Z4809,(R (R Z7701 u44 44) u108 108),(R Z964 u84 84)⟩,⟨(R Z1870 u108 108),Z5224,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2825,Z5689,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z398 1),Z4235,(R Z7172 u52 52),(R u1 Z398 1)⟩,⟨(R u71 Z1175 71),(R Z4908 u84 84),(R Z7842 u52 52),(R u71 Z1175 71)⟩,⟨Z2057,Z5423,Z2057,Z2057⟩,⟨Z3319,Z5779,Z3319,Z3319⟩⟩,⟨⟨Z580,Z4482,(R (R Z7303 u44 44) u108 108),Z580⟩,⟨(R Z1445 u84 84),Z5013,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5513,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3547,Z6735,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3837,Z6902,(R u65 Z30 65)⟩,⟨Z791,Z4704,(R Z7491 u28 28),Z791⟩,⟨Z1749,(R Z5139 u84 84),Z1749,Z1749⟩,⟨Z2640,Z5622,Z2640,Z2640⟩⟩,⟨⟨Z292,Z4082,(R (R Z7049 u44 44) u108 108),Z292⟩,⟨Z1046,Z4829,(R Z7749 u28 28),Z1046⟩,⟨(R u54 Z1930 54),Z5247,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u127 Z2865 127),Z5712,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z462,(R Z4345 u114 114),Z7203,Z462⟩,⟨Z1212,Z4935,Z1212,Z1212⟩,⟨Z2078,Z5444,Z2078,Z2078⟩,⟨Z3376,Z5807,Z3376,Z3376⟩⟩,⟨⟨Z631,Z4514,(R Z7341 u52 52),Z631⟩,⟨Z1558,Z5034,Z1558,Z1558⟩,⟨(R u126 (R u110 Z2390 110) 126),Z5534,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3615,(R Z6762 u52 52),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3895,Z6926,(R u65 Z64 65)⟩,⟨Z810,(R Z4745 u114 114),(R (R (R Z7562 u44 44) u52 52) u108 108),Z810⟩,⟨Z1792,(R Z5161 u84 84),Z1792,Z1792⟩,⟨Z2698,Z5644,Z2698,Z2698⟩⟩,⟨⟨(R u71 Z325 71),(R Z4124 u84 84),(R (R Z7078 u44 44) u108 108),(R u71 Z325 71)⟩,⟨Z1079,Z4856,Z7782,Z1079⟩,⟨Z1977,Z5268,Z1977,Z1977⟩,⟨(R (R Z2928 u118 118) u128 128),Z5733,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z509,Z4382,(R Z7256 u28 28),Z509⟩,⟨(R u57 Z1254 57),Z4970,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2125 121),Z5462,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3430,Z5832,Z3430,Z3430⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4564,Z7383,(R (R Z678 u30 30) u46 46)⟩,⟨(R u127 Z1594 127),(R Z5059 u84 84),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u127 Z2430 127),Z5555,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3654,(R Z6791 u52 52),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3998,Z6963,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z885 u26 26),(R Z4764 u84 84),(R (R (R Z7628 u44 44) u52 52) u108 108),(R Z885 u26 26)⟩,⟨Z1831,(R (R Z5181 u84 84) u114 114),Z1831,Z1831⟩,⟨Z2764,(R Z5666 u114 114),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z342 7),(R Z4178 u84 84),Z7145,(R u7 Z342 7)⟩,⟨(R u7 Z1137 7),Z4884,Z7818,(R u7 Z1137 7)⟩,⟨(R u71 Z2018 71),Z5295,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3034 57),Z5757,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z543,Z4444,(R Z7285 u52 52),Z543⟩,⟨Z1375,Z4989,Z1375,Z1375⟩,⟨(R Z2210 u44 44),Z5486,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3489,(R Z5858 u114 114),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z714 7),(R Z4627 u114 114),(R (R Z7419 u44 44) u108 108),(R u7 Z714 7)⟩,⟨(R Z1653 u94 94),(R Z5092 u84 84),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5577,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3719,Z6836,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3786,(R Z6881 u52 52),(R u1 Z17 1)⟩,⟨Z768,(R Z4680 u114 114),Z7471,Z768⟩,⟨Z1712,(R Z5118 u84 84),Z1712,Z1712⟩,⟨(R u121 Z2548 121),Z5608,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4056,(R Z7020 u52 52),(R u71 (R u65 Z221 65) 71)⟩,⟨Z969,Z4814,(R (R Z7719 u44 44) u108 108),Z969⟩,⟨Z1900,Z5231,Z1900,Z1900⟩,⟨(R Z2849 u63 63),(R Z5694 u114 114),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u65 Z422 65),Z4316,Z7177,(R u65 Z422 65)⟩,⟨Z1194,(R Z4914 u84 84),(R (R (R Z7849 u44 44) u52 52) u108 108),Z1194⟩,⟨Z2064,Z5428,Z2064,Z2064⟩,⟨Z3326,Z5784,Z3326,Z3326⟩⟩,⟨⟨Z589,(R Z4489 u114 114),Z7307,Z589⟩,⟨(R (R Z1470 u30 30) u61 61),Z5018,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u110 Z2330 110),Z5519,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3575,Z6741,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,Z6911,(R u65 Z34 65)⟩,⟨Z797,Z4716,(R (R Z7508 u44 44) u108 108),Z797⟩,⟨(R Z1761 u114 114),(R Z5143 u84 84),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2646,Z5628,Z2646,Z2646⟩⟩,⟨⟨Z296,(R Z4098 u114 114),(R Z7058 u28 28),Z296⟩,⟨Z1056,Z4836,(R (R Z7757 u28 28) u52 52),Z1056⟩,⟨Z1937,Z5251,Z1937,Z1937⟩,⟨Z2874,Z5717,Z2874,Z2874⟩⟩,⟨⟨(R u90 Z472 90),Z4353,Z7221,(R u90 Z472 90)⟩,⟨Z1224,Z4955,Z1224,Z1224⟩,⟨Z2082,(R Z5448 u114 114),Z2082,Z2082⟩,⟨Z3385,Z5812,Z3385,Z3385⟩⟩,⟨⟨Z646,(R Z4529 u114 114),(R Z7353 u28 28),Z646⟩,⟨(R Z1577 u63 63),Z5039,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u110 Z2396 110),Z5538,(R u110 Z2396 110),(R u110 Z2396 110)⟩,⟨Z3620,Z6766,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3939,Z6934,(R u65 Z68 65)⟩,⟨(R u1 Z823 1),Z4749,(R (R Z7584 u44 44) u108 108),(R u1 Z823 1)⟩,⟨Z1797,(R (R Z5166 u84 84) u114 114),Z1797,Z1797⟩,⟨(R (R Z2715 u84 84) u114 114),Z5650,(R (R Z2715 u84 84) u114 114),(R (R Z2715 u84 84) u114 114)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4136 u84 84),(R (R Z7103 u44 44) u108 108),(R u71 Z329 71)⟩,⟨Z1103,(R Z4862 u114 114),(R (R Z7793 u44 44) u108 108),Z1103⟩,⟨(R u7 Z1987 7),Z5272,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2941 57),(R Z5738 u114 114),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z518,Z4403,Z7266,Z518⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z4974,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨Z2136,(R Z5467 u114 114),Z2136,Z2136⟩,⟨Z3439,(R Z5839 u114 114),Z3439,Z3439⟩⟩,⟨⟨Z683,Z4574,(R (R (R Z7393 u44 44) u52 52) u108 108),Z683⟩,⟨Z1600,(R Z5063 u84 84),Z1600,Z1600⟩,⟨(R u127 Z2435 127),(R Z5560 u114 114),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3668,(R (R Z6802 u44 44) u108 108),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z162,Z4008,(R Z6980 u52 52),Z162⟩,⟨(R (R Z913 u84 84) u114 114),Z4772,(R Z7646 u28 28),(R (R Z913 u84 84) u114 114)⟩,⟨Z1848,(R Z5188 u84 84),Z1848,Z1848⟩,⟨(R (R Z2770 u118 118) u125 125),Z5670,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z362 71),Z4196,(R Z7150 u52 52),(R u71 Z362 71)⟩,⟨(R u7 Z1146 7),(R Z4890 u114 114),(R (R Z7823 u44 44) u108 108),(R u7 Z1146 7)⟩,⟨(R u71 Z2023 71),(R Z5300 u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z5764,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z547,Z4450,(R (R Z7289 u44 44) u108 108),Z547⟩,⟨(R (R Z1391 u89 89) u123 123),(R Z4996 u114 114),(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩,⟨Z2228,Z5492,Z2228,Z2228⟩,⟨Z3505,Z5866,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z722 7),Z4636,Z7437,(R u7 Z722 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5096 u84 84) u114 114),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u110 Z2484 110),Z5582,(R u110 Z2484 110),(R u110 Z2484 110)⟩,⟨Z3737,(R (R Z6846 u28 28) u52 52),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3820,(R Z6891 u28 28),(R u65 Z21 65)⟩,⟨Z777,(R Z4686 u114 114),(R (R Z7479 u44 44) u108 108),Z777⟩,⟨Z1720,(R Z5124 u84 84),Z1720,Z1720⟩,⟨(R u54 Z2566 54),Z5613,(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨Z247,Z4066,(R (R (R Z7032 u44 44) u52 52) u108 108),Z247⟩,⟨Z982,Z4819,(R (R (R Z7728 u44 44) u52 52) u108 108),Z982⟩,⟨Z1919,Z5236,Z1919,Z1919⟩,⟨Z2854,Z5699,Z2854,Z2854⟩⟩,⟨⟨(R Z436 u89 89),Z4324,Z7187,(R Z436 u89 89)⟩,⟨Z1199,(R Z4919 u84 84),Z1199,Z1199⟩,⟨Z2070,Z5434,Z2070,Z2070⟩,⟨Z3351,Z5794,Z3351,Z3351⟩⟩,⟨⟨(R Z597 u108 108),Z4494,(R Z7318 u52 52),(R Z597 u108 108)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z5024,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨Z2339,Z5525,Z2339,Z2339⟩,⟨Z3591,Z6748,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,Z6918,(R u1 Z38 1)⟩,⟨Z802,Z4734,(R (R Z7518 u44 44) u108 108),Z802⟩,⟨Z1770,(R Z5150 u84 84),Z1770,Z1770⟩,⟨Z2655,Z5633,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z316 7),Z4103,(R (R Z7064 u44 44) u108 108),(R u7 Z316 7)⟩,⟨Z1067,Z4845,(R (R (R Z7763 u28 28) u44 44) u108 108),Z1067⟩,⟨Z1954,Z5256,Z1954,Z1954⟩,⟨Z2888,Z5722,Z2888,Z2888⟩⟩,⟨⟨(R u90 Z482 90),Z4358,(R Z7236 u52 52),(R u90 Z482 90)⟩,⟨(R Z1231 u84 84),Z4959,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u57 Z2095 57),Z5452,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3413,Z5820,Z3413,Z3413⟩⟩,⟨⟨Z651,Z4535,Z7365,Z651⟩,⟨(R u127 Z1583 127),(R Z5044 u114 114),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2405,(R Z5545 u114 114),Z2405,Z2405⟩,⟨Z3639,Z6779,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z88,Z3974,Z6939,Z88⟩,⟨(R u65 Z847 65),(R Z4755 u84 84),(R (R Z7608 u44 44) u108 108),(R u65 Z847 65)⟩,⟨Z1814,(R (R Z5172 u84 84) u114 114),Z1814,Z1814⟩,⟨Z2719,Z5656,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z333 71),(R Z4150 u84 84),Z7120,(R u71 Z333 71)⟩,⟨(R Z1123 u94 94),Z4866,Z7802,(R Z1123 u94 94)⟩,⟨(R u7 Z1995 7),(R Z5279 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z5743,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z525,Z4422,Z7272,Z525⟩,⟨Z1358,Z4979,Z1358,Z1358⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5475 u114 114),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3446,Z5845,Z3446,Z3446⟩⟩,⟨⟨(R u110 Z691 110),Z4590,Z7400,(R u110 Z691 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5067 u84 84) u114 114),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2441 127),Z5567,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3691,Z6810,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z180,Z4022,(R Z6990 u52 52),Z180⟩,⟨Z924,Z4780,(R (R Z7669 u44 44) u108 108),Z924⟩,⟨Z1856,Z5211,Z1856,Z1856⟩,⟨(R u62 (R u54 Z2780 54) 62),Z5680,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u71 Z366 71),Z4212,(R Z7156 u52 52),(R u71 Z366 71)⟩,⟨(R u71 Z1161 71),Z4895,(R (R (R Z7828 u44 44) u52 52) u108 108),(R u71 Z1161 71)⟩,⟨Z2042,Z5307,Z2042,Z2042⟩,⟨(R u127 Z3257 127),Z5769,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4462,Z7295,(R (R Z569 u28 28) u44 44)⟩,⟨(R u90 Z1423 90),Z5000,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R (R Z2238 u108 108) u123 123),(R Z5497 u114 114),(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,⟨Z3512,Z6716,Z3512,Z3512⟩⟩,⟨⟨(R u71 Z736 71),Z4654,(R Z7446 u28 28),(R u71 Z736 71)⟩,⟨(R u1 Z1669 1),(R Z5102 u84 84),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2507,Z5590,Z2507,Z2507⟩,⟨Z3757,(R (R Z6859 u44 44) u108 108),Z3757,Z3757⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,(R (R Z6870 u44 44) u108 108),(R u1 Z5 1)⟩,⟨(R u71 Z746 71),Z4662,(R (R Z7457 u44 44) u108 108),(R u71 Z746 71)⟩,⟨(R u65 Z1695 65),(R Z5108 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2518 57),Z5599,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R Z191 u84 84),Z4034,(R (R (R Z6997 u28 28) u44 44) u108 108),(R Z191 u84 84)⟩,⟨Z940,Z4802,(R (R Z7695 u28 28) u52 52),Z940⟩,⟨(R Z1866 u108 108),Z5219,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z5685,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z386,(R Z4229 u114 114),(R Z7165 u52 52),Z386⟩,⟨(R u71 Z1171 71),(R Z4904 u84 84),(R (R Z7837 u44 44) u108 108),(R u71 Z1171 71)⟩,⟨Z2052,Z5420,Z2052,Z2052⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z5775 u114 114),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨Z574,Z4476,Z7300,Z574⟩,⟨(R u90 Z1432 90),Z5009,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2310,Z5506,Z2310,Z2310⟩,⟨Z3525,(R (R Z6727 u44 44) u108 108),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3830,Z6896,(R u65 Z27 65)⟩,⟨Z785,Z4699,(R (R Z7485 u44 44) u108 108),Z785⟩,⟨Z1732,(R (R Z5132 u84 84) u114 114),Z1732,Z1732⟩,⟨(R Z2635 u52 52),(R Z5619 u114 114),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z285,Z4076,Z7040,Z285⟩,⟨Z1023,Z4824,(R Z7743 u28 28),Z1023⟩,⟨Z1925,(R Z5241 u114 114),Z1925,Z1925⟩,⟨(R u127 Z2859 127),Z5709,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z455,Z4340,Z7199,Z455⟩,⟨Z1206,(R Z4931 u114 114),Z1206,Z1206⟩,⟨Z2075,Z5440,Z2075,Z2075⟩,⟨Z3372,(R Z5803 u114 114),Z3372,Z3372⟩⟩,⟨⟨Z620,Z4503,(R Z7330 u52 52),Z620⟩,⟨Z1554,Z5031,Z1554,Z1554⟩,⟨(R u126 (R u110 Z2384 110) 126),Z5530,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3611,Z6757,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,Z6923,(R u1 Z44 1)⟩,⟨Z807,Z4740,(R (R Z7548 u44 44) u108 108),Z807⟩,⟨Z1788,(R Z5157 u84 84),Z1788,Z1788⟩,⟨(R Z2664 u123 123),(R Z5639 u114 114),(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨(R u71 Z321 71),Z4112,Z7074,(R u71 Z321 71)⟩,⟨Z1075,(R Z4853 u114 114),(R (R Z7772 u44 44) u108 108),Z1075⟩,⟨(R u110 Z1965 110),Z5264,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨Z2923,Z5728,Z2923,Z2923⟩⟩,⟨⟨Z493,Z4372,Z7247,Z493⟩,⟨(R u57 Z1250 57),Z4967,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2119 121),(R Z5458 u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3425,(R Z5826 u114 114),Z3425,Z3425⟩⟩,⟨⟨Z663,Z4548,Z7378,Z663⟩,⟨(R u127 Z1589 127),Z5052,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2426 u63 63),Z5551,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3649,Z6786,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3992,Z6950,(R u71 (R u65 Z115 65) 71)⟩,⟨Z864,(R Z4761 u84 84),(R Z7621 u52 52),Z864⟩,⟨Z1819,(R (R Z5178 u84 84) u114 114),Z1819,Z1819⟩,⟨Z2757,Z5663,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4166 u84 84) u114 114),(R Z7132 u28 28),(R u7 Z338 7)⟩,⟨Z1129,Z4880,(R (R Z7812 u44 44) u108 108),Z1129⟩,⟨(R u71 Z2012 71),Z5290,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3022 57),Z5750,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z538,Z4438,(R (R Z7279 u44 44) u108 108),Z538⟩,⟨(R Z1366 u28 28),Z4986,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z5482 u114 114),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3470,(R Z5854 u114 114),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z707 7),Z4614,(R Z7413 u28 28),(R u7 Z707 7)⟩,⟨Z1638,(R Z5089 u84 84),Z1638,Z1638⟩,⟨Z2454,(R Z5573 u114 114),Z2454,Z2454⟩,⟨Z3713,(R (R Z6825 u44 44) u108 108),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3776,(R (R Z6878 u44 44) u108 108),(R u1 Z14 1)⟩,⟨Z754,(R Z4675 u114 114),(R (R Z7464 u44 44) u108 108),Z754⟩,⟨(R u65 Z1703 65),(R Z5113 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2530,Z5604,Z2530,Z2530⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4044,(R (R Z7012 u44 44) u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z966 u84 84),Z4810,(R (R Z7708 u44 44) u108 108),(R Z966 u84 84)⟩,⟨Z1871,Z5228,Z1871,Z1871⟩,⟨Z2826,Z5690,Z2826,Z2826⟩⟩,⟨⟨(R u1 Z402 1),Z4237,Z7173,(R u1 Z402 1)⟩,⟨Z1182,(R Z4909 u84 84),(R (R Z7843 u44 44) u108 108),Z1182⟩,⟨Z2059,Z5424,Z2059,Z2059⟩,⟨Z3321,Z5780,Z3321,Z3321⟩⟩,⟨⟨Z583,Z4484,Z7304,Z583⟩,⟨Z1447,(R Z5015 u114 114),Z1447,Z1447⟩,⟨(R u110 Z2322 110),(R Z5515 u114 114),(R u110 Z2322 110),(R u110 Z2322 110)⟩,⟨Z3550,Z6737,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3839,(R Z6907 u28 28),(R u65 Z31 65)⟩,⟨Z794,Z4710,(R (R Z7497 u44 44) u108 108),Z794⟩,⟨Z1751,(R Z5140 u84 84),Z1751,Z1751⟩,⟨Z2642,Z5623,Z2642,Z2642⟩⟩,⟨⟨Z293,Z4086,(R Z7051 u52 52),Z293⟩,⟨Z1051,(R Z4832 u114 114),(R (R (R Z7750 u28 28) u44 44) u108 108),Z1051⟩,⟨Z1931,Z5248,Z1931,Z1931⟩,⟨(R u127 Z2866 127),Z5713,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4346 u114 114),(R (R Z7211 u44 44) u108 108),(R Z464 u26 26)⟩,⟨Z1217,Z4952,Z1217,Z1217⟩,⟨Z2079,Z5445,Z2079,Z2079⟩,⟨Z3378,Z5808,Z3378,Z3378⟩⟩,⟨⟨Z635,Z4518,Z7348,Z635⟩,⟨Z1559,(R Z5036 u114 114),Z1559,Z1559⟩,⟨(R u126 (R u110 Z2391 110) 126),Z5535,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,⟨Z3616,Z6763,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3899,Z6927,(R u65 Z65 65)⟩,⟨Z811,Z4746,(R Z7576 u52 52),Z811⟩,⟨Z1793,(R Z5162 u84 84),Z1793,Z1793⟩,⟨Z2700,Z5645,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z326 71),(R Z4130 u84 84),(R Z7080 u52 52),(R u71 Z326 71)⟩,⟨(R u54 Z1080 54),Z4857,(R (R Z7783 u44 44) u108 108),(R u54 Z1080 54)⟩,⟨(R u7 Z1981 7),Z5269,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2929 u128 128),Z5734,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z512,Z4386,(R (R Z7261 u44 44) u108 108),Z512⟩,⟨(R u90 Z1328 90),Z4971,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u121 Z2126 121),Z5464,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3433,Z5833,Z3433,Z3433⟩⟩,⟨⟨Z679,(R Z4566 u114 114),(R (R Z7384 u44 44) u108 108),Z679⟩,⟨(R u127 Z1595 127),(R Z5060 u84 84),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2432,Z5556,Z2432,Z2432⟩,⟨Z3663,Z6792,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z141,Z4002,(R (R Z6967 u44 44) u108 108),Z141⟩,⟨(R Z888 u26 26),(R Z4765 u84 84),Z7636,(R Z888 u26 26)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5183 u84 84),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R (R Z2766 u118 118) u125 125),Z5667,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4180 u84 84),Z7146,(R u7 Z343 7)⟩,⟨(R u7 Z1139 7),Z4885,(R (R Z7819 u44 44) u108 108),(R u7 Z1139 7)⟩,⟨(R u71 Z2019 71),Z5296,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3071,Z5758,Z3071,Z3071⟩⟩,⟨⟨Z544,(R Z4446 u114 114),Z7286,Z544⟩,⟨Z1384,Z4991,Z1384,Z1384⟩,⟨(R Z2212 u44 44),(R Z5488 u114 114),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3498,(R Z5860 u114 114),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z716 7),(R Z4628 u114 114),(R Z7421 u52 52),(R u7 Z716 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5093 u84 84),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2479 u44 44) u64 64),Z5578,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3722,(R Z6837 u52 52),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3789,Z6884,(R u1 Z18 1)⟩,⟨Z770,(R Z4681 u114 114),(R Z7472 u52 52),Z770⟩,⟨Z1713,(R Z5119 u84 84),Z1713,Z1713⟩,⟨(R u121 Z2550 121),Z5609,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4062,Z7021,(R u71 (R u65 Z231 65) 71)⟩,⟨Z971,Z4815,(R Z7721 u52 52),Z971⟩,⟨Z1903,Z5232,Z1903,Z1903⟩,⟨(R Z2850 u63 63),(R Z5695 u114 114),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u65 Z424 65),Z4318,Z7179,(R u65 Z424 65)⟩,⟨Z1195,(R (R Z4915 u84 84) u114 114),(R (R Z7850 u44 44) u108 108),Z1195⟩,⟨Z2067,Z5429,Z2067,Z2067⟩,⟨Z3333,Z5786,Z3333,Z3333⟩⟩,⟨⟨Z593,(R Z4490 u114 114),Z7308,Z593⟩,⟨(R (R Z1471 u30 30) u61 61),Z5019,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2332,Z5521,Z2332,Z2332⟩,⟨Z3577,(R (R Z6744 u44 44) u108 108),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z35,Z3858,Z6912,Z35⟩,⟨Z798,Z4722,(R Z7510 u52 52),Z798⟩,⟨(R Z1762 u114 114),(R Z5144 u84 84),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2649,Z5629,Z2649,Z2649⟩⟩,⟨⟨Z297,(R Z4099 u114 114),Z7059,Z297⟩,⟨Z1058,Z4838,(R (R (R Z7759 u28 28) u44 44) u108 108),Z1058⟩,⟨(R u54 Z1940 54),(R Z5252 u114 114),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z2878,(R Z5719 u114 114),Z2878,Z2878⟩⟩,⟨⟨(R u90 Z476 90),Z4355,(R (R Z7223 u44 44) u108 108),(R u90 Z476 90)⟩,⟨Z1228,Z4956,Z1228,Z1228⟩,⟨Z2083,Z5449,Z2083,Z2083⟩,⟨Z3386,Z5814,Z3386,Z3386⟩⟩,⟨⟨Z647,(R Z4531 u114 114),(R Z7357 u28 28),Z647⟩,⟨Z1580,Z5040,Z1580,Z1580⟩,⟨Z2401,Z5539,Z2401,Z2401⟩,⟨Z3632,Z6767,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3947,(R Z6936 u28 28),(R u65 Z69 65)⟩,⟨(R u1 Z830 1),(R Z4751 u84 84),(R Z7586 u52 52),(R u1 Z830 1)⟩,⟨Z1799,(R Z5168 u84 84),Z1799,Z1799⟩,⟨(R (R Z2716 u84 84) u114 114),Z5653,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4138 u84 84),(R Z7105 u52 52),(R u71 Z330 71)⟩,⟨Z1105,Z4863,Z7798,Z1105⟩,⟨(R u7 Z1990 7),Z5273,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2945 57),(R Z5739 u114 114),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z519,Z4409,Z7267,Z519⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z4975,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5469,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3441,(R Z5840 u114 114),Z3441,Z3441⟩⟩,⟨⟨(R u110 Z685 110),Z4578,(R (R Z7394 u44 44) u108 108),(R u110 Z685 110)⟩,⟨Z1606,(R Z5064 u84 84),Z1606,Z1606⟩,⟨(R u127 Z2437 127),Z5562,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3670,(R Z6804 u52 52),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z163,Z4010,Z6983,Z163⟩,⟨Z917,Z4775,(R (R Z7650 u28 28) u52 52),Z917⟩,⟨Z1850,(R Z5190 u84 84),Z1850,Z1850⟩,⟨(R Z2771 u125 125),Z5673,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z363 71),Z4200,Z7151,(R u71 Z363 71)⟩,⟨(R u7 Z1148 7),(R Z4891 u114 114),Z7824,(R u7 Z1148 7)⟩,⟨Z2024,(R Z5301 u114 114),Z2024,Z2024⟩,⟨(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),Z5765,(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z548,Z4451,(R Z7290 u52 52),Z548⟩,⟨(R Z1392 u123 123),Z4997,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2230,(R Z5494 u114 114),Z2230,Z2230⟩,⟨Z3506,Z5869,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z723 7),Z4642,(R (R Z7440 u44 44) u108 108),(R u7 Z723 7)⟩,⟨Z1659,(R Z5098 u84 84),Z1659,Z1659⟩,⟨Z2489,Z5584,Z2489,Z2489⟩,⟨Z3739,(R (R Z6852 u44 44) u108 108),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3821,Z6892,(R u65 Z22 65)⟩,⟨Z778,(R Z4688 u114 114),Z7480,Z778⟩,⟨Z1723,(R Z5125 u84 84),Z1723,Z1723⟩,⟨(R (R Z2584 u52 52) u58 58),Z5614,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨Z268,Z4067,(R (R Z7033 u44 44) u108 108),Z268⟩,⟨(R Z991 u28 28),(R Z4820 u114 114),(R (R Z7729 u44 44) u108 108),(R Z991 u28 28)⟩,⟨Z1920,Z5237,Z1920,Z1920⟩,⟨Z2855,Z5702,Z2855,Z2855⟩⟩,⟨⟨Z440,Z4326,(R Z7192 u28 28),Z440⟩,⟨Z1200,Z4922,Z1200,Z1200⟩,⟨Z2071,Z5435,Z2071,Z2071⟩,⟨Z3352,(R Z5796 u114 114),Z3352,Z3352⟩⟩,⟨⟨(R Z598 u108 108),Z4498,Z7320,(R Z598 u108 108)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z5025,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨(R Z2347 u125 125),(R Z5526 u114 114),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3593,Z6749,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3862,Z6919,(R u1 Z39 1)⟩,⟨Z803,Z4736,(R Z7520 u52 52),Z803⟩,⟨Z1773,(R (R Z5151 u84 84) u114 114),Z1773,Z1773⟩,⟨Z2658,Z5634,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z317 7),Z4106,Z7069,(R u7 Z317 7)⟩,⟨Z1070,Z4846,(R (R (R (R Z7764 u28 28) u44 44) u52 52) u108 108),Z1070⟩,⟨(R u110 Z1955 110),Z5258,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u54 Z2894 54),Z5723,(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨(R u90 Z483 90),Z4359,Z7241,(R u90 Z483 90)⟩,⟨Z1232,(R Z4960 u114 114),Z1232,Z1232⟩,⟨(R u57 Z2099 57),Z5454,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3415,Z5821,Z3415,Z3415⟩⟩,⟨⟨Z652,Z4537,Z7370,Z652⟩,⟨Z1584,(R Z5045 u114 114),Z1584,Z1584⟩,⟨Z2406,Z5546,Z2406,Z2406⟩,⟨Z3642,Z6780,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3976,Z6940,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z849 65),(R Z4757 u84 84),Z7613,(R u65 Z849 65)⟩,⟨Z1815,(R Z5173 u84 84),Z1815,Z1815⟩,⟨(R u54 Z2722 54),(R Z5657 u114 114),(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨Z334,(R Z4154 u84 84),Z7121,Z334⟩,⟨(R (R Z1124 u94 94) u118 118),Z4868,(R (R Z7804 u44 44) u108 108),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u7 Z1996 7),Z5282,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2961 121),Z5744,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z529,Z4426,Z7273,Z529⟩,⟨(R Z1362 u28 28),Z4980,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u110 Z2167 110),Z5476,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨Z3451,Z5847,Z3451,Z3451⟩⟩,⟨⟨(R u110 Z693 110),Z4594,Z7404,(R u110 Z693 110)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5069 u84 84),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u127 Z2443 127),Z5568,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3707,Z6812,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z185,Z4024,(R Z6992 u28 28),Z185⟩,⟨Z926,Z4781,(R (R Z7678 u44 44) u108 108),Z926⟩,⟨Z1857,Z5212,Z1857,Z1857⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z5681 u114 114),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u71 Z367 71),Z4216,Z7157,(R u71 Z367 71)⟩,⟨(R u71 Z1163 71),Z4896,(R (R Z7829 u44 44) u108 108),(R u71 Z1163 71)⟩,⟨Z2043,Z5308,Z2043,Z2043⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z5770,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4464,Z7296,(R (R Z570 u28 28) u44 44)⟩,⟨(R u90 Z1424 90),Z5003,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R Z2239 u108 108) u123 123),Z5500,(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,⟨Z3517,Z6718,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z739 71),Z4655,(R (R (R Z7449 u28 28) u44 44) u108 108),(R u71 Z739 71)⟩,⟨(R u1 Z1672 1),(R Z5104 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2509 57),(R Z5592 u114 114),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3758,(R Z6861 u52 52),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3764,(R (R Z6874 u44 44) u108 108),(R u1 Z6 1)⟩,⟨(R u71 Z748 71),Z4663,Z7461,(R u71 Z748 71)⟩,⟨(R u65 Z1698 65),(R (R Z5109 u84 84) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2521 57),Z5600,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R Z192 u84 84),Z4036,(R (R Z7005 u44 44) u108 108),(R Z192 u84 84)⟩,⟨Z958,Z4806,(R Z7696 u28 28),Z958⟩,⟨(R Z1868 u108 108),Z5222,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z5687 u114 114),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4231 u114 114),(R (R Z7167 u44 44) u108 108),(R u1 Z389 1)⟩,⟨(R u71 Z1172 71),(R Z4906 u84 84),(R (R (R Z7838 u44 44) u52 52) u108 108),(R u71 Z1172 71)⟩,⟨Z2053,Z5421,Z2053,Z2053⟩,⟨Z3317,(R Z5776 u114 114),Z3317,Z3317⟩⟩,⟨⟨Z575,Z4478,Z7301,Z575⟩,⟨(R u90 Z1433 90),Z5010,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5509,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3545,Z6732,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3833,(R (R Z6897 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z787,Z4700,(R Z7488 u52 52),Z787⟩,⟨Z1735,(R Z5134 u84 84),Z1735,Z1735⟩,⟨(R Z2637 u52 52),Z5620,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z287,Z4078,(R Z7043 u28 28),Z287⟩,⟨Z1032,Z4827,(R (R (R Z7744 u28 28) u44 44) u108 108),Z1032⟩,⟨(R u54 Z1927 54),Z5243,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u127 Z2860 127),Z5710,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z458,Z4342,(R Z7200 u52 52),Z458⟩,⟨Z1207,Z4933,Z1207,Z1207⟩,⟨Z2076,Z5441,Z2076,Z2076⟩,⟨Z3373,(R Z5804 u114 114),Z3373,Z3373⟩⟩,⟨⟨Z626,Z4504,Z7336,Z626⟩,⟨Z1555,Z5032,Z1555,Z1555⟩,⟨(R u126 (R u110 Z2386 110) 126),Z5532,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨Z3613,Z6758,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,Z6924,(R u65 Z62 65)⟩,⟨Z808,Z4741,(R (R Z7557 u44 44) u108 108),Z808⟩,⟨Z1790,(R Z5158 u84 84),Z1790,Z1790⟩,⟨(R Z2665 u123 123),(R Z5640 u114 114),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u71 Z322 71),Z4114,Z7075,(R u71 Z322 71)⟩,⟨Z1076,Z4854,Z7777,Z1076⟩,⟨(R u110 Z1968 110),Z5265,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R (R Z2925 u118 118) u128 128),Z5729,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨Z499,Z4374,(R Z7248 u28 28),Z499⟩,⟨(R u57 Z1251 57),Z4968,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2121 121),Z5460,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3427,Z5829,Z3427,Z3427⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4554,(R (R Z7379 u44 44) u108 108),(R (R Z675 u30 30) u46 46)⟩,⟨Z1591,Z5054,Z1591,Z1591⟩,⟨(R Z2427 u63 63),Z5552,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3651,Z6787,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3994,(R (R Z6955 u44 44) u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨Z877,(R (R Z4762 u84 84) u114 114),(R (R Z7623 u44 44) u108 108),Z877⟩,⟨Z1822,(R (R Z5179 u84 84) u114 114),Z1822,Z1822⟩,⟨Z2758,Z5664,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4168 u84 84) u114 114),(R (R (R Z7133 u28 28) u44 44) u108 108),(R u7 Z339 7)⟩,⟨(R u7 Z1132 7),Z4881,(R (R (R Z7813 u44 44) u52 52) u108 108),(R u7 Z1132 7)⟩,⟨(R u71 Z2013 71),(R Z5292 u114 114),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3032 57),Z5754,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z540,Z4440,(R Z7281 u52 52),Z540⟩,⟨Z1372,Z4987,Z1372,Z1372⟩,⟨Z2189,Z5484,Z2189,Z2189⟩,⟨Z3471,(R Z5855 u114 114),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z710 7),Z4616,Z7416,(R u7 Z710 7)⟩,⟨Z1640,(R Z5090 u84 84),Z1640,Z1640⟩,⟨Z2463,(R Z5574 u114 114),Z2463,Z2463⟩,⟨Z3715,(R Z6829 u28 28),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3783,(R (R (R Z6879 u44 44) u52 52) u108 108),(R u1 Z15 1)⟩,⟨Z758,(R Z4676 u114 114),Z7469,Z758⟩,⟨(R u65 Z1704 65),(R Z5115 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2544 121),Z5605,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4050 u84 84),Z7017,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z967 u84 84),Z4811,Z7713,(R Z967 u84 84)⟩,⟨Z1879,(R Z5229 u114 114),Z1879,Z1879⟩,⟨Z2831,Z5691,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z415 65),Z4240,Z7174,(R u65 Z415 65)⟩,⟨Z1187,(R Z4910 u84 84),(R (R (R Z7844 u44 44) u52 52) u108 108),Z1187⟩,⟨Z2061,(R Z5425 u114 114),Z2061,Z2061⟩,⟨Z3323,Z5781,Z3323,Z3323⟩⟩,⟨⟨Z584,Z4486,(R Z7305 u52 52),Z584⟩,⟨Z1461,Z5016,Z1461,Z1461⟩,⟨(R u110 Z2323 110),Z5517,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3572,(R Z6738 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3840,Z6909,(R u65 Z32 65)⟩,⟨Z795,Z4712,(R Z7499 u52 52),Z795⟩,⟨(R Z1759 u114 114),(R Z5141 u84 84),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2643,Z5625,Z2643,Z2643⟩⟩,⟨⟨Z294,Z4090,Z7055,Z294⟩,⟨Z1053,Z4834,(R Z7754 u28 28),Z1053⟩,⟨(R u54 Z1934 54),Z5249,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u127 Z2868 127),Z5714,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z467,(R Z4347 u114 114),Z7216,Z467⟩,⟨Z1222,Z4953,Z1222,Z1222⟩,⟨Z2080,Z5446,Z2080,Z2080⟩,⟨Z3382,Z5809,Z3382,Z3382⟩⟩,⟨⟨Z641,Z4524,(R (R Z7349 u44 44) u108 108),Z641⟩,⟨Z1564,Z5037,Z1564,Z1564⟩,⟨(R u126 (R u110 Z2393 110) 126),(R Z5536 u114 114),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z3618,Z6764,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3903 u84 84),(R (R Z6928 u44 44) u108 108),(R u65 Z66 65)⟩,⟨(R u1 Z814 1),Z4747,(R Z7578 u28 28),(R u1 Z814 1)⟩,⟨Z1794,(R Z5163 u84 84),Z1794,Z1794⟩,⟨Z2709,Z5647,Z2709,Z2709⟩⟩,⟨⟨(R u71 Z327 71),(R Z4132 u84 84),Z7099,(R u71 Z327 71)⟩,⟨Z1082,Z4860,(R (R Z7787 u44 44) u108 108),Z1082⟩,⟨(R u7 Z1984 7),Z5270,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2930 u118 118) u128 128),Z5735,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨Z514,Z4396,(R Z7263 u52 52),Z514⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z4972,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨(R u121 Z2128 121),Z5465,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3434,Z5835,Z3434,Z3434⟩⟩,⟨⟨Z680,Z4570,(R (R Z7388 u44 44) u108 108),Z680⟩,⟨(R u127 Z1597 127),(R Z5061 u84 84),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 Z2433 127),Z5557,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3665,(R Z6796 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z159,Z4004,Z6976,Z159⟩,⟨(R u90 Z895 90),(R Z4766 u84 84),(R (R Z7639 u44 44) u108 108),(R u90 Z895 90)⟩,⟨Z1845,(R Z5185 u84 84),Z1845,Z1845⟩,⟨(R (R Z2767 u118 118) u125 125),Z5668,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4182 u84 84),Z7147,(R u7 Z344 7)⟩,⟨(R u7 Z1141 7),Z4886,Z7820,(R u7 Z1141 7)⟩,⟨(R u71 Z2021 71),(R Z5298 u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z5759,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z545,(R Z4447 u114 114),(R (R Z7287 u44 44) u108 108),Z545⟩,⟨(R (R Z1389 u89 89) u123 123),Z4992,(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩,⟨(R Z2213 u44 44),Z5490,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3500,Z5863,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z719 7),Z4631,Z7427,(R u7 Z719 7)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5094 u84 84),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z5579,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3733,(R Z6839 u28 28),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3792,Z6888,(R u65 Z19 65)⟩,⟨Z771,(R Z4682 u114 114),Z7473,Z771⟩,⟨Z1714,(R Z5120 u84 84),Z1714,Z1714⟩,⟨(R u121 Z2551 121),Z5610,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4064,(R (R Z7027 u44 44) u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨Z973,Z4816,(R (R Z7723 u44 44) u108 108),Z973⟩,⟨Z1905,Z5233,Z1905,Z1905⟩,⟨Z2852,(R Z5696 u114 114),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z428 65),Z4320,Z7183,(R u65 Z428 65)⟩,⟨Z1197,(R Z4917 u84 84),(R (R (R Z7851 u44 44) u52 52) u108 108),Z1197⟩,⟨Z2068,Z5431,Z2068,Z2068⟩,⟨Z3337,(R Z5790 u114 114),Z3337,Z3337⟩⟩,⟨⟨(R Z594 u108 108),(R Z4491 u114 114),Z7309,(R Z594 u108 108)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5021,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2334,Z5522,Z2334,Z2334⟩,⟨Z3579,(R Z6746 u52 52),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3859,(R (R Z6913 u44 44) u108 108),(R u1 Z36 1)⟩,⟨Z800,Z4724,(R Z7512 u28 28),Z800⟩,⟨(R Z1763 u114 114),(R Z5145 u84 84),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2651,Z5630,Z2651,Z2651⟩⟩,⟨⟨Z298,(R Z4100 u114 114),Z7060,Z298⟩,⟨Z1062,Z4839,(R (R Z7761 u28 28) u52 52),Z1062⟩,⟨Z1951,Z5254,Z1951,Z1951⟩,⟨(R u54 Z2881 54),Z5720,(R u54 Z2881 54),(R u54 Z2881 54)⟩⟩,⟨⟨(R u90 Z478 90),Z4356,(R Z7225 u52 52),(R u90 Z478 90)⟩,⟨(R Z1229 u84 84),Z4957,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2086 57),Z5450,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3388,(R Z5817 u114 114),Z3388,Z3388⟩⟩,⟨⟨Z649,(R Z4532 u114 114),(R (R (R Z7358 u28 28) u44 44) u108 108),Z649⟩,⟨Z1581,(R Z5042 u114 114),Z1581,Z1581⟩,⟨Z2402,Z5540,Z2402,Z2402⟩,⟨Z3633,Z6770,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3955,Z6937,(R u65 Z70 65)⟩,⟨(R u65 Z840 65),(R Z4753 u84 84),(R (R (R Z7593 u28 28) u44 44) u108 108),(R u65 Z840 65)⟩,⟨Z1808,(R Z5169 u84 84),Z1808,Z1808⟩,⟨(R Z2717 u84 84),Z5654,(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4142 u84 84),Z7110,(R u71 Z331 71)⟩,⟨Z1108,Z4864,(R (R Z7799 u44 44) u108 108),Z1108⟩,⟨(R u7 Z1992 7),Z5274,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2946 57),(R Z5740 u114 114),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z522,Z4414,(R (R Z7268 u44 44) u108 108),Z522⟩,⟨Z1341,Z4976,Z1341,Z1341⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5470,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3443,(R Z5841 u114 114),Z3443,Z3443⟩⟩,⟨⟨(R u110 Z687 110),Z4582,Z7398,(R u110 Z687 110)⟩,⟨Z1614,(R Z5065 u84 84),Z1614,Z1614⟩,⟨Z2438,Z5563,Z2438,Z2438⟩,⟨Z3689,Z6806,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z164,Z4014,Z6985,Z164⟩,⟨Z919,Z4777,(R (R Z7663 u44 44) u108 108),Z919⟩,⟨Z1851,Z5208,Z1851,Z1851⟩,⟨(R u62 (R u54 Z2774 54) 62),(R Z5674 u114 114),(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨(R u71 Z364 71),Z4204,Z7153,(R u71 Z364 71)⟩,⟨(R u7 Z1149 7),(R Z4892 u114 114),(R Z7825 u52 52),(R u7 Z1149 7)⟩,⟨Z2030,Z5303,Z2030,Z2030⟩,⟨(R (R (R Z3119 u122 122) u123 123) u128 128),Z5766,(R (R (R Z3119 u122 122) u123 123) u128 128),(R (R (R Z3119 u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z551,Z4456,(R Z7292 u52 52),Z551⟩,⟨(R (R Z1393 u89 89) u123 123),Z4998,(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,⟨Z2233,(R Z5495 u114 114),Z2233,Z2233⟩,⟨Z3509,Z6713,Z3509,Z3509⟩⟩,⟨⟨(R u7 Z725 7),Z4644,(R Z7442 u52 52),(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),(R Z5099 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u110 Z2495 110),Z5587,(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3741,Z6857,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,Z6893,(R u65 Z23 65)⟩,⟨Z779,Z4694,Z7482,Z779⟩,⟨Z1724,(R Z5127 u84 84),Z1724,Z1724⟩,⟨Z2613,Z5615,Z2613,Z2613⟩⟩,⟨⟨Z269,Z4068,(R Z7036 u52 52),Z269⟩,⟨(R (R Z992 u28 28) u52 52),Z4821,(R Z7730 u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1921,Z5238,Z1921,Z1921⟩,⟨(R u127 Z2856 127),Z5703,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z444,Z4330,Z7195,Z444⟩,⟨Z1201,Z4924,Z1201,Z1201⟩,⟨Z2072,Z5436,Z2072,Z2072⟩,⟨Z3353,Z5798,Z3353,Z3353⟩⟩,⟨⟨Z599,Z4500,Z7324,Z599⟩,⟨(R (R Z1497 u94 94) u125 125),Z5026,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u126 (R u110 Z2377 110) 126),Z5527,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3595,Z6752,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3863,Z6920,(R u1 Z40 1)⟩,⟨Z804,Z4737,(R Z7537 u52 52),Z804⟩,⟨Z1779,(R Z5153 u84 84),Z1779,Z1779⟩,⟨(R Z2660 u123 123),Z5635,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u71 Z318 71),Z4108,Z7070,(R u71 Z318 71)⟩,⟨Z1072,Z4847,(R (R (R Z7765 u28 28) u44 44) u108 108),Z1072⟩,⟨Z1957,Z5259,Z1957,Z1957⟩,⟨Z2910,Z5725,Z2910,Z2910⟩⟩,⟨⟨(R u90 Z485 90),Z4360,Z7243,(R u90 Z485 90)⟩,⟨(R Z1233 u84 84),Z4962,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u121 Z2112 121),Z5455,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3417,(R Z5823 u114 114),Z3417,Z3417⟩⟩,⟨⟨Z653,Z4539,Z7372,Z653⟩,⟨Z1585,Z5048,Z1585,Z1585⟩,⟨Z2408,Z5547,Z2408,Z2408⟩,⟨Z3644,Z6781,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3978 u84 84),Z6941,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z853 65),(R Z4758 u84 84),(R (R Z7614 u44 44) u108 108),(R u65 Z853 65)⟩,⟨Z1816,(R Z5174 u84 84),Z1816,Z1816⟩,⟨(R u54 Z2725 54),Z5659,(R u54 Z2725 54),(R u54 Z2725 54)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4158 u84 84),(R (R Z7124 u44 44) u108 108),(R u7 Z335 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z4870 u114 114),(R Z7806 u52 52),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u7 Z1997 7),(R Z5286 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R (R u121 (R Z2964 u89 89) 121) u122 122) u123 123) u125 125),Z5745,(R (R (R (R u121 (R Z2964 u89 89) 121) u122 122) u123 123) u125 125),(R (R (R (R u121 (R Z2964 u89 89) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨Z531,Z4428,(R (R Z7274 u44 44) u108 108),Z531⟩,⟨(R Z1363 u28 28),Z4981,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u110 Z2169 110),Z5477,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨Z3452,Z5848,Z3452,Z3452⟩⟩,⟨⟨(R u110 Z696 110),(R Z4598 u114 114),(R (R Z7407 u44 44) u108 108),(R u110 Z696 110)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5070 u84 84),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u127 Z2444 127),Z5569,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3708,(R (R Z6814 u44 44) u108 108),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4026 u114 114),(R Z6993 u28 28),(R Z188 u84 84)⟩,⟨Z928,Z4782,(R (R (R Z7683 u44 44) u52 52) u108 108),Z928⟩,⟨Z1860,Z5214,Z1860,Z1860⟩,⟨(R u62 (R u54 Z2783 54) 62),Z5682,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨(R u71 Z368 71),Z4224,Z7158,(R u71 Z368 71)⟩,⟨(R u71 Z1165 71),Z4898,(R Z7832 u52 52),(R u71 Z1165 71)⟩,⟨Z2044,Z5310,Z2044,Z2044⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z5771,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4470,(R Z7297 u28 28),(R (R Z571 u28 28) u44 44)⟩,⟨Z1426,(R Z5006 u114 114),Z1426,Z1426⟩,⟨(R (R Z2240 u108 108) u123 123),Z5501,(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,⟨Z3519,Z6723,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z740 71),Z4657,(R (R Z7451 u28 28) u52 52),(R u71 Z740 71)⟩,⟨(R u65 Z1689 65),(R Z5105 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2512 57),Z5593,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3759,(R (R Z6865 u44 44) u108 108),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3773,Z6875,(R u1 Z7 1)⟩,⟨(R u71 Z749 71),Z4666,Z7462,(R u71 Z749 71)⟩,⟨(R u65 Z1700 65),(R Z5111 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2522 57),(R Z5602 u114 114),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z194,Z4038,(R Z7007 u52 52),Z194⟩,⟨Z961,(R Z4807 u114 114),Z7698,Z961⟩,⟨(R Z1869 u108 108),Z5223,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z5688,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4232 u114 114),(R (R (R Z7168 u44 44) u52 52) u108 108),(R u1 Z392 1)⟩,⟨(R u71 Z1174 71),(R Z4907 u84 84),(R (R Z7839 u44 44) u108 108),(R u71 Z1174 71)⟩,⟨Z2055,Z5422,Z2055,Z2055⟩,⟨Z3318,(R Z5777 u114 114),Z3318,Z3318⟩⟩,⟨⟨Z578,Z4480,Z7302,Z578⟩,⟨(R u90 Z1436 90),Z5012,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5510,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3546,Z6733,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3835,Z6901,(R u65 Z29 65)⟩,⟨Z790,Z4702,Z7489,Z790⟩,⟨Z1739,(R Z5138 u84 84),Z1739,Z1739⟩,⟨(R Z2638 u52 52),Z5621,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨Z289,Z4080,Z7045,Z289⟩,⟨Z1044,Z4828,(R (R Z7746 u28 28) u52 52),Z1044⟩,⟨Z1928,Z5244,Z1928,Z1928⟩,⟨(R u127 Z2862 127),(R Z5711 u114 114),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R Z461 u26 26),Z4344,Z7201,(R Z461 u26 26)⟩,⟨Z1210,Z4934,Z1210,Z1210⟩,⟨Z2077,Z5443,Z2077,Z2077⟩,⟨Z3375,(R Z5805 u114 114),Z3375,Z3375⟩⟩,⟨⟨Z628,Z4506,(R (R Z7339 u44 44) u108 108),Z628⟩,⟨Z1556,Z5033,Z1556,Z1556⟩,⟨(R u126 (R u110 Z2388 110) 126),Z5533,(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3614,(R (R Z6760 u44 44) u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,Z6925,(R u65 Z63 65)⟩,⟨Z809,Z4742,(R (R Z7561 u44 44) u108 108),Z809⟩,⟨Z1791,(R (R Z5159 u84 84) u114 114),Z1791,Z1791⟩,⟨Z2697,(R Z5641 u114 114),Z2697,Z2697⟩⟩,⟨⟨(R u71 Z324 71),Z4116,Z7077,(R u71 Z324 71)⟩,⟨Z1077,Z4855,(R (R Z7778 u44 44) u108 108),Z1077⟩,⟨(R Z1973 u118 118),Z5266,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2926 u118 118) u128 128),(R Z5732 u114 114),(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨Z503,Z4376,(R (R (R Z7253 u28 28) u44 44) u108 108),Z503⟩,⟨(R u57 Z1253 57),Z4969,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2123 121),Z5461,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3428,Z5830,Z3428,Z3428⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4562,Z7382,(R (R Z676 u30 30) u46 46)⟩,⟨(R u127 Z1592 127),(R Z5058 u84 84),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2428,(R Z5553 u114 114),Z2428,Z2428⟩,⟨Z3653,(R (R Z6789 u44 44) u108 108),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3996,(R Z6957 u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨Z880,(R Z4763 u84 84),(R (R Z7627 u44 44) u108 108),Z880⟩,⟨Z1825,(R (R Z5180 u84 84) u114 114),Z1825,Z1825⟩,⟨Z2761,Z5665,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z340 7),(R Z4170 u84 84),(R (R Z7141 u44 44) u108 108),(R u7 Z340 7)⟩,⟨(R u7 Z1135 7),(R Z4883 u114 114),(R (R Z7814 u44 44) u108 108),(R u7 Z1135 7)⟩,⟨(R u71 Z2016 71),Z5294,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3033 57),(R Z5755 u114 114),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z541,Z4442,(R (R Z7283 u44 44) u108 108),Z541⟩,⟨Z1373,Z4988,Z1373,Z1373⟩,⟨Z2207,Z5485,Z2207,Z2207⟩,⟨Z3472,(R Z5857 u114 114),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z713 7),(R Z4625 u114 114),Z7417,(R u7 Z713 7)⟩,⟨Z1649,(R Z5091 u84 84),Z1649,Z1649⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z5575 u114 114),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3716,(R (R Z6835 u44 44) u108 108),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3784,(R (R Z6880 u44 44) u108 108),(R u1 Z16 1)⟩,⟨Z759,(R Z4678 u114 114),(R (R Z7470 u44 44) u108 108),Z759⟩,⟨Z1706,(R Z5116 u84 84),Z1706,Z1706⟩,⟨(R u121 Z2547 121),Z5606,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4054,(R (R Z7018 u44 44) u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z968 u84 84),Z4813,(R (R Z7714 u44 44) u108 108),(R Z968 u84 84)⟩,⟨Z1894,Z5230,Z1894,Z1894⟩,⟨Z2848,(R Z5693 u114 114),Z2848,Z2848⟩⟩,⟨⟨(R u65 Z418 65),Z4248,Z7175,(R u65 Z418 65)⟩,⟨Z1193,(R Z4913 u84 84),(R (R Z7845 u44 44) u108 108),Z1193⟩,⟨Z2062,Z5427,Z2062,Z2062⟩,⟨Z3325,Z5783,Z3325,Z3325⟩⟩,⟨⟨Z586,Z4488,Z7306,Z586⟩,⟨(R (R Z1469 u30 30) u61 61),Z5017,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u110 Z2325 110),Z5518,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3574,Z6740,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3841,Z6910,(R u65 Z33 65)⟩,⟨Z796,Z4714,Z7503,Z796⟩,⟨Z1760,(R (R Z5142 u84 84) u114 114),Z1760,Z1760⟩,⟨Z2645,(R Z5626 u114 114),Z2645,Z2645⟩⟩,⟨⟨Z295,Z4092,Z7056,Z295⟩,⟨Z1054,Z4835,(R (R (R Z7755 u28 28) u44 44) u108 108),Z1054⟩,⟨(R u54 Z1936 54),Z5250,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u127 Z2869 127),Z5715,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u90 Z469 90),(R Z4348 u114 114),(R Z7217 u28 28),(R u90 Z469 90)⟩,⟨Z1223,Z4954,Z1223,Z1223⟩,⟨Z2081,Z5447,Z2081,Z2081⟩,⟨Z3384,Z5811,Z3384,Z3384⟩⟩,⟨⟨Z644,Z4526,(R Z7351 u52 52),Z644⟩,⟨Z1574,Z5038,Z1574,Z1574⟩,⟨(R u126 (R u110 Z2394 110) 126),Z5537,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3619,Z6765,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3915,Z6933,(R u65 Z67 65)⟩,⟨(R u1 Z817 1),Z4748,Z7581,(R u1 Z817 1)⟩,⟨Z1796,(R Z5165 u84 84),Z1796,Z1796⟩,⟨(R (R Z2714 u84 84) u114 114),Z5648,(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4134 u84 84),Z7100,(R u71 Z328 71)⟩,⟨Z1088,Z4861,(R (R (R Z7792 u44 44) u52 52) u108 108),Z1088⟩,⟨(R u7 Z1986 7),(R Z5271 u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2940 57),Z5736,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z515,(R Z4400 u114 114),Z7265,Z515⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R Z4973 u114 114),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨Z2131,Z5466,Z2131,Z2131⟩,⟨Z3437,(R Z5838 u114 114),Z3437,Z3437⟩⟩,⟨⟨(R u110 Z682 110),Z4571,(R (R Z7392 u44 44) u108 108),(R u110 Z682 110)⟩,⟨(R u127 Z1598 127),(R Z5062 u84 84),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2434,Z5559,Z2434,Z2434⟩,⟨Z3666,Z6798,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z161,Z4006,(R (R Z6978 u44 44) u108 108),Z161⟩,⟨(R u90 Z907 90),Z4771,(R Z7641 u52 52),(R u90 Z907 90)⟩,⟨Z1847,(R Z5187 u84 84),Z1847,Z1847⟩,⟨(R (R Z2769 u118 118) u125 125),Z5669,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4184 u84 84),(R (R Z7148 u44 44) u108 108),(R u71 Z361 71)⟩,⟨(R u7 Z1145 7),(R Z4889 u114 114),Z7822,(R u7 Z1145 7)⟩,⟨(R u71 Z2022 71),(R Z5299 u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z5762 u114 114),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z546,(R Z4448 u114 114),(R (R (R Z7288 u44 44) u52 52) u108 108),Z546⟩,⟨(R (R Z1390 u89 89) u123 123),Z4994,(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩,⟨Z2226,Z5491,Z2226,Z2226⟩,⟨Z3501,Z5864,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z720 7),Z4632,(R (R Z7430 u44 44) u108 108),(R u7 Z720 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5095 u84 84),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u110 Z2482 110),Z5581,(R u110 Z2482 110),(R u110 Z2482 110)⟩,⟨Z3735,(R (R (R Z6844 u28 28) u44 44) u108 108),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3818,Z6889,(R u65 Z20 65)⟩,⟨Z774,(R Z4684 u114 114),Z7474,Z774⟩,⟨Z1717,(R (R Z5121 u84 84) u114 114),Z1717,Z1717⟩,⟨(R Z2556 u114 114),(R Z5611 u114 114),(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4065,(R (R Z7031 u44 44) u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨Z976,Z4817,(R (R Z7727 u44 44) u108 108),Z976⟩,⟨Z1914,Z5235,Z1914,Z1914⟩,⟨(R u127 Z2853 127),Z5698,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u65 Z431 65),Z4322,(R Z7186 u52 52),(R u65 Z431 65)⟩,⟨Z1198,(R Z4918 u84 84),Z1198,Z1198⟩,⟨Z2069,Z5432,Z2069,Z2069⟩,⟨Z3339,Z5793,Z3339,Z3339⟩⟩,⟨⟨(R Z596 u108 108),(R Z4492 u114 114),Z7311,(R Z596 u108 108)⟩,⟨Z1487,(R Z5023 u114 114),Z1487,Z1487⟩,⟨Z2336,Z5524,Z2336,Z2336⟩,⟨Z3589,Z6747,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3860,(R Z6915 u52 52),(R u1 Z37 1)⟩,⟨Z801,(R Z4733 u84 84),Z7513,Z801⟩,⟨(R Z1764 u114 114),(R Z5146 u84 84),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2652,(R Z5632 u114 114),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z305 7),Z4102,Z7061,(R u7 Z305 7)⟩,⟨Z1064,(R Z4843 u114 114),(R Z7762 u28 28),Z1064⟩,⟨(R u110 Z1952 110),Z5255,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u54 Z2882 54),Z5721,(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨(R u90 Z480 90),Z4357,(R Z7228 u28 28),(R u90 Z480 90)⟩,⟨(R Z1230 u84 84),Z4958,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u57 Z2089 57),Z5451,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3390,Z5818,Z3390,Z3390⟩⟩,⟨⟨Z650,Z4534,(R (R Z7360 u28 28) u52 52),Z650⟩,⟨Z1582,(R Z5043 u114 114),Z1582,Z1582⟩,⟨Z2403,Z5544,Z2403,Z2403⟩,⟨Z3635,(R (R Z6775 u44 44) u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3958,Z6938,(R u65 Z71 65)⟩,⟨(R u65 Z843 65),(R Z4754 u84 84),(R (R Z7595 u28 28) u52 52),(R u65 Z843 65)⟩,⟨Z1813,(R Z5170 u84 84),Z1813,Z1813⟩,⟨(R (R Z2718 u84 84) u114 114),Z5655,(R (R Z2718 u84 84) u114 114),(R (R Z2718 u84 84) u114 114)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4146 u84 84),(R (R Z7114 u44 44) u108 108),(R u71 Z332 71)⟩,⟨Z1114,Z4865,(R Z7801 u52 52),Z1114⟩,⟨(R u7 Z1993 7),Z5275,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2947 57),(R Z5741 u114 114),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z523,Z4416,(R Z7270 u52 52),Z523⟩,⟨Z1355,Z4977,Z1355,Z1355⟩,⟨(R (R Z2161 u46 46) u58 58),Z5471,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3445,Z5843,Z3445,Z3445⟩⟩,⟨⟨Z689,Z4584,Z7399,Z689⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5066 u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2439 127),(R Z5566 u114 114),(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3690,(R Z6808 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z178,Z4018,(R (R Z6988 u44 44) u108 108),Z178⟩,⟨Z922,(R Z4778 u114 114),Z7668,Z922⟩,⟨Z1854,Z5210,Z1854,Z1854⟩,⟨(R u62 (R u54 Z2777 54) 62),Z5676,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u71 Z365 71),Z4206,(R (R Z7154 u44 44) u108 108),(R u71 Z365 71)⟩,⟨(R u71 Z1158 71),Z4894,(R (R Z7827 u44 44) u108 108),(R u71 Z1158 71)⟩,⟨Z2041,Z5304,Z2041,Z2041⟩,⟨(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),(R Z5768 u114 114),(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z557,Z4458,Z7294,Z557⟩,⟨(R u90 Z1421 90),Z4999,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R (R Z2236 u108 108) u123 123),(R Z5496 u114 114),(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,⟨Z3510,Z6715,Z3510,Z3510⟩⟩,⟨⟨(R u71 Z733 71),(R Z4650 u114 114),(R Z7444 u28 28),(R u71 Z733 71)⟩,⟨(R u1 Z1666 1),(R Z5100 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2505 u108 108) u128 128),Z5588,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3756,Z6858,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3824,Z6894,(R u65 Z25 65)⟩,⟨Z780,Z4695,(R (R Z7483 u44 44) u108 108),Z780⟩,⟨Z1726,(R Z5128 u84 84),Z1726,Z1726⟩,⟨Z2632,Z5617,Z2632,Z2632⟩⟩,⟨⟨Z270,Z4072,Z7037,Z270⟩,⟨(R (R Z994 u28 28) u52 52),Z4822,(R (R (R Z7737 u28 28) u44 44) u108 108),(R (R Z994 u28 28) u52 52)⟩,⟨Z1923,Z5239,Z1923,Z1923⟩,⟨Z2857,Z5705,Z2857,Z2857⟩⟩,⟨⟨Z447,Z4334,Z7197,Z447⟩,⟨Z1203,Z4925,Z1203,Z1203⟩,⟨Z2073,(R Z5437 u114 114),Z2073,Z2073⟩,⟨Z3355,Z5800,Z3355,Z3355⟩⟩,⟨⟨Z605,Z4501,Z7327,Z605⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z5027,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨(R u126 (R u110 Z2380 110) 126),Z5528,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3596,Z6753,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3864,Z6921,(R u1 Z41 1)⟩,⟨Z805,Z4738,(R (R Z7542 u44 44) u108 108),Z805⟩,⟨Z1782,(R Z5154 u84 84),Z1782,Z1782⟩,⟨(R Z2661 u123 123),Z5636,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u71 Z319 71),Z4110,(R Z7072 u28 28),(R u71 Z319 71)⟩,⟨Z1073,Z4849,(R (R Z7768 u28 28) u52 52),Z1073⟩,⟨(R u110 Z1961 110),(R Z5262 u114 114),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨Z2911,(R Z5726 u114 114),Z2911,Z2911⟩⟩,⟨⟨(R u90 Z486 90),Z4362,(R (R Z7244 u44 44) u108 108),(R u90 Z486 90)⟩,⟨(R Z1234 u84 84),Z4963,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u121 Z2115 121),Z5456,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3422,(R Z5824 u114 114),Z3422,Z3422⟩⟩,⟨⟨Z654,Z4540,(R (R Z7373 u44 44) u108 108),Z654⟩,⟨(R u127 Z1586 127),Z5049,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2423,Z5548,Z2423,Z2423⟩,⟨Z3645,Z6782,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3984,(R (R Z6942 u44 44) u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z856 65),(R Z4759 u84 84),Z7618,(R u65 Z856 65)⟩,⟨Z1817,(R Z5175 u84 84),Z1817,Z1817⟩,⟨(R u54 Z2726 54),Z5660,(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4160 u84 84),(R Z7126 u52 52),(R u7 Z336 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z4877 u114 114),(R (R Z7808 u44 44) u108 108),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u71 Z2007 71),Z5288,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3020 57),Z5747,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z532,Z4430,(R Z7276 u52 52),Z532⟩,⟨(R Z1364 u28 28),Z4982,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2171,Z5478,Z2171,Z2171⟩,⟨Z3454,Z5850,Z3454,Z3454⟩⟩,⟨⟨(R Z699 u94 94),Z4602,(R Z7409 u52 52),(R Z699 u94 94)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5071 u84 84),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2446 127),Z5570,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3710,(R Z6816 u52 52),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z189,(R Z4028 u114 114),(R Z6995 u28 28),Z189⟩,⟨Z932,Z4799,(R Z7692 u28 28),Z932⟩,⟨Z1863,(R Z5216 u114 114),Z1863,Z1863⟩,⟨(R u62 (R u54 Z2786 54) 62),Z5683,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨(R u71 Z369 71),Z4226,(R (R Z7159 u44 44) u108 108),(R u71 Z369 71)⟩,⟨(R u71 Z1167 71),Z4899,(R (R Z7833 u44 44) u108 108),(R u71 Z1167 71)⟩,⟨Z2047,Z5418,Z2047,Z2047⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z5772,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4472,Z7298,(R (R Z572 u28 28) u44 44)⟩,⟨Z1427,Z5007,Z1427,Z1427⟩,⟨(R Z2241 u123 123),Z5503,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3521,Z6725,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z742 71),Z4658,Z7454,(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),(R Z5106 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2515 57),Z5594,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3760,(R Z6867 u52 52),Z3760,Z3760⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39254 ok39254)
