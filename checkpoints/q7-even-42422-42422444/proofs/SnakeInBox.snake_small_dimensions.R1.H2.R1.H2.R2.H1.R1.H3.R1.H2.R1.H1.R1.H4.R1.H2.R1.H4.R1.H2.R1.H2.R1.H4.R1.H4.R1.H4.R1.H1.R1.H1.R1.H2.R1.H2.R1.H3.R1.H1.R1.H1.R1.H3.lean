import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s29775 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539325) (lf 90117) (lf 90117)) (node (lf 10671579287) (lf 126458467762266) (lf 10671579287) (lf 10671579287)) (node (lf 114912455614601) (lf 1053962167626055770) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407411962059) (lf 891809487940730928) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 352267) (lf 102264782405656) (lf 352267) (lf 352267)) (node (lf 129205167022243) (lf 1053936878321745964) (lf 129205167022243) (lf 129205167022243)) (node (lf 62127843418185) (lf 891787498916200456) (lf 62127843418185) (lf 62127843418185)) (lf 2023607)) (node (node (lf 14161191059) (lf 6862963500321660567580) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 954865383637680186) (lf 1499191) (lf 1499191)) (node (lf 48934106603545) (lf 7453205263087864905748) (lf 48934106603545) (lf 48934106603545)) (lf 3522845)) (node (node (lf 101715094462601) (lf 12214337590) (lf 101715094462601) (lf 101715094462601)) (node (lf 97926090784102505085681668) (lf 954875278705459276) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 12986944728738600517664) (lf 891795195497594902) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3244369))) (node (node (node (lf 1597575) (lf 12214255627) (lf 1597575) (lf 1597575)) (node (lf 88521290514584) (lf 15704391786) (lf 88521290514584) (lf 88521290514584)) (node (lf 129207314784459) (lf 126451891175526) (lf 129207314784459) (lf 129207314784459)) (node (lf 7315693645) (lf 1071953475720118320) (lf 7315693645) (lf 7315693645))) (node (node (lf 918828891648401540) (lf 819738702581776408) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 90673421238059478307602444) (lf 8633977046484216512566) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5839167571) (lf 666609716570521612) (lf 5839167571) (lf 5839167571)) (lf 2023647)) (node (node (lf 14295408787) (lf 85769423683612) (lf 14295408787) (lf 14295408787)) (node (lf 135252212498582) (lf 954875276826345536) (lf 135252212498582) (lf 135252212498582)) (node (lf 103972048137830297584074776) (lf 7453376399873705295892) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3260715)) (node (node (lf 87421711769747) (lf 125356808634426) (lf 87421711769747) (lf 87421711769747)) (node (lf 125907840311429) (lf 8634112166567665778764) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876069) (lf 7453376403172240179226) (lf 1876069) (lf 1876069)) (lf 3490139))) (node (node (node (lf 11074084997) (lf 1053942377423388726) (lf 11074084997) (lf 11074084997)) (node (lf 10773348923200854310916) (lf 94566053576748) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114912724082885) (lf 1071965571220619334) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911055) (lf 909835982286176326) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695879) (lf 954846690329395224) (lf 1695879) (lf 1695879)) (node (lf 7449468971) (lf 8412679167994082541622) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726248130400632852) (lf 7674566187574735667212) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3293449)) (node (node (lf 84023517546408279848181766) (lf 954848890426392604) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4362575901) (lf 7516979264) (lf 4362575901) (lf 4362575901)) (node (lf 6510321755) (lf 7231844335302459260950) (lf 6510321755) (lf 6510321755)) (lf 3391803)) (node (node (lf 18143888236557) (lf 116561655005256) (lf 18143888236557) (lf 18143888236557)) (node (lf 127007486189767) (lf 1035944469373648980) (lf 127007486189767) (lf 127007486189767)) (node (lf 127008828350631) (lf 909815090625626144) (lf 127008828350631) (lf 127008828350631)) (lf 3309929))) (node (node (node (lf 1630343) (lf 117656804851798) (lf 1630343) (lf 1630343)) (node (lf 1035923583015338118) (lf 954857687056285740) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449731147) (lf 7305631303900850290696) (lf 7449731147) (lf 7449731147)) (lf 111830139851395718072385586)) (node (node (lf 10805715085) (lf 1035911485232824344) (lf 10805715085) (lf 10805715085)) (node (lf 62126769446929) (lf 1035927977907241014) (lf 62126769446929) (lf 62126769446929)) (node (lf 103367511405016791359471638) (lf 936825694213242892) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3162391)) (node (node (lf 1253401) (lf 85769960947740) (lf 1253401) (lf 1253401)) (node (lf 5033746499) (lf 963880277863219272) (lf 5033746499) (lf 5033746499)) (node (lf 12913153249393756520526) (lf 792716003695263766) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3227973)) (node (node (lf 86321998758028) (lf 13691191372) (lf 86321998758028) (lf 86321998758028)) (node (lf 5436416071) (lf 8486529212276024311894) (lf 5436416071) (lf 5436416071)) (node (lf 8121016393) (lf 765702102512386084) (lf 8121016393) (lf 8121016393)) (lf 3391859)))) (node (node (node (node (lf 155659) (lf 117656804573195) (lf 155659) (lf 155659)) (node (lf 53330676293663) (lf 15301640288) (lf 53330676293663) (lf 53330676293663)) (node (lf 110514207752328) (lf 125351842578528) (lf 110514207752328) (lf 110514207752328)) (node (lf 130857656139978) (lf 7453367408067613327408) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 80999653353768227677749252) (lf 117657945423896) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1053944578930204834) (lf 837769593765707830) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 101553901283135817486237712) (lf 5682263784414951669772) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1693419988264583256)) (node (node (lf 945840594210685075) (lf 774704905868115996) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 65425170161703) (lf 102262098362426) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526426882121) (lf 7674611227969055965204) (lf 66526426882121) (lf 66526426882121)) (lf 3277089)) (node (node (lf 101715631349897) (lf 119858981978166) (lf 101715631349897) (lf 101715631349897)) (node (lf 112713432342723) (lf 981896875395989580) (lf 112713432342723) (lf 112713432342723)) (node (lf 7181475939) (lf 8781587010278994346006) (lf 7181475939) (lf 7181475939)) (lf 3391829))) (node (node (node (lf 873787397950718084) (lf 1106016) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1335331) (lf 7822239236948668891180) (lf 1335331) (lf 1335331)) (node (lf 1053962173263995074) (lf 720652914045222924) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 62129856929895) (lf 909835981346619454) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 647185) (lf 954846689523925016) (lf 647185) (lf 647185)) (node (lf 792728653582860428) (lf 8043699250522946633782) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698586323) (lf 6272568601973985820684) (lf 14698586323) (lf 14698586323)) (lf 3187075)) (node (node (lf 117108257235077) (lf 900805693824106524) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638576050203) (lf 963886874261880896) (lf 34638576050203) (lf 34638576050203)) (node (lf 50033349713947) (lf 909808494495481876) (lf 50033349713947) (lf 50033349713947)) (lf 3440941)) (node (node (lf 120407060603027) (lf 12483231802) (lf 120407060603027) (lf 120407060603027)) (node (lf 8412634141899923931268) (lf 1053954471044661324) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369781444) (lf 747685504979615776) (lf 15369781444) (lf 15369781444)) (lf 3342687))) (node (node (node (lf 13221601413) (lf 9060614208) (lf 13221601413) (lf 13221601413)) (node (lf 11611185285) (lf 900814490990870572) (lf 11611185285) (lf 11611185285)) (node (lf 936861435992506508) (lf 7305541231908302716936) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584210993) (lf 1071965570348023878) (lf 7584210993) (lf 7584210993))) (node (node (lf 927837191354318982) (lf 963853889584152600) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879702699) (lf 963870383869182006) (lf 11879702699) (lf 11879702699)) (node (lf 14295908548) (lf 765688908372852748) (lf 14295908548) (lf 14295908548)) (lf 3244301)) (node (node (lf 118207768879251) (lf 8412697168098940895260) (lf 118207768879251) (lf 118207768879251)) (node (lf 96111964126363120197550110) (lf 125351842578496) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510321749) (lf 720658409657204758) (lf 6510321749) (lf 6510321749)) (lf 3162431)) (node (node (lf 18143888187405) (lf 125357748158536) (lf 18143888187405) (lf 18143888187405)) (node (lf 127008023109831) (lf 8486529211176512684116) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805189808295) (lf 7674728328156437577760) (lf 135805189808295) (lf 135805189808295)) (lf 3441003))) (node (node (node (lf 79791760533807327459983364) (lf 125351842578443) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1400875) (lf 8634058105779951190060) (lf 1400875) (lf 1400875)) (node (lf 14027448523) (lf 7305658325498614562824) (lf 14027448523) (lf 14027448523)) (lf 16510632146)) (node (node (lf 11879456905) (lf 94568469331996) (lf 11879456905) (lf 11879456905)) (node (lf 11216124835161333678096) (lf 900822184887844922) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 135804653068487) (lf 675621312126959636) (lf 135804653068487) (lf 135804653068487)) (lf 3293463)) (node (node (lf 18143619768329) (lf 109962706092076) (lf 18143619768329) (lf 18143619768329)) (node (lf 15235326147) (lf 109959216627784) (lf 15235326147) (lf 15235326147)) (node (lf 12913148743045081579550) (lf 936849887629803542) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3260743)) (node (node (lf 2214846487) (lf 125358553464916) (lf 2214846487) (lf 2214846487)) (node (lf 4899528713) (lf 1035945570093285462) (lf 4899528713) (lf 4899528713)) (node (lf 8121098313) (lf 7305703380186586021930) (lf 8121098313) (lf 8121098313)) (lf 3424633)))) (node (node (node (node (lf 548883) (lf 963853892201398296) (lf 548883) (lf 548883)) (node (lf 35736342700049) (lf 983136) (lf 35736342700049) (lf 35736342700049)) (node (lf 58829979623499) (lf 8053981280) (lf 58829979623499) (lf 58829979623499)) (node (lf 1071985919098699946) (lf 7674737344151785357360) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 112710479126669) (lf 126454038577176) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941055131661) (lf 981884780365217846) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912858317001) (lf 6272559594774731063308) (lf 114912858317001) (lf 114912858317001)) (lf 1007725)) (node (node (lf 83418980732527781374738436) (lf 7822257242551085383708) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101717107859607) (lf 1026922977675739194) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287332377) (lf 7453277320681902964756) (lf 53332287332377) (lf 53332287332377)) (lf 3211559)) (node (node (lf 828746454143238280) (lf 128655075131446) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 125907840311491) (lf 981896877006602316) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789635) (lf 7674566195271317061658) (lf 15369789635) (lf 15369789635)) (lf 3359063))) (node (node (node (lf 4630585349) (lf 917511) (lf 4630585349) (lf 4630585349)) (node (lf 11208532131) (lf 837764092986343468) (lf 11208532131) (lf 11208532131)) (node (lf 59928820162635) (lf 87969185333280) (lf 59928820162635) (lf 59928820162635)) (node (lf 13503521126143666798638) (lf 1071967769371164734) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 647215) (lf 83570937298968) (lf 647215) (lf 647215)) (node (lf 96768634421388) (lf 7896161326730020814902) (lf 96768634421388) (lf 96768634421388)) (node (lf 14430134467) (lf 7305586270103599759372) (lf 14430134467) (lf 14430134467)) (lf 3482023)) (node (node (lf 14295474325) (lf 918820092333621276) (lf 14295474325) (lf 14295474325)) (node (lf 1532074) (lf 1053958868151468096) (lf 1532074) (lf 1532074)) (node (lf 122610245066955) (lf 6493947550754970746902) (lf 122610245066955) (lf 122610245066955)) (lf 3211569)) (node (node (lf 120409073868947) (lf 14362001472) (lf 120409073868947) (lf 120409073868947)) (node (lf 98530627489893313900199942) (lf 8634040113371674230868) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15369535652) (lf 7305703374689027883040) (lf 15369535652) (lf 15369535652)) (lf 3490145))) (node (node (node (lf 1105927) (lf 981894678989979720) (lf 1105927) (lf 1105927)) (node (lf 56628540203047) (lf 8043699245025388494892) (lf 56628540203047) (lf 56628540203047)) (node (lf 114362968211596) (lf 6493929528659879837704) (lf 114362968211596) (lf 114362968211596)) (node (lf 7583965233) (lf 8781650092559614853200) (lf 7583965233) (lf 7583965233))) (node (node (lf 5435957261) (lf 981868289167409176) (lf 5435957261) (lf 5435957261)) (node (lf 16040452267) (lf 981884781841825846) (lf 16040452267) (lf 16040452267)) (node (lf 14295793812) (lf 7674638245168773726220) (lf 14295793812) (lf 14295793812)) (lf 3211535)) (node (node (lf 100615985488019) (lf 1035913683048071196) (lf 100615985488019) (lf 100615985488019)) (node (lf 1441187619047702576) (lf 8053981248) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6241820701) (lf 7305676347593705472022) (lf 6241820701) (lf 6241820701)) (lf 3350935)) (node (node (lf 85837127663780156267462668) (lf 13422755912) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8486466157489772093574) (lf 1053958868554301524) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1108012517094375590) (lf 891800693055733792) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3260783))) (node (node (node (lf 110511187435657) (lf 7895909108658213191704) (lf 110511187435657) (lf 110511187435657)) (node (lf 90068884532267569981440010) (lf 94566053838892) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893198023) (lf 891813890416492552) (lf 13893198023) (lf 13893198023)) (lf 8121147495)) (node (node (lf 14027202705) (lf 109961632350236) (lf 14027202705) (lf 14027202705)) (node (lf 11879694480) (lf 102262634971194) (lf 11879694480) (lf 11879694480)) (node (lf 999917328870719638) (lf 675621313871790100) (lf 999917328870719638) (lf 999917328870719638)) (lf 3195163)) (node (node (lf 48930482233365) (lf 119858310889516) (lf 48930482233365) (lf 48930482233365)) (node (lf 14161633475) (lf 1035937872975020104) (lf 14161633475) (lf 14161633475)) (node (lf 14967038159) (lf 909809593067487254) (lf 14967038159) (lf 14967038159)) (lf 3195211)) (node (node (lf 4228112411) (lf 14228062292) (lf 4228112411) (lf 4228112411)) (node (lf 5973286981) (lf 119854284406874) (lf 5973286981) (lf 5973286981)) (node (lf 1621361844068073544) (lf 936842186350641194) (lf 1621361844068073544) (lf 1621361844068073544)) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 83571944390680) (lf 1335429) (lf 1335429)) (node (lf 87046201075363972919787536) (lf 15301804132) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 99740291233317385788735498) (lf 1053967664647323748) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742765) (lf 8781560002974881234992) (lf 7315742765) (lf 7315742765))) (node (node (lf 112711552835717) (lf 774702706307989528) (lf 112711552835717) (lf 112711552835717)) (node (lf 59926672416781) (lf 7527172402059630149686) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912791199888) (lf 7231790286609372577804) (lf 114912791199888) (lf 114912791199888)) (lf 892989)) (node (node (lf 10268876947) (lf 954848888547180572) (lf 10268876947) (lf 10268876947)) (node (lf 101167352037526) (lf 954873077803057216) (lf 101167352037526) (lf 101167352037526)) (node (lf 66526963769417) (lf 936849887495585812) (lf 66526963769417) (lf 66526963769417)) (lf 3326247)) (node (node (lf 50031738724379) (lf 109963645616186) (lf 50031738724379) (lf 50031738724379)) (node (lf 125908377215173) (lf 8486529206778466173004) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504007331) (lf 7305703371390492999706) (lf 15504007331) (lf 15504007331)) (lf 3359067))) (node (node (node (lf 4630683653) (lf 954857688062918700) (lf 4630683653) (lf 4630683653)) (node (lf 15235080355) (lf 837764096744439852) (lf 15235080355) (lf 15235080355)) (node (lf 100344827939109294114947140) (lf 8255111230) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131407411994831) (lf 122052099637310) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1433745) (lf 900803496411463704) (lf 1433745) (lf 1433745)) (node (lf 4228259887) (lf 954863184077553718) (lf 4228259887) (lf 4228259887)) (node (lf 8043744303020015894674) (lf 6272586616372495335436) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3178761)) (node (node (lf 47832447000599) (lf 8043735265026314502172) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362575931) (lf 117655261069376) (lf 4362575931) (lf 4362575931)) (node (lf 122060489244874) (lf 6272613643467817746454) (lf 122060489244874) (lf 122060489244874)) (lf 3326257)) (node (node (lf 981886983818403986) (lf 15435874368) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 98531217821735768159698950) (lf 8634058127770183745620) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6912794663) (lf 8781442900588476366880) (lf 6912794663) (lf 6912794663)) (lf 3424613))) (node (node (node (lf 581639) (lf 981896878013235276) (lf 581639) (lf 581639)) (node (lf 88859811120685952352403462) (lf 7896161321232462676012) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6376005711) (lf 7305604282303086018568) (lf 6376005711) (lf 6376005711)) (lf 974931)) (node (node (lf 3288604689) (lf 83570937561112) (lf 3288604689) (lf 3288604689)) (node (lf 35737416622125) (lf 1026920778115612726) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232775720983) (lf 936825693676224524) (lf 52232775720983) (lf 52232775720983)) (lf 3326223)) (node (node (lf 7895918115861830975622) (lf 1026906484464451612) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1441187618913386528) (lf 954873078608461896) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 53332690034767) (lf 7231916392896497319958) (lf 53332690034767) (lf 53332690034767)) (lf 3506497)) (node (node (lf 86322065875085) (lf 125358016593996) (lf 86322065875085) (lf 86322065875085)) (node (lf 48933166964805) (lf 981902374564741206) (lf 48933166964805) (lf 48933166964805)) (node (lf 8121016421) (lf 8781559994178788212768) (lf 8121016421) (lf 8121016421)) (lf 3408241))) (node (node (node (lf 900803497552822404) (lf 702645112269930520) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 129204227498147) (lf 1026915281094344748) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040714439) (lf 7305793433487435923464) (lf 16040714439) (lf 16040714439)) (lf 7986798647)) (node (node (lf 1812111379) (lf 126454307012636) (lf 1812111379) (lf 1812111379)) (node (lf 1507492) (lf 918836586081779770) (lf 1507492) (lf 1507492)) (node (lf 9076798001593970114710) (lf 693635712381304852) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326235)) (node (node (lf 84122774184073) (lf 128654404042796) (lf 84122774184073) (lf 84122774184073)) (node (lf 55531042021443) (lf 109959216758856) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332690018337) (lf 1071939182068744214) (lf 53332690018337) (lf 53332690018337)) (lf 3457357)) (node (node (lf 6375858207) (lf 14362214486) (lf 6375858207) (lf 6375858207)) (node (lf 5436416009) (lf 1026940569324912730) (lf 5436416009) (lf 5436416009)) (node (lf 109412288176133265261609034) (lf 909820589123387434) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3416479))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 155653) (lf 155653)) (node (lf 14966579355) (lf 128657491050586) (lf 14966579355) (lf 14966579355)) (node (lf 114912455598217) (lf 119854821408858) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407411962027) (lf 936845484885524528) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 614411) (lf 10201071640) (lf 614411) (lf 614411)) (node (lf 837765199746654370) (lf 1053936878858616876) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 62128917192781) (lf 8191246156226359771144) (lf 62128917192781) (lf 62128917192781)) (lf 16577781975)) (node (node (lf 10403111059) (lf 774704902110019612) (lf 10403111059) (lf 10403111059)) (node (lf 34638307680295) (lf 963872582892437562) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332287348809) (lf 7674566191972782178324) (lf 53332287348809) (lf 53332287348809)) (lf 3178785)) (node (node (lf 88520954912905) (lf 112162400469046) (lf 88520954912905) (lf 88520954912905)) (node (lf 97926681079912863791333380) (lf 954875279242330188) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738600452128) (lf 8191246163922941165590) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3293521))) (node (node (node (lf 1335443) (lf 1105984) (lf 1335443) (lf 1335443)) (node (lf 88521290514576) (lf 15704457322) (lf 88521290514576) (lf 88521290514576)) (node (lf 129207314768067) (lf 128650914431082) (lf 129207314768067) (lf 129207314768067)) (node (lf 7315693613) (lf 108863999754302) (lf 7315693613) (lf 7315693613))) (node (node (lf 918828892453707908) (lf 819738703118647320) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 97318390292645) (lf 900819988549009462) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107603027) (lf 8191020978444014092300) (lf 6107603027) (lf 6107603027)) (lf 1958111)) (node (node (lf 10537345173) (lf 85769960554524) (lf 10537345173) (lf 10537345173)) (node (lf 12416639129) (lf 981896874993221696) (lf 12416639129) (lf 12416639129)) (node (lf 1794139) (lf 7674737328758622568468) (lf 1794139) (lf 1794139)) (lf 3309867)) (node (node (lf 102815008792731) (lf 126456320278586) (lf 102815008792731) (lf 102815008792731)) (node (lf 125908377182341) (lf 1035940071998275660) (lf 125908377182341) (lf 125908377182341)) (node (lf 6778560549) (lf 936833390794637338) (lf 6778560549) (lf 6778560549)) (lf 3162463))) (node (node (node (lf 13221568645) (lf 102262098051083) (lf 13221568645) (lf 13221568645)) (node (lf 11611185315) (lf 7822320301741961707564) (lf 11611185315) (lf 11611185315)) (node (lf 114912724082829) (lf 114357464399952) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911023) (lf 8781560015069509140550) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433759) (lf 8412670144302153367576) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 8486466144289054965814) (lf 4228243495) (lf 4228243495)) (node (lf 102762974726246480931749908) (lf 720652912099065868) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3326217)) (node (node (lf 84023517546408279781031942) (lf 954848890963263516) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4094009373) (lf 8053850176) (lf 4094009373) (lf 4094009373)) (node (lf 6241869909) (lf 7305631311597431685142) (lf 6241869909) (lf 6241869909)) (lf 3473723)) (node (node (lf 33537319477275) (lf 117661166649416) (lf 33537319477275) (lf 33537319477275)) (node (lf 127008023060679) (lf 1053958868151566420) (lf 127008023060679) (lf 127008023060679)) (node (lf 135805726941383) (lf 936836688792502304) (lf 135805726941383) (lf 135805726941383)) (lf 3342697))) (node (node (node (lf 1122313) (lf 119855828107354) (lf 1122313) (lf 1122313)) (node (lf 1035927981061849222) (lf 8043744281021662281772) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989319) (lf 720650713075810312) (lf 6375989319) (lf 6375989319)) (lf 2023651)) (node (node (lf 11879456909) (lf 1053925883205468184) (lf 11879456909) (lf 11879456909)) (node (lf 11215908654132681342992) (lf 1053942375879884854) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122609976631495) (lf 8781587004781436207116) (lf 122609976631495) (lf 122609976631495)) (lf 3211543)) (node (node (lf 18143619768341) (lf 100067101294636) (lf 18143619768341) (lf 18143619768341)) (node (lf 13356277955) (lf 963880279473832008) (lf 13356277955) (lf 13356277955)) (node (lf 105784551419033653416149022) (lf 8191147084731138834454) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162439)) (node (node (lf 87971467526284) (lf 117661971955796) (lf 87971467526284) (lf 87971467526284)) (node (lf 44535120453641) (lf 8634103164865969160278) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121098341) (lf 792723700276658212) (lf 8121098341) (lf 8121098341)) (lf 3252619)))) (node (node (node (node (lf 286731) (lf 702645113813434392) (lf 286731) (lf 286731)) (node (lf 35736342732825) (lf 15435874400) (lf 35736342732825) (lf 35736342732825)) (node (lf 114362699792520) (lf 125352379449440) (lf 114362699792520) (lf 114362699792520)) (node (lf 130857656139946) (lf 7674728336952530599984) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 81000833945388945089052676) (lf 119856968712216) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1053944579064422562) (lf 900819985864589366) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 101553901350691461298487312) (lf 5903624713299868942348) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 1007723)) (node (node (lf 1220629) (lf 7379517370382741323804) (lf 1220629) (lf 1220629)) (node (lf 65425170161687) (lf 102262635233338) (lf 65425170161687) (lf 65425170161687)) (node (lf 66526426882073) (lf 765693306419363860) (lf 66526426882073) (lf 66526426882073)) (lf 3326241)) (node (node (lf 6789122479188201341064) (lf 12214599734) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 117111478853827) (lf 8486484170782192386124) (lf 117111478853827) (lf 117111478853827)) (node (lf 7181492323) (lf 999881586957287446) (lf 7181492323) (lf 7181492323)) (lf 3424597))) (node (node (node (lf 1089541) (lf 15301927012) (lf 1089541) (lf 1089541)) (node (lf 2617548835) (lf 8043600165833586163756) (lf 2617548835) (lf 2617548835)) (node (lf 1053962173398212802) (lf 720652914447876108) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129856929871) (lf 936857579513495614) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 385035) (lf 963853888912883736) (lf 385035) (lf 385035)) (node (lf 96768634470564) (lf 918834385984782390) (lf 96768634470564) (lf 96768634470564)) (node (lf 14295916739) (lf 6493929530858903093260) (lf 14295916739) (lf 14295916739)) (lf 3252619)) (node (node (lf 14295441557) (lf 7822338307344378200092) (lf 14295441557) (lf 14295441557)) (node (lf 94905178124558541550665770) (lf 981901273039798336) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584825608357357961290) (lf 936830092259754004) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3457325)) (node (node (lf 120409073885339) (lf 13422362688) (lf 120409073885339) (lf 120409073885339)) (node (lf 8412670172895966150788) (lf 112158240014412) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369781412) (lf 6494019613846566944800) (lf 15369781412) (lf 15369781412)) (lf 3375457))) (node (node (node (lf 11074183301) (lf 7516717067) (lf 11074183301) (lf 11074183301)) (node (lf 15369347237) (lf 900814491527741484) (lf 15369347237) (lf 15369347237)) (node (lf 936861435992506508) (lf 630578720528236552) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129856716849) (lf 8781587038866296668234) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1187857) (lf 963853890657894424) (lf 1187857) (lf 1187857)) (node (lf 11879702695) (lf 981884780768084022) (lf 11879702695) (lf 11879702695)) (node (lf 14295908500) (lf 792710504392294412) (lf 14295908500) (lf 14295908500)) (lf 3260685)) (node (node (lf 100615985504407) (lf 981870488190664732) (lf 100615985504407) (lf 100615985504407)) (node (lf 11732417495893667069982) (lf 125352379449408) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6510321741) (lf 8191075027137100775446) (lf 6510321741) (lf 6510321741)) (lf 3244351)) (node (node (lf 33537319477269) (lf 126457259802696) (lf 33537319477269) (lf 33537319477269)) (node (lf 7896134315035445444742) (lf 1026937270790029396) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1108016365720846534) (lf 882793493800976416) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3457387))) (node (node (node (lf 9740205138888510980100) (lf 85772107743256) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 58827831877675) (lf 981879284283686956) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448519) (lf 747672310840082440) (lf 14027448519) (lf 14027448519)) (lf 991349)) (node (node (lf 14026940553) (lf 100066027552796) (lf 14026940553) (lf 14026940553)) (node (lf 97318457409680) (lf 954865381221597242) (lf 97318457409680) (lf 97318457409680)) (node (lf 122609976533143) (lf 7231799298206673846292) (lf 122609976533143) (lf 122609976533143)) (lf 3326231)) (node (node (lf 48930482233367) (lf 112161729380396) (lf 48930482233367) (lf 48930482233367)) (node (lf 13624729795) (lf 8486529204579442917448) (lf 13624729795) (lf 13624729795)) (node (lf 122610245099727) (lf 101165136805910) (lf 122610245099727) (lf 122610245099727)) (lf 3293511)) (node (node (lf 4228128799) (lf 126458065109076) (lf 4228128799) (lf 4228128799)) (node (lf 48933703852101) (lf 1053959968602800214) (lf 48933703852101) (lf 48933703852101)) (node (lf 13282196226605658701896) (lf 7453277332776530870314) (lf 13282196226605658701896) (lf 13282196226605658701896)) (lf 3449251)))) (node (node (node (node (lf 548899) (lf 981868290710913048) (lf 548899) (lf 548899)) (node (lf 53330676293657) (lf 126459138850916) (lf 53330676293657) (lf 53330676293657)) (node (lf 58829979639883) (lf 8634112179761805312100) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584194667) (lf 891809489148756016) (lf 7584194667) (lf 7584194667))) (node (node (lf 112711552868493) (lf 10201464856) (lf 112711552868493) (lf 112711552868493)) (node (lf 24741897609229) (lf 100062001102902) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724066449) (lf 6493920523659648335884) (lf 114912724066449) (lf 114912724066449)) (lf 1007709)) (node (node (lf 10182981044251920580612) (lf 837755300114546716) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 135802102669479) (lf 1053944574903140410) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426865737) (lf 7674638249566820237332) (lf 66526426865737) (lf 66526426865737)) (lf 3227943)) (node (node (lf 828750302635278472) (lf 12214730806) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 125908377182403) (lf 1026932871938179148) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789603) (lf 720660608680460314) (lf 15369789603) (lf 15369789603)) (lf 3424599))) (node (node (node (lf 1409392645) (lf 1106032) (lf 1409392645) (lf 1409392645)) (node (lf 11476967587) (lf 7379535393577343860780) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921869) (lf 1071944680097038368) (lf 44535388921869) (lf 44535388921869)) (node (lf 13503521126143398363182) (lf 114355115524158) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 81605370723245044590002182) (lf 7822320290746845429784) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 8043735279319965663286) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 7674521151578461880332) (lf 14430134419) (lf 14430134419)) (lf 3514795)) (node (node (lf 14295408773) (lf 8412634117704157593628) (lf 14295408773) (lf 14295408773)) (node (lf 1532058) (lf 116555749425216) (lf 1532058) (lf 1532058)) (node (lf 122610245066907) (lf 693636810148102166) (lf 122610245066907) (lf 122610245066907)) (lf 3244337)) (node (node (lf 837756402579759250) (lf 14630469696) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 98531217785703672605851654) (lf 963886876006727764) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 7453277327278972731424) (lf 1892455) (lf 1892455)) (lf 3514795))) (node (node (node (lf 73735) (lf 109960223260744) (lf 73735) (lf 73735)) (node (lf 10846928735012479320070) (lf 8633995055385167888428) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1695823) (lf 828744803935240200) (lf 1695823) (lf 1695823)) (lf 13577312605488510795824)) (node (node (lf 2214731785) (lf 981868289704280088) (lf 2214731785) (lf 2214731785)) (node (lf 16040452263) (lf 981884782378696758) (lf 16040452263) (lf 16040452263)) (node (lf 1761367) (lf 792710506137124876) (lf 1761367) (lf 1761367)) (lf 3244303)) (node (node (lf 118209782145171) (lf 85769423945756) (lf 118209782145171) (lf 118209782145171)) (node (lf 1441187619047702560) (lf 7822338331533634011208) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 6241755165) (lf 765694405930991638) (lf 6241755165) (lf 6241755165)) (lf 3375425)) (node (node (lf 85837127663781805736230924) (lf 116561923440716) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8486466157489704943750) (lf 1053958869091172436) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1108016365720617126) (lf 8781541979780278698016) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3285391))) (node (node (node (lf 684626317392527492) (lf 8412417942723020161048) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 102816082665643) (lf 8486529189186280128556) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972619) (lf 101164197281800) (lf 14966972619) (lf 14966972619)) (lf 8121147479)) (node (node (lf 7674638256168252833928) (lf 112160655638556) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879678096) (lf 7822320309438543102010) (lf 11879678096) (lf 11879678096)) (node (lf 1108007568553951382) (lf 8191029990041315360788) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3244315)) (node (node (lf 48930482233353) (lf 11543511084) (lf 48930482233353) (lf 48930482233353)) (node (lf 15235375299) (lf 1035937873511891016) (lf 15235375299) (lf 15235375299)) (node (lf 14967038111) (lf 936831191234363414) (lf 14967038111) (lf 14967038111)) (lf 3293515)) (node (node (lf 6375596059) (lf 119861129461846) (lf 6375596059) (lf 6375596059)) (node (lf 4899512329) (lf 119854821277786) (lf 4899512329) (lf 4899512329)) (node (lf 1925227) (lf 93464394448938) (lf 1925227) (lf 1925227)) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 10470088732) (lf 1597573) (lf 1597573)) (node (lf 88521357631641) (lf 128658296356966) (lf 88521357631641) (lf 88521357631641)) (node (lf 120410416455883) (lf 1053967665184194660) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584194661) (lf 936845485422542896) (lf 7584194661) (lf 7584194661))) (node (node (lf 112711552966797) (lf 774702706844860440) (lf 112711552966797) (lf 112711552966797)) (node (lf 90673421238059478307651620) (lf 7822320307239519846454) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912791167120) (lf 7305577262904345001996) (lf 114912791167120) (lf 114912791167120)) (lf 761917)) (node (node (lf 117108257235091) (lf 85768349941788) (lf 117108257235091) (lf 117108257235091)) (node (lf 135252279746726) (lf 963880277192015936) (lf 135252279746726) (lf 135252279746726)) (node (lf 53332287234073) (lf 936830091722735636) (lf 53332287234073) (lf 53332287234073)) (lf 3162411)) (node (node (lf 85231410240267290920763402) (lf 116560715481146) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 117111478853765) (lf 8634103159368411021388) (lf 117111478853765) (lf 117111478853765)) (node (lf 15772442819) (lf 8191147086930162090010) (lf 15772442819) (lf 15772442819)) (lf 3391835))) (node (node (node (lf 4630814725) (lf 94567060602924) (lf 4630814725) (lf 4630814725)) (node (lf 15235113123) (lf 900814488306450476) (lf 15235113123) (lf 15235113123)) (node (lf 100344827939109294114947084) (lf 107760394633284) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131407411994799) (lf 130849266401342) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1695889) (lf 918817894920978456) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 954863184614424630) (lf 7449485359) (lf 7449485359)) (node (lf 46734814781461) (lf 7674539165976971395084) (lf 46734814781461) (lf 46734814781461)) (lf 3211529)) (node (node (lf 84022336846697872777953286) (lf 954848889352650780) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4094124077) (lf 117655797940288) (lf 4094124077) (lf 4094124077)) (node (lf 122060489244826) (lf 6493974572352735019030) (lf 122060489244826) (lf 122060489244826)) (lf 3359031)) (node (node (lf 981886983952621714) (lf 15704342592) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 118210990497987) (lf 981901274516242516) (lf 118210990497987) (lf 118210990497987)) (node (lf 61029808136231) (lf 891813892027105312) (lf 61029808136231) (lf 61029808136231)) (lf 3457381))) (node (node (node (lf 1122439) (lf 116557293027412) (lf 1122439) (lf 1122439)) (node (lf 127005875298467) (lf 8043735273822407524396) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449747535) (lf 693629115311538184) (lf 7449747535) (lf 7449747535)) (lf 1007699)) (node (node (lf 5436088337) (lf 8634103130781108699160) (lf 5436088337) (lf 5436088337)) (node (lf 35737416605713) (lf 1026920778652483638) (lf 35737416605713) (lf 35737416605713)) (node (lf 48934106488855) (lf 76971720032268) (lf 48934106488855) (lf 48934106488855)) (lf 3178773)) (node (node (lf 7896026202252887867526) (lf 1026906485001322524) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1597507) (lf 8634031099575349706824) (lf 1597507) (lf 1597507)) (node (lf 53332690001999) (lf 7305703369191469744150) (lf 53332690001999) (lf 53332690001999)) (lf 3522881)) (node (node (lf 720662262378037388) (lf 126457528238156) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4899528773) (lf 1026938369496318038) (lf 4899528773) (lf 4899528773)) (node (lf 6913040457) (lf 936836689329520672) (lf 6913040457) (lf 6913040457)) (lf 3457393))) (node (node (node (lf 900803498022609030) (lf 702645112806801432) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 129205167038635) (lf 8634112148975479734316) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040845519) (lf 882780299661443080) (lf 16040845519) (lf 16040845519)) (lf 7986667575)) (node (node (lf 1812127763) (lf 128653330300956) (lf 1812127763) (lf 1812127763)) (node (lf 1507476) (lf 954865382027067450) (lf 1507476) (lf 1507476)) (node (lf 53332287348821) (lf 6493974571253223391252) (lf 53332287348821) (lf 53332287348821)) (lf 3391773)) (node (node (lf 101715094462613) (lf 11543642156) (lf 101715094462613) (lf 101715094462613)) (node (lf 46734412161093) (lf 8043735291414593568844) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332689952801) (lf 7305793441184017317910) (lf 53332689952801) (lf 53332689952801)) (lf 3490125)) (node (node (lf 10805829787) (lf 14362280022) (lf 10805829787) (lf 10805829787)) (node (lf 5973286921) (lf 1026940569861783642) (lf 5973286921) (lf 5973286921)) (node (lf 109412288176133265261609002) (lf 936842186887659562) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3441021))))) (node (node (node (node (node (lf 286725) (lf 83571943604235) (lf 286725) (lf 286725)) (node (lf 14966579351) (lf 14630649946) (lf 14966579351) (lf 14966579351)) (node (lf 114362699792580) (lf 1035953265466703968) (lf 114362699792580) (lf 114362699792580)) (node (lf 131407411765419) (lf 96762929332272) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1155085) (lf 109961363914776) (lf 1155085) (lf 1155085)) (node (lf 1053937981860438178) (lf 94566053969964) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 62128917192777) (lf 936823495189987336) (lf 62128917192777) (lf 62128917192777)) (lf 16577781943)) (node (node (lf 14161207443) (lf 7379472334386467536924) (lf 14161207443) (lf 14161207443)) (node (lf 34638307680279) (lf 8634058113476532584506) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526963769431) (lf 720657310145576980) (lf 66526963769431) (lf 66526963769431)) (lf 3211553)) (node (node (lf 101715631349909) (lf 116560447045686) (lf 101715631349909) (lf 101715631349909)) (node (lf 97926681115941660810297348) (lf 963882477960216652) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12986944727638820388896) (lf 909809594007109654) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3342673))) (node (node (node (lf 1597587) (lf 13422878792) (lf 1597587) (lf 1597587)) (node (lf 88521290481808) (lf 983152) (lf 88521290481808) (lf 88521290481808)) (node (lf 981897982156300482) (lf 666609718516678668) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 7315497005) (lf 12348751934) (lf 7315497005) (lf 7315497005))) (node (node (lf 253969) (lf 837753101628162072) (lf 253969) (lf 253969)) (node (lf 95119232770189) (lf 900819989085880374) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107619411) (lf 8781316788803793485836) (lf 6107619411) (lf 6107619411)) (lf 16577847519)) (node (node (lf 117108525703317) (lf 7527172387765978988572) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416630936) (lf 112157702848576) (lf 12416630936) (lf 12416630936)) (node (lf 51133398212635) (lf 8781541973183208931348) (lf 51133398212635) (lf 51133398212635)) (lf 3375405)) (node (node (lf 120407194837147) (lf 128655343566906) (lf 120407194837147) (lf 120407194837147)) (node (lf 8412670172896167502018) (lf 1035940072535146572) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 107598678076771388835266596) (lf 738678305724858400) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3277151))) (node (node (node (lf 10000375941) (lf 116557292929088) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565667) (lf 900814489917128748) (lf 125905692565667) (lf 125905692565667)) (node (lf 112713566560397) (lf 130850138996824) (lf 112713566560397) (lf 112713566560397)) (node (lf 1076488969238724782) (lf 936857580050448454) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1695903) (lf 954846691403137048) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 8634040096878999814198) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726248130400518164) (lf 738667310608580620) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3178765)) (node (node (lf 87421443301523) (lf 963856090218020892) (lf 87421443301523) (lf 87421443301523)) (node (lf 35738356244535) (lf 1035953265466703936) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241869901) (lf 7453205264187376533526) (lf 6241869901) (lf 6241869901)) (lf 3506491)) (node (node (lf 15944730714125) (lf 119860189937736) (lf 15944730714125) (lf 15944730714125)) (node (lf 127007486173379) (lf 116555749523540) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805726941351) (lf 87966836310048) (lf 135805726941351) (lf 135805726941351)) (lf 3359083))) (node (node (node (lf 40133852209157) (lf 9060679776) (lf 40133852209157) (lf 40133852209157)) (node (lf 1035927981531652230) (lf 963864885774172204) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449731143) (lf 7305649318299359805448) (lf 7449731143) (lf 7449731143)) (lf 2023635)) (node (node (lf 14026940557) (lf 1053925883742339096) (lf 14026940557) (lf 14026940557)) (node (lf 11216124826914795126800) (lf 1053942376416755766) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122609976631447) (lf 5903633724897170210836) (lf 122609976631447) (lf 122609976631447)) (lf 3227927)) (node (node (lf 13745439023113) (lf 102266124582956) (lf 13745439023113) (lf 13745439023113)) (node (lf 13624713411) (lf 1053952271081799752) (lf 13624713411) (lf 13624713411)) (node (lf 12913153249393756520478) (lf 8781442895090918227990) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3211591)) (node (node (lf 1302559) (lf 119860995244116) (lf 1302559) (lf 1302559)) (node (lf 5973286983) (lf 1026938370301657174) (lf 5973286983) (lf 5973286983)) (node (lf 7584129097) (lf 891813892429758502) (lf 7584129097) (lf 7584129097)) (lf 3375481)))) (node (node (node (node (lf 548875) (lf 819738704125280280) (lf 548875) (lf 548875)) (node (lf 53328528777241) (lf 15704342624) (lf 53328528777241) (lf 53328528777241)) (node (lf 114362699776136) (lf 128650377511008) (lf 114362699776136) (lf 114362699776136)) (node (lf 130857655943338) (lf 882802289893998640) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 81000834017446539126980612) (lf 10201333784) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 954863182198341686) (lf 1417261) (lf 1417261)) (node (lf 101553901350691461298454544) (lf 6051198665889813790732) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1007707)) (node (node (lf 46731190542357) (lf 819740901605031964) (lf 46731190542357) (lf 46731190542357)) (node (lf 11437512784544503578646) (lf 8486529196882861523002) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287332425) (lf 792714902438805524) (lf 53332287332425) (lf 53332287332425)) (lf 3195173)) (node (node (lf 720660063086346376) (lf 125356540198966) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 125907571876035) (lf 8634058123372137234508) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504023779) (lf 1071939182068957206) (lf 15504023779) (lf 15504023779)) (lf 3473749))) (node (node (node (lf 1409359877) (lf 15436144742) (lf 1409359877) (lf 1409359877)) (node (lf 2885984291) (lf 819749697698054188) (lf 2885984291) (lf 2885984291)) (node (lf 1679437) (lf 82471224541206) (lf 1679437) (lf 1679437)) (node (lf 13503521126143666995246) (lf 1071965570347876414) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 385055) (lf 1053925882802470936) (lf 385055) (lf 385055)) (node (lf 96768634470540) (lf 918834387058524214) (lf 96768634470540) (lf 96768634470540)) (node (lf 14295916691) (lf 675616914080448524) (lf 14295916691) (lf 14295916691)) (lf 3318163)) (node (node (lf 10537312389) (lf 7896125283639350624284) (lf 10537312389) (lf 10537312389)) (node (lf 94905178124558541550665754) (lf 116554675683392) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825608357357961242) (lf 8781587009179482718228) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3522861)) (node (node (lf 102815008776339) (lf 13690830912) (lf 102815008776339) (lf 102815008776339)) (node (lf 8412670172896167501956) (lf 963886874932985940) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 125909249589412) (lf 7674611234566125731872) (lf 125909249589412) (lf 125909249589412)) (lf 3408225))) (node (node (node (lf 13221666949) (lf 918844284206678088) (lf 13221666949) (lf 13221666949)) (node (lf 15369281669) (lf 7822338316140471222316) (lf 15369281669) (lf 15369281669)) (node (lf 114362968260748) (lf 6493920521460625080328) (lf 114362968260748) (lf 114362968260748)) (node (lf 7584194641) (lf 1071967769371279434) (lf 7584194641) (lf 7584194641))) (node (node (lf 2214731789) (lf 963853891194765336) (lf 2214731789) (lf 2214731789)) (node (lf 16040468655) (lf 8412697182392592056374) (lf 16040468655) (lf 16040468655)) (node (lf 117112082825364) (lf 7305703363693911605260) (lf 117112082825364) (lf 117112082825364)) (lf 3293453)) (node (node (lf 118208171548823) (lf 981870488727535644) (lf 118208171548823) (lf 118208171548823)) (node (lf 11732412989545260630046) (lf 128650377510976) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6510321693) (lf 8781370837496880168982) (lf 6510321693) (lf 6510321693)) (lf 3277119)) (node (node (lf 85837127663781805736280084) (lf 128656283091016) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8486430125394151096454) (lf 1026937271326900308) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108016365720846502) (lf 7453376406470775062560) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3162479))) (node (node (node (lf 9740205143286557491204) (lf 7379400274593406222360) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 90067113590792198824411146) (lf 981879284820557868) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966989007) (lf 765686709349597192) (lf 14966989007) (lf 14966989007)) (lf 958565)) (node (node (lf 11879587985) (lf 102265050841116) (lf 11879587985) (lf 11879587985)) (node (lf 11879694508) (lf 1026922976333267002) (lf 11879694508) (lf 11879694508)) (node (lf 135804116066455) (lf 7305586274501646270484) (lf 135804116066455) (lf 135804116066455)) (lf 3490073)) (node (node (lf 48929945346057) (lf 116559775957036) (lf 48929945346057) (lf 48929945346057)) (node (lf 14161600707) (lf 1026930673720262728) (lf 14161600707) (lf 14161600707)) (node (lf 14967070935) (lf 882787994900611094) (lf 14967070935) (lf 14967070935)) (lf 3342663)) (node (node (lf 6375612447) (lf 128657088397396) (lf 6375612447) (lf 6375612447)) (node (lf 5436416069) (lf 117655798153302) (lf 5436416069) (lf 5436416069)) (node (lf 1621357445350457416) (lf 792726998811541546) (lf 1621357445350457416) (lf 1621357445350457416)) (lf 3506553)))) (node (node (node (node (lf 1106053) (lf 1026904286984699928) (lf 1106053) (lf 1106053)) (node (lf 87045020344130017658339344) (lf 128658162139236) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 99739700883462732043010058) (lf 1035953266137808996) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742821) (lf 8781541988576371720240) (lf 7315742821) (lf 7315742821))) (node (node (lf 95118293049477) (lf 10201530392) (lf 95118293049477) (lf 95118293049477)) (node (lf 59926403964965) (lf 100063074844726) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912791199944) (lf 828743704692031500) (lf 114912791199944) (lf 114912791199944)) (lf 1007677)) (node (node (lf 10182981046451145187332) (lf 837755300651417628) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 135802102669463) (lf 1053944575440011322) (lf 135802102669463) (lf 135802102669463)) (node (lf 48933972287513) (lf 792714904183635988) (lf 48933972287513) (lf 48933972287513)) (lf 3260711)) (node (node (lf 828750302635262088) (lf 12214796342) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 117111747322053) (lf 112157703012428) (lf 117111747322053) (lf 117111747322053)) (node (lf 15772475619) (lf 6494019610548032061466) (lf 15772475619) (lf 15772475619)) (lf 3490135))) (node (node (node (lf 2483134469) (lf 917515) (lf 2483134469) (lf 2483134469)) (node (lf 15235063971) (lf 8412553061706957799468) (lf 15235063971) (lf 15235063971)) (node (lf 42336231399437) (lf 101166881873968) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503516619794991923246) (lf 999913472794427454) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1187975) (lf 7896107267041817853976) (lf 1187975) (lf 1187975)) (node (lf 3288719403) (lf 954863183003811894) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 675616915825278988) (lf 14698569923) (lf 14698569923)) (lf 3547567)) (node (node (lf 7822122132367603810436) (lf 918820093407363100) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12550750362) (lf 116556286296128) (lf 12550750362) (lf 12550750362)) (node (lf 122610245001371) (lf 7674539171474529533974) (lf 122610245001371) (lf 122610245001371)) (lf 3260721)) (node (node (lf 981871590655615122) (lf 786496) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 98531217821732469624815622) (lf 963886876543598676) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927751) (lf 7674638256163890004000) (lf 7449927751) (lf 7449927751)) (lf 3375461))) (node (node (node (lf 188423) (lf 1053952273028038728) (lf 188423) (lf 188423)) (node (lf 10847144907794593103878) (lf 918828889500385324) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436465227) (lf 7305586267904576503816) (lf 5436465227) (lf 5436465227)) (lf 1007735)) (node (node (lf 3288473609) (lf 1035911484024815640) (lf 3288473609) (lf 3288473609)) (node (lf 1071953480082866342) (lf 100063075106870) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 48934106587159) (lf 8781442889593360089100) (lf 48934106587159) (lf 48934106587159)) (lf 3260687)) (node (node (lf 118209782210711) (lf 85769960816668) (lf 118209782210711) (lf 118209782210711)) (node (lf 11806208975238779502624) (lf 918844281589432392) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1826911) (lf 8781415873493153955862) (lf 1826911) (lf 1826911)) (lf 3408193)) (node (node (lf 88521223397525) (lf 119860458373196) (lf 88521223397525) (lf 88521223397525)) (node (lf 1646665) (lf 116556286525524) (lf 1646665) (lf 1646665)) (node (lf 9076870067985174806694) (lf 7674755349754201849888) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309935))) (node (node (node (lf 7379382255801213173892) (lf 8486204919017992585240) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129204361732267) (lf 8634103141776224976940) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040714443) (lf 891787497708175368) (lf 16040714443) (lf 16040714443)) (lf 8121147447)) (node (node (lf 1204243) (lf 10469769244) (lf 1204243) (lf 1204243)) (node (lf 3959873587) (lf 900822186498523194) (lf 3959873587) (lf 3959873587)) (node (lf 1108003719927611542) (lf 8781325800401094754324) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3277083)) (node (node (lf 10330573015638421454868) (lf 125355869110316) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 8338874188302428700867) (lf 1053952271484534856) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1004422578034032798) (lf 82469278171158) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3342667)) (node (node (lf 4228112407) (lf 14362083414) (lf 4228112407) (lf 4228112407)) (node (lf 5973352521) (lf 8486529214475047567450) (lf 5973352521) (lf 5973352521)) (node (lf 61030076801099) (lf 7453376411968333201450) (lf 61030076801099) (lf 61030076801099)) (lf 3375485)))) (node (node (node (node (lf 1204359) (lf 963856091224653852) (lf 1204359) (lf 1204359)) (node (lf 88521223381137) (lf 15435956326) (lf 88521223381137) (lf 88521223381137)) (node (lf 120410282221763) (lf 125352379547748) (lf 120410282221763) (lf 120410282221763)) (node (lf 7584194637) (lf 8191291214212866113584) (lf 7584194637) (lf 7584194637))) (node (node (lf 774704907479523460) (lf 7822239225953552613400) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 90673421238059478307651596) (lf 8043681236124437119030) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912656949392) (lf 7453151215494289850380) (lf 114912656949392) (lf 114912656949392)) (lf 14020074998952721350716)) (node (node (lf 10537312403) (lf 1035913683047809052) (lf 10537312403) (lf 10537312403)) (node (lf 135252279746710) (lf 109957605818432) (lf 135252279746710) (lf 135252279746710)) (node (lf 66526963769369) (lf 81369766543380) (lf 66526963769369) (lf 66526963769369)) (lf 3195179)) (node (node (lf 85232590831888008332066826) (lf 119859250413626) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125907571875973) (lf 1026932872743518284) (lf 125907571875973) (lf 125907571875973)) (node (lf 15772442787) (lf 936833390257618970) (lf 15772442787) (lf 15772442787)) (lf 3440987))) (node (node (node (lf 9463472261) (lf 94567060668460) (lf 9463472261) (lf 9463472261)) (node (lf 1017906985415508131) (lf 1026915279751872556) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 100344827939107644646129676) (lf 108859906261062) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040943823) (lf 891820484265033796) (lf 16040943823) (lf 16040943823))) (node (node (lf 1302663) (lf 7896161310237346398232) (lf 1302663) (lf 1302663)) (node (lf 3154468903) (lf 8043744286519220420662) (lf 3154468903) (lf 3154468903)) (node (lf 48933972254741) (lf 693631314334793740) (lf 48933972254741) (lf 48933972254741)) (lf 3227913)) (node (node (lf 84023517438318590189256710) (lf 8412670146501176623132) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4094124061) (lf 119854284357696) (lf 4094124061) (lf 4094124061)) (node (lf 122060489179290) (lf 828750302432985110) (lf 122060489179290) (lf 122060489179290)) (lf 3522871)) (node (node (lf 1286173) (lf 917568) (lf 1286173) (lf 1286173)) (node (lf 127007083520195) (lf 981901275053113428) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407143526599) (lf 101165807894560) (lf 131407143526599) (lf 131407143526599)) (lf 3506533))) (node (node (node (lf 1237127) (lf 116557293158484) (lf 1237127) (lf 1237127)) (node (lf 127005875364007) (lf 8634031084182186917932) (lf 127005875364007) (lf 127005875364007)) (node (lf 5302214727) (lf 6493974564656153624584) (lf 5302214727) (lf 5302214727)) (lf 1007667)) (node (node (lf 5436219409) (lf 1026904285441196056) (lf 5436219409) (lf 5436219409)) (node (lf 62126769446957) (lf 8634112154473037873206) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232641372183) (lf 7453376395475658784780) (lf 52232641372183) (lf 52232641372183)) (lf 3195157)) (node (node (lf 7896026205551489900678) (lf 1053928082228723740) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4765294659) (lf 954873079682203720) (lf 4765294659) (lf 4765294659)) (node (lf 53332690001951) (lf 7453277321781414592534) (lf 53332690001951) (lf 53332690001951)) (lf 3547567)) (node (node (lf 87971467575444) (lf 128656551526476) (lf 87971467575444) (lf 87971467575444)) (node (lf 40136939708425) (lf 117655261151318) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121098343) (lf 8781587015776552484896) (lf 8121098343) (lf 8121098343)) (lf 3482023))) (node (node (node (lf 106507) (lf 94568200896536) (lf 106507) (lf 106507)) (node (lf 129204361715875) (lf 1035922479812231212) (lf 129204361715875) (lf 129204361715875)) (node (lf 1712209) (lf 7453376393276635529224) (lf 1712209) (lf 1712209)) (lf 2023655)) (node (node (lf 10134659219) (lf 10469900316) (lf 10134659219) (lf 10134659219)) (node (lf 1343636) (lf 8412670162993851039802) (lf 1343636) (lf 1343636)) (node (lf 48934106603593) (lf 720657308400746516) (lf 48934106603593) (lf 48934106603593)) (lf 3440925)) (node (node (lf 88520954929289) (lf 11543707692) (lf 88520954929289) (lf 88520954929289)) (node (lf 55531042086981) (lf 954875277631717452) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332287299617) (lf 882787996242837526) (lf 53332287299617) (lf 53332287299617)) (lf 3178833)) (node (node (lf 10805829783) (lf 14630518874) (lf 10805829783) (lf 10805829783)) (node (lf 114912455614661) (lf 1035947769116541018) (lf 114912455614661) (lf 114912455614661)) (node (lf 109412288176133265261412394) (lf 8781587021274110623786) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3473789))))) (node (node (node (node (node (lf 548869) (lf 1105931) (lf 548869) (lf 548869)) (node (lf 1318945) (lf 14630715482) (lf 1318945) (lf 1318945)) (node (lf 936859236700815496) (lf 1053967664244621408) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 129207851638955) (lf 7305793455477668479024) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 42334217805837) (lf 116558433779736) (lf 42334217805837) (lf 42334217805837)) (node (lf 1053944579064430763) (lf 8633913996089433210934) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 101553310987325458780586000) (lf 5534689831825006821388) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 16577650871)) (node (node (lf 14161240211) (lf 774704905331245084) (lf 14161240211) (lf 14161240211)) (node (lf 34638307581975) (lf 981886981401952314) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348761) (lf 6494019607249497178132) (lf 53332287348761) (lf 53332287348761)) (lf 3244321)) (node (node (lf 101715094446217) (lf 117659958689846) (lf 101715094446217) (lf 101715094446217)) (node (lf 97926681115943860034904068) (lf 963882478497087564) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1859683) (lf 936831191771381782) (lf 1859683) (lf 1859683)) (lf 3375445))) (node (node (node (lf 1597603) (lf 14228185172) (lf 1597603) (lf 1597603)) (node (lf 88521156264080) (lf 7379517379178834346028) (lf 88521156264080) (lf 88521156264080)) (node (lf 1053955576194228418) (lf 666609718919331852) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1957999) (lf 936856480001851454) (lf 1957999) (lf 1957999))) (node (node (lf 385041) (lf 900803493190172696) (lf 385041) (lf 385041)) (node (lf 97318390243469) (lf 7822338321638029361206) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430150867) (lf 5903633720499123699724) (lf 14430150867) (lf 14430150867)) (lf 16510730462)) (node (node (lf 10268876933) (lf 7822320292945868685340) (lf 10268876933) (lf 10268876933)) (node (lf 1531963) (lf 112158239719488) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 7674755343157132083220) (lf 52232909840411) (lf 52232909840411)) (lf 3391789)) (node (node (lf 102814874558611) (lf 12483166266) (lf 102814874558611) (lf 102814874558611)) (node (lf 7822338331541218279556) (lf 1053954470507790412) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 125909316706469) (lf 828753601639006240) (lf 125909316706469) (lf 125909316706469)) (lf 3318163))) (node (node (node (lf 11074117765) (lf 7516717063) (lf 11074117765) (lf 11074117765)) (node (lf 15369281699) (lf 8633977040986658373676) (lf 15369281699) (lf 15369281699)) (node (lf 114362968260804) (lf 5460866824533992112136) (lf 114362968260804) (lf 114362968260804)) (node (lf 7584211025) (lf 8781587036667273412678) (lf 7584211025) (lf 7584211025))) (node (node (lf 1695919) (lf 954846691940007960) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 963870383332311094) (lf 7449600047) (lf 7449600047)) (node (lf 117112149942421) (lf 6494019602851450667020) (lf 117112149942421) (lf 117112149942421)) (lf 3195149)) (node (node (lf 100615582834835) (lf 981870487116922908) (lf 100615582834835) (lf 100615582834835)) (node (lf 35738356244511) (lf 1053967664244621376) (lf 35738356244511) (lf 35738356244511)) (node (lf 6241869853) (lf 7674566193072293806102) (lf 6241869853) (lf 6241869853)) (lf 3522875)) (node (node (lf 33537051025429) (lf 13422559304) (lf 33537051025429) (lf 33537051025429)) (node (lf 127008023044291) (lf 116556286394452) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143297191) (lf 999887084515213344) (lf 131407143297191) (lf 131407143297191)) (lf 3391851))) (node (node (node (lf 9739988966106397196292) (lf 125351842578439) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8486322024707295297670) (lf 963864886311043116) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449862223) (lf 738665111585325064) (lf 7449862223) (lf 7449862223)) (lf 1859795)) (node (node (lf 10805715081) (lf 83570937692184) (lf 10805715081) (lf 10805715081)) (node (lf 91882494649641645491191824) (lf 100063612108854) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 118211661586583) (lf 6493929535256949604372) (lf 118211661586583) (lf 118211661586583)) (lf 3277079)) (node (node (lf 48929945346069) (lf 11543248940) (lf 48929945346069) (lf 48929945346069)) (node (lf 14161584323) (lf 109958679756872) (lf 14161584323) (lf 14161584323)) (node (lf 12913153249393488019486) (lf 101165136592918) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3227975)) (node (node (lf 2214846491) (lf 14227865684) (lf 2214846491) (lf 2214846491)) (node (lf 48933166964745) (lf 1026938370838528086) (lf 48933166964745) (lf 48933166964745)) (node (lf 8121000009) (lf 101166210547750) (lf 8121000009) (lf 8121000009)) (lf 3408249)))) (node (node (node (node (lf 286739) (lf 954846692946640920) (lf 286739) (lf 286739)) (node (lf 53330676293661) (lf 917600) (lf 53330676293661) (lf 53330676293661)) (node (lf 1663051) (lf 128650914381920) (lf 1663051) (lf 1663051)) (node (lf 129207784521898) (lf 7453376415266868084784) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 95118293082253) (lf 125354526933016) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131685) (lf 963870381587300406) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553901350691461164236816) (lf 6124985642184786214924) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 1007675)) (node (node (lf 10182728842672787832836) (lf 837755296893321244) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11437512780695877238806) (lf 1026922977138868282) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526963769429) (lf 7305703368091958116372) (lf 66526963769429) (lf 66526963769429)) (lf 3162407)) (node (node (lf 828750302635278484) (lf 126456051843126) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 117111747289283) (lf 981896876469731404) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772459235) (lf 720660606935629850) (lf 15772459235) (lf 15772459235)) (lf 3490133))) (node (node (node (lf 2483101701) (lf 15435874315) (lf 2483101701) (lf 2483101701)) (node (lf 2886000675) (lf 819749698234925100) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921925) (lf 82471627194390) (lf 44535388921925) (lf 44535388921925)) (node (lf 110620845065368920025317422) (lf 111056580591678) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 647199) (lf 83570400428056) (lf 647199) (lf 647199)) (node (lf 95119165653132) (lf 918834387595395126) (lf 95119165653132) (lf 95119165653132)) (node (lf 14698602707) (lf 7231799293808627335180) (lf 14698602707) (lf 14698602707)) (lf 3350935)) (node (node (lf 117108525670533) (lf 8043699236229295472668) (lf 117108525670533) (lf 117108525670533)) (node (lf 94905178115550791936065562) (lf 1026937269984591936) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 104576584816600607743361050) (lf 5903651740395191353366) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3178801)) (node (node (lf 120409073901723) (lf 14227767360) (lf 120409073901723) (lf 120409073901723)) (node (lf 1630279) (lf 8412679184486756958292) (lf 1630279) (lf 1630279)) (node (lf 125909249589412) (lf 765699903489130528) (lf 125909249589412) (lf 125909249589412)) (lf 3440993))) (node (node (node (lf 13221798021) (lf 963880280480464968) (lf 13221798021) (lf 13221798021)) (node (lf 1026915284114751620) (lf 7896125292435443646508) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713499443340) (lf 666607517547266056) (lf 112713499443340) (lf 112713499443340)) (node (lf 7584194609) (lf 1071971067906162768) (lf 7584194609) (lf 7584194609))) (node (node (lf 3288473613) (lf 981868288093667352) (lf 3288473613) (lf 3288473613)) (node (lf 11745452199) (lf 8634058111277509328950) (lf 11745452199) (lf 11745452199)) (node (lf 117112082825364) (lf 7453277316283856453644) (lf 117112082825364) (lf 117112082825364)) (lf 3162383)) (node (node (lf 118209782161559) (lf 1026906483659112476) (lf 118209782161559) (lf 118209782161559)) (node (lf 35738356162593) (lf 128650914381888) (lf 35738356162593) (lf 35738356162593)) (node (lf 6241820749) (lf 765694404186161174) (lf 6241820749) (lf 6241820749)) (lf 3309887)) (node (node (lf 85837127663781805736280076) (lf 13422690376) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8486466154191170060422) (lf 1035944470044786772) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1071983720075411622) (lf 7674737335355692335136) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3244399))) (node (node (node (lf 9740205143287027277830) (lf 7822122132363240767512) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 90068884478223274941366282) (lf 94565516967980) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040730831) (lf 7305703361494888349704) (lf 16040730831) (lf 16040730831)) (lf 958549)) (node (node (lf 14027071633) (lf 10469507100) (lf 14027071633) (lf 14027071633)) (node (lf 97318457409680) (lf 102262098100282) (lf 97318457409680) (lf 97318457409680)) (node (lf 1108007568553951430) (lf 7674521155976508391444) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3162395)) (node (node (lf 18143619751945) (lf 117659287601196) (lf 18143619751945) (lf 18143619751945)) (node (lf 15235342531) (lf 1026930674257133640) (lf 15235342531) (lf 15235342531)) (node (lf 122610245099679) (lf 891795194289569814) (lf 122610245099679) (lf 122610245099679)) (lf 3162443)) (node (node (lf 2080595991) (lf 14227996756) (lf 2080595991) (lf 2080595991)) (node (lf 44535120437257) (lf 1053962166686449754) (lf 44535120437257) (lf 44535120437257)) (node (lf 1621361843396968520) (lf 891806189405847594) (lf 1621361843396968520) (lf 1621361843396968520)) (lf 3539321)))) (node (node (node (node (lf 1204357) (lf 83571944325144) (lf 1204357) (lf 1204357)) (node (lf 87046200935750735069642768) (lf 15301738596) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 99740291179273090748661770) (lf 1035953266674679908) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742797) (lf 909823887658270768) (lf 7315742797) (lf 7315742797))) (node (node (lf 112710479093893) (lf 7822194189957278826520) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055082509) (lf 100063611715638) (lf 26941055082509) (lf 26941055082509)) (node (lf 941365585509941392) (lf 666609714825691148) (lf 941365585509941392) (lf 941365585509941392)) (lf 893021)) (node (node (lf 86321931657363) (lf 900805692213428252) (lf 86321931657363) (lf 86321931657363)) (node (lf 135801968320663) (lf 102262635364410) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426865689) (lf 8781442893991406600212) (lf 66526426865689) (lf 66526426865689)) (lf 3309863)) (node (node (lf 1269787) (lf 12482773050) (lf 1269787) (lf 1269787)) (node (lf 125907840344261) (lf 112158239883340) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504007363) (lf 765696604954247194) (lf 15504007363) (lf 15504007363)) (lf 3342681))) (node (node (node (lf 2483200005) (lf 1106040) (lf 2483200005) (lf 2483200005)) (node (lf 11476983971) (lf 837764096207568940) (lf 11476983971) (lf 11476983971)) (node (lf 44535388872717) (lf 96764875489328) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943847) (lf 1071971067906097214) (lf 16040943847) (lf 16040943847))) (node (node (lf 1302673) (lf 900803494800850968) (lf 1302673) (lf 1302673)) (node (lf 3288719399) (lf 8634031089679745056822) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 8781325796003048243212) (lf 14698569875) (lf 14698569875)) (lf 3383707)) (node (node (lf 1237015) (lf 918820093944234012) (lf 1237015) (lf 1237015)) (node (lf 12550750362) (lf 981902372551442496) (lf 12550750362) (lf 12550750362)) (node (lf 120410684874907) (lf 693636811892932630) (lf 120410684874907) (lf 120410684874907)) (lf 3309873)) (node (node (lf 981886983952629915) (lf 15301640256) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 98531217821735768226848774) (lf 981901273442500692) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7449927719) (lf 792721501253402656) (lf 7449927719) (lf 7449927719)) (lf 3391845))) (node (node (node (lf 319495) (lf 109960223457352) (lf 319495) (lf 319495)) (node (lf 10847144912193109417990) (lf 918828890037256236) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5436465223) (lf 675614716802023432) (lf 5436465223) (lf 5436465223)) (lf 974947)) (node (node (lf 5435957257) (lf 83570400690200) (lf 5435957257) (lf 5435957257)) (node (lf 1450033) (lf 100063611977782) (lf 1450033) (lf 1450033)) (node (lf 52232775721031) (lf 891789696731430924) (lf 52232775721031) (lf 52232775721031)) (lf 3293455)) (node (node (lf 6715326495144419672198) (lf 8486529180390187106332) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1441187619047604256) (lf 7896161336625625464904) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332690034775) (lf 792716001950433302) (lf 53332690034775) (lf 53332690034775)) (lf 3440961)) (node (node (lf 88521223397517) (lf 13690994764) (lf 88521223397517) (lf 88521223397517)) (node (lf 44535120453701) (lf 981902372954128470) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584145509) (lf 909815091565248544) (lf 7584145509) (lf 7584145509)) (lf 3342703))) (node (node (node (lf 900799099506311300) (lf 8633778871607937433624) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 102815948431523) (lf 1026915280557473836) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966972615) (lf 74772696776712) (lf 14966972615) (lf 14966972615)) (lf 7986798679)) (node (node (lf 1543675923) (lf 125354795368476) (lf 1543675923) (lf 1543675923)) (node (lf 12416491669) (lf 900822188109135930) (lf 12416491669) (lf 12416491669)) (node (lf 1108007568553853078) (lf 7674539170375017906196) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3293467)) (node (node (lf 10330573015638421454856) (lf 126455380754476) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1613893) (lf 1053952272021405768) (lf 1613893) (lf 1613893)) (node (lf 53332690018385) (lf 999881586957074454) (lf 53332690018385) (lf 53332690018385)) (lf 3391821)) (node (node (lf 6375596055) (lf 125358687682646) (lf 6375596055) (lf 6375596055)) (node (lf 48933703852041) (lf 8634103167064992415834) (lf 48933703852041) (lf 48933703852041)) (node (lf 61030076604459) (lf 891806190613872682) (lf 61030076604459) (lf 61030076604459)) (lf 3391869)))) (node (node (node (node (lf 1335431) (lf 12214919222) (lf 1335431) (lf 1335431)) (node (lf 725166411895472272) (lf 15436021862) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 129206375243971) (lf 1053968764158951526) (lf 129206375243971) (lf 129206375243971)) (node (lf 7584194605) (lf 8781587024572645507120) (lf 7584194605) (lf 7584194605))) (node (node (lf 918820095555379332) (lf 819738701508034584) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 90673421238057828838834188) (lf 900819987475267638) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1728595) (lf 7674512144379207122956) (lf 1728595) (lf 1728595)) (lf 2023663)) (node (node (lf 117108525670547) (lf 1053928081825726492) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107986675685179542) (lf 109959216431168) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 66526426767385) (lf 7674728321559367811092) (lf 66526426767385) (lf 66526426767385)) (lf 3244331)) (node (node (lf 85232590957989897410068490) (lf 12483035194) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125908377247941) (lf 1026932873280389196) (lf 125908377247941) (lf 125908377247941)) (node (lf 8634112179769926238370) (lf 84668301426714) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3473755))) (node (node (node (lf 10000343173) (lf 963870384875814966) (lf 10000343173) (lf 10000343173)) (node (lf 1351717) (lf 94565516705836) (lf 1351717) (lf 1351717)) (node (lf 100344827939109294114897932) (lf 1071965570817966150) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943791) (lf 8781541999571487998020) (lf 16040943791) (lf 16040943791))) (node (node (lf 1433735) (lf 8043735262827291246616) (lf 1433735) (lf 1433735)) (node (lf 4228243499) (lf 963870382258569270) (lf 4228243499) (lf 4228243499)) (node (lf 102762974726248130400632900) (lf 7305631306099873546252) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3260681)) (node (node (lf 84023517546404981246148614) (lf 8486457122796149047324) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362575917) (lf 119854821228608) (lf 4362575917) (lf 4362575917)) (node (lf 120410617757850) (lf 720658407912374294) (lf 120410617757850) (lf 120410617757850)) (lf 3359035)) (node (node (lf 18143888236565) (lf 983104) (lf 18143888236565) (lf 18143888236565)) (node (lf 118211393167559) (lf 1026937269984690260) (lf 118211393167559) (lf 118211393167559)) (node (lf 131407143526567) (lf 891800691847708704) (lf 131407143526567) (lf 131407143526567)) (lf 3228009))) (node (node (node (lf 1368199) (lf 116557293224020) (lf 1368199) (lf 1368199)) (node (lf 819750800901554310) (lf 954857686519414828) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6375989323) (lf 828750301493461000) (lf 6375989323) (lf 6375989323)) (lf 811091)) (node (node (lf 9731940489) (lf 1026904285978066968) (lf 9731940489) (lf 9731940489)) (node (lf 62125695672337) (lf 1035927977370370102) (lf 62125695672337) (lf 62125695672337)) (node (lf 103367511432038939215151126) (lf 8781541968785162420236) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227925)) (node (node (lf 7896026205551422750854) (lf 1053928082765594652) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 5033730115) (lf 954873080219074632) (lf 5033730115) (lf 5033730115)) (node (lf 52232909938767) (lf 7674638250666331865110) (lf 52232909938767) (lf 52232909938767)) (lf 3195205)) (node (node (lf 87971467575436) (lf 13691125836) (lf 87971467575436) (lf 87971467575436)) (node (lf 48933703852103) (lf 117655798022230) (lf 48933703852103) (lf 48933703852103)) (node (lf 7584145481) (lf 1071944679627096096) (lf 7584145481) (lf 7584145481)) (lf 3359091))) (node (node (node (lf 221195) (lf 100065759117336) (lf 221195) (lf 221195)) (node (lf 129205167055019) (lf 1035922480349102124) (lf 129205167055019) (lf 129205167055019)) (node (lf 53331750395977) (lf 7674737322161552801800) (lf 53331750395977) (lf 53331750395977)) (lf 2023639)) (node (node (lf 10403094675) (lf 10469965852) (lf 10403094675) (lf 10403094675)) (node (lf 12349374612) (lf 954865383100809274) (lf 12349374612) (lf 12349374612)) (node (lf 66526426882133) (lf 7305631310497920057364) (lf 66526426882133) (lf 66526426882133)) (lf 3490077)) (node (node (lf 101715631349911) (lf 102266795671606) (lf 101715631349911) (lf 101715631349911)) (node (lf 55531042021381) (lf 8634031101774372962380) (lf 55531042021381) (lf 55531042021381)) (node (lf 12986944728738600517712) (lf 8781532967083465801750) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211601)) (node (node (lf 14966595743) (lf 125358956118106) (lf 14966595743) (lf 14966595743)) (node (lf 110514274869385) (lf 1053962167089184858) (lf 110514274869385) (lf 110514274869385)) (node (lf 109412288167125515646877738) (lf 1071950177185234986) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3506557))))))
set_option maxRecDepth 524288 in
private def p29775 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d9c09d4f8f8c9612227c6c0811e5d3e2e3b186b89f133d0c10c4f8786c23daa788cf1101653e1615e8ef29f071d943b8c7f30ee13e0616480c88d9f014c05986cf0fe21ae403580051de93c4e0598f1302791d9e05986cf0da61fc43f186b90ece01a400383b09eff017c16580c89ef707c403f8f7a9efb0c1c77f4f7b81f60c1c7974f798b42093a355c0d508ba1aaa7bac45500a60d847ba4f7780a63dd61f183b29ee33dc40594f738efa12227b8c6d30d7a01aa36cc6d901653dbe17b831c9edb014c0b4813c9ed717dc20c4f69868a08527b3c30104bd3d962bd8e9a8d570fa4185c0530d550c1618583050fbd3d160b48f449ea71b3c0594ef59dea09523f0cf53016519863fc87e10cc13d8e029802f00cd3d8635e87329ebf05a406982b71dfd3d76191831c9eb7014c01883f300d13d661a782e88fb7030c05e87da9eaf15ec2464f55816e030c1784eff80a63c6c3d3871704a6003c0028efe9e37014c36086e91e353c4678882569ea71b543a6c7d30e993d4678a86f28e471e9c39147618fc61d823b6c7510ed93d3e3d386f68e1f1c3c05946d18da202ca781c32901663c0c0cd4e9b8166123474d86ce9e9b3cfc1ac4f339e6608527a5c0fb027509b6194826c9e93150425285570a593ce602f8f389e8f020413647418ff21d027a2c05301a607a410a813b1e873c5438346cd8e461e9c3664f4181c60a9c1754f3f8fd21d5a356c6ad0f093cf6165825e9e771a743f387f90fed01ce05b80bd00e51a2633584a30a2e150c34446b38d661e3a79cc2cb0fb5127624e85808f371fe43cd47539e2a1c7a39fc73f10061d4a3f4c7eb0fd11b5e36b80b28f131fe43c44f3782460bea35bc3510d6e1cfa780c46f01911c760598f010e391c6e3f8871a9e6b1f8c3894f338e0e1af63f186bc9e6305a410a4f2f80aa02cc78981429e5b200c39f47318e3a1cc417246c78fe61b1a740ceef05c91f7e330869d1d021f7a790c08100ae08bc790826f0e223cae3f9871c9e233c443894f0d80ae3c82387c6cf0fe21b12357c76d0d5b02cc35786d88d531c3c38b86a90d5a1ae43b58f0c9e531b4c05946ab81661b3c36986a90d561ae43b38f0d9e1a01aa793c0b307661b4c792c7e30ecd3c8e38b87a70ed53c8611782549e3f0d8426e83b89e3b288413589a69e37019c001813a8e631fcc3984073807e01ca78cc46901913c5e78980b29e1f3c3c0594f158fc61b92789c6e51e231f8c3694f0f8daa3ad409d47378d5a1cda786c00707651b863f886e09ddb019c0598eed0d711bd63e986f49df73bec3874f0b83de04ea784c7f10e1d3c1e02d80728de31fcc37847638fe21d8a782c0b31e071bc4780c7f30da11b9e37387d30e293bfe09d80671dfb1b8477dc7f10d713be610a810f0e0a1b763f986dc9def1ab438b47c78ff21f1a77ac71701661ab436b4ef3845e094a778c10303753bbe059872f1ddb1fc43674eeb808a02723edc23104bd01e602d80788d631ac43ed4e9380863a4a39ec39509911ad635a873c9dd308e4334468989821e3c34486b38d661fb2773c54d041a16023a9c75306a53b960488450839b06640e64edb843a078a766cecd0e7d160e34e85831db61fda771c23500511ade35b87529dc3160433784a10f5e1e2c2604edf8466011c1274edd894e04c4265473b8ea6200c39d4edb8ff21eb276cc4a71daf04942654ed58cd61a22769c13906193b4637e878b8fd61e2a376c6b30dd91d163d087b30e893b3e3c3879990061e62766c8030fc91e4640187909d97008c012859e9d9308ec168828485c319ec283813909bd0846170821106b13b1e16782849d8b0e7c2234ec38afe12763f487eb0f5d125624a80bb09393b0600b8025074d3afe27584e302113af602d80e900e53a5e1b58e96974b11c41b5842a97332e6475e85d70bc62e9275ecbab0bb22e8a5cccb9f173a17745cc4c7f98fe32141f08c8098ff0fd41f28c7e9d7702dc05d85750cfe13d23a4c7f10e913ae603083cd0d060f2a75bc7691d6b1f4c3734eb3818200a211ac2350cd113c634184f100c211c41e64eb180c211c41e54eaf88e610aa756c10109713aae331866709e53aa60ff85749d4f039c02d818900e51e8e3f887a29d4b03f409a4227816a02f41114221844e02dc1104ea388da126a750c2f11d3f030c1114e9d80b603a403b4e9b8fe21df274cc119048600a274bc471084913de27b866509e13a3e1b28e8e9d2b11ac03083fd06c60f32749c05b01d6100c03b4e9180b611ac20083cc9d1f110423484249d1b11ac20083ca9d1712c42598e8705f13a2634e83510fee1fe43aa4e87849a091c0144e858cea14743444e838d3a1e64740c8030fe939fe16882869cfb08dc14145fd8d1a185c20885fc8f6f1fe43db4e7b8d1a1514312829b1cf31a7439587dd0ff939de3468545082214ba73ac5c71cb139ce2a0852c9ce3040408381dc9cdf19ac339850b0d1139b608381b49cd7199c33285d10b960b4c12f4e699cd22f1427f8bdc9cd314142878bb29ccf19ac33a86889227399c19c83411225399e490833d15dd3996599833f14bd398e1a08343147d241e490833f120d398625584ad0051397672e8e5f8c32288272ec24b12f5396e34782f5068a0ce41954e59846e0b3c1334e578a821a342ab84a50a55395630e854b0871394e16e861f0535) (ReplayFast.packedGroup 6 0x410637f87fea07f1eb42bf503d835614ea81dc3990b5140e62c98028a06f1e2c26050358f5a1ebc3c490338fd2130432c8ed4a063120c30e843aa05f164c2c88028a03b153480e502d8f8a1fd2815c50f098212fc085837703c61144103847d0b0940a62548538a023150c8084f3f9e7e0d4a813c13105f9409613d860aa0471a7432a8ed48f3f1de43cf502184660a123e4c7e90f91407e0d58332a03b01fc03e901b8682406610781cea02f3d243ce90158fd23b52809c5890bfd4046251852ea01f19fc353500d80ae1dac7928ef71e52002c12a500b810611843d94fc7842a3f1c044500986520d32803c0ef044540163638764a0070d841f48f8b87663e2c035500183fe03bc372490780aa13744838eb702853ff60198055019a3ff44008fff8dc21b127fec1c901110d2615c834f06913fee01880d507e601aa7fcc5950c113fde15c834f0dae1d3c1a44ff59f1601a27f9c03d013d3fc6166846f0c8915ae2b58fef895e14e27f6c201020606ca7f5c5331cd93fa632385b50c5d3f9e0fa830702753f061b184eb1f811cc6147822d0e611c7e15e822f06520c1c38f4fa389b2050a2cec59d1f453f9616682f08b8716f42e186688b3f167c334436f86de0db43344fe38eda0ec2781c081057e3c0a36ac081057e0ca436a4fe19df609527a5c3071e961b9c1294fdf9ed60e9a7eec46b07991d4e3a982708e3f1c7c1384fdb88ee0f4a7ecc20502ad3f5e0748fae9fab163c2d44faf807e3eba7e9c1811d793e6602e8f989fa3148c0cf4fcf86520afc377871b1f9a003c1384fcd865207c40cd473d894e1cf27e5c57d090d3f2607e815e9f8f1b1c3824fc584aa004c1d94fc38b1e183a7e0c47707953ece7d9810e9f7f0fe40354fbd88d60f2a10bc57d042d3eee070849a9f6f1ecc36c86b90eda3eda7dcc235049d3ede035800707613ed609e8fb38dc21b6a1c2c2550e221c643af876d0f860e141da84ff0bdd3ec626e81429ee71ecc7b94faf830e3c1a7d6c36307a53eae26985b307a53e8635e806a9e470104783471f9e461c7a7cdc35d07653e4e23583d29f0f1d6c34e4f7b88f20322398c2b50e6209ba7bbc0890d921b7c0874f6d8d3a1d6c1a94f6b86d20d9c3344f5f80ce3bf4785418381ce060c01f8f069eb31ffc3d8857e9eaf1dec3ff4f538e920d2a791cf351f093c860b48f0a9e3f3c8c1d946d380be1b4a2afc1f90abd023603e808c9deb015c77a4f1180ae3c42355c0830d551aa602c86a889e313c42794e99824e3a62389c0570e2509b6040826c9d4311647ab4e7385723d62731c0831ed539560418f868ad3119c2b44e5385863dea483c45f1e3d200e0768ea0900307a47d047f980c23e4a3fbc1e91ed91fce0f48f5e8fe3115c7bb47eb857a3c82035c05300d5019e029806680db014c036406980a601a2037c05300dd17fe34585fe8bf71a2c2fd45f98d1617e2295c68d0a55169633685a4833701fc0cd425380ae094a137c08104dd067603f819c833f01fc0cf43b580b20ed21d9c0590765022603e8088882f020c20b43b180b20ec21dcc05907710ede02c83b684b3015c12c425580ae095212bc05704ad050e02a8142827b015409e413f80aa04fa0a0c055028104ee02a813a882b020c20a408b80fa022a3f1c4831ca9131633784c4898719bc26144c18cde1302138c08104e11066041841886571a3c195452f8d1a14ba296c68d0a591f763468e72865f1a3c197432d8d1e0cb225fc66f097d1f5e73189068fab0cfc72947d382fe3e6a3c9c7eb0f251ee63f587b88f9b1fe43fb47778ff21dda393c7f90e4d1bee3fc86fa8f7f1f8c3df46df8fc61b7a3d9c7f11ea51dbe3f887cc8ebb1fc43b7475b8eba1d6a3a3c75d0e8d1cb63ae872c8e031d7438047b18f661ec23d0c7b30f411e563d987948f1f1ecc3c7477b8f661dea37fc7b30dfd1f2e3ee87ca8ef31f743bc47bb8fba1eea3e2c8030f891d463a887d68f871d443e147a98ea21ea23cbc7510f2d1e163a887848f4f1e9c3ea47c18f4e1f023d2c7d30f491c263e987088ebf1fcc3af470d8fe61c3234ec8010d391ffe3ff869c8fef1fdc34e47f58fea1a723fec7fd0d391fee3fd869c9e67034c0298f329f0b015c7c24f0b81f601547854fa981be00f47834f3d80be3cf27a4c68d1e913a360308e8c9f4f03bc7514e7580be39d212fc05f04bd099e02f826684c7017c131426180be0982132c05f04c90f3603083cc82af01740ab415d80ba05720afc05d02bd01d602d807480f7016c03d415b80ba056a0acc05d02b101de02d8076879f01841e743d180c20f421e5c06107953ac61b58eb09d3b010474e4e5980be39627d2c05d03fa05fc0ab4f339e66019a7d1c59b00511cae3ee872a9e9f0ae406c834f05c53d2e0f88057060e3d2a741c5411d05157e2af81430fc31ba43a7834c8abf157c3f0834c87a701841e94ef39e361d3e3d3874e8e2f3d3c38b4713858607c41948ef3069a1c4c3f1874a8eeb1d443ba4ebd80823af2377c7f10ddd3e8607b816302753e7e01283aa9f3b080c3874f9b80be07f418881569f3307f40644f978462093a38ec3c309e91b5638e82708a53016c02080768a4b14a429287de81671b540594f9580823a9a7c9c0f11f2311ac0644f6789421f7a387c0f10dcb11b4064408d8e1e0232369c0530166014c36987e30dca)) (q (ReplayFast.packedGroup 6 0x16143d88758802b00541ea9143225506160fb84dd027900560c280148db70b7419f8358830b01841ea91430ba50056030805b030a1fcc00a8c8082230724066808a81831d3c1a540378d0e0c8200ac0150a261434432401580b6018402e8c5502ce042c05e801d10b61b6c624801518b206d40eb8838802b042c42d83d5002a089c02d806100ba31540b3810b18c206340df880a802b016c030805d18aa059c07b81ef027a1b8c36e86f10db6312408580c1037a04440ce8039006e31e4632911318fa149c00a8c8290730634407904b1021005602d8061018202fc05e8021002a3d042ba8c6f209621141d3809b10711b6e02d806100ba315407b86db18b207bc7da914e8db700cc02d806100ba315407b805f18d202f400e81b5037a044436d86e11fce31d242dd05f10b6146442f514f80660714088514d8b52452e33384ce8fe7016c03087f31901452631b85d48fe7140c28488648d5b0c1c3f9448b8d5a122a8a3c26b1cb520263398ed480a3118c02881f709ba20248a2c0d5056e1ecc78986b90006019a8a1c0c1016a126a8a0c3e507e231e271ec3f307f638f2895c3e900c2016c63f50d7845e3bd2786c2bd1e19211642282dd10b921864308c8098f71a048954c6b8a86435a430c3db18f506160c288288ba70fe41fd8e44830b016c0c288610ba6313a416c7691e4a3ad479480090279174e430818500c2016c64085d3105a31aa639c7a70c6520b6416818500b60bdc6334c6b80b60614639482d830a08fc1f28c6b105a20dc2f3882b227f16342d54c6b80be016c635482d8b7220b2898c6670cc613d2638c2c31ef9174e28c850d0a36217c0958818830b06141ea80c1016a01841f483fb093639122e7c5d30cc6173a430c5190a1a140c42f913110c10616030805b07c206141fc8c70830b0fe40c2513d8dc204ea678c16919e144ee21086089e2f0c1c1618f16830b0f84030805b22761464286851b0afa140c430885f103231840c2904aa2770f8402d8061190144e604d8450a26f0d8420a51318cfe44c27c5c013000a3e2a802d005011544d630d90e4a267128425f513180c2017425384f498a731cc0b58c52a25f09643738142a25b06ac0ee512b80be0174190512984960be2893c58d0ba10c6602f805d0631449630286070b950d260f583488d531aa412a473b8e760d4a891c66704794486199828aa23f0d741ec83b0a23b08ac88dc2c504a93e867d08780a23300f406f8074a22f11e41e651158c7216542e55113888a44461b284248a6714cc0dd508f9dd2097a3b9c4170c5e1e9c3b946f786520a4437b819b0006003c84746f78dee1bd439186cb04da0014044510f8a4e067a886c1f9058e0d32847c2b5211d442e0f780fb02854426258910786e619a2882c5351d2d440e15e8258a2030414273815ea1ff07d40a1441b883615aa3f5c0df00ed0b7e04185f7045e3bd412a87eb0e320b7c3a8862ea1fb11d43008373084d43ee0ac8320a1f3017c06450f7894e43d634386689f2710247c9840ca1e700fc03c465f86460bea25dc65f097616927abc3431ead43c6210844ea1df16342d450658b5616a402790649eaf1894043843f8ffa1de421f47e38a963d5c3f145f98c52162c2fc50ed81360ab2875c38d073a00a27cfc0171f3d43a602480a29fc33f8403550e789063d62872d0890b01438e81a85808e3b1a0c38e50e188c2437e31987a70dad437631290dba02a1fea819c5490cd6143c3ff87fb0f1e40ca86cc4110a55435e25184c09da719ec76950d58942140426047438f961d0a869c7cb0bf5400e22e9002a05b09ac81685fa8d631ff43588652a1a312bc29f4cbb839206fc65d5037a06e1fea867d063097d43360e28cc2a1970b3c11b8260a1933bf409d50c7859642f2862c0490141430e11d8668a183395c28285570f361eb42c050bf81020ad436b50bd8462098285dc0ed05d542e623083610b760ee285bc5bb076d42d6837842aa167020c22f87b2a1630b0c0fc8f28a15f05b40a050ad8aee159a855c0ed03fe0322854c47907a1429e16490a69ef30a347bc50a7854642961198282a147009483f8e6102693c8e0738f2296e3179c2f18b7096db17742f085d916d94286257903ca13f16242d2509d886610bc64c509b8cd63cee733833f1e753a2619f82dd1d113fd67fa83b0a13332840b68c86a12f03bc0708c9ea12b17dc39850938866022a848c3e3076d423e14880890d9a3d1a846c5c704cd422e3b78630a1131ec43ff50878bee18c2842c60b1749420e07b80fb19113c4e02a8f129ea303dc0e281ef03363d4409e5081809e00a283fc59720fb1a14334507b856a08b4147826ea0f311942da83b2a0ef031c05d8261003201da83ac64b05d141ce100810302bd0eb623883ac9e2f07a478b814085e709a419842ed85e602e41764aeb8136078a488c91106822baa770c69b09f63b82838c4a109f61302837c4af0a7541b607f81b2a0d7199c2d4506989521322833c0e509310eb61b583cc874b0e9400d83aca0cb0d941d350638f1e1ffa830c5410b01417e25484caa0bb12a4267505b84960bf282cc09b20af06ac0f050558d0e13e2829c687063941461cc904f894e13322ffc7fd0f9617fa826c6670b5616a40278367074d412e25384caa0930e7c2d750478d0e053c18e50458b1e1822821c4210a71) (ReplayFast.packedGroup 6 0x2322912c3332426068c0ac5223817615d2910c55717d943165368f4914cd38d60f181dd218a069c05a80289b8f488471a857d1b8d48862bc85771b85487e600855717d538e66e28e330af638e290ec21d03c6037c0c6521b83ba07840708224a43339dc7a48b86a42f308c16e8a82a42b1a343458c00959f1a343458acea0471fbc81151b1a362113a55fc6730cea2afa909c68123ca0c82908c3311d9219a2907d19f06620b448bc8330a41b199418e50e78a96439a905c39f24130d9421352078b2619a2902c557207e395a529ca530c2e29ae30c861314a929a65348bff0c3229aa534c6130c3e29a28f8d1f10c32184c5425203a406185c30c8a56a4072a0c3128ba8a403049426851ff84b647f62e885cd23f711e41e551f9832e14ba394c72923ef0bcc3ea51cf8d1a473a8fac7cd23e71d541ac443b8906021c21d4add8ce219d456e51f19846187c5414a818cfa3b1a529ca53174e189454047938f3a1e4c1704a538c3a187c5294c198f261e7253acc190c3e186c53a4c199832188c54051ef82ae13e28f6d1ed0a8a15045cb51ed97e6152c5c851eb8d0a47a62cc8668a3cf479c5f9854712a9479e2a0854d129947961c18330a3970cfc8e551e3893a3b528f0c4a90992417c1b2804d075140660439018a3bf1a0c3344b93972624dc2a589549727154c2a68b9692672e4c2a5854d126547762a988f497272e4c2a9894ea3b71a1476351d98952013c02584cea2f345e4142493b9566150455a4939927215042a3893a92732edc2a68938a3af188c3e651d58946474e2508bd8928f15444a351798b2645e28e8c62106fa433a4a3c5430a92251a8e7c4a3219d473619f87fea37f150c2a785491711404e13490128f7b46fc3de50398b6216ac1d09038a397084c62a421f8186087a867c66f219d472602380a2a20f0dc48834bdb89fe143c5ed51c79d921742498c931238e24ac2a5893aa38f15342a98b7c9263153c2a4855112614716023809ea387083c7b651c181ca027a8dfc78f098946f625b81b10a7546ee76a87e70f6e1e2425d84bea0c7418c26251b98d06172a8dbc36b08e2109a8dac4050086102a671c371020e3acc2154cd599c6194466a51b38cfe19a28ccc0b9017646628d8c42b08d2114243bc20f10ed0cbe3a2832ea21f19cc88751af8046009414580c7085540fe3cd903ea35b03ac03b51ab892603228d4c4b10051469e16b83589e9b3d3476a50138c2a404a8d2c14f09ed468e10d80c8a3430dcc215502b8fce1fb43c487b12055467e34086a6a33b1e3c3de519b8cfa17528ccc28b004e10aa3e4c6710f9217e28cbc4b300514656287851316c9464e287851316cd46461cb90eea31f0c748c6c201020606d28c5c4ff21b5462633e85caa30f41040e9518581e20bc25abc5050a322d5a8c1cead0cd14606014917f896619a2767c4a320223b3c25f517d8966054c82a517b81ba3dca3d5c7990f551a2608686889f0f0f0c8a743559f0e0d528bcc2330b5d3cfe79f8e66a2ef083c62a51758c2630728b9c2c905e117fe33685fea2e319cc80a516f846e0b3c145516d8a1a143c27d8b62a2d31a2c8b4516b8a0a22f28b4c61521b517fe34586150b1217fa8b3cc230c36306a887c50521b51dce23087728def0ae437b4f578aa63d5a781c1f11e051b560f886d4822700e40894c8388ea320a83ac0dd20e942c602b90b0a15b1164856490783ee241a804c2bf20113fa62328fe89e970b0c7a54b9d8c2a2e720e6c33d039938f61f48e3c83e707cc8874fa383ee3e8a85bc465216d2dc62ec8b7084db0afc1364ea181b63a82739c0d91ce5395622e8e548ad307e42b441118066044284fc615213d17e630985f8a11b0b4c84650718a9241c2803c1ff200d200602a88009d0b19ac7424533840614ca8b2c1230cbd1fae01e87ea9fd7080c7f54ec98c063b2273ec2cf1cf9458e2dd86a8a2c306ac19a515f817202ec1428027084d15fe241857ea2bb1acc737515b83563ed28acc23104bd0a7673c829c9feb0b2c1324113897a044a3b3c767000200347fa51578462098a3e4c7c91da945562c785aaa2a705a4638515186ba0ed27a7c28f1e9d3e2e23a82d10c0a1912354cf8b0d51440e1179102a29f19fc257856d09dd450e2b6906e9223244419c833d123143363c484c0925f150c4974b0d8bc617745864c138bc617746094b9d86fa427a5cdcb9d219a187430d8b9aa19b2e7460c8621174d2e7630986170c2a2e726c9ca5d0c3e2f42497c5510a9e24ba41cc839219a364a5b7c5e516dd44ae2f285df0bd2305a88dc6850b1a172a4e5c9d10bba272a63fcc7f0ba70fa42e94b7393922dbe2f48a1896db175c2f285e316e52dae5b78b6d16d514ce0838532a2271b9c0a0508984560b0c1294ff381be3fca7e3c233049d3ed6254853a9e83080c83641cd8a8e0732763c6691ed63a6e2cc8028997b0d8c7de4c838c0a42d21c1c2371d8d00ee01d83ed0b460e0a640c59b083e182263ec0ed044931e663c8b2d09fe2d0a63cc4fb0a0a2cd2549ca8f152613ec5464c758462099a637c2cb04c131a615c80dd0ca23a6a024c0490139319628085070a162f1a630c5bb223531662a184a3097d31568448584989307a406c8f1290cb03347e3485f8f9e18ca42dc4d30fed211625c8668907307240df8cbc90171dbc31947f386b2))) (q (q (ReplayFast.packedGroup 6 0x2a363fe858921a51e4e3c98b2a94b33d243d0849694ab05ec0bf81dc917b0e5490048ab827219ec25285571e9222a660c84de877f15c41df84f6913311cc2ba488b88ea441c2154863892246aa42ec0611ef51f2e01384b88f1b10441be8c5916c21e340cb87cb20260cd21d4cf6b0751216644b8a590426155c2c04793951a22a459484a50aae1e4c7a4484d86de0f4a424cd291b0a058c6eb4841804e22f241dc2d3211d008680f80208f93144427d88aa892f1a2c30c91cc83ab146c5af40bf8ce6405a010c1d5240e496c00f8021017e0cc2179c0c5092d07560ea8a0d03aa21344f381d513fa07544eb884d16f60bcc0ea8a5312e62df4335903f136917e62588e8683ab0bcc529884d03aa27b4501897913761a34287866b24aa21345bd833f1e761ffc3fd923d10821e3c80a922f0ce62b749308ac483ab0bcc529884d16f61a2c0ea85f913ca19ac92a850f0f9221645288b23245e0cfc79d87ff15521e3c8b285dd244a49845c547c992e2120c4d9850f0cd6494479d888b22ca26222fcc1d505e6294c4268b7b0bf2274c426896d135e120c208868b0cd60cfc35887f50c4e18a43cc85e913d6395c4e0923913c517e60ea82f30bf225ac28784110946120c29585550f920ccc907819706ee2d823e4c50f0666065c5db879d0fd2399c4b145f985e6294c2fc868b135a143c335884d16f60cfc79d923d130517e620882f30a1e0754241884d16f648143e48a530bf22124441812305fa0ccc0d389b91362208c743858d24ad17e628784110f92120c345866b2396497c91b89b90cfe16348f241d5940a1a2c179866b24aa294c4268b7b03aa2e0442e8e65082248bc3fa87991cae2ecc8d9849f245a39da0eac68b05e619ac529884d16f6143c0ea8a55164a0cfc79d923d15590756179850f109a2dec20885f91076075444c483ba2ca218c51641d5a4aa20ec9178a3f0426430453291b3096612c42148e8706660bf40ea8dd68bf310442fc82f30a1e21244579165152a218e1998675032e40543ce8bb6909321345bd8a5305e61a2c335903e8bf30bcc287868b24aa294c4268b7b02c217e4424922f10c60ccc9099225032e46cc2728b6106ee483a431c161064a2e1474591b28bf3143c3358a53109a2dec19f8f3b247a264a179c2f3109a2df45298b7b14e22f1c5a1866f067e1fd43cc922d17dd0bce1798a030d160bcc92a8a53109a2dec5c88a6d177a218c6018b3f090619bc91792510d62234c313862902462ff417e867d0b96091c334836d24510bce4268b7b0bf21a34529884d18462f4c5418ba9169e19bc2419217067e4944472812305fa08fc1798e7aa4a319bc28891ca8bf317e442689f0907b0b744d745f992fa17e433792510d1a294c4268b7b107a2c9c45d833f02461a7417e872d047e47da41ec83d137d498e33e83bd0b9520f6337868d14a640fa3e3c6270d6117e69289255109a2dec28892631482295c41e82130822120c9178585240a1eb453387890f8e49842fc8a7ea4c7294c4f085110cde1a3424191cb137d497e3468411090648148e589b0a46f1444337868d246e120c8e589aaa4a321345bd925113dd495e25891b2a4a31a345298bab150a497c5a84b858cde49443468b2524ae2e12928c4a30d1a104492f8a951672155c92851e5878647942e852618d0619a424f84b309621304743810b05f91ac616e833f0d61497e337903f867e1fd43cc922d176d14ae2a0903f0a5549762588668a4b70ccc0d39255245e16a42d583911d0d49663cc852ca4af0cfc2ab821321c949560969253849a0bf2531cb37067e298a928c7931cad0b86252855705c1493e1ce85aca49b153c5ca524b84621742924c473084d48e62c69238a48f17448dcd1b9248b0b4c12f52438786102a920c14f242548fe2c685aca47b1a344268b7b0666065c52987ff239e1e841bb92350aaa483a91dc3c3234948e61e191b8a31719cc8c551bf8d0a0f0c2e84b7ba37e2dea91bc4a3082214341bd847f097e10e43bc878c9d870b741ac4b7f9d863b52526ca4d0c4a185c52e4a4d96fe1864526523589461f725f7cb971dca2fcc73b8c0e81c307740f080e1014100de0a78036976f128c73b43a78032009c1d34b7d8d1a1a2c5f74b7b96fa152c2a08b7a96fb2df42a28bb6a467163483e4b5396a6152c5ac522f8b26164491450a18ada428228ac51510a1482e28785130a2e22da6c9cd930c26186452f4bb98d1a1a2c5dc52078036025c1d091b08a2b144428a8b68a2db2b5c2868aa4a2b715242a18bf296332c645964ee597e6128c5e34b198a322c625abcab50a262a7a428c8d91172143446344fd89fa45b45ab885090a72d7c5ea8bbd176a12144294ecf97763d245d94b618a863b3a45ec0230972481a27ecb61117a13f271ac541177902fe05f922896c32eb45e3850916b122f627f851316c1215e1e585ce90ab03bc77248538a8248ca27ecb6909fa2f7a428cbb50a062d7a427c8bd1e9222fa426d22f22b60e8c1cc8393073e04c417e82471c6a48a41038015109a2154429885710a2152c82584112182213a8adc4a922b606ac29f8473241548ce7a48557207d48c633590daa45f04c426840bf817e0a12916c197066522d628e85050a3222d2915c4a7236548a601481a70665489619981a72449489e913850b0a3e2d82913c8b70a12) (ReplayFast.packedGroup 6 0x1ca611983308beb288c19981ab0bea150450345f582620bf419981ab032e08fc17d85f50e520c8c3aad04b24491ca62c49215053e19b41928ed90e5213441bb85a50f6a1eec3cc87fd1e920cfc59d47299db243143ce87b90b4a0ddc90045f5866606ac50345e58cd626cc79d89888ab312c42cb91de892f0df43de8b9c889312c483f429f8c4618545414085810a0a7c1bfc02114110a7e042829f004225d214fc29f004202144f48021142a143c2a4866b00421a2c30c8449067e125c34083330662065c0d5826921b627fc32b865906fd125e335868b0c320cfc3fe872b092e1e3c3fd8f3b0ab22b3425184c102160bf411f91f715b1156685091711581112601089b6853f02140108bcd004229e460d86190d16302c2a4866f16960cfc24b87cd0f421d5480f8bfb09460a7c5f3867f06660cc40cb8269202248d41bf85f50892307214fd22d1e91021614f89730e52179404290a1053e2df433f89b50ab2178c606455990a61624311866d0bc62fc425185588e530a7c2f285e31789179604290a1053e2df433f8bc717e63b948ad8c0f0b121854538866d168615661998331032e09a41bfc33f092e1fd43d087c50a5a1e342fd429f810a0a7c39443798f3248d214fc5e5053e178c4bd429f8bca0cc41348333032e143c2a490a10cda06f431185e30f8e0cfc3e48bff0d1a473c3ff87fd06fa0de41bf85a30f421cac14f829b202248d416d85590116105c3ae86c48f930cfc311850f0a9219b434584971e761fd43d087c5164a189c807855521ca48d41098ad1248223423e3c5e50f27178c4de45e586621e4c542867f0706175c2f28a7f14960f0c8e385ce8f270cc41348333032e428490a87931846188c2a490a10cda2d4419f84970fea1e843e28b250c4e403c2aa923518051e4e3118333032e428490a85490cfe19b43c98b4f18020cfc25187cd0ffe1d543d0852d1d8615542bd87c70d4d1e4e8509215137e188c19882690666065c2a490a10cda0cfc24b87f50ffa1e843e2872b164a1f54313823f201e0bf42aa8123246a234a394c9f1010a428439485e316451ca64f8808521422ee439480210f2649041998331032e09a44f689e5112e1f242f18a5e8f9319b419f849715521e84313900f0aaa1f7432c90db0a3a178c46247938e520cc41c1896d0f26178c55c47938f26178c5e84793866209a48508bb90cda26bc19f8f3b0fea176428c87c5164a178c3138bcf17522d723c6c5550c4e1a9a394c6230c2a2972042c78d203e02145be802114ea1e4c427872922ca2afc3e488538a86178c5f847c990a613fc4fa4729a03e02143c6802114ea1e4c42792250f922164455854317ae2b2c39488ce9157216455f8b7d10a719b442990da90b3145c27f88c890a70cfc2f18a6e909f178c5a04793810a28423c6c085178a02142f18bc68e5304e41928d6a810b407c0108a75010a2dec3c691650666065c3948793117e48545038a630946486490f92348f2728a44df47298f1a048c17e83330346065c11f9165203e02145bd802114ea19b43c988ab066208cc142824f0172031c168801b009e010424c85750d4e19f41e9840709fa31fc429872914851e3680f808516f6008453a866d244a1e3442788590666065c45fca2b0a1e19b433a88bf02160bf411f91bb06fa24ec34680bf1e76293a49dca51171a1a2c79d4859a45a28a2427cb7b17721e4c1998197109e22ac742851d0fda3cec3d888588f272ca45958b3316422cc463c84a50aae120c208852a8f1b2dec33692150f261e34199819714b22a5a3c6cb3f169e1e345934793976a298459a8bd5118e2e0c6328483239502160108a75203e1e4c49d916502460bf411f8333032e02145148a6514572b3c5154a658a1e0bf41998197047e1524336872912e202fc2f18a648e53399c3f48f3b0e522b72042c549242a26fc5038a63218a48d48088f49243e02145f64a638cda1e843ff833f12f924ee3c9802114ea407c9128333032e24ec2878a63159e2a3c515c50f0a9219b451580bf0bc62b1a515cabd14560cfc8c5493b832e15243368a971276296690a854911a629b447288cd14b2226a536c4a30a921444109879f17da2a44533479f8cf604e43cf48d391a629b4601821315230cfc5c24a8f952202fc5474a97952e2b945178ac914b22b4a531c675117e042c52dc32505f528a62878a29017e178c59c4a298bc62cf249dc549167e22c459d85570946144433d8bb6917f15242878ed50fce1e2483884c10cb6128c53190328f27008480f879302460bf41988233049e006c04b804f2361225e2f18b328f27407c010866d244a0ccc0cb8793112e22ae49d8ab315622adc52c8a28912f19b453a8bb9032e213c52d88aa909f225c45f884f067e3a0a52dc1971d0a1f9c3cd85e31d9d22ae5da8bbd118e3194455479f8aae1e7a42cc85914b52fbe0918324976f04e43cf48a9a33a2e723cfc8a90a5910e63cf8438976702cc3d2856297530f0c2e74b8b812e078a3e4d07306651e363e4878c8d63120c62a444985ba1ac42bd8358810b103c16e833f0cda1a7439682a1010a1f543fe87bb213e17dc1bb84490d612e163e687551d8529d653a86130c32185453b4b618a0e439249dc54912752c962c485fa964715242a08bba95bb1a343458bfe958b1a343458bf6889311f42244aa993d2)) (q (ReplayFast.packedGroup 6 0x43628d2c4a70991468e1618256a33b10741ba51958b7243828b1c46522c5332626d8cc8a2ff0b4414546b79cb60d1435b4d058cde15443e64cf9803601da678cca119f2070468243d99932323c64d846504560d741ec8cf08baf284c50c8a250bae287a509d17f142e1774509517f8bb2178c50e5171805e01a2629cc5302e605a46b5426584ca09841898ee89f1303ec09e483b8ba220ec2e54f61a1860a0a777cf6105c534ce0f58d329c730d8422e83b2989b11a4904432d85ea0cb25ebc20303650576102815c82df05bc5eb8c4c99731cdc7394b87810201fc65c4aaf85763bbc74d48bb91762e1c09c8aae8e3f325c6438c89191e1c7c6484e2383d23e2409d4de5856a0ba248ecde5060e388a43ac95110ea084c48e421781b6085a6e3cdc71c7145b611b82cf04bd45168ac804101723c1a89ad21b03fa0772590c1031641305e0738224980b30145e4850f182d443e238836b07a51f0e2db911d0e321f0c2f650e1a01a0ecc86ec00d00263bd27e5c3df1f95434e1b9853f0a7616b41b29248a18b119c31a50c1884214fa0adc0fd02b542ae1698264a0c3155c83046b38d662022851c455091142862a690e4a0eb00a408c82faa0cf04ac26643738cce14ec29f8373249141562398424a08f04c482f503f884614e2812c5c70811405e0278af2a0270c8c82350098886419a7ffc56d1fdd1d163a2852c951b19b45464ff78d1e083419e8c5493bb18744ee4fdf8c26185c4ef427f84fe09cc0104f8f81ba3e3a7b8c0531ee100ee217803a9fb3115c26d911e9f630dac5d290850b2a0f4a7bdc2cf01913d9e22e836107613d261fe8fc09b3707dc7d8411182223ffc4004d999b3234c426e8d9a82df05bc0b48ce69e77163c3054f1f81aa01aa78bc6bf00d13c3e2ca90248fc718743f1457f8a9615fa772c1991e913b6e2a4850f23c53b4633f806100ba12bc2b684f89d9f0ddc761c47d080d3b062e38a649d370aec83a4e8383e24022664c1631991251e04d844e9273251c49c4e77804e428a292c68d0a49157e02a855e9ccb19b489a4e5780ae3c5a6f1c08321c1378602a8f0e9a5307ac7fb482d80aa20b2678c5bb1e3e3182664c1e915a1331638a86bf00ce001412a4c7b80823b8a63cc66d23ad315e34785490cde0ce48314c518a8a1fea627c04d1d8204d2610c0ef1e0130662a384a3021a130476881cc981f0b348554bc3841e15342c04b5ba32a2d6c28c8bc29803010c03c48619c7a21825ffc15322612ff60a3831e97ef19940844b8d8052045c0d384b31719037e06f80a097e316441c985a897df033c37b4beb8a86473a5ebc16f02c631425e7c66306392ee62e2866896a72d4c2a4854f16a92a6e34285d094a32a6c5284bb78a9602125d4c593048a16aa5cbc1fb03752e360a48108970b1a1c92e4b83862a19a214dc26b05352d761c984ab099d2b961198ae496af1a0c8bf4b4f969e2f1c2a58b82969f15242a78b96967b189423f854b18a92cde0918eda9663069c08e81e0852f0a5c6f68cd30526378a14bcb31051e0a5c6644b31998a0a446f04b25823a06a40f0493b835224ea591c4af21e9215e4688856963f031c58f42f3816e0bca590c20102b12c7e05d82ea963708cc1444b198cd6437257dc2010206055a579c36500512a465488af50a262bea548c50f15212b960638282959f2b3c6828cf1189d2b4e09e80090f652b4607b813c959f2b3c62b816f1a912b3e0b1816518c509be2fb826e959b0dc42124a9b96ae146454d4acba1ea17e653185f8958311dc1e64abf8846411255ec32911012ade2598108956712dc0d48ab3249214fa559c5390a76109c0d48eb295630dfc8e98bbc954b069429d4a9b95362a7c2878aa495533a1c08e82fa8ee717dc3b94a978f8a17ea45ac8b5244d2a4628c8af2951f04143344a8b8b5616442c982fd14ff04740144a43948a143c5214a6d802a2092532c2d304c122ce53288b30a3a2d62532c5170a1e22da16fc2c505bd214602b91448a2b152c23f858483ab145442881d5178d086e0d2821b03b9298e343917e94bf3984014811f0995297612582b094b3026c2264a51a2da2aea527ca4f163e2cd42868b42949f2c64289850f16391d9e02c8766945701347ef4a2982aa41524f9c1010cd1279605d80c50449275610e91a29367272c4e74971845e1b5249dc4b70a75234e25185430fb9234634185cc919f13d47ec84ee914f2c6c5458139114d232620591b51e0d22fe0d5853e91572b945f5813911c91ca6394824e8bb7176c61048978bce178c4e7485385fa2fbc17c484f8946128459b47dda4b21fd23e4c1a30665179633d8f6686ff128c2528bb484770a1419840218bca00841bf40858cd6443a010c085004208ec8b292248043407c04287c90bca008409882fb0666065c3ee89ff017e27da3eeced906491f262f2802114311f1e3288e808f7b1a0c33487b98b2e3a6a3dac3c30aaa46923cfd1eb00511c2e28b888c8bcb1c2c2f285e3141d1d561c784ce8e17179450845f58f0a1c2a11dcc7b21ee129c76c868706621d5411d812f09923dac91445e5810a17d419981970bca02fc3cf8ed90bc627e205fc505017d17962fa833303561e7c8b28a031db21a2c30a87b50a9617944b847b58bce271445e89d48bcb179428289f28f3f04c43aa878f8262296a3c6c4a50f3d) (ReplayFast.packedGroup 6 0x3ca295dc17d25764ae60bf8c9482fb05f495f8c9f2572325a95fc181029e115c22a845b19363274652910f0d0a171c18d52bb832a0c4495d8c8ea57b02a4057909701da115c22a845908b6324c64d8c9d1946329431d910ea577311c0a78161060202a42298ca1032a0c5464b92b9193e115c1fb8c9b00de213435c85b325754ae6645814f19424ae40788c93069e26fc4d8850513694ae60a7814b00ba058418080a908a6328493a8c47032a0c4418a8c8f2572326c426836f0b663ef41fe8c991eb61ae495dcf0923454ae605480b108a60f9c2328ca501920b44648822f04a63bec03752b786d63a3295acc950622323a840cf6b21014ace02f8f6300ce32340158231006200a47b58c98a5633254957c311190d4ab61028158a557135c65052a982be321a953c45b19494a9611b823105524a8e07482cb05e14a8611882fca53f32446468c9305520a3c4ba529d846e08fc07380eb01d2324c154823719220a3c6508c9f191615f44b9529b81ae01aa753c0e7075e11f4753840500f606260c48c949d4f010c7538c94a5330374328848ca52f0f7c650529586223252949d15919194a361ea83e125194a464268c9aa51f052c18e528d9d62326a945c36106be326c64c83ff24a1435e04090d6a513095c7888f09000247da42fc0eb10be0f5429452879f2a325242fc649058a11942dd885f24f716ec2328f251e6a0ecc0098c60a493037416283e322c531362208c4ca2ef14d45d251058c9216dc15b862ca1cb16dc7e091769fc307e40f88ca30a6a32227e0c00100163f8231dc5b303fe11dc03085c7191e0adc32190010192327c0738c4707f23fa464e863b1f813fa604184550d9d18ee64f80e7188e0fe42e38c8f0b6607fc64b8fe9190e18ec1838c9923463bec7fd4fe9878616f42d98f8f0602468c78486b900de05840ac810520f93f0623b81ff00c2190c06480e7188e171c64782b71d6213ac607cf7d192d2be605281f5190e13ac590816102fa01bc623463b86c6171c643863b249244142f986050e3d18ee2e38c8f00c2303c64982b70b6610b42208c9f01ba194464b81f500c2171c647836503fe11cc64b8af9191214d4882842b1f8218ec7be80c901ce311a57ccc970b8e323c1b281ff08e6065c7f48fc124921814648833706522be27f4cc871efa03ec1838c472346010c07383ff0e2a0f2c03a8eb509a6058409e4fc19f8216f41b2839507863e3c83e81050a6212e27c7d1010b853df664390991ef93a6e93d8c948ea3432c6484209a50e082474d45f1869e325a104c5b507c20aec3258457041217c41d942098c960aec2da83e108ae08241db85f198e61daa104c64b057616d422b885f06ba32640098007001a192c15d80dd250e0b9419f828d0b6a0f8422b8059184a309c35e8f350f7e01ac12a85ed0be2311c64785a10c46010c7cb8c8d051e32441c185f31fd21d443b786d90efa3e3c246854b0412157428290e4a50f16d415d864b08ae202e405872ea50b0f946505283992a4a060c0927f988e49f61f38ca0a4f749e46458fa524ef040c93b527983d6325a93bcc8903e2325a3e8c2c708b60f2c1e684d309d616cc6518ca103f218cc85687a50fa149d60c08c94a41716ec1ae84650771023e04781e29167132c76b906c886b1a2c21a41d583aa22cc905851f0a322302939c2f905f649c60258134a4df145c28e8bbea4db0d3c6d744e389c613a47744dbd9a8e15dc6a5416d9b7a317c0b68d3c9e63034c7984b0588b23dca21bc4ed0cd110d6346868f160910be2178d27086a327a217c437085e3272665c32904e1331e66382bf19953e8606b8fa1214549ae0b48140a4d30d7483c526788f23b042e3802707a549960f484db0281498622b857d07be123292fc01b07992a5e0408a96a4bb013c1d5525b885e428c2fb92598efe1dc420b50a3885e428a8bbc2c50d9d421e2878a08828b05140844443888646da7b4c2c1210d1fce1a0854d0fe524160d7833291eb0d048bb48839e2620b400883b08d931b244418213041a23ba441c9b5041623d2364c88d1106083c43546c5867e0d044824111885a04420cdc0fb0d921b143658f150dde1c247858f69033549460218076a483083c0e6523d894e477a667c087199d1ac62a586b0a46f120c2c2522f894213fc260522d867609ac913c2dd0d6d3b3608684c099e3399c7668e5a907320e4678522587a610121aac33906a9315e095904a952f0afc6f0472586fa315a14dc29b04d62a5c3924e898c3e3a2290fcf2d1cb547d62a6833d0d1e083c8fa51778a9a45da2d1cc8d0b46326237bc1c10ded472e33e85952395452e1cf914b209147a634586170aa61f325ebc67d23d12cb601284b50a7e2f5c29c4919965a153448c5219928615244aa52178a9a152449e520fa41e484e13b8330a41f00a40d88332848b164c1229048a4131a2c3099230a40f0be417d804b04f53aa629a8ea8a40b03dc09f51f78d72019a802c0d11ece10cc8024ad183ea2b428f2c17f09e5478e287851711ad2abe06e8aaea3af1654305427b84f60a0412751d38c6e182a8e7c5970cd147361b8853108553d0629f8f410a710a6e19d829aa39718dc2e540a3808a028a8e3c24b227d46ee1cf84c8a36b298c0144c0f88f6303a8d5c20306653bbe33e86370b99037e7778f62807b00f406f50d9894a)))) (q (q (q (ReplayFast.packedGroup 6 0x328c64b86d31b35309e6438abd870a322c476c16b19411d6605b80190eb24a8478347598eb2311c643820702d232840c68abc8eb308c411b8c91016e322c0fd8c89066e325c1948fe50eb1220622c8f708eb332446468c9305520a3c4b246d38dc61bac795876d0da608a41188237191a3244136828d051e42ec64946d384c23b042d98c9b08c60fa498342959916325c0ff8ca303f6322414a8043194a119c16386d301aa3d5214acc8b192e07ec64480c5018602f46128c27046208dc6468c91066e0ca444089d5133e23b44cb854d0682074c38086ff0d3a1d6414a8965234e0aa20a5cc4719424c2c26c814b19454a860b083851916325c9508043194a4a8c6498649069e26f293ad2751e0d3d7e375876d076d0f961778c92829708140ff8c871ebe322a021c0c304c23b0464d825f060216cc0f28ca107ca010c0a58c8709b605043758eb50eda1afc1da9151076e001c64c845700da327c7498c4680873b0464d80c304c232841f2825f060216cc05b9311194608140ff8c8719163d7c26d92651e0e1bac021876d22a23262988cec11936030c12f846309ae4c444448155190d2af664b823719224c5464581fb19120cdc55e5315a626328c1028f5f190d4c4e2bc888ca62313640f280c304c2097c76085b30602326c0a083e50dd61db4983530fa616311c0b08ca1070a322c0b58c870402076c364530d8f4a1da2985d309191607f484c530982e632827aacf5519254c1e26e83b6a60b0c04980c0c32542097a855c00d19220ee42d990ca9ebf4c1c9828ca5188e034c64b81e5018a030c0298f5f06023ce4646802f2156097c8b680670b6617142e3822919221ae435e8ee919360afc95f871b2006118c64e8ca3239a080c2f98ccb19113d7e62380d303ca4c04646802f1ebe019c64486b904061b84651926b260713646505301a60a329462380d3192e4c0c64d83e9260201bc65186b904061b847908c88a60f4c146528c47192e07940618c930572037c180834a81bf311c64b834f0572034c8ac8c8d005e037c146828f192208dc73a8e59050a326c2d9860520063272982cc4701a6325c0f280c325fa3d546498649069639cc180873322b21af47b18c8c9de745b40408c908697034c1a78ef306954c0e06185c721794c0606981e5016e030c1f484dd08c61d9c15c82bf1926324497fc2a305dd0ba632482e88da703ec03f81e501861b4a97ec2c7192d4bee180825ea5f3321c97bc4db19414bd623c83d2a2e30b0465282b5192609048b852f3992e4bc615c82c719263294078846f1efd4bbe8b68c90a5db11cc6514f9981b6499493087850dd53a9e0768f988f870d841d94385992a3e5417e4189880233e474840e7860e3e1438c876d09b6454203dcc8f01ce3a9c65283851926062475e807b1e0e32341ea80430b461f0c650864707b24bae2008c9e870b06241c28c9b0c92039c03d8f2307aa0ffc7d1cc8d0b461f0a753cc8f01ce4bac649838519363e8c0c4807b1e460ffc2d185b1253d0e160c48ca11d4e327c7498c9906ba0f942dc82b701ce3c1c791802b191a168c1158384a5d70b3407382f0a50f0f541f983cd06c632627d1c47901ce016c1688c9701923e6416181ff03f6321c651830721063e8c3748ef7250e08ac1294fa39f463282943d28719194ba62d982cf19220b2c64982d3194a015415990bf0f4e192431950df859e324404082cb19260b4c65280550566037422d864b21bd31ce194819e8fa33294325845b01ba16cc15980c709a60f0c3e88c8700aa07d49738c8f059e324463990bea5cf07d402a8307225e3ca47978f35001e0962897c009001644ba3e8c3c70fa147ee15982cb191e325c117830704b21b9c885517b8c9645ea386cca508ca119c2308c9b194632748eb856d17490b7e23082de8483171c64d80cb017602dc05c8241188e03ac07392c7193e322c6498651056a0a3c17287390f0a49846504241845a08fc2e38c9b0b66032c05d802f07d201ac80186b90d761b0464e871b23f61c3439b8c93056a0a3c83d824105ca17cc2d1865106ca327c2208426a3f703c464f91fb08ae116c64d85c7194947ee0768c8b019602048fd92e3857e325a8fdc05324f21eca7c7c0e9188e00bc0788c9f019602dc058845508ae116422d8c9d1936328c652836b09d647ec88783d51f1e171c1808c8f04a63bec035517181d2311c0768c8b01e2327c06580b925c6323c8b892e504c145c606580e9188e03b464592e3191e02e48b88c9b25ce09828b8c0ed191603a4623816903d2014c0788c9f01960f8c8b886bd257e325a973c0cb01d2311c0788c9f01da322c9718c8f004e05a40f480bb079a0f4c1ea84d309c632848b88ca30afa1ae43d18566a5cb115422b8459193a326c65184e3221d4b8e0b481e925c331c464b52df82c205a40ab8c86a5bb134c6458ca1031a15f42758ca308b207b42b352a989a6137495452db87f6035435c877d00de05cc645909725b311642bb9298a5af13ac6514f6588b23d9296ac3d50196327c84b80eb1916311c65092d382e601ba968c0e7191603ac64f80e9192601c4650865102d6224a967c307192d4b360088013027a1b9c12a52cb8ed21dac75a8ef7027a4b26007825495a71e043be8f1515a54b1e02d80e901914b1619392c3837a06ca960c1eb05721eca95fc081057e) (ReplayFast.packedGroup 6 0x1ae435e87630dc249ac09d84d3001200442748ca524ce326c22b87f1257e16cc3a846ef80ea1aee1fc80688ac707d402a80750002001c001802f027632343758f15218e1db42d987f11936171c65284e988b60b1c794448f8eda32641ea857d00ea00ec2018c9b00b2115c930835d1fb2447c7e5864b0766321c26984d7085a32942d98ca321fa3e2c6488c97010207ac1a792c10e0608640b0815902ba32540828b8288070f542be84031946116494c440386d60f542be80750ca24a64247845b085a329487e8e970a62100c2e192f4880713a433443eb80ea11f464e842f08aa121a1e8c47900760b3496342f3859a3c0215ec7191e121db435c83b3000e01b2151c7d3192909be160826e840b02041478e8083cb03ac75141af905a0ec2055c0ab06d60d8c64c81af089610bc64f83ed070a322c650857d16a906be05580eb19f102ae23b838519162b041e584d309d6328464380ab191e171c65280d7029606bc64f414b88b6052a06bc03b05660aec06b41af80b600ec0758e930a523dec7bf923f0b464a7a0a5c1e900aa01d42be864707ea2b4c24640d7a58e324a055c385191611dc1e584eb190e07a42698ac10b66325c03dc3072226468a021cef7220500ee0218c4700760f540a58c9f016e328492883eb1931010e01d814b07f2327a01dcca10086323c0a58c9f007611646518c97040a321c18381ff1916080c84180750afa05ac0d78e228077325c0a58c9f00ea00ec055807b1916010c647805703ca0b0c059870901ae321c1028ca30af606bc9878218835f02dc061834f05e2324a06bc043191e015c0a58c9f00ea02ac0f282c31e523cd41838259001e23b46f040ab8296327c03a8043191e01fc0558c890402080c6438c9719464c0c973407b8296327c03a803b0086323c0f2807b03f6311c6448c9700fe0b0c367407581ae036c3ac403b8b6606bc64d814b193e010c6478403188e0e14645807507fe326465085b70afa329417981af1936052c64f8043191e015c0f2803b221e134c35d80b30f661e943be8487085a3a5c291856f0ac6328a01dc14b193e010c647805703ca030c64e842f06be121c3c0877f0efa1d843b887b30076105c15e82b7191a17cc6488c9304660a8c1424075870a322c0d78c9b0086323c06280b7079a0f441d6801b09a6327403a808302c205346438e57192d100e20186bb808614866658c8e8807328498586bb0002303a179c081010632447c58c9c83fb01a400383b2835f052c64f8457035e321c1008c8900fe07940218c8f00ae07f464580db192e0b0c05987a5040a328c65084d7215906be0d78ca0852b16e464741af8296327c22b8043191e136c0d78c8b00f607ec6238c89192e035c72941af89b6052c64f83df08ae036c2be816b08061bac3b687850f2e0edc93085dd0a41052e0a58c47070a322c65081af0dd60bcc64384031936100414a440382d6010c64792cf24c90bce3778c930296311c64a84030086323c05b8fd30302325c6468f07058608ac00d82f304a9100e38c81af8eda0a540a58c470086323c1ea84010806328464d8c990b72454426b84db035e328a377c14b188e0e146458043191e079415b80d9052a0f5420084031942326c64c85b906ba438461384630e32328c3b68205076a136c64342f38b6616e47488c9a852b052c62380b700ee006c00b85291d26168c64c80bd05e640e44e483f1194106be1028c868297010c64781af01a6322c0fe81fb190e322464b83072616052c7a586e91d6a001477b86bf052a16cc8d141af8dde010c64781e5035e326c2dc83e921c2332e1618c9699073bf403741afa61606bc64e80830dde1aec65046b786721ada35dc043191e320c65183fb00de1af41c3d0b1192d06be0218c8f0dde07940d783d507fa4c2c64c806f00621aec360875f0f8217bc6528c0f057a0adc6488c930c0a0e1c7f84c0fa616010c647805703ca3bb403f8c890402303a2f7c2c521c90e1e1e185b307fa326465083d5236e2e942169191199608cc2d185ef17b60e1a665c0c3120a0a2a0d7c36b0086323c64180c501860eb47588eb90b66332c64c803107e601ac35c8f091e1a32447aa8ba5216a12bc0d78fd1a1860a2a7aac5950c0a1732377c0a91906328c22f8c9d0dde0f541f98c991997110417946ef999632940548c831946118c64d86ef0d724c2c0374c838086323c0f2820503fe321c6418c96999702a40588043191e07942338ca3040a303a613c0b10086323c2dc846304ae328c1028f528ddf3c2437780b10086323c61385b31e1a095412b8c910452003c6658f53a59e321a665c1e5018a030c10082051912328c22f8c9d06d61814145842b064e3f42613c71b0152010c64781e5192e309c651820503fe321c641d1531915309e05480b10086323c0f280c50aaa117c64e836b221e3df41008c89216a320c2f98c91045e332a440c3f91101035606c80d50eb3322c1c28c4685d30aec174429580ce01b406b83f307d2327c64c8e951935052e0fe81fb190e3c2c644404380864a54980404380864c140a54043a602010c65292a31926192465282bb070a322c18081e5192e0d3c7398f530e5d052e64381e5188e4c2c14a80d31942052c85786d39d6a1afc1fd806e8087321c061875904be010c76083011936309c6238169191607ec0ff8c892106)) (q (ReplayFast.packedGroup 6 0x8bc1668c9301aa49dc063807f0a4203d401287111e6a3cac3788f2904e2067c22e85f30d4914960ae8419194a0b4c64782d1192208bc1668c9301aa325c06381031912041429085b30b86326c292871704a910660ae841919260b241658c91191e1b3c38886d50b663c3236ac6cf0e22057420c8c930596323c1648c91045e1b546308c9a8dab05740818627018e00941e98ebf201d1b3e0818c8902ba10646498c970592324419482cb191e08bc93b80c70a4203d40128f2b0de209c40cf85f30bee1a96291842b193910660ae80c7020a00940118419191e1a9464d8e2307a6054c13146a58832323c06a86a5188e32540818c89020a1484011831119f2098a352c15d0172005c93a441981aa49dc0818c8900fe148420c8ca308ce1b3c62383851916015c06a86d70e6e1a9464b46cfa4ee17bc2f6c3fb1941106606a8521004a005c011841908b611942308e57193e326c64e85b309d63ef47a492b707aa326462386491ff63e8c36087370f820b947bc85ec8833015c06a92770206322403f85210dae1cdc64b8419188e0e1464586a58c9239ca20cd27700ae040c644807f0a423ca40ae80c7004a106464d927d24f5106627583d3079616cc1ea86ce86071654777415d992e2ee464780570206322403f852101ea008c0f8815d03fa394c37a830308a611e423d84750db2326c6518c9d0eea149c0f9836106521c8420c43039ca61bd40ae81fd020632245dc8c8f020a008c18185b30b86326c2928309192114960f8852101ea0094117832921ae3c340cf845d0e22148c64e8f2b085617cc13843098c6e4482181ce530dea05740fe8103191207c45dc8c8f020a03d401280230fe23ccc1818c9d1e0244847578c910a4631ca181c02502ba3ccc0fe8103191201fc29081f11772323c02b81050fe21b5c3918e530e9a1bd407a8023184a25c48908c910d4a08bc1948f031d0609b433486d5033e0d0c18483030b0e1864292497180ae17cc35286690c0625c2799c15d03fa040c644807f0a4207c45dc8c8f00ae009408287f10db21dd472986f501ea008c6518f33193a149c0f983291922448430185f30cd210641b08c9b09da4bd2799cc891e0214ec2154f0180ae17cc302897192e232423f8cf011946118c22f8c9b193a10de97a87f1086d3c067748c9b1e02117464e4ee989d64bd2729c15d03fa040c64481f11772323c02b807f020a1484012801d00761afc059845301923ba46518e5308ae115464d8c9d09d6170c8874e53804a04140ae86bf020632240f8807f0a422ee4647805703fa02cc00e803b08a603247748ca30e2a008c7298c9b08ba327478085b31e1a324430291209e031914300c6010d4a19a2774c45908c6326c729c5c325aa445a0fec01d0076032c03a80c908de327a0aec10319122ee4647801d007632940ae80cb00ea032464f846b08da11a464d8ca3193a149c95581fc8e4317cc8908c9083fb42e4986856882bb32940818c8903e22ee4647805700fe14847298e5701663ca43d28f2502ba134c0a481fd1936482c85b8c9907aa300493f41fd89a6040c64481f1004a007401d84eb194632842b490ad0a46149c64f8c9d1fba218c74b415d8206322403f852103e22ee464780571cae1b5c3d3815d194616dc29090c50be61c820aece57004a3f6c64d8c951772323c2dd80570206322403f852103e23ca435e8f251dd205740b08181250207f46234ee99772323c2dd8103191201fc29081f106023c4272bc10308ce11942308ca31936327475f910e9ca719f472b4721820632240f88bb9191e015c29080232242324411783290e4209c42fb8c9d1ca6435a72bcca5020632240f88bb9191e015c03f81050a4203d401280230cd216548908c91045e0ca439082710bee327472980b30dea067c2918eaf0d4d394e0818025003a00ec229846708b611942138ca3193e326c4318ebf1f791c8603f852101ea1c8479586f50da2067c23284610a46326c5d28c9c97734a545dc4e238b8217243344cf990ae329423285b300fe0fa474d830a9393327c84b80eb1916311c0b483e900dd148697e8ca5139218dc29082b31997008c1304c27804a008c84685c70c02298c97a4c0f803a03ac7c84bb98046097a4e4c9c925fa32925c1c1431d6e3d9a560c10306652726159802313920a2c9718c9093930acc2908023105a098442bc5bf177120b608383328fe311d430090b48ac307e464b4487988e0fdc2bb807500de116403a86b90d861e8c3c28487085a3a5c29185608f2f116c23e8c9d085e0fac2fb835f24b10f26342825b0b99007e2cc8627004e008c01d801f190e057c88083c90d060f0c7748856803f116c03a85990b66189c01380550ec2007c64782cb046e17248478c9101020b0432386d70f661e9c3be862f0be617dc64e8471210a109c257842d251a122200fc76100ea08a400f803b058a1e5c040808319223274164823308e2323496380c9188e03b4645825502d23c2435c8f628f2f0b1402a845b00ea08a47948f35259e09623b0c1f5192d1d6622d8465193e1fe464d434b991607a41808c930076018c0b480f3192e4bc41a5475182d207a407a800321064b0c79946ef83ea1af402a8075257e324435c8763001200443d982c30572323c64992a3188e432c2d985c70fe2326a274c1f500aa01d40b485630dde) (ReplayFast.packedGroup 6 0x52c16981fd0b66321c0f7807f1936015429080f5003a00ec36b86d90f6602cc3a7876d0d723ad42af8d9b194611ec06489c907c20ecc1b08c9d1d060d3464883270c0a45ba0a5cbf70b96199c084413f88d6327a09ec1071c4502ae055815d190e04fc09e814b01560c040ae8c8700aa008c2e38f3d22da32946498c910c92035464b81f505be42fc1a287371bc904f664b813d188e02bc0a585b301560c040ae8c87004a008c1838c8f0b8e45b412f870d21be3a3464f413d82ba426409e80a90bda01ba09ec45301560574643813d193e115464e8721027d04f622980f5015e057464386b90dc204f42698063015600ec65084d91946096464982e9257a15d40c6905f111a13ec28288c685d31b0439b80a908a6052c055801d00760fac64785c71ef6329464b8c9105d20d1416f43eb815605747a9425982ba321c01d84028297057464380f5004a09641e983cd09a6052c64f8401188e42641f580af015204f477e872287d7052c64f825901560574643803b07d6324c201c0f1192e3dfc1838c8e87d7009412c83cd0296327c2008c4702ba321c06a87610825052e0ae8c870ec2009412c83d302ba052c623909900ea0f341ea84d3190e03d4641813c8297009412c83d319420f341ea84d302ba321c29080f5070a0ffc55e8c8b193207a42be814b027a329437583d10f0a324c20183ea8827009412c83cd07aa0f4c269815d190e148407a8413027a3c4c75a80011e2d104e0ae909884b302ac180815d190e008c0638267027f4b3c64740ab82ba321c29080f50156114c23b847108d6328c64e8c9f03ee020c03a93031e5d02ae00b848f0156327c09f91ad188d04fe12c8c9301aa009424783cb02ba328484c86d3027d09660558c9f004a123c1e683cb003a00ec20980f105e63e0438640ab804a123c1e685b307960574643852100ea1aec6518ca10156311c38f813f21320fdc64986e91d6a18ec77b86bf191e01a4002825881570e14055816b19151c7e012848f079632840ae813f1d6a42641fb86bf0ea51aee03a8025091e0f342d983cb0966134c0ae8c870a4203d40fb84591e5e44bc7118c8e891f05741ea86bb1d6a1afc2478c470e3e323c31d8c9321321d4a3accffb19311d4e06a806e8e470ff484c8f5b19311c860ae845b08b232946518c2722ee4734084463b804600ec20982cb0c751c7e2478c470d763ad435f86e91dee0f5429087170e3e324c0548412891f1aec375878507aa0e1420083ff1916327c64c8ca10afa0fac2478c9308260f44953471f87aa1484373c6e700d51c5e78f86e7800a094a35dc6bb192d04fe0ae8c8701ea134c84c813e8d77057464380f503ea04ec55e86a5a132311a20ccfc11e21104e0ae8c8700aa148407a802508320b3416582c9194a323c64b8c9103ea02042098f2900ea327c35285b722063bdc20086e9188e42647f346a587960f3426985b321fe10de373910288330574643852101ea007401d80c90ff24b1c06580ed193e311c645816903d204ec6f08eb500021afc35d42df81020574643852101ea008c01d81f505be324c20c8c8f059610dc7bf92c701da311c64581690c5e378431dc759194a171c130462f8596157e01192fa886f0b7c6498419191e0b2c0ae8c8703ea020402a85210046114c23b847108f202cc36b8ca3193a32943a687a70bee443418086350b66099a20cc15d190e07d404080550a420c1c21b845308ee11e40598ca3194a1d3488642df82ba321c0fa80550a4203d401282df191e0c1c20c845308ee11e485f8ca30c5e329216fc2df1912041c0ae8c8703ea01540118e230abe031c229847708f2099c85f8ca3194a0c04317c74f2219157e16f8c89020e388c2af8c9d0102009401183d30e2e134c230862f194a0c04846455f85be32240838025004611c42af8c8f1c460f4c26986d50c5f057464381f50a4203d43f090fe8abf11c421bc15d190e07d429080f5004a0c1c20cc4130e960d32209cf151e6a050c7d5910285bf057464381f504d203d40cb8437033e148c317841905be32745d285f30e3d0b7e07a815d190e07d421b819f0a420204291862f0832323c183855f194608bc01282df07a6134c797910b08261d4a16fc5b305be440c65287150c761d341a48c8a8c5f11dc2388ca30a4e327220cc0810a42057464381f500aa09a40cb86a501663ad485f87a7004a008c20c8ca50e2e16cc2e09085193a19242fb862e8e2f057464381f50a4203d4012802307a6134c379cf2f0dab0c04131441985a6171c20c46a582ba009422986a50b8e2adc1e946a588a6329423384611946327475f8fb0886f057464381f504d2020402a8521004a1bcc37a86bd1e2a02cc1388c8f086e0b4c652845b193e1a9474a8e9119321b3e7fd8c468d4b0b4c652845b193e114c0ae80250e1a3a341e58c4707aa149684c806e886f114c0ae8c8701ea009400e80230076032420c85c7194a116c64f909725aa303c64583cb10b6311a20cc26707a60c04269910a84e31bcc79a822f03e70c1c129415d8a4203d40128103020a322403f815d24ee106465282cd05a20b4c6498c971922323c06a832900ae14941388c9b1dd2328c21b8c9d03e6117c782427182ba106465282d3191e09c41688c91045e14842dc825484e3057420c8ca505a6323c02b81031912325c1688c910652))) (q (q (ReplayFast.packedGroup 6 0x1d464f803b00c601ec3fc8c9b190e4bdc84c8c8701aa324c03a8c9f0076018c03d87f919360fa405480a5014e0614651870f00be323c2dc92cd25960eca0c2d099190e03546498075193e00ec031807b0ff2326c1f480a9030a0bcc983805f052906161f487690eda3ad43618185000601b203dcc4701aa324c054801d00760b3416582c9194a323c64885b71e1a1c643b6807b19360fa485b82bd09a605840ac909880f7311c06a8c930596323c1668ca50b6e0b246488f0d0e2a1e943a68c9701a6322c03d92b90653007401d815902ae134c2758301194644342b48713064e148c194407b990e426406a8c930596323c64b8307059a32942db82c919223c3478486b90e2a3ad403a8c9f014a01ec09d84d3000601b41ea83f3197a3262179c03b019601d464f80d519260bcc65287f90192326c23482df06c232721a5c0531cb231d46488c8d01020afc0178eec865306ec64442df87d241e2138c03b00be3dec64886b90ede03247bf82d31926329432484611ed109660f690b283fb0ff464c803107aa11ac030803b01921fe443180cb192646dc03585f30d721dbc88241738af20d3c10c415d807601842338ca50166324c05483fd193200c41ea806b0d7e1c240578ca11842322c0b985790be2086206fc0431946322c6238169026e32840c69312816703c417940439916311c0b48043192e02a4057805f015731c464740438076010c166870e8087322c6238c930156114c01d80c90086323c1a58c47015605a406f40ab85a6323c021c6ad192d007601280ab193602cc6448107003a114c232846308ba32946518c9d0a6a1804215401d816632240ae8c870a4203d400e803b03fa328c1f5804304b23294138847b01920b7c64f90971f3a03ac6458c93188e05a462442df85be0ca464542df8156326c94b8259194a07f46518385188e0574643852100aa0fac02182df04e21d847db432980860964652827103fa328c16f83eb02ba321c29080f503d20ec212cc04303fa328c1f5815d190e0ca464782df0a4202ac1ee8c9a80870fac1948c8f0156326c0ae8c870a42010c20983dd1949010e06383eb0652323c0558c9b02ba321c07a80a500ea035464f8c9304b20b341648143194a324437485bb0085104e1f58329191e0574643852101ea0b4464b8c9103ea0c1c7c643dd8b764b9c64b432986520f741658c9301aa05746438c9703ea4ba21eec15d190e02ac64d92f706520b2c64980d502ba321c64b81f5059e3244040852101ea008c379432983fa328c0598c89020e0574643852101ea008c16f83eb0652329442b827104ce0c043b08f2e86530fac19480ab1936057464380f500460f7462383e3199616cc1db87691d6a097c18090ff192d0fae0558c9b02ba4be21eec0ab19364a8c1048c92877311cc754432983fa328c16f80ab19360574643801d0076327c800846d191603240f480eb188e05a497b81fd194602cc64480ab19360574643852101ea3c4c3b3808307ba327464c85351d1d0b7e00e803b019601d4064846d193d07f60fe8c8f00460ca41dc80d519260b2c16f85b304c10ee664b83eb0156326c07a815d190e0ca46cd86eb0eda3c540fe8c8f03ee137402a852100463cbc95f800d19220ee416785b304ce100e340831c87d702ac64d80f502ba321c1948d9b0dd61db478a81fd191e07dc26e80550a420fac79792bf21550fae0598c89020e035464982cb04ca16cc16f432983fa323c3178c9301aa0c040ae8c8703ee008c13192e904bd07f60ae8c87259e0ca464980ab193607f465285bb07d6057464381f709ba148407a82df225e3cba1f5c0ab1936057464380f50592324464b8307086e366a0fec3291926057464381f70156326c26e852101ea0b340fe83eb04e302cc6448025004602040418c9104e232721f5d2cf1e5d0ec64768f12829716ec0a5432981aa057464381f70156326c26e852105d316e40a5427188ea181414581b10855052e80690dd077102ce0a582e9194a02cc647815d190e07bc03f80ab1936148407a801d00760b340fe827101924b1c07680f1188e322c64f816908ae4b3c6f0427185d232940ae8c8703de01fc0558c9b00aa1484229847508f611bc36c8c9d1946327c3b6836109ba4a5c1d8414b82ba321c0598c8f259e324c64b827101aa02cc647814b0156326c0ae8c87003a00ec22984570192327c0759097188e1ab4645427181aa0ba465280b3191e057464381ef0156326c29080f5004a031c1688c9719220c1c19482710296067c22e8523193a18fc21542e98166323c0ae8c8707d6324c06a82e887d70fac0558c9b0166323c2dd815d190e0b2464892f723f50fae0558c9b0166323c2dd815d190e0fac96782de87d7057464380b3191e0ba696780ab193611940ae8c8703de148403f80b3191e16ec78842df8156326c0ae8c8701ea007401d80cb00ea032464f846d08d2328c4838c9c8167008c05982df01aa31bc64942df81660b7c01186d502950b7e0558c9b02ba321c00e80230076114c232846308ae32946518c9f05a630843878267019203ac1a58c46829702ac64d815d190e01fc0f780f50a424bdc79740b3992e065c0558c9b02ba321c00e803b02960b4c0fe80b308a6115c0648c9f212e272407880eb19161ae46498c470dc23c840b4830101bd02ce0ae80ab032e) (ReplayFast.packedGroup 6 0x3bd438c80e70eda321c1da84d302f903a60748c9301d6327c1adc65100ae326c1f08457070a322c29084e925310bbe15c8c968313015c64d8189191e0bbc07480eb1926327c290856885df015c64d8189191e16e41c28c8b03ca324c64b834f1371079606b8fe51949062606b8ca5070a322c02d803b05a6432c53290bd24f2324400c8c8d0312032403b846f07aa327c95281e50ca20f920f2c3851916035c652846f193e11ec65180750102015c64d80591eca0ad458f8c928313020402b8c9b00b2032c07480eb1926327c15a828f08ae1f1a02bc0d7194a0f44649805701d6327c3288385191613a40c480d7194a0f44649805701d6327c32880d508f20e1464581e5079a4bd41ea92d11d4208ae96b8c868313035c65283d11926015c0758c9f0ca2035402d801d0b66171c64782b703121ccc39c8f350f0a0954114822b191a0104160c02903cb0d8c1b58c99193a0fb4851418981ae32941e88c9300ae03ac64f86510be1015e06b8ca507a2324c23c83851916016c01d80c905660b4c1688c8f1922325c11780570b66095479a87331e9e39cc646865125d614a202bc3851916035c6528c9703d60b44648808107a2324c1698c8f00ae0acc06a8189193e194473987330e5e3cd43d98f8508aa11641838c9d1946321c1b58ee881af016c00e80d70b6616dc2da8c8f1936432c6488189193e01d422d8647058232340208231217a00a405c835b06c60dac0f28c99193a0f5492d42c181ae16dc64785b3058202e494e82608583035c2d985b51936062464f864708b601d42db8c8f219632441608385191600ec0f283d507fe3264650857d091a1e5c3c184710e6e3dfc649826f851e0b920f2c07720ee497a0c4c0eb0311035e0f280d7193e3a4c650826f05de0f6464642ef81ae327c0f28c9b08ca3a4c64c83db06ba0ecc3b58ef704de323c075885f19260bbc7868c9085df0b2497f426f891620bc0f28c9b08ca035c64f8e9319320f6c1ae83b30eda03ac02c83851916432c64882c124f21b6406a8c930596431c130826f17520bba245c62703ca173c64d846501ae327c7498c9907b60d741d98f2500b20e1464592a319260354324883524f2104e15d8f2884df035c64f8e930b4632340f28c9b08ca32641ed835d07661d9479580eb0076324494f822d1efe0b2c2348c9d05de0a3413740d79942104c41781e519360f84323807508ca01641c28c8b24c21e043c28f2507660edc1b084d309ae3274651855f08e6035c36c441383ca326c1048c9301d20f84323807508ca189c1c28c8b0076173c7bf8ca124c21e0479283b3076e0d8426b92ed193907960f2846b193e191c2098c93143a11c464e846b193e02ec1e08e9d24a2168c225909d247e2762209c1e508e232740418385191611dc65181ed08d6327c2bd864700ea114c05d82bb143a20c41e0848b24a242720f2c03b0826323c0f28c9301d23dfa0f2c385191615dc6518c9703d60d3c0f28c9f08b618020f2c40103c918063248c9f106a20c455745778c92035c1c28c8b192e119c4058e728827035c1c28c8b0826328c0f68c970aee324c06a86490c0239ca2bbc41319460e1464581ed08ce035c02d803b01d23e0464890d700ea327c200849a88270e14645927901ae0e1464584131926035432485770c03015c02d801d0e661cbc79a900b04aa447464e8229191a0dac02080288827035c02d803b01d23e046488f0d192e1c543a687a508260c1c64a8c8703020ca2209cf0d0e2a1d34388877101d2007401d8713069a322419381bb0a4614d464e84612516398a0d9c413036517d61f08457043217d494c417d82be05f40ac45f1870a322c2bbce73192d15a615b845707c216e494c87811e4a3cd47e244e9992e32e43c143df88ae07a40b583df09b613a4006888289d305ac1ef84e88abf322c01d81ed03ce328c64484730a6a15d2290c385191615f465044e983d2136c0d743d788ae0f5c7cd42959936323c15b807508a60824652847508f632746519297232a007401d81ed03ee322c64383852556311c7b3876b0eda3bdc361806f0dce058414a4205994a11ec651805900ea114c1188237191a324415a85610ca20812271cc930ca2035423c8471194a32741308231046e323484a8c9087a7098c651845900ea431c646802f07a611e465283f90c8e10de03586c30f0a12342bb8ca087a70fac01d90f884c700ec23b843719420fdc23b8c9309d20f4c26984eb09c6321c84c87530d721b8413183010ec20502274cca107ee01d4013835b06c60dac64c8c9d08aa432c5328c91194a192c92d448f807610de1f58f7e88270c9c1a44317882649e41808c9301aa007401d8c97069e0c5c64a83110626321c959875121910c5e20992790602035400e832706921d2c3a786bd1e364acc18b8c86882705a495843eb9fea03b464580f1193e0f7664a83b186020c4464384e9192d0d2e05c90bd191a1b0439b801d192e0ec464383110fa60d2c0f58c8a87631ae464b80b9217a323436087370dc202ec0fa834b06020c4c0a084d309b64a421a5c0cb01720d2c1338e5925ca324484b8f4f19150bce01780cb00d50af615b80d5003a00ec35e8f3500de1c5c0b09099052b0c040ab4185990e07d47be40a98b1e16ba053c0d319164ae406a8c9300c601ec0698c8b13ca3a9a052c0d51926)) (q (ReplayFast.packedGroup 6 0x7c0538c8f056e015c62380d5005605ce0c28c968057052c64d806100ae311c00f80a7191e007401d817302ae056418084e709d63284651845908ce117c64f8ca5193a3c641fd82d119223e1478486b91e3e3fec0158c9923b63a520b9c0af0296326c02b8c47003e029c64780d5003a00ec0b092bb02be13ac6508ca307f60af464b8707192a05fc0b98c8a8297007401d817d015e052c0c484d302b24aec0af417d80ae311c00f80d5014e323c15b85b902f906260a5805d03ca11740c48c9c83cb007c0538c8f056e035417441898312327c02b8c4700763c6493e801f014e323c15b8057188e03548b18ca505a216e46488f0d0e323c243b686b9076a001c78f414b803e029c6478057188e321c0a585b307d24bdc64b830723461c547848eb50d7243fc0018f1e8297321c00f80a7191e0adc02b8c4701aa014c0f28ca50b7611940a5882f1dea3c443d98005027247da0f2c01f014e323c15b8057188e03542dc83e90d5632747c58c911e1a3c2435c852483130ebc00f80a7191e0adc02b8c4701aa00ec924829507c6115c652818919220b44064805d190e1d8440380530f663ca47b88fb70d723cd4002806f0272094a0c4cc97014e323c117808108ae015c62383e3003e0adc06a8053003a00ec0c487b31e523edc35c8f3509a601bc1298161060e0564643418988ae015c62383e3003e029c64782b701aa007401d81f5190e04fc12987191e121ae478f806f000e05840ac84d31fc504fe0fa8c8706023a6a074cf2507ad029e05380e905a6329400f813f193e192c02b8c4707f2273a053c0e905a6329400f813f193e192c22d82cf1922020464b82b300be035402b8c47003a00ec1ea80a7191a08c41048c9b0312328c13185b3078609740af8c8703ea437a0c4c057188e014c00e81f911021ecc015877d058104fe074801f027e0b4c652864905660b4c65282cf1922325c0c483d501aa015c623801d03ca422c35c872f00de39cc64a8c8b0fa642620f2c2b305a632941678c91192e062402b8c4708ca11842338c9b193a328c1fe8c991ff61ae436087371ce6322c80381bd1f9e32248bb83b91e761c342eb418980ae311c06a83d50102014c00e85f30bee32746268c99006201ac35c86c10e6e19241728e73051a09ac64a8c8b0fa6321c0fa87b308ce328c8038021134d029e0408053005e0a3c116806b0d721b0438d873720f63d1c05382e3068e18ac3d9413f81d20b3c64882d3194a007c06a8057188e192409f8c8d0e62029c2f985f70e66327435e8c4d0eb104fe00f80e905a632943248057188e017c00e8231027e405c64c83f3139d04fe118801f00ae311c07482cf19220b4c65280c700be007464e85f704e23fec64c804f00520d8c1b48c9b0c220fa44e640e980be00ec0748c9f1e3232740c4813f193506260748c9f00be00ec7c8413f81d2327c02f803b027e1b94651413f81d2327c02f801f00ae311c01d80c908de32942da82bb0ac21aaa074c05f003e0b5c02b8c4700760fe406480e909c6326c1048ca5040a11ec23a8267194632741808561256213745c18f6700061db4361807a81d3015c62383f9003e19440748c9b0782273a074c5b300ae311c1fc801f0ca2035401d8209194a11ec23a8ca3193a3dd4792876d0f021b0c750806f1916034e0b08224814f0ad4137401f803e324a052c3dd191501ee1f1929a80eb11f41f7842f1f420d7c94d86290d721d7420b406da5be322a00fc057188e007401d801f0b6601b4647848f218e0a8c646802f00ea326c2da83e9194a01ac23a847b0d72327465187631ece325426e92af255101d61658057188e0f4c09f406d803e00ec2db85b9194a326c166885c803f007c02b8c4700be323c02e80a5192e0b0c0c2401f81d2329402b8c470076079400f8c8f0b9e029c7c080c9192201ec7868c970e2a3c243a687a50d72062402b85ed188d007e0f280e9194a015c623801d00763dfc229801f19360fa403a8c9f08d211b49798c9d19460d8416f876d0d86034c79c8c8d005e0b1403680a501cf05840ab40d380ae311c1b082df0eda1b0c04183e900761a142b080e7061601b4069816118fa322a03ac057188e0fa400e8075058a323479c82310d0a420464c83d700621db4361929a803f114c165801d00761fe423b83c5193e328c194802b1d66096c00f432980ae311c165803b0ff2327c1fc864700ea10da0f2c057188e00ec0f28c8f091e0b2c8638c8d05460b1464d87f907a6327a151c057188e007406980a50546322a162c057188e0fa40178453003a00ec801806b193a1ae4239876319460edc98392b1255107960748ca500ae311c01d82c5014e3e040648c9100f63c3464b87151e121d343d286b903ca326c232817c83cb015c623928700ae311c0c4c06f02c20ca484c40a7858a015c623803b018e114c053817d19361fe423b8471193e328c64e83f90ac23fa20bec3e90d51029e02b8c47014e0292074c057188e00ec05982cd193e032403a845308f211d423d8c9b193a328c7ba80831e4a1904801802f191a431c1c38c8e81cf015c623801d006200bc64c8c8d01af08c4840405781d2015c0f28c9280af03a40c485b300ae326c06b8ca5070a322c02d801d007603541ad8c9f08de3a4c0648c9905660b4c16883db06ba323c6488c97010208bc78681eb1942) (ReplayFast.packedGroup 6 0x32c05d8057188e11f41f780f300561b8409d8161192a0c4c03786c10d861cdc3c2865109120b94216828d0442457c73e901f0c0e2b34334406f80ae1b3a015c057188e1ae47fd401f8602002c64381f5000a032c02b8c4700a61ecc79486b90e063c54035801f00561d64649406b8016321c0fa80050196015c6238053003a00ec64f909701e2322c6498f21069e34a464492c51e6100ae0058c8703ea015c6238005019602d400e8c950626035c646802f07f23dc200fc00500ae311c07680a48027002c6438c9703ea00140658057188e31c400580570d49002e0028057188e004c0768c8b261200ac647800b0602007c3a48005002603b4645806b064e325c0f582c3069901ae0158c8f003e3c2400583011f0a324400990a7191a422464b402ba52a002e009800b000a015c623806b191e0fac341802a80d7001400980ed1916002c0358c9b01e2327c650857d00ae311c1fb806f14160f0c4e3406f800a004c0768c8b01e2327c005806b193632842be84eb1946007c26980cb00ae311c0298487193a0964128898a80d7007c3b18005002603c464f800b09a6015c62383e308ae16e41db402b803e1d8c002801301e2327c00584d30172015c62383eb1e7216cc646908f1e7a139c1148c9b1f1e424200fc6b9000a004c0768c8b01e2327c0658057188e32841fb92d28027002c0028057188e324c0098c9b09d6328465192db1942015c623801f07ee00ac64f401f8016004c64d84eb1946328402b8c471926007c64782bd0f0200ac96c8c9e80571e8c0058013193613ac6518ca11926007c64782b700ae311c2698005019602e402980ef191607b42bc8259193a159c2b2846702ba148c65283ad0c6e2e92009cc93003e323c15b800b09a600ac35c87631e124a142dc825500260ed2015c057188e0014065801d007600ac0ab8161250601ba015c057188e324c00f8c8f0016134c00280cb016a007418086870056328c2728ca107ce0bcc0358c8d006208d48408c9880570adc02b8c47000a118c01581ed1916425c94b807b0e2e001c7f187188057001406582e8803f007401d801f252a055a00fc00b000a02e40a7801f1936139c276908e803f002c0a78161000a032c05c8057188e007c35c8f632525007e005814f02c2324c2698005019602e402b8c47003a1d8c64a87d3250245640798f671942323464e8f63069616cc1db915108ca32646528c4d04821814648400b803a00ec0af92b50016326c2dc801f19260adc02b8c470016326c00e803b02be056495d800501964a0c354401f992e002c64d801d0076057c0ac92bb0602007c64785b9000a032c02b8c47058603b464581eb01e2327c1f18418803f007401d929502bd002e00e803b02be056495d81610602001406580bb00ae311c0058c9f212e03c4645819519260c4418a8c8f192e213415b81eb0b664a22005cca1003a00ec0af815925760c0400280cb0176015c62383f70016324c0768c8b032a0ec418a8c8f192e213416181eb0b661062005c05708fa007401d8159000a0b5c95c80f2800b052c64d800b000a11dc2b08ca2800b002c0028761190d0016073813f193e00ac0a58c9b00c2007c0538c8f056e015c623801d0076057c0ac830102c2035435c8f091f0a094c12b8c91000a16cc8878fad0192327464c82d100ea329206ac0e7027e327c0a58c9b00ae311c00f80d502fa01bc64c83d506c60f2a073cc970016052c64d81f503f208aa005c13f193e00ac0a58c9b003e029c64782b700ae311c06a801d0076039c64c803107de05f47b88fc10d72020c00585b31e121e8c64e910f04a60c0464b8307192a321c0ab8fa525b9039e0c48c91027e327c015814b1936018400f80a7191e0adc02b8c4701aa014c01d836301ce3ca40418c9d08e2032464b82d1194a06142d987d11f820f547584185814e323c2db882e81cf0624648813f193e052c64d8061003e00ec0c280e7079a03241e58c9705a21f42073c1850296326c2388c9d010607941e785b301ce325a0f2c4d3003e029c64782b701aa015c62380530056052c64d8471193a020c36c87a9027e327c23b8ca3215a32820c4c13f193e00ac0a58c9b003e029c64782b700ae311c06a80530102435c85f8f290b661e9c35e817d19320d8c0c283ad222e327465285f70c9618c20c2c057188e007c0538c8f07aa0af20bec03107de4a6a09fc02b0296326c030801f014e323c15b8057188e0354029803b08d605f406482d11922020409f8f2921ae1af42d98ffb1d2a326209fc17d0296326c030846b0076032464b82d11922029c647818903f207c40f5813f07aa328c6448c8b1f0a3bec57c40e78056007c0538c8f056e015c62380d500a6007401d8ef51e22001418083071dda039c643417d830a05f464e8ca5003e029c64782b700ae311c06a80530c9216dc6f18189992e07e40f58ca31f4e322a0c2cca50056007c0538c8f056e015c62383d5057a1f3c32485b70c6505f6652802b0296326c00f80a7191e0adc02b8c4701aa325c0be910f075a0f540c290e509d607e4651417d814e00ec0a58c9b00c23c6400f82d7194a0b5464b802b191e0adc02b8c4701aa00742d9817d07aa0f0c0c2815f0bde1a147f08f55174905f6053814b1936007c64b836b08d600ac64782b701aa3ac475c84d325ce321c27586a68057))))) (q (q (q (q (ReplayFast.packedGroup 6 0x184c46d441591ae22bc1078878825321b448b8213125102ae2ab84830155046e08d812900510f7e06d83de882705ac93243fd883a2cb20ffc1ff04490f6601183d887f7153480d43f983e22fba1fbc45d226d0fce1528ede87df01047cb43ed88d240221f5c07d170d0fa61008ef087cf016c63d43e58cde462a1f1c66b20450f862a6843a87bb0cfc80c43db81b234a21ecc01715650f5e2a7849687a7152c81843d18a6e338a073c53501cd0f3e0258ee2879707bc7c443c580aa07d436b43b98a6a3aba1dac3db24d10ece1cb844687630ec41068213123d0ec643b88ac86ab1a3c1aa43af841e1fca1c3c54b246d0e167f6832086d31274404436185a645621afc4a91dad0d6e094839b09990d3612d823c86970bd476943478cde40da195c38b09910ca6340918f06650c5e2a381990fb90c562c69048829719bc0a5430b86821fea179c551021a457491741cf810e073a177c4a923b23ee2175c68309e90ba61919075024e0bea172c4210c1e183433386a30a710b8e2b78aa485430d0c04385531cf20a8216fc6371ff10b16340831a858316542cc828a857b10847a084b7026a013402290f0856f13d407e88ce856b45b419841cb8f421e6c3ff87ad03961602151c44900510a6e34782f50cc105de2b684af2085014e02a805302ed0a5602c81e484e31414404426f88da113210bc171042d099e25484211e82133a131c3970b61096612c89030672240212cc33f0676243a12bc343067a28e212ac66f20c5094e1b783ca803300640118134843f02e410f4251825a04743dc4115897a0452120c04b008e078211bc101235108be2fd8743065508ae2d48fd50b2246c2114d07f0f3d0826817824b0b5d073619e90410399081607f81b4840701148e0409f808a027a0fec36f079d07ce25b84b51d0d0016002912b03e6179c2f08c1483e744ac60e85a12256176a0f6c02705060a241688c8083cb49a423286ae8367008c00b824e80f3010403c419d8d1e0cf491841958c2a2a320c4c12d02ad06162c6924e82fb196432a8551206d05ce19182f882db012c020819082d3096c531908082bb0f0c893415784920bf20a5c551021a40da09fc573145103ce63280f30a2e14745d640f398ca2f7c6328511176903c63248e1c81bf037c46c88c709f62332073c2031131037e06f88591181037e287916a81ab299430540b181860982057cc291856461a056c07d056a0a4474040ab8a8a185c208843921b1029e02f80d6814b314c0b6408b823a416a03dc39509a101d60d38335054a076a037c28121d63f52036c4ff00d712841be854f097d01a600b811d01c1019e09991d905f90196210860e80af092409982fc808748642a8854d178d00ee05a885501de405c2264031a2b638d45e3402f888e113c00fc0e501390076346866f11a5004e30f86290b160a6a007c0d90825002e22c80d10866149c0ce86f90dea1dd43658415000e022a004c2cb05d500165b58b7116da2de2001c0972451000600483010026323c0058c87000200140018f39191a45c497740038006324a004c0010012325c00280f1193e004c647800b190e015c623800f191605a400080b1015a032c1638563194a019c35c86ef2279003e000800501da00261778c9280070bbc000c00b000a032c02b8c470002000c84b801d02e6323a001c00100ae00c400280f300123274645800f1936002c64380b9188e00ec64780030d721b84784801f03fa037c652401f9d620eb426985b325921fda004c00b190e015c230845f0011000e645803b191e002c6438057188e05a4018800501e600bc000800f1936032c033801f0e46000c64c8e95197a16cc2698cc51d6a1fda01dc02f000a02e4949800b190e015c62381690062324c00280cb1ec61b0439b803b19223d3c64b403b8d821cdc35c876f0062324c0178001001e326c00280cb1cb239d42d98ca50c920b9414683830be618b2018c001015e002c64380050196015c62380f101da327c645801d02d24b84647402f80020c040178c8f015e002c64380050196015c62390991dfd00be0028057188e007464f909701e20c5c645401d801e326c02b8c4708b2116c6518ca50b8e098a007c00b190e001402b845708ca118c64f9097001332940218ca28003002c64380050196015c6238c9703ea000464980ed191605a400e80aa800300140658057188e014c0058c87192e07d40048f291e6a3c543d987030d72000405d801f19320074647830718e23c4438b81f300d616cc032800f00f643fc64d84d31f5900760008057188e00740178c8d04620014015c0b904bd0076000800b190e325c0fa8057188e014c00280cb00121ecc35c801d00763bb496f8c8b00d2425a00fc057188e00c400280cb00ae311c00e803b02fa019c84b806c801300040058c87192e00246478307104100267798001992e004c647801f0002326400e8081192208dc0418c9d000a02d480b8c8d00120c040058c8703ea032c02b8c47213200aa034c057188e00140658fbe805704ec77e8f628003007c00480010602002c64381f5000a032c02b8c470056324c07880ed193e322c1f78169219201a2015c01f00fe32240418c9d0102324400483010016321c0fa800500ae311c00e803b0056425c6458169069e04ec7a286e9037a1d3c0d9402b85ae0c040058c87000a) (ReplayFast.packedGroup 6 0x36546f585b91a0d0fde88d82ad1f2d05060e2814122ae0fdc7ca840287ef08c402d814122ae175c87581c507ed00266ed80091a550fde08c856e87cb24ac49b892d125e0f921efc57902750c4e27f850f13e90bae3288d310ca2358c6738d3b195635740f3c1bf0015050602d83ff0282079c2df868504620c8c27341e78d0a08c42e5859705d105061ff80410462016c7358a8122da01041ef8f97066208c41ff825f05a6016c7358f39038a079c0e28119028204220f3c04107fe3a4c15980c300b639ac012811920ea04247ca81e7137a0fe47cf82ad088a030c08c83f91f3e10b40cb80f5056605841ea821914b206dc489852305d60374244877f0ee20c4c2bb841303ea36fc1fb8dc08aef35346a28d431caa34e2209c4890f023c5402a813b1ee61234421431384320374244877f0ee21df41a7831300aa07a47b98ad30826136c1db44139c5a402c71443139af235bc6a78e551ae10bae17582b30b660f541f7831287f33b5c82f81b687df030c459855e86270c4c6db8d611c2e036c02a81e91bc50f7e1ff823104be0b4c2d39188876f02040418df88627086471d8d8d1bfe39247268e2103ea015404087c301ba1aba10cc45708b6115472142158d5e1f0a0f3c4610ca2191c71086510c8e35941ef8e14838b05e42f6419b87962b446ce4009840e07bc7198d871b4603dc0df800919c2176c70d834f01b2085438387051e2a1bc44008fcd060245b46fd4009837e033401985bb033602241a7828d0012386a07dc14107fe3a4c1ea804100b63c8c75e91451e0e3ea418086850196076c07d85ed03ce07bc0e2880102c632ec78a8707042a05a443882191c660d3c70d42198626136c1a78e1082d31a148988168838b07bc07b8d911bb6373c6da8cc11b8607140b384db07f23d444388b831b5a0c9c17584af1baa44948cc41e79a6a361c6af8cb31a8e079c0b885bb069e35ca07dcf231f52076c8a283011d2608c4020805b19ee340c00081c101f633bc0c08d1881f7079c6918d2b026e03ec26d816b170621c469382eb09662bca0a0c3ff1d260f542f6821919de34ac69184db028216cc1f78f231d7a4514681830108261bac3b68f67076e349c23284751a590fbe1ea8e93043217b467783ff1a4634ac26d823102c2197c8b68f3904be342468982b305a6346c0408d2d03ea119444180d91a063e5468c4141846201048ab826114ca0c0405c8d1b1a5a3c1c0fa85b508ca05847af8140862735cc26d8e2a843308642f683ff1d2608c402d83130cbe3ce412f91571cd60b4c38e82fb1f2a351c6ed8dcf08c2136c4fc43139d26010402d8f231d7a45147838fa91a8e376c6e78cc11b6a0c0417d80b9019601540b384db00fa0c4c85e92051b86035c78a81f50572041c794885708ca37721b2ca2512fa0b744df42198bda08c402d820704320fbc2d390eb020e0d942b79157086f19f433443658462016c87581070b4e01048a28f07017241f485e42198bda3a4c020805b051a08642bb84370cbe3c1c7d480b9217a1a1417385bf06c90b9e180828d05ce192466a8ffd1b1110de1808e931abe3ff4668865f1f510d96334810701ad0b9e180828d0cbe3ea421b89bc843317b41ff8e9307aa08c402d916d1e72097c8a291571cd60cc406182b305a605842d982eb23ae168c17382191ae603dc2f742e79b1237f47278e4701ee020426d8c4908c611747288e4b06ca0ee210cc34f03d603640b0828d0c920b9c39a87370e12085410c81bd036e417c423884b16722ccc36b84fb08ca39122d1cd5f1c36384470f8cc909b6168a2f7cd731c0638ac71b8df11c6607a406c84650102136c78945ed83020bea2edc2a7001116ee0df80f9019a00cc77c45b98066071484945b786ca0e5c79d842688eb010402d823115e60ffc53282d30b8a16fc8ac907d096e11d44458397224a15a62b48f968b4711947af45678ace09822bdc1f5152d15e626d8f5e8aef197c75e456f8646063a2b4c65f1f520ab22b3c0b90cbe3c1a039c17901fa01cc0ac4565869e26c22b1c29110c906060c083112289131e2638eac8ac3152c8ee455f9cd230445f684fb17a907be2af81ef03d207d46c7455f8abe079c0f88d3e8abf34cc697446788ce24d42a68b9488eb11d45329111096e215a29ad16d21961a14892916f08522b04294c1b10a4f12dc0844525816e031424d402b805601da290c45b22f5146e72786491c3513b601980cf052203e40e28f7689d703dc7d98f0a89d3042c17d44e78cd20bec080908089cb134c45a8b690a0e22e2271c3f71f063d9a25fc8b5119a2d8c28d8bde893b135c26c8d6e809311340248446853f0a7c53c8619183509e613c823c892f46ec3339048891f08342888c18839b128c0cc868f003a40dc2bc81cc891b0d1439f843e891719b42374487872e3f5223dd2350f562f0a23cc26121960b2c154445f8cce054c084432d8aa206642518745065901fe03f852708be2eca23bcc6303023522046c43308aa0232237c54d238511a608487b888cf152c2a98952887f0d14196437b9a0a1eb4337837b08fe143412a8585039210fa230c4611b6a19246ee44618ca2191c6dc4453841e399221dc9190aa2152448d4439890a0eba21bc34f19b23ff46b9442f895e15b48a1867f1fda13ca20ccb490c2a2d3220bc41711ba185447144178c36)) (q (ReplayFast.packedGroup 6 0x16c02c406380aa37246608ddd1b86373c6da807d057607d40f24059880a3b042e080830cd2076c73080331a56376c28d8163082900e65c291b4806703cc06f40119ba61594716400f801e1b8c36e801101ee044c7058dc90aca389a008cd131a361594681400f83360f2c67b400780e6071403980070017455c3408f5c800f001c7ca818305f5001e02d804100e605ac0e6800702321ee48c44007846201cc000816900b607347358f390082097c080813b056645b4198816b0b6605841ea8063019e0044003800f001600cc6c68d7f1af233d425e834f135d002e6ad8d611ab2339c005835d097a00e43b2875f0dba0e0408a842d037a3fca019c0d900660d3c324884b00fe2ce459984ff03cd00ce6b78d6d042e353a007c1eb1aea35e46ab864907dd001e00780068023063c69f84771a7633946a68d410c9212f455c8b33068a2bfa007c1eb1aea35e46b68d5719d232b432484bd0392078c4a04007800e35346aa8cb71af2359467a803303920a441a78864800f003c0668219000e35ec6b78d5b1aa233b4658834f007207242b14007800e07bc1ae8d58801f020403e8ca8800f119402c81ef001e001c008835d0dbe32bc67581c9021d086669c8d431a82085e0408294819f016c0e6816b008203048c440cd819a34ec0678ca6819b03640668caa83df01642328f2683cf360414a8d7c839b01cc118816900b6010412f8101018e030c0b581818b9205c62e08111011905ae03982d322b217147ae41698d0a3d720b3c11b099905062528b2a827b0cf40e6413b9cc2419a088c66901f712dc07d41018e3a12c48cb40fb896a00a206bc50f13dd01fe5738b51068a2c5a039c07f228a06040208f07017242f4118805b05f603f4151807280ff010478380b9217a03ac000823100b601fc0418404815b0dc483f4083877a04f4014407f80823c1c05c90bd01d60004041805b00823c1c05c90bd228a01fc17b868501d602ec05b8001046202b2060c66708d102b620283bd078600a4293808d8aea1a9a041c5c7080901fe8a280411e0e02e485e86850639002e6b28d5b076a3562000c04100b63a4c1ff81411d7a451478380b9217a1a1406b8001001603f44f985bf22620bdc0908d6900fe35946b086470abd01fe328855f1ad5002e02081411e0e02e485e85ed01f600048a2868500b60ffc75e80d7019602ec05b8fa91e463a4c1ea8169010601fc005808d10ae12dc2ba408da23611347cf407f8082050478380b9217a4514342805b04620ffc75e8f6b01763ea423a821707ed002e0058d7719d234fc6b78d751ae232b424e803303924012005c0f50602023442b810703de0bac03f80c1015a20e469b8cb51b0a002c6c540c19956358c6ae8d3103ce339a056c57d069e02b46798d8302e217d2056c34f05723a84060878280ff34ec6a18d491a8a352c69782b900b236f426b807e811b1a14353408380b601041188e61099500060a0914500823c1c05c90bd0d0a016c11883ff1d7a035c07a8f6b0b6602ec05b83011f523c8c74983d5026e000404680fb010616342df91311f2e0fdc10b82c1043248a490785751b8e02b42308dc519fa059c46b40ad83d2040432889bd12a6082c46b408387aa05047918ebd228a3ea40208f070172016c85e868507fe035c000808d0b9611d4334810701f604dc07a85b3060207bc09d81010ca23af48a2830100823c1c05c90bd0b6604dc79181ef02023ea402a80cb046218dc89081110106335c0568dee822337146cf8cdb1a3a37cc0b184ec810709c404141019c0a38041388d0c811b45140208f07017242f43428fa91d7a016c06b89f301fe16347cb82ad06660b02000c137008205048a28f07017242f4342831d05ee016c020823107fe050478380b9017642f48a286851ed6040410b80d701ea032c7d48ebd1e460f5407d81110002199c08383090b95020e1ef84db02d60afa000c0550b660c0483e885724660b047cb8327051a020c000807d011a3ff41ed8d171a2a191c0b58f98811b07d402a808d09b609c415fcb831a01023603e8ddf1b6e375c16384330a4100060fa8001011a330c138c16707bd02360fa816310020f7c3748cd30e9e0d22041c055011a32fc6668cdd01060f6a046c1f500aa09c46d88cff1b9a0ae4019808c84e301f402a83db1ffa343a10bd125070644841e88fd1241e10aa088c04102823c1c05c90bd01f604048a2868500b63dac06b81f506023ea475e8f2307fe116c22b813b08ea14d46e98cdf0222349209dc45508ae348466e8e411b9a072410b8f43100104060a0914500823c1c05c90bd0d0a016c06b81f501963ea475e8f2307fe0fdc2df885713e6041c07d84750202115c22a8da119ba383c6fa86f71b9904060a0914500823c1c05c90bd0d0a016c06b83ff1d7a3ea409b83f70b7e27cc09d824b10ae041c19b84b708ea3f0c21a85a107d603ec25680f502d207d402a85b301960c0479183d5020209c41fc82b91e5203cc79288491c7237da138c1db03ea04dc02a80cb057e4afc1e28f2f0f7e1d3c201865118d23dcc2f5850504e2152c335884910721f9c21882590f99100e3518e831b310fe66d581631a0d04ee02085688203016c02083ff02823af48a28fa91e0e02e485e83f7060207d409d86e30d8e032c2bd868510ae035c080810701f60fac6f082b9198e) (ReplayFast.packedGroup 6 0x39aa0f4c20f0db5079e2cd925683cb0ccc590831c83b7155c1b441cd8ce613fc80a41cb8d8a245c1a18a3a838f3ac42ea41c5a36e453a0e1c197228506be2a885491251066e16e91f483270d1472d835104d20b5c16e90ed1489064686786592461063e5488af6831719d491841838136251c0f0840f23f106062ab818118d63b843c381c306f106060e381cb246905e67cb82c482e30d14744416b81360aba0b1c23f04d61f520a1c0230f9504568e5810f9d2e0b7a07bc33b067228ea079c281066103a60a4852880cb1a2c4e680650d4603dc074858f021e411489d906480cb03a42c780f700ca44ec08a4065802a03dc07480f31faa163c34f811500ca0e841408110822b03dc07480f3237a3f542c7810f074e044c02785aa81d3043c07b80e909fa12bc33f856d229e14e41b58471022a0f32074c0f7028615b408780f70d1600142d985950c6e44ec62283a5092a30ec621845b18720b1c7fc86351d621f3c0748c3c82870014094c67d022b18dc3534113802a03ec81f8028821f043c82f80f6821f03dc079901f01ee12a40958113028603d43458221186204a408a842123c2163c334868102b630bc08788a68287044c09580f7095203cc3459029117e14fc11081b101ea30c4033811502761a84334413b802a167208ac3b116c9044e07b80f300ce00542b691bd205219fc25491090052430c198410f841e082c45b41018c6e3c3a07bc68d138903d627284be81e71a3c4cc40f18ada13ca06fc01522c240f413b80fa81b716548e940d9972e078a044c38f099100d601a8293045a0224366826c81a700540968a7e81a303b48b940cd81fa056205eca8f02b102d632d90cc80bf12841a3405d8aae0cf418b4051867a0cb200ac01500a2017c02e83250d020c8202dc6130fbd00560288323002a016c41240738d1a314202dc05b016a209c1cc80bd00e502d641b80b5106502f69008226816b178c415406181360ac202dc81f016a20dc33a805b040e20a42a4850f1daa1fb43d8858508fa018202dc12300ba016c0c640b5906e207c40d882910460d0402f805d0a1e083c1138da901be3522005c46301ba1374005406180c2016c20540a589fe1acc2a880cc80e7016c02e812b03190146536806100b610240528073103229b4028880f073220542f1881681030ce421f4073817a02d406c80da80a30144052881900ba016c0398123032101ce02880a51032089c06d405190520c6428780d101e203cc039808101a63cdc052882300c2017c02e805b044e207469e8dbb1b4e317c1a080511e9901ce287854900c2017427b80730aaa042c87140f381e203442878823014a02f405a806100be017402d8805044a203469e8dbb1b4e317c33a8e67060e3b6c3f7846303ee1d6c428835681e303442878823014a081c10780f101b6203473387e70f1213a40528c6b1da2204a078c05d00b6204440e8123031503462878549014a017402d880909421f9c3c484c1021603c4103818b101a03446b540f18a92143c40487e70f1244cc1bb87ed0f6229b4030805b1d861612069c0811db5029605280bd016a034a06fc3071e7d029602e805b0149036e02e805b03250366111812300e50346068806100be247418384db1bcd034602e80d11ace136c71240d180c2017c02e891d1add033e13d8330819b13fc89940cb8256417a041c4a9072a133a040c6730cea20fa03ec33b067a2422039c05b00e501de304860f05a23d82039c05d032101661cf914c8057191c3288e20801f003c44b8b73142d003e5128b6f13a100367ea827a800300040208077017242f4118802b00f20c8c0b4817905f5002e441800d035d002633480078a6211cc566400180e6001c09b800b000201cc003813702d100060208073000208c408c805b04be0b4c3dc926300510006118800122ae01042b3400184620004004847d000e04dc020805b001e000402c800908fa1012031c66d0cde2f3202cc041000e04dc11881691e0e02ec05b868500b63b041e1817080ab034406d8cc280233984267400f84be1f6c06382d302020604202400984620bec00080590646016c00484010082097c09d8007026e040416982b3018e45b419887db1e7201c47ca85b307aa126421691911f2e475c87682ad07da19f435385cb0aea161c291800f00aa27e403184e30c920042031c6491bb21594718405580aa018c70a8e071a1e37a470784bd0bee2ec2031c4e31c3236cc6888e09076a3adc66440559c26138c70b400f801e01547098e211c1a385c6f683b51f06395202ac4db1c2a381c6878de91c1e12f42fb89ec801f003c1db80630c9226f402a8dd11b96375c6d7835d0ee5015602a81e901b20d3c6f18e2e80c7015471d8ddf1c9239340fa80d908ba0852007c55f09b61354324864f1a4a374c7168e3f187e31041a784bd08762a4c48883048013016c02082310002016417d832304be04ec003813702020b4c06387db1e7201c40b08f95080a17242e08083022200242ba800f09b2157c0788e5080b301640208f0701d6032c8a283011f523af417d823100023e542d9800707aa016c26983c3007216342df87b91f2e018c07a81e902861bac3b6807d1a3e4544691407d851a010478380eb228a0c047d48ebd026e3ff41738cd080b3010478380eb05f608c400091450d0a3ea475e8f95000e))) (q (q (ReplayFast.packedGroup 6 0x1b208fc06d000e178c335800f141e26f41e1811f13de143c8b2889304260a6432a865923960b642248a2105fa18541b48339067e269c4bd818904860b1a1b4c369070f3ea479181e28533001c2f1806d001e459444982130a92143c1e18ed50fce1fb43db87b10b0a11f48e582d90892288417e868b0c2a162411f82990b4a2e7419f837713be44e44bd43698a92433c7678c5483e31a2c91841cf9f2e0c6a097c0ff037101b62eb800f000e178c2f3806d025e0a8450789f911261e4c10686730a9a20d441882f3068239bc4f787e70fda1fbc1b483d11e9a1bec3d8875b0aaa15742ad8a050b0a0d4c7da80dd0572065c74081cf1ee504be03680070bc6283c4fc80070f260c8c2828673037a1a1400385e3025e097412d838706660be41988f5d231a06c490381f120410e1e19183410d0a001c2f189a7070e10fc17d801b0b2e405408581110dfa49045024387934e1a3c2a6866b082e29d486d412f86821414339854d0cd60c0c8b48a2080db001c2f188fd13f2001c2f18a0f22ca224c28289bd1cde084c3f687b120c22814036812f13dd01b600385e3141e224c4de82130a0a39bc3f687b120c228143f387890a9201b42c2913313be11f41bb901f2272269c4bd868f07d90a861508bdd0a16235a150c51d0a0a232a133c625054105d60908028829712840a54137826e05d2097c12f071641a2097c4a904ce47ac097827a800f001c50442db86662c8419042d9825a0944200825b15350a6610985490a3a3b6c918855514ea45f41d24007800e285a136c1a90a4d047e25391a520960e6c08f826c84cf12a48f584cf07360e541c5802920fa16541ec40bf832e06ac05f8bf8800f001c0078a13136e4594447851d0cd6084c13389f70786472c2248433142a1a2c14c8339067e26844ba8331031209dc16342998d62276439e89e90a9231543e6865123e5099e8b2888f0426147473787e70fda1fbc3c487b10eb60e1c83086db13b227fc4ba809b164a07c481382fd13d2042c2a490d483e3092412181da800f282450b88f7000e284c1338323136e223c364851d076e26dc1a0854d07c6104c3ad86db03e1099e0038a1305f20bec025868506660cc418e80ff04664634193811083e304044ba41db81f608a2042c36f1535001e5048007142e23dc2a6843313421a3c19e808513ee100c28e9013111d066e07e8838800f003c504800703e2076c3358417079e2e6413385dd161a18745a28957033629ca133cb0f1226256453b8c150d1e18943388085033a2f9428e901311b9076e0ed800683e324cc2a68541072a099c4a4400794120f540038417242e0a6458789131796305453b81f10d1e143c3388b18853317745868b4512ae3014539868f0c3e0d620f8d21710d22c3c4898867169225645e58c1514ee1a3c107850f0ce23b6c7a692311daa0b6416d82990fce1fb43f786fb0f621d6c1fd858506a607c45824417860639f406d43cf8e7a0e5413383cf0bba2d144ab8bf517c2083c1e843cf92b22c3c5f283cf17f1076e02b8a130606472c12d81ef1c45001e4f48007082a076c50988f705be0c0c8e5863723ae02b41e18e23087e2f6c11084170842276220bc4b91d5a041c17e82a51071105690b8551129d076e2188415142623dc2198b0f137a105c60481db17f1105e1fe843f082e0bcc7c38be4887f197c191843b842e0be20edc20f0a1e123c0cc81db11ba11ec3da8be48867184c50a443197361052003c66b085a24cc0038b9b082a2f2c49e8911165e2bf45df85dd0906083c3478bc90d62160c5db926f0aaa2ebc91d88c2882b282447b850f08262c3c489868f2066042c086865f11b9104e201868b1429100e1ac89b6800f10b450982df0606472c71180070251100611b91de87f312c418c43f781fe04d21f7c1ef011106be0d78927035e15345ac43ed867631e21d6d06f095e0eb47f743eb884618221d6cafb09ee13c41e383ac87bf18e488a84711ff1071e0e38ff8865f09ac19743dba1860a22057c087015d0cbe20884a503320cbc29743d18a0a076a1e7c199017d0f360cc878c8797155485043c5894e0c621dbc64f0c9a0eba1dac67d064e19a21acc54d041e19ac1a083e311ea1d6c328835887630ec42a9854d16a90ec6494854b12490e9e26782fd095a12ac1d2c249048600a21d0c0b91d3d0e062b880c881b303640f041718cda05c21a5c34504261cec1a541938fde1d6c3f3874115ea2d9c58e8193153d0de673f86a686d718dc73f435d84d61ada1abcb21226903de07b8ae9067e28ca1a8c0bd06410d3e00c82fc869306d410281b305f900561b7914e802300540084111802a044207dc01501f5030600a80c08073005401c4167802a059a19bc015079d046e00a811a85d30054174406f802a01ba0f9c01503e5082600a8208846f005411b4327802a1ee218cc0150f79094600a8250845300541144003802a000a184c01521010c1e00a9016816700540594305802a483a175c015205d0b9e00a9180858f005491442bf802a2e3215dc01513a90a8e00a8a8a852b00545794293802a17e2148c01515510a3600a8aca84f7005452f4271802a218a136c015150108b600a9038844f00547634223802a43aa10cc0151ced085e00a8e98842b005474341f7802a3a2a064c015019100a600a802883df005473041eb802a) (ReplayFast.packedGroup 6 0x3a0d7c1090826072c4d58065000e19ac0d787cd0fce0d744e388f10a1e0d621aecaa32326399a084c00f000e17a4289835d137a138c4bd89931442042484d89a70aa2150c19988fd03562812238c47106720cfc51b4471947e0cec5774469896608521aece5d227d063e5288b5b149e290c01082dd06ba063a0c9c021153e2d540c98e6688bb00846068b4115aa29bc0848b0888af1a3c3458b128827104c5ba86191491104e309861f148d0ffe1a1834112cd0cbe17a832e87bf1a2c84d43a386720cfc51a410984d633c2016c3270b99001e003802d02120e6434083a3048e09340f786690b2205d426643a387321272084c109005a001c2318247049a1172084c007005a04241d18462807b305c01e81e287b70e442d441bd855e0aac071809e805b1a04003802d037a163c8aa8fd50cd2091c18480d506c70414190423d9e763f0c31e8424837b001c3408109005a118c0de823d0cd2127c12682470222092c224847509120b642d4845506ee041c199843509b6433c918867313c508f612685910b4e08f47c98f0701d602ec912423d8646104a0dec02d08c604243408007047a0d8c33481bd0b2616c41ce847b071b432c23b43638cce16b41c684c705f906f6084802d000e05cc180846304c6136424484db0d020f6c0de423d821200b400381730602118c131868106c619a411e859320b616c411180ff21a50d8e33385aa86031a0419890cb05b508f600386810cd2164c016846304c61364244828909b606f61768109000e00b40b9846304c611d416c866b0b620ddc1ce82a321d21b24110829718621fec4b6878b226625ba016c1090d02001c919802d05be472c8aa8fd507be02b475881f3072e1092016c02d037905a64f98134805b001c9198109047a09341238455105a001c9198109047a07cc21a824d048e471c0168a5305b21a04877845506ee0e341ff84c7020e04140b4806921d205f411084a510722b3c437423da466471c340817309a608f412d82da837b001c016904d246500b60039233238e163408482d90d0246442d48363227e0004053838313e6041c0828457000e471c176830102d20cc426284691b2e342c6368d53044200b40b281bd09d5112622485dd08e1139e023804b03c51296497819086c71634893836323f911a66f9926d1bd9115e4de85e91355099685e83208213001c084826508c60e64252849c84cb129c2c690f48213001c13284e9057212cc0a9824704960a345e782f70212065c22b825908ea169c01284892026093434083212196098453283310172030c80782250aaa15b475781b7026e0284223847d08d2139c26dc33f06722592234cd9314d2128c296879d202a19c4224c4db08d10996276800709e20e74132815307f70bac2d5426589da13a4003915502e611d412c84f1073a0ddc13184d909121a0433590530642432c2d583310cce164c17582a305fa0994532810b01fe031c165900f0b6e43441558555086a05f4224923104aa1eb43388bc107f61602278c5b1000d13b623184e9800e163453182b9227d136626c85dd1fbe288226cc4d9183e185c5d144e789ce19545bf8b7c89cf19ac91887ff1eb219643d0852d13f913961cf85a889c71a2c51044dd83de132208bc11704d9136e309861f14f51366309861d1741135e26b8bc50a962e0226bc549249913568f18bc50a3a2312269c58d247e061417e8f6b02223ab2262c4c50bd225a44e6826b1331131678e897a897f27ac2ee89ee896f03fc199425981ae177412c8a0a81af035c5074489891226f2252d05102420ae224ec5ad05fa07e62c881f8891f22442ee8892891317744dc4413882616a223dcba90b56416c22a866301fb03f4190447784c20b2c155447588ea1774505854913d511d6507854913dd11c672f897a88d3307c30c8a7c88cb02e4063849888c726cc2f485e11439118619d896688bb07bc91943a38b1a1a1491f83a3072647fc1b4445b82ea416a22cc68b0f9a47a453544578b1e298a06ad0cb01a9066e590819a88ab088c17585a8874b0e942a4854b13a50e961d289e688931e243e684c5149910ce0a983208863143c38541678732059a209cbcf028e0baa1ffc3ff0002449a1fdc8750416083c46a43dda38a0ab20b3cbf10b52199c2c9816686a70e7c83591ba857308542c8828c845b16c41c8822c83f3164c0ba41d3859609920cfcecb13e506762a7923081f3000420440dd947a0cec57640738a3a3b543f7875b0fda1ec43f386fb0fd2084c335854d06823b9c2c28f4d06a6116406e81f905723a047b986d10c4a021c1ee86f1033a01cc0e980f9033d0fb6447851d1411096628789ea82fb09640be833d068628c21e8c0270036093a1e7cfb508e60f2a171c4af05c50f2e2548f40876f07bc33443a58a92153c4eb423d8b32096c1e48e7f04790e6e28e850511110e2e254866886d307bc83e4313877a12e471142d98626278c28289e68433006c10c429996420cca0bac13302e905f61a08258826f034c0f1411f8cce170427c406d8782173a003c5d700da1a1c00385e30cd6047c0078a0f137a23f41e18341041e0a6444982210a3a04dc4f784a70e7a277c61884ef0c420f2a09bc51d041e0d042a6866b021a40d45e18555026e05f430a91cb144104de08686891daa28143f684af0dda04dc27c4299a026)) (q (ReplayFast.packedGroup 6 0x3dc33a866b0f9a1f9c0ab818702460bf41238ed505b20574922923882af19ac3e687e7031610c44f38e85110d049602985dd14361a2c03280f714160494247816700a601942ee80f714361a2c33a8192824b19d428e819324620e642a6819d0a0903de3098a1b232213b205ac4ab0429022e5d4808b04460822029c4eb016a055c0298065141e175c510868b01ee1a5c5cd8a750a1222f404d8bcb01ae399c81584a1094627e47c38bf881ef283c33a80f7024a3b6403d89f9176e277a07bca0f01ae03dc4f740b582ae19d40328007016a0d640e5919109ae07444298e6902ba0d8491c41cb94421a2c0c9c47504b248c20abc67500a6019433581570326144c09580cb00f62b740d78b9b0f9a1f9c76a835b09c9064e509815780a6064c0c3866b016a28843458505141e15343e687e70cea096476a405380ca001c0298157039607c427f842d098a07a20f8c67503d3072c029815700ca04c40f48b9b14ea0e541d341e980ca014c0ab813120960a844fc8a21141e1a2c9188bb70a82277c1ca905d1409072e029815700ca0e640cec131204e133c12683d282af014c0e589ef0bae13ac51088930cea1a2c28b8a0f0a923a140ce923114ea142404d902b093e128425189f917f21a0c5928669063209440ab419d94421a2c2758675173606744ef41cb80a601940e5919109aa135c0e8c0b5238e008422b923108ae0194003866b0cae19d42628ae3145a2a240e89238839712fc27588931442145c33a868b016a11d49184073804e0db40f5405380a601cc0c9c06507321274123824d03de0e64266903b0b2205d2039c053016a001c1d884d500e624340e5895c80e7014c05a800700e62b5455c8ae311421a2c0869032816b019405a84d90892092c13140b5a322471c52940738cea13541d88073097e224c733810d246202d43f340738cea13541d8805300ca46448e380731cce064c91887e717a2196c3c48ecc80e719d40c988e280a713ac449867511fa283c28e8ed50fda1bb43f386fb00ca0f542a6820d00a601cc20c81f1169901ce80e8072830f0194003866b076213c48e3919114a6061428781e90d060f0c91c815d0c4e0e0c169825f0046091c91f8377044e0be417e849f0216061c0bd924309ee11f47f5833507461fec3e6878b0fb2130c329883d12d907a603284f105b2143c8c891c714a60ec433585150eae1fec3458a0d11f626ec0f489788a2b001c3f488091cce261a287c06509e246448e3818514a60ec4003866b0a1e1a0c1e1923902ba0e0c169825f0046091c91f8377044e0bf417c849f095e042c0bd8add09ee1a743fd8feb0e021e2c19a84c315fe2f144a08b3324822eea0c2c24d0309143e00384c51cd201942789191238e0ec452992310a1e1a2c4ae450f83262882278c3b1000e144c2f18a09142a27a44c6850f09e1144e1d884eb0cea288434580d72462285c284c6151441141647e85dd11f113ce7f5866888b31164287851d1139134e345805e8763019449884f309a646442f183b089ff001c56c85d915bd13ce26985dd09e615242a8895089e72f042a6893e89e319d490444ed8c262772275c007132513a64fb850514111396507850513f1138e2f1908713d1134e26989410a9a2f12269c5490aa2254a262c6730cea2b1a195c3c3175216348dc815c8237132c195811a83470ccc19881a304fe0322252c671131d102e205840d077a0eaa23dc325225111de124812705f910ee21d82fa88cf2bec199414d878605348d584f687471a3c34589a481bb0e8c06e445d864a0f7a1aec67106b9116644f8517156910b676c82b78d060f0c25382b72095105620a8aab0a9e2ad220ac54b0a922a9a209c2e3095e24ec8f743f581a60bea1f8c56113ae153447943df85f20bec0d992708477030c11d43dda49607aa0aec68302b90ec690b8415177d0d6e253835b0e3a052418c406580ca118a1aec6730cea2b0a0e8c6272059072e33a81f0832719ac76a84590fcd063e1ee82aa81ef1524918406580ca471c007406581ee003c1ac806481eb08141994065831e072c07b8007001e064c2c6841300ca19ac1d887ff0dfe1dec0e8867524620d7407a812b0cfa0bf4929866907a7091c0f7435d801e163491e80f683a30ec45508a271546242c54c81d1153d0d660988b5d204e132c256821483a3021c1a1806509060f4c7ab840f08220ddc54e905d095214fc085819703a106be0d789350a8a252a0d7c5530a8e2e3a0c9c58d09c9063e0c991c7032603dc2c684e50bd219ac0d783f10a12147c1fa851917ba235c5378c0d172a3b640c741af832603dc2c684e514a617a400381af14de11745a08ad5181a119c1ef41af832603dc2c684e50bd2001c0d7802108ce294c1ac86550d163b544ae8b4d174e1fb410787b10a290d663eb866b0f9a1f9c7338a2d152a2ab4486820f1679063e0c78952835f17a422b819301ee16342728a53000e264c50789df12f6269c2a5833b0315064e2f485e7142d064617e82f902560c920a2c1ad0289063e3458f5681ef003c8e380f68213316450240f781ee270407b85e913dd03de007858d021206bc1ac823f1356001c01084c501ee063c8c940f7804203dc20980650cd606445a987cd0d3a48c43f3872d0cea0d743ea8a268323008407b841300ca10b42d4819306ee15240c84359a27e) (ReplayFast.packedGroup 6 0xcb458b4411883e183a07cc3bd1ed603e42e84403823e0f82200c49908150fd630f862318390c3e1b784f485870be412183f484470094341822284af0b4c18e407d80fa095c48a41c182d20b4c1614055861e288a01acc5b18ee32146258c6d18ce318c02a81c100690f1609983c487f311141568607235d0fde8d9925708d10fb64308e3d22810f8e12682470b1a0f865ab83f900510f761ee847f090a277a1eeca0f0902275a079c0f300410f6e199823b04090c5e18b889487b305d417e43d39d6242a4822437380a60dca1e7c12101150e3e1c7817486eb19941ba43b79f8e0eda133c66f04cd0f2644a88930bc6223a1e3c87910e6178c43d43b78276182a1d8c6371e750eae02681688753012c11a8669066e164412743a587ee0cca1cac025003604d21c0c22d09290dce4e58b7886db031c2ba436186de3acc12942ff809a013c17f435b8cce19941ee434b82ea0bea09ccbe711be04e456d4319976a04e455d4317932a04e44fd430f93c21044503430d84d62982028c95b16222b6c0288bfa85a70be417d804b1d490b0e2e0831e848b44a48f840e5a2960e7c5ae91b1008e0044122809d017603942158ec482f73ffc8a1841d035200a202cc12b00b103c60bd84af0cfe03c215bc12b20b50a8e0cc80808543092c17e829b823208b20c5c58d03150a56060867d078219042ea429381724482032c84f00c90a461cf905c845b064c10a822c84c7012c7e3425f8b1a48f20f4c20b03d1088e1e388ce8423091c42940d180c203440b541ffa2720a5452c419f833e04d20f8c573070107ae92a82a283d32484109895283a32fc45d4845a823f198c08f41cd86720d2a0e5c599079106ae1b384c6833b03bc0ff4195804a0f620c9c59107b5018e3358062830f12ac3aa41838d1e0c5a01dc0910075059e2a68ff682c7199c14941578d1606520a0c62507c1049614882f881ef0dd433285d081bf0f2c21380c520da0f3a06ecf6b01af01341d5408b8cfa022a04ac0570751022e19383b6810712bc18c406582822ca2029c08300a6019404a91c7049612242d88341073a022c28240bf92f617744bb409580a6025401084db08c2265a04ac3ff11d20cfc477402b8056146a041c08309d60494041c5d701ba020c05f81570cea014c34d8065000e03dc5078a21137a0ce44d381890246214c11f824302ce058c06b89ef13f23b5425081cd0fce1e743d787b7012a2e7484f8a0513be0ddc0c14095a25a415c10380950b02155406f415780a626f41a088fc817f020c60480dd00a601940038157161e061c4ac81230042062417e824302c627e405f833507e607820c3c3411691055e19c8b488107178c06e80530d3601940038a0902ae048c4db8083067226840c482fd0486058c4fb84e910121f9c3f687890f361ec433e816713d212848998377030e27fc0d5811120b20dca0c3c557030615fc4ec416783de3b5a0b1c3c30d060afc0f591ce82af178c47b8341136d03762eb805302ae224c5078e850fca1e4406e89f905c228140b38163134d059e19c89bc82c7059c80f88fc81bb019402981571126283c28e8e850fce058c003816701ba23f20b3c3411379058e34183c3000e19d433589a706760cf44bd88fd085a27bc0b381631409059e341878918d6128c085829b05fa161c121924682af014c34c86950bc6282444783ed1d0a1f943c8815713ee0b844ff81871342059c80f88f6830f0ce44db41578bc628241f680530d321a54032800702ae26840b388f701bb00840c4832510a60bec12180dc82cf178c20141578d060f0c2f1888f1d0a1f9c003833b067a25d447b842d13d2055c4ff81638ada104a0abc0070f1219d43358c6b0946042c14d82fd0b0e090c0f5866881ef008423840dd84a21002041c02101b9014e0b3819300ca014c2ee815701ee020c003866b130a262c4c789910a92471c0c3868b0ffa00844b1872b12fe26040b188528327001c04180530bba263c003808302ce055c8e3819d0d1e1a2c0c98021150d067600381670106055c0329191082a471c22c80530bba03dc33587fb0fea1f144c2898b10fe26444c189630d62439c106855511d600840e6897f130e09ac91c83c30d06189c20985fd1311059e0ab806500a61774041800702ce263a0abc08300a604962f180071319020e02985e3024a06740418ac50196014c2f180830d1604946098c07033a1a4c32e865b0d2219d42ee806507aa001c46d82b70a3a3a145f183e30fca04e43ad86b50f22137c270830d061e15742ad82c321c208445a34083824a06740ab80650cea014c2f1812b00f62e6c0e580832461072e0ab819d024a072c02985e309d1072e032835b0bad055e0ce812500a6178c03281570e7a2e6c76e873d0cd624cc3e687e707da399a0abc19d024a014c2f1806503a204c40e58157010728242a0854b13fe020c4ec41d183a2014c09285e31412153447b41d1824a014c0ab81cb8bc60e6c504419d824a014c271812500a6178c0ab89e90bc6152450441858b2e0ef41c484b52339055e092867500a6178c9048a14824b0194092815702cf0e6491f858d030a091c0f7843682af055c0928065238e06740c38166833b00841d1419382ce01920c5c67d0221059e0c2868b0d1a1634501867d0222091c1a7415780ca04948c883a5000e019409280530bba)))) (q (q (q (ReplayFast.packedGroup 6 0x42c0a080530b1e05841ae817d126209141598ed524621f9c347865b0f1213044cd424589d625ec31289de815f04f41d180af001507a611086c9062e34f2057c5d705da0484095824500a6131c8f8848f053a02bc1fe8215092d02be08580a3015e2e4c0f482dd1869091620c824722a904f62eb83530746002c085828302320cbc1c08053048a04f21c0c1ed042a0be2197c3530016042c197846b027b04f433789f0865f002c1418119024e0d4c1d180530b1e0be412383cb05c31154832428386a605f4005810b02b600cc141829d091e105425d861f05c10a0e005835300320e541bf832f047a0a0c063863f084a41121a9c5d700160d4c24b824707dd0d4e005835307323f541974353824204ac87989b306a60e0463f83d3065d099e4f889e106ca25f413388fe87470e8c2eb43af875e22521cdc39b13ea142c44643afa3ce0f3450843a380160bdc192812b22aa0172197c05300fb01f4197430b944a287c2ef89d0814b27bc4fc80a511f907260e48a2485670b6450889fb09f627c2032ca1913f626a44f089f109421a3c8e8405d80a60e8c51189bf12fa010c30c80648017175c52d805d0016014c065814083eb28444df88ff13f60d944e883dd0a060eba005c05d0b1e002c0b0c42107964552005ca5b00ba032c0058141937e0f94512400b8a0a017452d841f06ba19ac065893107aa163c0be816105b23b543f387ed0fd21ddc3d8830b0aaa0bf4123824d079607cc088840f221e14ec34f90731e7609a485282b3074211940a0843d041e3d346a48ddb1b8a37440fa800a828326b44de89b50282259a21eca0f12e6262c913899e86170c2c4d689bd0afe26d2185cbc3141e275c4cf861d0d1e0c2a20fc58f00ba45541e5905f20c90cbe4be8a0711fe151c5038a2311fe27ec4ca89a9065e2782032ca2313e226544d4826b0cde133a02ec5d714b605f417e806500b20dfc02e832d98060cb49108c1080bb0f94520861f00b90f9650889f111fe25f44d483650cde187c8fa437f80a606be243846280cb08fc0be84f100ca06bc0e4ca23143e25f44d4836500250196278846b23ce05f42c784f50796103c02e837f0392107c4b0405d882a2cfc59a892316762bc45a180650cde01721bfc37f039307244aa894309f625120e4c46b23ce10540be89f10cde04f43fe87f500fe12f40e481bf0ef21e64107843d20222e221bfc46b23ce10540be841f129a0f944aa894506fe120c2ab852a883f10544f8866f23aa107c3fa807f037e1e64107852f17e513c6126824700a6163c1e584f520ca11547ea802509e113d62c783cb1faa2fc4278d11115ca08f21dbc1b3076d11ae2358a570c3a2a121e6ca0713f6265447f83cd135113b6346868f133913ae30f861d12d513a60f784ca89cb2d741e844e386de441c07b44e18d06104c1e183ac88fb11f4491833d15e1137e254905f17ae05d226ec2fd01e6034a26ad1670c2a45d2170c03100661ffc20f87951576231c5da8bc705c22ef225dc66f185a0c6618c88c688932c0455d8b3514c22f54186844889471054018841e88eb1a04947413d827a11f423a8af0827b105402187fb0d3a04f43ff405197f62f9c0288557181511d602184bb124509562868254886f11c42d7413d8f161e843a3843709ba11d409e84a309a913764a1894520e2255209ec47509aa04f40cc808115ad13565ec907117e511d65da8bbd1dca2f1a21bcb01160641c4585405196961354028429d886e29020f4c17d08ea01fc14e81e889b315b408944d792862fac4a644d596220d1456d43cb8c1e182431f90a481bf037c88383ca899f11f490f87f4886346dc209407f86763db4218807e8417082c4af894512aa1a2c5b04437945e10dc53840af84422e4c1a180ae835f308c5d58ae717da2a144b081af18060cbc58b44c78d1e1a2c58a447591b221ec23a846e898b075456744c3914a239c44d88a3116248b447244bb967e2cd4251c13d16851276331869f0c1111f61a0833912290e4e1c98c4e815f02bc520429d88fa3a2414e8f6c8933120c1d744958a661a9a247cb1711ce2d445738bed039a3042242c2830186031c31f808c88fb11f4218448185063b24061847f818e023223ec20b08e910c634e8f6d0eb61b6c51c8345145d02be4918b27086202ba196c07f065911d6452834511450a7614e889a88d7189430f8baa82df11ac24c416582de33ec62e81651a75012624d804887270e4c0ba44719ed621121f7c13307de05d21f5c409001d04ee09d83eb0051116e090813300523dac22d4419883205d2234c13b0052441c304860f0c7e0a0a230c329066606c493941a38076068a105c2130416255221bca39113607345334089894e02240ba904a86870d0c21b8a40871704ec1c54437868610da218c8b10862248a0a5cc1b183a237c5e68be712b62d2c30985010682052a14ec20b1211021e043829c88930b7435b43f587ea2a1430d8a7886770cec224445b8266137222cc0d90142115e05b81ba86770cec19f8af0889328e419c8a40861b2f4c1868b0086eb165c1ba85ca888b1ff412a90cf0f7612ea208d11918fd07b62cd81ed082103de2cb80f6886f0d04484434386860cfc4914431841a082c5a1442d8c3a186c5cf441fa3aa0d1a20cc423079501460288bcc882b1a343478b06865b2f5457389611806) (ReplayFast.packedGroup 6 0x144065812320b5032e06581130306014c5a7833b240605020c1c0cb00a6044c0058211051206061768a23056625f44d483650305044e018800b06be0142070c24101c1032e06584170bad032e065800b006204ec1088112827706a403441138b1e002c01880510246086c0af921d00fe2afc822813b042a41941ce80a880ff18fc31e80c880a300c40058051003601fc089417184860924088411380a2083400dc00b00620c941618027004a006c087c1130d4604ea028c03100160144055856d025201fa055c0ab0419032e0189047001502ae20b805080bb19f431b805c80ff19fc7ff856d0861014603f85d700160c94018812500a219fc2b6841307760eb203fc00b064a00c402985d700ef163c0928423096a127403b406587ee0bf2018c00b0302048c06580650062026c57581e1040e065c10989be806301940058181038619f403f80cb082a0fd419d80ab00c6088c01887f51e5a26544d489bf12fa451c51140ab8246315c45e818705fa06cc06c80971f2e0c9c8fe4065838601fc06580ab00c647b420a8a25135226fc4f089f11422286419c837d00ca1f8c11780548157043c065800b0302070c0918ed904fa0e9c1bb8a2513c2284450389fb0156288a087c0cb137e032c03f91ed082a05c4512407f819626fc00581810196070c1ac810f2322048c82d822323e200c420a84490cde01fc10381e303ba1fac1f4818c844709f40e1c1c30bad084e4ca89a9067212320e1c1810426032c20a8059006226fc02c82a10385084e08785d682e326544d48a1902e225f2087c0cb137e002c0c0812320b6032c08791ed082a070e5128995135227c44be83450cde3a22087c3590015032e029827d0bae0dfc02981c30cfa165431b80cb021e17520e1c5d70912002c0c080530522070c5bd824509b613b433587cd0fce096476a8e670949070e81382b709e906060c084350016014c19281c30f1e07dc0318031041a084c2ac82c2842713542618a11137e084c03f420d80a601420fbc1f7001501ce039866883ef0c94092805103ee088a0e1c5d70302014c192912905f2066611f81c88303066411785d7001606643c7867f064a163c0fb9129024a060403b8027004a006c170419984fa059e0b3805083030a440f6812482cf175c0058325024a009c012801b01031154231407da396014c47f89a913e2284444a851114222254503820d1831007606b925d05f9002e00e8913001606045738b1712c22d446088167032e06648a18c02803b06044df8255030201f4005801d045e1354263847d13520b3403180430d3a1d1c4ca82a303860202166c73d001d09560c089bf001600740c0807d045e11f426389a9085a265447f8a1914220d14245422f8b2a18dc06588d080fb060411784c7003a163423e88ff1446184c166919113a201f4508824b0b5e416c2a6831506ee042c12a89f0859b08bc0c08a230c2623fc263801d0b1a11f400589e10aa601f4508832b13a248ac1bd89f0845f09f400e4181862e0072065c63722da475a00ec0cb144a00740c0820f8bae0736150847a8303032c4df80cb08fa007450f8995135223fc4f0834505ea154c30e85d7049606045118a110b1618a4117820f04d20abc15580e305ae200c1788355059a30ca0c0c2910039032e00e818100a5007600e8053144a0074029807c803b0074512801d00fb0bb44be8a11132a26a447f8365137e187c1a2854d041e30dc1aa401d803a19ac0be89bd134e283c4c988fd0d1e0d1423780cb04890076005842f003a24e403e83f0819706bc2eb407d80161cf402d8004803b05f405f861f003a1a3c33587fb0fd2002c2eb805b04b21774733898e80b7163c915401d8bba268a005c34b08fa0d2c00e80430016016c13e807c80b7016c8e3800a803b0d2c00e80cb00a3073444a401d8696016c0058381003a0cf4028407d89aa0502028c00b00b60d2c1c0801d15620cb48e3806300a2186c03e401da38e00721c0c34b08fa0d2c005805b04fa058426a89a9070219b420a91e70d3a1d1c151c995054623fa1c0cc0b12b62b6c5fd819902ce2d2a19ec33d11fd0d4e1a9894d0a8a24da1a9c5530a8e2e42151c9bf0546281a1a5c00b062f014c13ec5950c6e182c8b68302821b010c5e6895b17ce237c086805e8283018c2638a23132a26a44fd89f11432162417a85e480fb28444fd88ff0282281a02ecf3b208a45b47aa405b80fa016c02e426b89fa2ddc57b818384d637b20a0c5570305019615980648047165433e91d3090a09f47b08023097101f602d814100fa032c26181cd942226544d489fb039a26fa03ec05b02820c5c095807d00b20cbe03d800e862f130c50889fb0a0e0eba0dfc2ed12fa288c4d488ff06ca281c13581991b290506029805b882e002e0df800b00a611f40218141098e288c50f8995135227ec4f88a250b160bd4250866f00b5002e00581610bad04f650889fb1432289444a866d0a0e04f214ec421218214f433386a3227506fe00581818522175a00ec41500c624e448a8b0716062c445858b01162e155c27d861b0302128c73281bf00390a4612591548507090c1a54167841e12320b0c2b708f505060a08ac90cee2b820a0c6790cf62fa209eca1113c226a447f848302cd039614880e4815f0acc50889e11352286439289f08017175c057813d0016)) (q (ReplayFast.packedGroup 6 0x14c0c8810b0086288c3458026803b002c006805900ba017c22e801d120a06cc0af833120423f1c1d0804b00d5007602e805f05fa01640298343053e042c021801c80bf0174005800d00be0642035c0410319019e51189e1143227c44fd88a900d5017e033872880b3002c02c805d801a002c02e824b049a0ccc0d8821500be10741c8802e80bf0174125805f00a60034005833303620934123845503e901c6511868b04cd01be4f08a2511fe26fc50883650931017e005805d001a093412381f30b1e19a408786a12379017617c82fd064a046409383fa80632a0c53384d314c10076511868b00390036006800b10a600c402e824303121f2402f809b166207fc198827f04e2003a02fc00d0016214c018805d00be014c11f87c900de042c09181311f920bdc0198d6b117622ac18c83d7027101be006800b10a600c402e824303120ad417d8325001e175c33e806f066a069c0148327077a1742037c27f07e601bc03a81a7057605fc14a406f8cfa00a419383bd0baa190415d81e280bf002c0c480ce80bb002c00680310042016615a83030bad00c6005800d042200c492a8193058d00c60069255042200c408e80d305d6016433e807280b3003492a8031023a084442981310496020402c403180160034429824b00420174198800d10a6092c10892550062017c02cc46b13c225f44f88a25140e26fc508805905660cfc337868d21cd017e134800b001a214c12580210b1e084492a8031047e0d7416c8ed50fce1c9c3c48489017e16a43ea8377021212fa018c4e504f5009e5118a1913e223fc4df89fb056618541a0805e803b27c44fd82b300bd006e08c812700510036005801b001a007401381012426014c90a80570061009e00e800d0016006c0138330803b175c006c01b001a19f403880ca801b003403b801b003a0bdc14d806e80ef003400581cd00360cc400e8233035e0f6a00ec2f905360c9200dc01d00160bec192800d003601dc198406d8c8201b203bc2fd04860a8413982a500ee003a018c031137d01de080867d00ee222c199844f089a0c240d6827080ef0ccc35380e7235609bc2ba4031a3ce0acc51288ff1432284402c834108a5006e33e800b05fa0ad400d833103660f4411980310b2a18dc33481c700f612e200ec00d041e007202cca0713f6155c508401d8bae007400582fd001a091c02c8053242a08ec8f880770b520cc433191791d9211fa03bcab1068624e41bb839709fa433c26b8a6117aa2cd45e38b5f107a10e202cc58f0b5200341cb81af0615007617d8325001a01642eb400d8016003433e80a5003a01c4909805701ba0cc48b6808d00ee138c10b407780160294006810100ed0236005800d014a19f400e9213066245b417c83250232049c014832706de174202bc057079d01c6125858d02c227cc21b401d80160034052905b05fa092412182b505f60c9433e8095003a003c03883bd078200a408985cd0cce05140464113905a170a038c00f064a19f41ad85d10b9e0c9c3218641028a03240388408812b0bf4124824303de133417e8243049207bc82d867d0236025200ecf9f003a0d9c11340a5801a002c05283310196009e131800b066245b433e82f903220c9408c8127064e19a4756802706de45241ed40cb8cfa002c2c6801b0cd206440d5884101520f6a052c00d05fa002c15a801b066208cc181803180620cca00dc00b056a19f42c682470cd20c0c199823b1cd9003600d80a5001a11dc08c85d704960fea052c00d010f416c2eb403184760d22006c01b001600c4198812b04d2003402ac34308d60d4c4be89f111fe281c4f083650cde1a34043400d8662049c095805304d2015411f800d06ee029202ad1550bad00c600582fd2392175c123803104760ccc02981b5004a10a4176805512fa23fc4f08365199d02ae203800e8063002c17e823f019600c42c785a906ee02aa065c58f0b520e6423181f481570bf411f833104d202963358489014a141405f85dd07fe0b744ed8e7b140101de029832505f601be0ad81e880370c9417c801b00a3092c2eb401b80160c9417c82fb0662012c7e3823307b6006c25b806e8063281c3468266803708cc02583930019002e0058077024600c400d856d127601447ff841b095e19fc0558853046a05ec1838b8b012e08742288f87093502ae0188051003605dc005856d12763ffc20e84af0cfe050410a80ca80ef0144018800b00363ffc20e81770ada0c9402982c305f213840cc401b8016014401881130cfa006c0918077022e2bac0688249064e05c203bc0770062044c33e805302822c6c05582ef030102ae01881130cfa16340f986688037044c0058051006202ac00d832500a60b0c0fb8185001d044e00580510062044c04d8b2502ce048c59b8aeb01a2090c12481ff01f600a420e89470a720e2475141138156175c0058031024601441168193035209b452a8124819708d42cf407780a2002c018842103da0b9414e849d035201dc192812305fa08cc10a83f3061243c203bc2e500ee0be47e383f305fe43c2028c0cb00623ffc0e280310016032c2b6893b00a212bc33f81230436050411a84d909ce087403f86a68197002c02880310196044c08b800f0bae19f40a08243049203ec0148327077a20ea0a0c8530015045e01281a90586295408b41138016) (ReplayFast.packedGroup 6 0xe5400586811f52080c02281690b1e001606b840d0009009e006801f0032042c0be82ed0146007473e8a65006624c42eb82971e76294c013401d801a002c34080fd0039009e0298030803b175c006801f026a01341768019072a0074144805e803f0034005801f004e0864035801f00160034013821909be074409981210d020c9c1b4825b069a09e41348007005a11f48f38a231432189c0ab406b85ee0a0a033c68105f20aac15781d301c60bc406190fa80c7030c06640579f523f5c154404383a2175a00fc00d0266002c340801f00860bdc0e7404380161a0400680270432010c26f806700ae018c333834d02e9019e20b802680c713245eb838e8087002c006802704321a0402186670952045402b817504b60d3417b831a80af0a1c1bc80c306d9010e013800b001a04cc0908228804f175c00fc00d0242007c8dd80b5092d007e00681330242002c340801f0716037a00fc00d0242002c340801f0cd212ac10a800d00161a0400f8669035616ba00fc1f90019007610a80a8801b0034198800b003a088417e82430492003403582fb20b6009c34081ef0066175c0398667020a0c442e8836f0051007600e80270cce003402191d3003e0cbc025401f808600340138667003a474c072800b05fa09348c8807903aa08843408057020e0414262886b1072027400f80bb04a6104400388b880af08b400e40438bae009c33385ab03e6009c333801d0b560934021803300161a0402b822d004a041c0828063013a007c05d884d08560ecc208837280c7002c2d4822110720e5c60084c5000e21ea02bc0270cce16ac126824700161a0406a836308d1010e00e84d100f60e7c002401d8016007417e823f20b6003402b80db008600cc0334043803a009c02b82fd04860924256808a803b002c00e804280af021c2eb802700ae07cc17e4057801a009c03180570066014c03740639f860dc411e4057804e12b4255821505f9010e003806e804f003417e807700ae01ac12484cb0016009c03886810cd21654019822100c60294007840d081212442498e230b7a024c04082290886001c23e804309aa1a9c1908555033602541e340a585fa132c005802700e21a043348595047e0ddc0198063000e27c423e804309aa131c222814a812b082c4914093849241fc34086690b2a10ac22782a704520b54064808d82a20c82040c681070a14fa03bc02700e22f5c17e81b3049e0104027800b0d0219a400784091c4616f43538075a55a0c8202fc03304421b2402f8da51b5e0a3c6db4073959e0f2202bc02700161a0433480710b2a2e6c02b4071804e175a035cfa900d5019e003806680d73af41564065800e06fa02fc96d11d225bc43e82f312f9017605b922280af001c09e402780161a0433480490b2248cc17e85a7049a009c7c981fd07da015a013c0791e0e02ec075802680af270447889c3110a0bcc4e8404b80a60602024c4cd0b4e0bf2013c84d0809005602981be801b002c340800d20b60bf41198249002a0c041998299064200040138feb020e467c18485c707d5009e340832106020ed442b8e23035a06c48cf85751d7611b4464800e802b003400582fd049208cc82d83f304d21a0400a828b22de45fc35380c3018e087c19085751fda02f40ac80fb0a7e009476584df081e00cc0cd800708fa131c4af804309aa17fc0864015801a002c17e82490466416c1f9801503de009c16f8221006602b40148107020a20e41e38acf00020c0a013c08700190056006800b0d0219a413a82c1010d00360058681001a0c041998b2106420e0c008c59509e604a2006c00d16360bf2006ce7d00161a04006866705fa42940618350801b39f4340866921860c8424086071fda14fa005c00b06620034008801500163cdc42981230cfe08cc0138189054a0afc01284b100ae0c3a013c0110016003400a8f3704fe214c11981230cfe009c0108667096212cc02482e707e6010402580579f4a078a025c18d05760efc00740279e6e048c33f866904fe00842c783f303c608740f891e4802b002c19880270022002c006867f14b604b413b823701a60dbc08e88ce8023003433f800b0022012c257856d00ae0cd40d8805d002a03c4277836f0875005623b82fd0486005202ec32515f60be417d84f906de0cda02bc00b001a19fc025856d095e004413b805708ee0054277836f0035005633f80e9002a00a202bc66908ce3aaa025c00b06620044006867f001609dc025805708ee006c11b836f09de46ac07a40578016012c0088277064a0be412582490bae015c1d2404b94b6004400582fd0492416c13b800d009615641f080290cce052402ac71d001d012e04380118016004419840498b1e0192017c5950c6e2342008c00d0cfe002c00884af0ada4844353401180160ccc006867f009246ac2b88feb040a06d41a4866921860bf400b858f0b4e468411f8053005e0044038404980160ccc8c6804b001a19fc13486a705a23b249088c571cda02dc06281fb00ba014c4458645029a012402a405d801a002c92b867f05020b9c093806b05f9012e0058331004f003433f800b064a0be417d804b046608dc25b83a8803b0e6c44a89fb0a0e2842006c00b001a407c013800b003a0924006824301f601741da80250609017602e85d680b30aac157809305e1009e17e805d00b2))) (q (q (ReplayFast.packedGroup 6 0xac016c11d05ee091c125868105720ea416280b10059004e02982ed06ca0594470889b114a239c00988e48057001400580110496091c340925522ca038401581a1020600c401780a080631a040f18225005f02e4132402d819a4832015c00d00310056008800b000a4594340801506661f2419883010502069c0f3830905720b1c06983f30082078c112800f004f03bc206401fa2ca1a0400f8aeb013603640f081a1020e0894334885501da03bc1fc8a58803f1a040d980d90122011c7cb83b700fe0c84100913480373ea460b81e2802b00140058011002a175a00cc0e101b2011c22c40158d02495412582470b1e11a406a83630cd100462eb81eb000b002c34080050646004419982f905f60ca4198831b036208c409381db219500460058005003200442ac843f000a0064008800b006e053c12d8323003600540b6824e8037002c00c8005002248cc0b18172802300640058005002a004400d865f0486092408c81da8037005400c800b000a006c12d801f07a20ba200fc0150036002c00c825b002209340c5401b80161a0400283230635004600a80190016001434080110cbe090c12582490256046400d8001003e029c1f5401f86260d8200dc00b0cbe046412482430d020c9c042801a8023002c002832308ea06dc00a8019003e39f400881271f2e0ec4032401f802a0064002800b0d0200440958127003a3ab40d580ad06de03da00ed2331f71006600580052026002c00286810032007400a8231000242f47ae80c7028e0c2442683ea803b00640058005064611d43408015048e42f41268f5d14ca031c0a386a7042a0bac2ba84b50cd100662eb800b0d0200141918011024e2ff48948015047e091c234805303910056005817300090046005865f0009003617581108013169c23840058012002c1988333000a1a0400680ff002a00441e28461026a0bdc0228019059e0c441c1801d036a2c8c2b6811e803b02dc17882b080330034004800b066603fc0028015078a04d40268045007e118417b8681064246341008b23095e15b42c6919f001e48442de840701660ac200ac33106661a048658321231a2c8c2b6919f05a2180c7c5856b0c8900360058009000a0ccc198868105fa08cc006832121960b3c2ac8011050a092417380290b822ffa006c33106661a048c68103095e15b48cf921104923ffc0418f8a8013007400580050012005400c8249001a0bdc340801f026a07048be856d00f9007e12d801e802b007400480050016005459185c1229d0056004801d001a39f409780db0029007e2ac8174801b002c004801d04b6001400682fb05fa0c4412484030ada096c2018039018215cc0db400d803e003400e8009000a002c0138b230ada0f7c188811e804f007c0068005004e002200fc00b00120014919816305f900360058009003a096c00290f7094e170417e813f001a092417d8311080603042b681b6803b002c00280090032007c12482430ab2007200fc019000a002400f802f163606cc217802f0372005200fc01900120f8c002400d80161a0412f84a71f7204cc006401980320024002800f0786453c00f800500120064013c00f078601f200fc00b000a002487b85990ab20f6200cc0050016002412f858d0d020bf41d5923e8013007c00490bd046200140058a65201e15b434080c3036e175c15c828d02a63dbc22f40098012007c00c834f071900662eb800b0012007c002868105fa00640188a65201e15b40154009803e432c002800b21ee08e413080b90596009c0048089031d0026005800521ee08e40048f970266412a004c00b000a43dc2c881750011009e0058681000a43dc11c845b05f9007e01680510bae007c01a8019004e00b400580050d0210bc09780430b56013c024804b055d013e52e804b813210cc17540438032010c0de804985924482021c01914ba0aac149809e806b010c016c01f000a002c340802d05ee0c7c0a982d3094e0ea2016c005085e175c013801f0056002c00f800503f243da015c12f00320a2400a4027803e175c002800b0d02016c018401d803a00a200fc5d700160bf400282b9003b1a04219400d809e413a004c005094e002c02490f6800b002c340800d000a0c0410c833316420c8412d8175063a0bdc01380ff0052013401f800f204a467c7f58e2308110016006800b0d02007c00e8005003e00340058681001200ac12e802d22de01640058681001a007c0028009005600b48b7804a805b0e542ca82bd230500ae004800b000a003400f80190d020c0c016802b055e026407e81348057002c340800d003e00640028303005a0bb402f400980160014006801f0d02009c0048b9b00a604f2004c59505be002409440278b1a0eac2d74005803e00340058681000a007617b8256800b003400f801900161a04002838d0bae0a442d5802d0cce03f40334005800a002c006801f00321a0400e8e7d04c2299405c80c3018e087c35380cd20da21342ba831d057a3ebc7758027033e01341f540278b56009c333853e804f00cc17680270882102424d4027852e114401a83970ba600ac5244005801a007c00c8027000a098423c80b9013d00160058027001a007c00c8681000a06f4016c28b00c60c82002c00b05f200341ca8681005a0ac415782c91fae461400280318b1e0eac054402d801a) (ReplayFast.packedGroup 5 0xdbc23883ea800f002c00291650d020bf41ab80070366036402380099f2e0c82003c0050016459400982fd05da00443408359246646441238079001200940838e7103c2486c4f28fbb0186008c129828518fe001c1b2826b149500268c8835922ca00bc10a80090a4a02b42234013802a007400580050026005400c81310022047409691c703b60944121825b04f22e6c0858007015e26fa00cc00b0022001434082fd02e2092419385950329005600a8011000a0064128800b0026471c2ac80d304b600b200cc00b0022004c00a91c70ab20bf41248243005212cc0a98054802b004c008800b000a1a0400c824b04860054128802b01a50056005800522ca009c00980190492092c0088681006a3e7c00780150036000435383eb081601740b7401b806201b400d8401081603bc047401585f6092412591650c82190c00a80b71e0e100200ac24b1f3e032490d808f020e3e5400a40358016004c1218249049600443408327005200ae07c800e804f004c00c82430492001409884e88033002c0098011000a459434082f9204e0bf408e812d04a20ed4238814309720824056836f003212548cd825d05be4484353805d05e20aaa00cc63722fe015c1f540138026006400ec00b16463ffc2b690fd201d0066002800b002604ec008800d003a006409682f702f10066005800522ca1a040098019003a004409d800d07a2497400780e1034a00f401584e7004e0892015c00b000a459400e801300221a0400c813b001a0f4492e800f0056072c0ed402b8d02190431b84270d4614f459083210002409200ec00b000a004c008813b05fa04b4128801d03b5003634092552466163400681f3003b0d341b581ca8033409c1ac82ee802700ac0098017801600440028681002e0474259801d05f9004e005801100561564002801300320944069825b005a096c2ac8681042a057451585ae8067170c055402da37e003a015c00500260044015811d025a09441da849f028612e4005868106de004405680050026047423883750216002c1768005002645940198b7b002218dc8bf843514a6014c19d8365068e0c346f6402b80160044002868105fa006400b801d020e01a200cc00500320bf200ac5c30811004e098902706b206cc00c4011801600148b286810022005400983330f920cc418081a7219608cc15c831b0612008417b818900520dbc00d83ea8027175c002801100164594016802b000a002c008824b0d02005411f9165006a00dc00d921b020e040c0d486690b4e08ac0eb8012806f030c85e8030806b08b401540318d020232015c02b0bad00be0dd921a80570044005800522ca)) (q (ReplayFast.packedGroup 4 0xb6c8e383eb00021a048b281e506660bf40ec8fd70561000e19981a7203e008407982df025202b42399055000604dc0d184dc800f0014009801100161a04003809b0012047409683b5001e0344030816b001a077c16482f10106115a007c11d0486034c18480ad128d003604d80d100c205ac0ef82c9230a44e452c8537035500260098005000e026c00591650d020bf482d8aeb03c2090c0fd8225017200ec0768b25020e43b400f8fd0800f00140058011000e156400b8009025a094406983b504b6003415c802c801b002c008825b22460dac4684009800e005c008800b0ab2001400991650d020bf415c8009095e3ffc2b682e301062f5c1f383071716089435380ef0065002634080d9005e011c0aa8008800f004c008800b000a45943408007001a0474096825103b60ed412d831b05ee448c1b5913b00ea0de2006c00b000a459417e8387001600148b280130d02001c17e801106ae09b400683d1001e005473e8f97014e409435380db0482025c5c583b9033a112a00ac00b000a459434083570641001e00280130022001c08e8131025a0ed40a18015045a093a00ac00b002200140038131023a04b41da8ead015a1a0412884710026459417c80151f523ebc075844a802b0014003811d025a04c4008800b076a1a0412884371d5a) (ReplayFast.packedGroup 1 0x161a0400291650022001c1998331034e000c0c48277058e0c9c1f0836f1ed6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29775 : (runProg 6 (evenMask 217) (s29775,get4 s29775 0) p29775).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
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
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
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
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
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
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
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
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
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
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6651 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h52 h64 h69 h84 h89 h90 h94 h95 h108 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u63 := (R u127 Z3211 127)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have good : Claims4 f s29775 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3879,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z742 71),(R (R Z5167 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1851,(R Z5833 u124 124),Z1851,Z1851⟩,⟨Z2757,(R Z7698 u95 95),Z2757,Z2757⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4754 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1067,(R Z5307 u120 120),Z1067,Z1067⟩,⟨Z2042,(R Z6865 u108 108),Z2042,Z2042⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u65 Z422 65),Z4923,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1341,(R Z5549 u124 124),Z1341,Z1341⟩,⟨Z2246,Z7076,Z2246,Z2246⟩,Z3458⟩,⟨⟨Z580,(R (R (R Z5089 u20 20) u84 84) u96 96),Z580,Z580⟩,⟨Z1734,(R Z5714 u120 120),Z1734,Z1734⟩,⟨(R Z2477 u64 64),(R Z7274 u108 108),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4131 u20 20) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z807 u96 96) u112 112),(R (R (R Z5187 u20 20) u84 84) u120 120),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨Z1905,(R (R Z5866 u120 120) u124 124),Z1905,Z1905⟩,⟨(R u62 Z2789 62),(R Z7729 u108 108),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4810 u120 120),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1102,Z5450,Z1102,Z1102⟩,⟨(R u57 Z2086 57),(R Z6897 u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u128 (R u127 Z3243 127) 128)⟩,⟨⟨(R u90 Z476 90),(R (R Z4988 u96 96) u120 120),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R Z1393 u89 89) u95 95),(R Z5598 u96 96),(R (R Z1393 u89 89) u95 95),(R (R Z1393 u89 89) u95 95)⟩,⟨Z2267,Z7152,Z2267,Z2267⟩,Z3522⟩,⟨⟨Z626,(R (R Z5109 u20 20) u84 84),Z626,Z626⟩,⟨Z1757,Z5743,Z1757,Z1757⟩,⟨Z2560,Z7377,Z2560,Z2560⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4354,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z887 u20 20),(R (R Z5245 u96 96) u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1951,Z6651,Z1951,Z1951⟩,⟨(R u127 Z2868 127),(R Z7819 u108 108),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4861 u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),Z5475,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2159,Z6941,Z2159,Z2159⟩,Z3357⟩,⟨⟨Z518,(R Z5018 u120 120),Z518,Z518⟩,⟨(R u62 Z1516 62),(R (R (R Z5635 u96 96) u112 112) u120 120),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u62 Z2351 62),Z7194,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3591⟩,⟨⟨Z654,(R (R Z5128 u20 20) u84 84),Z654,Z654⟩,⟨Z1797,(R Z5769 u112 112),Z1797,Z1797⟩,⟨Z2655,(R Z7455 u95 95),Z2655,Z2655⟩,Z3799⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4614 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z966 u84 84),(R Z5275 u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1993 7),Z6786,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u71 Z362 71),(R Z4896 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1202,(R Z5501 u124 124),Z1202,Z1202⟩,⟨Z2213,(R Z7027 u108 108),Z2213,Z2213⟩,Z3422⟩,⟨⟨Z546,(R (R Z5054 u120 120) u124 124),Z546,Z546⟩,⟨(R u1 Z1672 1),(R Z5673 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2422 u63 63),(R Z7244 u108 108),(R Z2422 u63 63),(R Z2422 u63 63)⟩,Z3635⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R (R Z5146 u20 20) u84 84) u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u52 Z1824 52),Z5802,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2674 52),(R Z7508 u108 108),(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3939,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z768,(R (R (R Z5172 u20 20) u84 84) u112 112),Z768,Z768⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R Z5840 u112 112) u120 120),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7706,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z268,(R (R Z4759 u20 20) u84 84),Z268,Z268⟩,⟨(R Z1074 u69 69),(R Z5428 u120 120),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2053,Z6885,Z2053,Z2053⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R Z436 u89 89),(R Z4935 u124 124),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1359,(R (R Z5569 u112 112) u120 120),Z1359,Z1359⟩,⟨Z2250,Z7113,Z2250,Z2250⟩,Z3472⟩,⟨⟨Z589,(R (R Z5094 u20 20) u84 84),Z589,Z589⟩,⟨Z1739,(R Z5725 u112 112),Z1739,Z1739⟩,⟨(R u57 Z2512 57),Z7286,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3708⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z4162 u20 20) u84 84) u112 112),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z811,Z5212,Z811,Z811⟩,⟨(R Z1922 u69 69),Z6041,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2826,(R Z7776 u95 95),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z306 7),(R Z4828 u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1123 u94 94),Z5456,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2115 121),Z6905,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3318⟩,⟨⟨Z481,(R Z4995 u112 112),Z481,Z481⟩,⟨Z1461,(R Z5608 u96 96),Z1461,Z1461⟩,⟨Z2313,(R Z7159 u108 108),Z2313,Z2313⟩,Z3530⟩,⟨⟨Z632,(R (R (R Z5113 u20 20) u84 84) u124 124),Z632,Z632⟩,⟨Z1761,(R Z5748 u124 124),Z1761,Z1761⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z7419 u108 108),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4458 u96 96) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 Z907 90),(R Z5255 u120 120),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z1972 u110 110),Z6724,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u52 Z2885 52),(R Z7829 u108 108),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4869 u112 112),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1158 71),(R Z5479 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R Z6978 u108 108),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,Z3375⟩,⟨⟨Z523,Z5030,Z523,Z523⟩,⟨Z1574,(R (R Z5640 u96 96) u120 120),Z1574,Z1574⟩,⟨(R u62 Z2360 62),(R Z7198 u108 108),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3606⟩,⟨⟨Z663,(R (R Z5132 u20 20) u84 84),Z663,Z663⟩,⟨Z1808,Z5774,Z1808,Z1808⟩,⟨Z2659,Z7463,Z2659,Z2659⟩,Z3805⟩⟩,⟨⟨⟨Z163,(R Z4683 u120 120),Z163,Z163⟩,⟨Z1023,Z5288,Z1023,Z1023⟩,⟨(R u71 Z2007 71),Z6811,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z366 71),(R (R Z4904 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1207 u20 20),(R Z5509 u96 96),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2232,(R Z7044 u95 95),Z2232,Z2232⟩,Z3428⟩,⟨⟨Z551,(R (R Z5061 u20 20) u84 84),Z551,Z551⟩,⟨(R u65 Z1695 65),(R (R Z5691 u112 112) u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2427 u63 63),(R Z7252 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3647⟩,⟨⟨(R u7 Z710 7),(R (R Z5151 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u52 Z1828 52),(R Z5809 u124 124),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2683 52),Z7636,(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4014,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z775,(R (R (R (R Z5176 u20 20) u84 84) u112 112) u124 124),Z775,Z775⟩,⟨Z1879,(R (R (R Z5850 u112 112) u120 120) u124 124),Z1879,Z1879⟩,⟨(R Z2771 u125 125),Z7713,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z288,(R (R Z4763 u20 20) u84 84),Z288,Z288⟩,⟨Z1079,(R Z5435 u96 96),Z1079,Z1079⟩,⟨Z2057,Z6889,Z2057,Z2057⟩,(R u62 Z3181 62)⟩,⟨⟨Z462,Z4969,Z462,Z462⟩,⟨Z1375,(R Z5575 u124 124),Z1375,Z1375⟩,⟨Z2255,Z7122,Z2255,Z2255⟩,Z3500⟩,⟨⟨(R Z596 u108 108),(R (R Z5098 u20 20) u84 84),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1744,(R Z5730 u124 124),Z1744,Z1744⟩,⟨(R u121 Z2541 121),Z7302,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4177 u20 20) u84 84) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z840 65),(R Z5222 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1927,(R Z6335 u108 108),Z1927,Z1927⟩,⟨(R Z2849 u63 63),(R Z7786 u95 95),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4836 u96 96) u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5464,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 Z2123 121),Z6910,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3335⟩,⟨⟨(R u90 Z485 90),(R Z5005 u112 112),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125),(R Z5613 u96 96),(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125),(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125)⟩,⟨Z2332,Z7177,Z2332,Z2332⟩,Z3546⟩,⟨⟨Z644,(R (R (R Z5118 u20 20) u84 84) u96 96),Z644,Z644⟩,⟨Z1787,Z5757,Z1787,Z1787⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7437,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3762⟩⟩,⟨⟨⟨Z88,Z4482,Z88,Z88⟩,⟨Z935,Z5260,Z935,Z935⟩,⟨(R (R Z1976 u110 110) u118 118),Z6753,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u52 Z2897 52),Z7847,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4880 u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1171 71),(R Z5485 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z6987,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,Z3384⟩,⟨⟨Z531,(R Z5037 u112 112),Z531,Z531⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R (R Z5650 u96 96) u120 120) u124 124),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u62 Z2367 62),Z7231,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3613⟩,⟨⟨Z677,(R (R (R Z5136 u20 20) u84 84) u124 124),Z677,Z677⟩,⟨Z1816,(R Z5783 u120 120),Z1816,Z1816⟩,⟨(R Z2663 u116 116),(R Z7470 u108 108),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3822⟩⟩,⟨⟨⟨Z185,Z4742,Z185,Z185⟩,⟨Z1049,(R (R Z5296 u112 112) u124 124),Z1049,Z1049⟩,⟨(R u71 Z2016 71),(R Z6841 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z370 71),(R (R Z4909 u20 20) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R Z5519 u96 96) u124 124),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R Z2237 u108 108),(R Z7049 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3443⟩,⟨⟨Z559,(R (R Z5065 u20 20) u84 84),Z559,Z559⟩,⟨(R u65 Z1703 65),(R Z5699 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u127 Z2444 127),(R Z7259 u95 95),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3663⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5155 u20 20) u84 84) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u52 Z1832 52),(R (R Z5820 u112 112) u120 120),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u52 (R Z2691 u20 20) 52),(R Z7655 u95 95),(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4042 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z783,(R (R (R Z5181 u20 20) u84 84) u124 124),Z783,Z783⟩,⟨Z1897,(R Z5857 u120 120),Z1897,Z1897⟩,⟨(R u62 Z2781 62),Z7722,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z292,(R Z4781 u120 120),Z292,Z292⟩,⟨Z1092,Z5443,Z1092,Z1092⟩,⟨(R (R Z2080 u112 112) u120 120),Z6893,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,(R u62 Z3192 62)⟩,⟨⟨(R u90 Z469 90),(R Z4981 u96 96),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R (R Z1388 u89 89) u95 95),(R Z5588 u96 96),(R (R Z1388 u89 89) u95 95),(R (R Z1388 u89 89) u95 95)⟩,⟨Z2259,(R Z7132 u28 28),Z2259,Z2259⟩,Z3506⟩,⟨⟨Z609,(R (R Z5103 u20 20) u84 84),Z609,Z609⟩,⟨Z1752,Z5738,Z1752,Z1752⟩,⟨(R u121 Z2548 121),Z7346,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4214,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z853 65),(R Z5233 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1945,(R (R Z6587 u95 95) u108 108),Z1945,Z1945⟩,⟨Z2863,(R (R Z7791 u95 95) u108 108),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z321 71),(R Z4847 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1137 7),(R Z5470 u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2131,Z6920,Z2131,Z2131⟩,Z3351⟩,⟨⟨Z503,Z5013,Z503,Z503⟩,⟨(R u62 Z1504 62),(R (R Z5622 u96 96) u120 120),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7190,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3551⟩,⟨⟨(R Z650 u69 69),(R (R (R Z5122 u20 20) u84 84) u96 96),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1791,Z5764,Z1791,Z1791⟩,⟨(R u52 Z2623 52),Z7443,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4522,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z943,Z5268,Z943,Z943⟩,⟨(R u7 Z1986 7),Z6772,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z342 7),(R (R Z4887 u112 112) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1184,(R Z5496 u120 120),Z1184,Z1184⟩,⟨Z2196,(R Z7004 u95 95),Z2196,Z2196⟩,Z3390⟩,⟨⟨Z541,(R Z5044 u120 120),Z541,Z541⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5665 u112 112),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2403,Z7240,Z2403,Z2403⟩,Z3618⟩,⟨⟨Z683,(R (R Z5142 u20 20) u84 84),Z683,Z683⟩,⟨Z1820,(R Z5794 u124 124),Z1820,Z1820⟩,⟨(R u52 Z2668 52),Z7478,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3827⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4748 u120 120),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1056,(R Z5301 u124 124),Z1056,Z1056⟩,⟨(R u71 Z2022 71),Z6856,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u1 Z392 1),(R (R Z4916 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R Z5539 u120 120),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨Z2241,(R Z7064 u108 108),Z2241,Z2241⟩,Z3449⟩,⟨⟨Z574,(R (R Z5069 u20 20) u84 84),Z574,Z574⟩,⟨Z1720,(R (R Z5705 u120 120) u124 124),Z1720,Z1720⟩,⟨Z2461,(R Z7264 u95 95),Z2461,Z2461⟩,Z3675⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5162 u20 20) u84 84) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u52 Z1837 52),(R Z5825 u120 120),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2740,(R Z7674 u108 108),Z2740,Z2740⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z746 71),(R (R Z5168 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1857,(R (R Z5835 u120 120) u124 124),Z1857,Z1857⟩,⟨Z2758,(R Z7700 u95 95),Z2758,Z2758⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4755 u20 20) u84 84) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1070 u69 69),(R Z5308 u124 124),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2044,Z6866,Z2044,Z2044⟩,(R u121 Z3058 121)⟩,⟨⟨(R u65 Z424 65),(R Z4924 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1352,(R Z5557 u124 124),Z1352,Z1352⟩,⟨Z2247,Z7077,Z2247,Z2247⟩,Z3469⟩,⟨⟨Z583,(R (R Z5091 u20 20) u84 84),Z583,Z583⟩,⟨Z1735,(R Z5715 u124 124),Z1735,Z1735⟩,⟨(R Z2478 u64 64),Z7275,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4138 u20 20) u84 84) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z808 u96 96) u112 112),(R (R (R Z5188 u20 20) u84 84) u124 124),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1914,(R (R Z5869 u120 120) u124 124),Z1914,Z1914⟩,⟨(R u62 Z2790 62),(R (R Z7734 u28 28) u95 95),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4811 u124 124),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1103,(R Z5451 u120 120),Z1103,Z1103⟩,⟨(R u57 Z2089 57),Z6898,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u128 (R u127 Z3245 127) 128)⟩,⟨⟨(R u90 Z478 90),(R (R Z4989 u96 96) u124 124),(R u90 Z478 90),(R u90 Z478 90)⟩,⟨(R u90 Z1423 90),(R Z5600 u96 96),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2295,Z7153,Z2295,Z2295⟩,Z3524⟩,⟨⟨Z628,(R (R Z5110 u20 20) u84 84),Z628,Z628⟩,⟨Z1758,(R Z5744 u120 120),Z1758,Z1758⟩,⟨(R u52 Z2576 52),(R Z7388 u108 108),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4411 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u90 Z895 90),Z5248,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1954,(R Z6675 u108 108),Z1954,Z1954⟩,⟨(R u127 Z2869 127),Z7822,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z330 71),Z4862,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),Z5476,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2161,(R Z6942 u108 108),Z2161,Z2161⟩,Z3359⟩,⟨⟨Z519,(R Z5019 u124 124),Z519,Z519⟩,⟨(R u62 Z1520 62),(R (R (R Z5636 u96 96) u112 112) u124 124),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2354 62),Z7195,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3594⟩,⟨⟨Z655,(R (R Z5129 u20 20) u84 84),Z655,Z655⟩,⟨Z1799,(R Z5770 u112 112),Z1799,Z1799⟩,⟨Z2656,(R Z7456 u95 95),Z2656,Z2656⟩,Z3800⟩⟩,⟨⟨⟨Z141,(R Z4642 u124 124),Z141,Z141⟩,⟨(R Z967 u84 84),Z5277,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1995 7),(R Z6789 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z363 71),(R Z4898 u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1203 u20 20),(R Z5503 u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2226,Z7030,Z2226,Z2226⟩,Z3424⟩,⟨⟨Z547,(R (R Z5058 u20 20) u84 84),Z547,Z547⟩,⟨(R u65 Z1689 65),(R Z5678 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2423,Z7245,Z2423,Z2423⟩,Z3642⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5148 u20 20) u84 84),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1825,Z5803,Z1825,Z1825⟩,⟨(R u52 Z2677 52),(R Z7518 u108 108),(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3974,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z770,(R (R (R Z5173 u20 20) u84 84) u112 112),Z770,Z770⟩,⟨(R (R Z1869 u108 108) u116 116),(R (R Z5841 u112 112) u124 124),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7707,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z269,(R (R Z4760 u20 20) u84 84),Z269,Z269⟩,⟨(R Z1075 u69 69),(R Z5431 u96 96),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z2054,Z6886,Z2054,Z2054⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z440,Z4954,Z440,Z440⟩,⟨Z1360,(R (R Z5570 u112 112) u124 124),Z1360,Z1360⟩,⟨Z2252,(R Z7114 u108 108),Z2252,Z2252⟩,Z3475⟩,⟨⟨Z593,(R (R (R Z5095 u20 20) u84 84) u112 112),Z593,Z593⟩,⟨Z1740,Z5727,Z1740,Z1740⟩,⟨(R u57 Z2518 57),(R Z7287 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3710⟩⟩,⟨⟨⟨Z35,(R (R Z4166 u20 20) u84 84),Z35,Z35⟩,⟨(R u1 Z814 1),Z5214,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1923 u69 69),Z6043,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2828,(R Z7777 u95 95),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z309 7),(R Z4829 u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5457 u112 112),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 Z2117 121),Z6906,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3322⟩,⟨⟨(R u90 Z482 90),Z5002,(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1469,(R Z5609 u96 96),Z1469,Z1469⟩,⟨Z2316,(R Z7163 u108 108),Z2316,Z2316⟩,Z3531⟩,⟨⟨Z635,(R (R (R Z5115 u20 20) u84 84) u96 96),Z635,Z635⟩,⟨Z1763,(R (R Z5750 u120 120) u124 124),Z1763,Z1763⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7423,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4459 u96 96) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u90 Z908 90),(R Z5256 u124 124),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1973 u118 118),(R Z6727 u108 108),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2888,Z7836,Z2888,Z2888⟩⟩,⟨⟨Z334,(R Z4873 u120 120),Z334,Z334⟩,⟨(R u71 Z1161 71),(R Z5481 u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z6983 u95 95),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3376⟩,⟨⟨Z525,(R Z5033 u120 120),Z525,Z525⟩,⟨(R Z1578 u63 63),(R (R Z5641 u96 96) u124 124),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u62 Z2362 62),Z7199,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3609⟩,⟨⟨Z664,(R (R Z5133 u20 20) u84 84),Z664,Z664⟩,⟨Z1813,(R Z5776 u120 120),Z1813,Z1813⟩,⟨(R Z2660 u116 116),(R Z7464 u108 108),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3806⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4733 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1032,(R Z5289 u120 120),Z1032,Z1032⟩,⟨(R u71 Z2010 71),(R Z6814 u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z367 71),(R (R Z4906 u20 20) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5511 u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2233,Z7045,Z2233,Z2233⟩,Z3430⟩,⟨⟨Z553,(R (R Z5062 u20 20) u84 84),Z553,Z553⟩,⟨(R u65 Z1698 65),Z5693,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2438,(R (R Z7253 u28 28) u108 108),Z2438,Z2438⟩,Z3649⟩,⟨⟨(R u7 Z713 7),(R (R Z5152 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1829,(R Z5812 u124 124),Z1829,Z1829⟩,⟨(R u52 Z2687 52),Z7637,(R u52 Z2687 52),(R u52 Z2687 52)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4018,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z777,(R (R Z5178 u20 20) u84 84),Z777,Z777⟩,⟨Z1885,Z5853,Z1885,Z1885⟩,⟨(R u62 Z2774 62),(R Z7714 u108 108),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z289,(R (R (R Z4765 u20 20) u84 84) u120 120),Z289,Z289⟩,⟨Z1082,(R (R Z5436 u96 96) u112 112),Z1082,Z1082⟩,⟨Z2069,Z6890,Z2069,Z2069⟩,(R u62 Z3182 62)⟩,⟨⟨(R Z464 u26 26),(R Z4976 u120 120),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1376,(R Z5581 u120 120),Z1376,Z1376⟩,⟨Z2256,Z7123,Z2256,Z2256⟩,Z3501⟩,⟨⟨(R Z597 u108 108),(R (R (R Z5099 u20 20) u84 84) u120 120),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1746,(R Z5732 u112 112),Z1746,Z1746⟩,⟨(R u121 Z2542 121),(R Z7303 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4178 u20 20) u84 84) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z843 65),Z5223,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1928,Z6345,Z1928,Z1928⟩,⟨(R Z2850 u63 63),(R (R Z7787 u95 95) u108 108),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z317 7),Z4839,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1129,Z5465,Z1129,Z1129⟩,⟨(R u121 Z2125 121),Z6912,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3337⟩,⟨⟨(R u90 Z486 90),Z5006,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125),(R (R Z5614 u96 96) u120 120),(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125),(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125)⟩,⟨Z2334,(R Z7179 u95 95),Z2334,Z2334⟩,Z3547⟩,⟨⟨(R Z646 u69 69),(R (R (R Z5119 u20 20) u84 84) u96 96),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1788,(R Z5758 u120 120),Z1788,Z1788⟩,⟨Z2613,Z7438,Z2613,Z2613⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4486 u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z938 u20 20),Z5264,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1977,(R Z6754 u28 28),Z1977,Z1977⟩,(R Z2902 u64 64)⟩,⟨⟨(R u7 Z339 7),(R Z4881 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),(R Z5486 u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2189,(R Z6988 u108 108),Z2189,Z2189⟩,Z3385⟩,⟨⟨Z535,(R (R Z5039 u112 112) u120 120),Z535,Z535⟩,⟨(R (R Z1629 u28 28) u64 64),Z5653,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u62 Z2368 62),(R Z7234 u108 108),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3614⟩,⟨⟨Z678,(R (R Z5138 u20 20) u84 84),Z678,Z678⟩,⟨Z1817,(R Z5784 u124 124),Z1817,Z1817⟩,⟨(R Z2664 u116 116),Z7473,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3823⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4745,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1051,Z5298,Z1051,Z1051⟩,⟨(R u71 Z2018 71),(R (R Z6844 u28 28) u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3021 57)⟩,⟨⟨Z386,(R (R Z4910 u20 20) u84 84),Z386,Z386⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),Z5522,(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R Z2238 u108 108),Z7050,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3445⟩,⟨⟨Z564,(R (R (R Z5066 u20 20) u84 84) u112 112),Z564,Z564⟩,⟨(R u65 Z1704 65),(R Z5700 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u127 Z2446 127),(R Z7260 u95 95),(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3668⟩,⟨⟨(R u7 Z720 7),(R (R Z5157 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u52 Z1834 52),(R (R Z5821 u112 112) u124 124),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2719,(R (R Z7656 u95 95) u108 108),Z2719,Z2719⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4050 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z785,(R (R Z5183 u20 20) u84 84),Z785,Z785⟩,⟨Z1899,(R Z5858 u124 124),Z1899,Z1899⟩,⟨(R u62 Z2783 62),(R Z7723 u108 108),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z293,(R Z4782 u124 124),Z293,Z293⟩,⟨Z1098,Z5444,Z1098,Z1098⟩,⟨(R (R Z2081 u112 112) u120 120),Z6894,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,(R u62 Z3193 62)⟩,⟨⟨Z470,(R (R Z4984 u96 96) u112 112),Z470,Z470⟩,⟨(R (R Z1389 u89 89) u95 95),(R Z5589 u96 96),(R (R Z1389 u89 89) u95 95),(R (R Z1389 u89 89) u95 95)⟩,⟨Z2260,(R Z7140 u95 95),Z2260,Z2260⟩,Z3517⟩,⟨⟨Z620,(R (R Z5105 u20 20) u84 84),Z620,Z620⟩,⟨Z1753,Z5739,Z1753,Z1753⟩,⟨(R u121 Z2550 121),Z7350,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4242 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z856 65),(R Z5235 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1948,(R Z6615 u108 108),Z1948,Z1948⟩,⟨Z2864,(R (R Z7793 u95 95) u108 108),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z322 71),(R Z4857 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),(R Z5471 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2145,Z6927,Z2145,Z2145⟩,Z3352⟩,⟨⟨Z514,(R Z5014 u112 112),Z514,Z514⟩,⟨(R u62 Z1509 62),(R (R Z5623 u96 96) u124 124),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7191,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3572⟩,⟨⟨(R Z651 u69 69),(R (R (R Z5123 u20 20) u84 84) u96 96),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1793,(R Z5765 u120 120),Z1793,Z1793⟩,⟨Z2632,(R Z7446 u28 28),Z2632,Z2632⟩,Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4562 u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z958,Z5269,Z958,Z958⟩,⟨(R u7 Z1987 7),(R Z6775 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2943 57)⟩,⟨⟨(R u7 Z343 7),Z4890,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1196,(R Z5497 u124 124),Z1196,Z1196⟩,⟨Z2198,(R (R Z7005 u95 95) u108 108),Z2198,Z2198⟩,Z3412⟩,⟨⟨Z543,(R Z5045 u124 124),Z543,Z543⟩,⟨Z1659,Z5668,Z1659,Z1659⟩,⟨Z2406,Z7241,Z2406,Z2406⟩,Z3619⟩,⟨⟨(R Z699 u94 94),(R (R Z5143 u20 20) u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u52 Z1821 52),(R Z5796 u112 112),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2669 52),(R Z7479 u108 108),(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3829⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4749 u124 124),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1058,Z5303,Z1058,Z1058⟩,⟨(R u71 Z2023 71),(R Z6859 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u1 Z398 1),(R (R Z4917 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R Z5544 u112 112),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨Z2243,Z7071,Z2243,Z2243⟩,Z3452⟩,⟨⟨Z575,(R (R (R Z5070 u20 20) u84 84) u120 120),Z575,Z575⟩,⟨Z1723,Z5709,Z1723,Z1723⟩,⟨Z2463,Z7265,Z2463,Z2463⟩,Z3677⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5163 u20 20) u84 84) u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u52 Z1838 52),(R Z5826 u124 124),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2741,(R Z7678 u108 108),Z2741,Z2741⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3895,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z749 71),(R (R (R Z5169 u20 20) u84 84) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z5838 u112 112),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2761,(R (R Z7701 u95 95) u108 108),Z2761,Z2761⟩⟩,⟨⟨Z247,(R (R Z4756 u20 20) u84 84),Z247,Z247⟩,⟨(R Z1072 u69 69),(R (R Z5310 u120 120) u124 124),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z2047,(R Z6874 u108 108),Z2047,Z2047⟩,(R u121 Z3059 121)⟩,⟨⟨(R u65 Z428 65),Z4925,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1353,Z5562,Z1353,Z1353⟩,⟨Z2248,(R Z7078 u108 108),Z2248,Z2248⟩,Z3470⟩,⟨⟨Z584,(R (R Z5092 u20 20) u84 84),Z584,Z584⟩,⟨Z1736,(R Z5722 u120 120),Z1736,Z1736⟩,⟨(R Z2480 u64 64),(R Z7279 u108 108),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4142 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z809 u96 96) u112 112),(R (R (R (R Z5190 u20 20) u84 84) u120 120) u124 124),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R Z1919 u69 69),Z6029,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u62 Z2792 62),(R (R (R Z7737 u28 28) u95 95) u108 108),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4824 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1108,(R Z5452 u124 124),Z1108,Z1108⟩,⟨(R u57 Z2095 57),Z6900,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u127 Z3254 127)⟩,⟨⟨Z479,Z4991,Z479,Z479⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R Z5605 u96 96) u120 120),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨Z2304,Z7157,Z2304,Z2304⟩,Z3527⟩,⟨⟨Z629,(R (R Z5111 u20 20) u84 84),Z629,Z629⟩,⟨Z1759,(R Z5745 u124 124),Z1759,Z1759⟩,⟨Z2585,(R Z7407 u108 108),Z2585,Z2585⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4430 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z897,(R Z5251 u112 112),Z897,Z897⟩,⟨Z1957,(R Z6699 u108 108),Z1957,Z1957⟩,⟨(R Z2874 u120 120),(R Z7823 u108 108),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4865 u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),Z5477,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2162,(R Z6955 u108 108),Z2162,Z2162⟩,Z3372⟩,⟨⟨Z520,(R Z5027 u124 124),Z520,Z520⟩,⟨Z1554,(R Z5638 u96 96),Z1554,Z1554⟩,⟨(R u62 Z2356 62),Z7196,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3595⟩,⟨⟨Z657,(R (R Z5130 u20 20) u84 84),Z657,Z657⟩,⟨Z1803,(R (R Z5771 u112 112) u120 120),Z1803,Z1803⟩,⟨Z2657,(R (R Z7457 u95 95) u108 108),Z2657,Z2657⟩,Z3801⟩⟩,⟨⟨⟨Z156,(R (R Z4666 u112 112) u124 124),Z156,Z156⟩,⟨(R Z968 u84 84),(R Z5282 u120 120),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1996 7),Z6799,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z364 71),(R Z4899 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1205 u20 20),(R Z5504 u124 124),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2228,Z7038,Z2228,Z2228⟩,Z3425⟩,⟨⟨Z548,(R (R Z5059 u20 20) u84 84),Z548,Z548⟩,⟨(R u65 Z1692 65),(R Z5689 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2424 u63 63),Z7247,(R Z2424 u63 63),(R Z2424 u63 63)⟩,Z3644⟩,⟨⟨Z705,(R (R Z5149 u20 20) u84 84),Z705,Z705⟩,⟨(R u52 Z1826 52),(R Z5804 u120 120),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u52 Z2678 52),(R Z7590 u28 28),(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3990,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z771,(R (R (R Z5174 u20 20) u84 84) u112 112),Z771,Z771⟩,⟨(R (R Z1870 u108 108) u116 116),(R (R Z5847 u112 112) u120 120),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7708 u108 108),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z270,(R (R (R Z4761 u20 20) u84 84) u112 112),Z270,Z270⟩,⟨Z1076,(R Z5433 u96 96),Z1076,Z1076⟩,⟨Z2055,Z6887,Z2055,Z2055⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z453,(R Z4963 u120 120),Z453,Z453⟩,⟨(R Z1364 u28 28),Z5572,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2253,(R Z7119 u95 95),Z2253,Z2253⟩,Z3489⟩,⟨⟨(R Z594 u108 108),(R (R Z5096 u20 20) u84 84),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1741,Z5728,Z1741,Z1741⟩,⟨(R u121 Z2535 121),(R Z7289 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4170 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z817 1),(R Z5219 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1924,(R Z6217 u108 108),Z1924,Z1924⟩,⟨(R Z2847 u63 63),(R Z7781 u95 95),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4834 u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5461 u120 120),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2119 121),(R Z6908 u95 95),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3326⟩,⟨⟨(R u90 Z483 90),Z5003,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1470,(R (R Z5610 u96 96) u112 112),Z1470,Z1470⟩,⟨Z2318,Z7166,Z2318,Z2318⟩,Z3534⟩,⟨⟨Z637,(R (R (R Z5116 u20 20) u84 84) u96 96),Z637,Z637⟩,⟨Z1764,(R Z5754 u112 112),Z1764,Z1764⟩,⟨(R (R Z2610 u116 116) u122 122),Z7429,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4470,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u90 Z910 90),Z5258,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6737,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u52 Z2890 52),(R Z7839 u108 108),(R u52 Z2890 52),(R u52 Z2890 52)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4874 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),Z5482,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2186 u108 108) u122 122),Z6985,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3378⟩,⟨⟨Z526,(R Z5034 u124 124),Z526,Z526⟩,⟨(R Z1579 u63 63),(R (R Z5647 u96 96) u120 120),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u62 Z2364 62),Z7201,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3610⟩,⟨⟨Z675,(R (R Z5134 u20 20) u84 84),Z675,Z675⟩,⟨Z1814,(R Z5777 u124 124),Z1814,Z1814⟩,⟨(R Z2661 u116 116),Z7468,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3818⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4739,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1044,(R Z5290 u124 124),Z1044,Z1044⟩,⟨(R u71 Z2012 71),(R Z6825 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z368 71),(R (R Z4907 u20 20) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R Z5515 u96 96),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨Z2235,Z7046,Z2235,Z2235⟩,Z3437⟩,⟨⟨Z555,(R (R Z5063 u20 20) u84 84),Z555,Z555⟩,⟨(R u65 Z1700 65),(R Z5695 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u127 Z2439 127),(R Z7257 u95 95),(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3651⟩,⟨⟨(R u7 Z714 7),(R (R Z5153 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u52 Z1830 52),(R (R Z5814 u120 120) u124 124),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 (R Z2689 u20 20) 52),(R Z7639 u108 108),(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4026,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z779,(R (R Z5179 u20 20) u84 84),Z779,Z779⟩,⟨Z1893,(R Z5854 u120 120),Z1893,Z1893⟩,⟨(R u62 Z2777 62),Z7717,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z290,(R (R (R Z4766 u20 20) u84 84) u124 124),Z290,Z290⟩,⟨Z1083,(R (R Z5440 u96 96) u120 120),Z1083,Z1083⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z6891 u28 28),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,(R u62 Z3183 62)⟩,⟨⟨(R Z466 u26 26),(R Z4977 u124 124),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1377,(R Z5582 u124 124),Z1377,Z1377⟩,⟨Z2257,(R Z7124 u108 108),Z2257,Z2257⟩,Z3503⟩,⟨⟨(R Z598 u108 108),(R (R (R Z5100 u20 20) u84 84) u124 124),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1749,(R (R Z5735 u112 112) u120 120),Z1749,Z1749⟩,⟨(R u121 Z2544 121),Z7332,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4179 u20 20) u84 84) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z847 65),Z5229,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1931,(R Z6493 u28 28),Z1931,Z1931⟩,⟨(R Z2851 u63 63),(R Z7788 u95 95),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z319 71),Z4840,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1132 7),(R Z5466 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),(R Z6913 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3339⟩,⟨⟨Z488,(R Z5009 u120 120),Z488,Z488⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R Z5615 u96 96) u124 124),(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨Z2336,Z7183,Z2336,Z2336⟩,Z3548⟩,⟨⟨(R Z647 u69 69),(R (R (R (R Z5120 u20 20) u84 84) u96 96) u112 112),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1789,(R Z5759 u124 124),Z1789,Z1789⟩,⟨(R u52 Z2619 52),Z7439,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4498,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z940 u20 20),(R Z5265 u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1981 7),Z6757,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2938 57)⟩,⟨⟨(R u7 Z340 7),(R Z4884 u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1177 u95 95),(R (R Z5491 u112 112) u120 120),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2193,Z6991,Z2193,Z2193⟩,Z3386⟩,⟨⟨Z538,(R (R Z5040 u112 112) u124 124),Z538,Z538⟩,⟨(R Z1630 u64 64),(R Z5656 u112 112),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2401,Z7237,Z2401,Z2401⟩,Z3615⟩,⟨⟨Z679,(R (R Z5140 u20 20) u84 84),Z679,Z679⟩,⟨Z1818,(R (R Z5786 u120 120) u124 124),Z1818,Z1818⟩,⟨Z2665,Z7474,Z2665,Z2665⟩,Z3824⟩⟩,⟨⟨⟨Z189,Z4746,Z189,Z189⟩,⟨Z1053,Z5299,Z1053,Z1053⟩,⟨(R u71 Z2019 71),(R Z6849 u95 95),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3022 57)⟩,⟨⟨Z387,(R (R (R Z4914 u20 20) u84 84) u112 112),Z387,Z387⟩,⟨(R u57 Z1248 57),(R Z5525 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2239 u108 108),Z7052,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3446⟩,⟨⟨(R Z569 u28 28),(R (R Z5067 u20 20) u84 84),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1706,(R Z5702 u120 120),Z1706,Z1706⟩,⟨(R Z2449 u112 112),(R (R Z7261 u95 95) u108 108),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3670⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5158 u20 20) u84 84) u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u52 Z1835 52),Z5823,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2731,Z7667,Z2731,Z2731⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4086,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z795,(R (R (R Z5184 u20 20) u84 84) u120 120),Z795,Z795⟩,⟨Z1902,(R (R Z5860 u120 120) u124 124),Z1902,Z1902⟩,⟨(R u62 Z2786 62),Z7724,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R Z294 u69 69),Z4803,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1100,Z5446,Z1100,Z1100⟩,⟨(R (R Z2082 u112 112) u120 120),Z6895,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨(R u90 Z472 90),(R Z4986 u96 96),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R Z1390 u89 89) u95 95),(R (R Z5591 u96 96) u112 112),(R (R Z1390 u89 89) u95 95),(R (R Z1390 u89 89) u95 95)⟩,⟨Z2261,(R (R Z7141 u95 95) u108 108),Z2261,Z2261⟩,Z3519⟩,⟨⟨Z621,(R (R Z5107 u20 20) u84 84),Z621,Z621⟩,⟨Z1754,(R Z5740 u120 120),Z1754,Z1754⟩,⟨(R u121 Z2551 121),(R Z7365 u95 95),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4246 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z859 u89 89),(R Z5241 u96 96),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1949,(R Z6639 u108 108),Z1949,Z1949⟩,⟨(R u127 Z2865 127),(R Z7799 u108 108),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z327 71),Z4859,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),Z5473,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2151,(R Z6928 u108 108),Z2151,Z2151⟩,Z3353⟩,⟨⟨Z515,Z5015,Z515,Z515⟩,⟨(R u62 Z1510 62),(R (R Z5629 u96 96) u120 120),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7192 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3579⟩,⟨⟨Z652,(R (R (R (R Z5124 u20 20) u84 84) u96 96) u120 120),Z652,Z652⟩,⟨Z1794,(R Z5766 u124 124),Z1794,Z1794⟩,⟨Z2651,(R (R Z7449 u28 28) u108 108),Z2651,Z2651⟩,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4578 u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z961,Z5273,Z961,Z961⟩,⟨(R u7 Z1990 7),Z6782,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2944 57)⟩,⟨⟨(R u7 Z344 7),(R Z4891 u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1197,Z5499,Z1197,Z1197⟩,⟨Z2207,Z7016,Z2207,Z2207⟩,Z3413⟩,⟨⟨Z544,(R Z5051 u120 120),Z544,Z544⟩,⟨(R u1 Z1663 1),(R Z5669 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2408,Z7242,Z2408,Z2408⟩,Z3620⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5144 u20 20) u84 84),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1822,(R (R Z5799 u112 112) u120 120),Z1822,Z1822⟩,⟨(R u52 Z2671 52),Z7482,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4751 u20 20) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1062,(R Z5304 u120 120),Z1062,Z1062⟩,⟨Z2030,Z6863,Z2030,Z2030⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4918 u20 20) u84 84) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z5545,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨Z2244,(R Z7073 u95 95),Z2244,Z2244⟩,Z3454⟩,⟨⟨Z577,(R (R (R Z5071 u20 20) u84 84) u124 124),Z577,Z577⟩,⟨Z1729,(R Z5710 u112 112),Z1729,Z1729⟩,⟨Z2472,(R Z7268 u108 108),Z2472,Z2472⟩,Z3689⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5165 u20 20) u84 84) u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1845,(R Z5830 u124 124),Z1845,Z1845⟩,⟨Z2743,Z7681,Z2743,Z2743⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3903 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z758,(R (R (R Z5170 u20 20) u84 84) u124 124),Z758,Z758⟩,⟨(R Z1867 u116 116),(R Z5839 u112 112),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2764,Z7705,Z2764,Z2764⟩⟩,⟨⟨Z267,(R (R Z4758 u20 20) u84 84),Z267,Z267⟩,⟨(R Z1073 u69 69),Z5427,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z2052,Z6884,Z2052,Z2052⟩,(R u121 Z3060 121)⟩,⟨⟨(R u65 Z431 65),(R Z4934 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1358,(R Z5564 u124 124),Z1358,Z1358⟩,⟨Z2249,Z7107,Z2249,Z2249⟩,Z3471⟩,⟨⟨Z586,(R (R Z5093 u20 20) u84 84),Z586,Z586⟩,⟨Z1738,(R Z5723 u124 124),Z1738,Z1738⟩,⟨Z2507,(R Z7283 u108 108),Z2507,Z2507⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4150 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z810 u96 96) u112 112),Z5210,(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨(R Z1920 u69 69),Z6031,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2825,(R Z7771 u95 95),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z305 7),(R Z4826 u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1114,Z5454,Z1114,Z1114⟩,⟨(R u121 Z2112 121),Z6902,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩,⟨⟨(R u90 Z480 90),Z4992,(R u90 Z480 90),(R u90 Z480 90)⟩,⟨Z1447,(R (R Z5606 u96 96) u124 124),Z1447,Z1447⟩,⟨Z2310,Z7158,Z2310,Z2310⟩,Z3528⟩,⟨⟨Z631,(R (R (R Z5112 u20 20) u84 84) u120 120),Z631,Z631⟩,⟨Z1760,(R Z5747 u120 120),Z1760,Z1760⟩,⟨Z2596,(R Z7413 u28 28),Z2596,Z2596⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4457 u96 96) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u90 Z899 90),Z5254,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6713,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u52 Z2884 52),Z7826,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4866 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),(R Z5478 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2171,Z6971,Z2171,Z2171⟩,Z3373⟩,⟨⟨Z522,(R Z5029 u112 112),Z522,Z522⟩,⟨Z1556,(R Z5639 u96 96),Z1556,Z1556⟩,⟨(R u62 Z2358 62),Z7197,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3596⟩,⟨⟨Z658,(R (R (R Z5131 u20 20) u84 84) u112 112),Z658,Z658⟩,⟨Z1805,(R (R Z5772 u112 112) u124 124),Z1805,Z1805⟩,⟨Z2658,(R Z7458 u95 95),Z2658,Z2658⟩,Z3803⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4681 u120 120),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z969,(R Z5283 u124 124),Z969,Z969⟩,⟨(R u7 Z1997 7),(R Z6802 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z365 71),(R (R Z4901 u120 120) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1206,(R (R Z5506 u120 120) u124 124),Z1206,Z1206⟩,⟨Z2230,Z7042,Z2230,Z2230⟩,Z3427⟩,⟨⟨Z550,(R (R (R Z5060 u20 20) u84 84) u96 96),Z550,Z550⟩,⟨(R u65 Z1694 65),(R (R Z5690 u112 112) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2426 u63 63),(R (R Z7248 u28 28) u95 95),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3645⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5150 u20 20) u84 84) u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1827,(R Z5805 u124 124),Z1827,Z1827⟩,⟨(R u52 Z2680 52),(R (R Z7593 u28 28) u108 108),(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4010,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z774,(R (R (R (R Z5175 u20 20) u84 84) u112 112) u120 120),Z774,Z774⟩,⟨Z1871,(R (R Z5848 u112 112) u124 124),Z1871,Z1871⟩,⟨(R (R Z2770 u118 118) u125 125),Z7712,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z287,(R (R Z4762 u20 20) u84 84),Z287,Z287⟩,⟨Z1077,(R Z5434 u96 96),Z1077,Z1077⟩,⟨Z2056,Z6888,Z2056,Z2056⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R Z461 u26 26),(R Z4966 u96 96),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R Z1365 u28 28),(R Z5574 u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2254,Z7121,Z2254,Z2254⟩,Z3498⟩,⟨⟨(R Z595 u108 108),(R (R Z5097 u20 20) u84 84),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1743,(R Z5729 u120 120),Z1743,Z1743⟩,⟨(R u121 Z2538 121),(R Z7298 u95 95),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4171 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z823 1),(R Z5220 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1925,(R Z6219 u108 108),Z1925,Z1925⟩,⟨Z2848,(R (R Z7783 u95 95) u108 108),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4835 u96 96) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5462 u124 124),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 Z2121 121),Z6909,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3328⟩,⟨⟨Z484,Z5004,Z484,Z484⟩,⟨Z1472,(R Z5611 u96 96),Z1472,Z1472⟩,⟨Z2320,Z7173,Z2320,Z2320⟩,Z3545⟩,⟨⟨Z641,(R (R (R Z5117 u20 20) u84 84) u96 96),Z641,Z641⟩,⟨Z1765,Z5755,Z1765,Z1765⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7430 u108 108),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4478,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z913 u84 84),Z5259,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6744 u108 108),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u52 Z2891 52),(R Z7845 u108 108),(R u52 Z2891 52),(R u52 Z2891 52)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4876 u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),Z5484,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6986,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3382⟩,⟨⟨Z529,(R Z5036 u112 112),Z529,Z529⟩,⟨Z1614,(R (R Z5648 u96 96) u124 124),Z1614,Z1614⟩,⟨(R u62 Z2365 62),(R Z7229 u95 95),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3611⟩,⟨⟨Z676,(R (R (R Z5135 u20 20) u84 84) u120 120),Z676,Z676⟩,⟨Z1815,(R Z5780 u120 120),Z1815,Z1815⟩,⟨(R Z2662 u116 116),Z7469,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3821⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4741,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1046,(R (R Z5295 u112 112) u120 120),Z1046,Z1046⟩,⟨(R u71 Z2013 71),Z6832,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4908 u20 20) u84 84) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5518 u96 96) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2236 u108 108),Z7048,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3441⟩,⟨⟨Z557,(R (R Z5064 u20 20) u84 84),Z557,Z557⟩,⟨(R u65 Z1701 65),(R Z5696 u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2440,(R Z7258 u95 95),Z2440,Z2440⟩,Z3661⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5154 u20 20) u84 84) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1831,(R Z5819 u112 112),Z1831,Z1831⟩,⟨(R u52 (R Z2690 u20 20) 52),(R Z7653 u95 95),(R u52 (R Z2690 u20 20) 52),(R u52 (R Z2690 u20 20) 52)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4038 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z780,(R (R (R Z5180 u20 20) u84 84) u120 120),Z780,Z780⟩,⟨Z1894,(R Z5855 u124 124),Z1894,Z1894⟩,⟨(R u62 Z2780 62),(R Z7719 u108 108),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z291,Z4774,Z291,Z291⟩,⟨Z1088,(R (R Z5441 u96 96) u124 124),Z1088,Z1088⟩,⟨(R Z2078 u112 112),(R Z6892 u95 95),(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u62 Z3191 62)⟩,⟨⟨Z467,(R Z4979 u96 96),Z467,Z467⟩,⟨Z1387,(R (R Z5584 u120 120) u124 124),Z1387,Z1387⟩,⟨Z2258,Z7127,Z2258,Z2258⟩,Z3505⟩,⟨⟨Z599,(R (R (R Z5102 u20 20) u84 84) u96 96),Z599,Z599⟩,⟨Z1750,(R (R Z5736 u112 112) u124 124),Z1750,Z1750⟩,⟨(R u121 Z2547 121),(R Z7339 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4182 u20 20) u84 84) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z849 65),(R Z5232 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1937,(R Z6497 u95 95),Z1937,Z1937⟩,⟨(R u127 Z2862 127),(R Z7790 u95 95),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4842 u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),Z5469,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),Z6916,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3341⟩,⟨⟨Z493,(R Z5010 u124 124),Z493,Z493⟩,⟨(R (R (R Z1499 u89 89) u95 95) u125 125),(R Z5617 u96 96),(R (R (R Z1499 u89 89) u95 95) u125 125),(R (R (R Z1499 u89 89) u95 95) u125 125)⟩,⟨Z2339,(R Z7184 u108 108),Z2339,Z2339⟩,Z3550⟩,⟨⟨(R Z649 u69 69),(R (R (R Z5121 u20 20) u84 84) u96 96),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1790,(R Z5761 u112 112),Z1790,Z1790⟩,⟨(R u52 Z2620 52),(R Z7440 u108 108),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4506 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z942 u20 20),(R Z5266 u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1984 7),(R Z6760 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z341 7),(R (R Z4886 u112 112) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1182,(R (R Z5492 u112 112) u124 124),Z1182,Z1182⟩,⟨Z2194,(R Z7002 u95 95),Z2194,Z2194⟩,Z3388⟩,⟨⟨Z540,Z5042,Z540,Z540⟩,⟨(R (R Z1631 u28 28) u64 64),Z5663,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2402,(R Z7239 u95 95),Z2402,Z2402⟩,Z3616⟩,⟨⟨Z680,(R (R (R Z5141 u20 20) u84 84) u112 112),Z680,Z680⟩,⟨Z1819,(R Z5789 u112 112),Z1819,Z1819⟩,⟨(R u52 Z2667 52),(R Z7475 u108 108),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3825⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4747,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1054,(R Z5300 u120 120),Z1054,Z1054⟩,⟨(R u71 Z2021 71),(R (R Z6852 u95 95) u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u1 Z389 1),(R (R Z4915 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u90 Z1328 90),(R Z5530 u124 124),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2240 u108 108),Z7063,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3447⟩,⟨⟨(R Z571 u28 28),(R (R Z5068 u20 20) u84 84),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1712,(R Z5703 u124 124),Z1712,Z1712⟩,⟨Z2459,(R Z7262 u95 95),Z2459,Z2459⟩,Z3672⟩,⟨⟨(R u7 Z723 7),(R (R Z5159 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1836,Z5824,Z1836,Z1836⟩,⟨Z2735,(R Z7669 u108 108),Z2735,Z2735⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4130 u20 20) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z805 u96 96),(R (R (R Z5185 u20 20) u84 84) u124 124),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1903,(R Z5863 u120 120),Z1903,Z1903⟩,⟨(R u62 Z2787 62),Z7726,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R Z295 u69 69),(R Z4806 u112 112),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1101,(R Z5447 u112 112),Z1101,Z1101⟩,⟨Z2083,Z6896,Z2083,Z2083⟩,(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨Z473,(R Z4987 u96 96),Z473,Z473⟩,⟨(R Z1391 u89 89),(R (R Z5596 u96 96) u124 124),(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2262,Z7147,Z2262,Z2262⟩,Z3521⟩,⟨⟨Z625,(R (R (R Z5108 u20 20) u84 84) u112 112),Z625,Z625⟩,⟨Z1755,(R Z5741 u124 124),Z1755,Z1755⟩,⟨Z2556,(R (R Z7366 u95 95) u108 108),Z2556,Z2556⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4334,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z864,(R (R Z5244 u96 96) u120 120),Z864,Z864⟩,⟨Z1950,Z6649,Z1950,Z1950⟩,⟨(R u127 Z2866 127),Z7802,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z328 71),Z4860,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),(R Z5474 u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2157,Z6939,Z2157,Z2157⟩,Z3355⟩,⟨⟨Z517,Z5016,Z517,Z517⟩,⟨(R u62 Z1515 62),(R (R Z5630 u96 96) u124 124),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7193 u95 95),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3589⟩,⟨⟨Z653,(R (R (R (R Z5125 u20 20) u84 84) u96 96) u124 124),Z653,Z653⟩,⟨Z1796,(R Z5768 u112 112),Z1796,Z1796⟩,⟨Z2652,(R Z7454 u95 95),Z2652,Z2652⟩,Z3795⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4582 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z964 u84 84),(R Z5274 u120 120),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1992 7),(R Z6783 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z361 71),(R Z4892 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1198,(R Z5500 u120 120),Z1198,Z1198⟩,⟨Z2212,Z7021,Z2212,Z2212⟩,Z3415⟩,⟨⟨Z545,(R Z5052 u124 124),Z545,Z545⟩,⟨(R u1 Z1666 1),(R Z5670 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2412,Z7243,Z2412,Z2412⟩,Z3633⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R (R Z5145 u20 20) u84 84) u120 120),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1823,(R (R Z5800 u112 112) u124 124),Z1823,Z1823⟩,⟨(R u52 Z2672 52),(R Z7485 u108 108),(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4753 u20 20) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1064,(R Z5305 u124 124),Z1064,Z1064⟩,⟨Z2041,Z6864,Z2041,Z2041⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4919 u20 20) u84 84) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5548 u120 120),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2245,Z7075,Z2245,Z2245⟩,Z3456⟩,⟨⟨Z578,(R (R Z5088 u20 20) u84 84),Z578,Z578⟩,⟨Z1732,Z5713,Z1732,Z1732⟩,⟨(R Z2475 u64 64),Z7271,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3690⟩,⟨⟨(R u71 Z740 71),(R (R Z5166 u20 20) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1848,(R Z5832 u120 120),Z1848,Z1848⟩,⟨Z2744,(R Z7684 u108 108),Z2744,Z2744⟩,Z3878⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29775 ok29775)
