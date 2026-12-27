import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s15729 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9127763976) (lf 90117) (lf 90117)) (lf 29140078338083) (lf 6376005711) (lf 3473729)) (node (node (lf 80999653353768227677749252) (lf 5682272791614206427148) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 3288719399) (lf 1826911) (lf 1008889888475185176)) (node (node (lf 46732801187861) (lf 828750302432985110) (lf 46732801187861) (lf 46732801187861)) (lf 12416639129) (lf 1144045712696787118) (lf 918817894384107544)) (node (node (lf 88521223397525) (lf 122056528871456) (lf 88521223397525) (lf 88521223397525)) (lf 12953460897) (lf 3195149) (lf 1144014369366933558))) (node (node (node (lf 1335443) (lf 855780694075883568) (lf 1335443) (lf 1335443)) (lf 10847144907794593103878) (lf 16040845519) (lf 3342687)) (node (node (lf 1695883) (lf 87970325725196) (lf 1695883) (lf 1695883)) (lf 62126769446957) (lf 1144036915530023070) (lf 864790093561856052)) (node (node (lf 7822230220957885309060) (lf 104463671476246) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1532085) (lf 1859795) (lf 918820093944234012)) (node (node (lf 4228112407) (lf 7674737338654227218470) (lf 4228112407) (lf 4228112407)) (lf 46734412161093) (lf 3326231) (lf 1008911877701107776))) (node (node (node (lf 11074117765) (lf 6493929528659879837704) (lf 11074117765) (lf 11074117765)) (lf 828759099600830600) (lf 6107603027) (lf 3457393)) (node (node (lf 5436088337) (lf 111060070252556) (lf 5436088337) (lf 5436088337)) (lf 12148170899) (lf 15772442787) (lf 12886007872)) (node (node (lf 18143619768329) (lf 91269800181786) (lf 18143619768329) (lf 18143619768329)) (lf 69823350956087) (lf 206716307161204) (lf 981879284820557868)) (node (node (lf 53330676293661) (lf 108863462883376) (lf 53330676293661) (lf 53330676293661)) (lf 40136939708425) (lf 3162407) (lf 8053981256))) (node (node (node (lf 9740205138888510980100) (lf 7305703361494888349704) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1417261) (lf 14295908500) (lf 3473789)) (node (node (lf 10403094675) (lf 87970862596116) (lf 10403094675) (lf 10403094675)) (lf 11437512784544503578646) (lf 130857656139946) (lf 1138808)) (node (node (lf 85232590831888008332066826) (lf 6494019613846566944800) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 9371810785588751548574) (lf 3162371) (lf 12080578612)) (node (node (lf 7084274890716363292816) (lf 7674737351848366751806) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 8634058124478226456714) (lf 3506485) (lf 15033368672)))) (node (node (node (node (lf 286739) (lf 9396199436) (lf 286739) (lf 286739)) (lf 1315079680977813508) (lf 6375989319) (lf 3162439)) (node (node (lf 7526974222789667537028) (lf 7305586270103599759372) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 7449468967) (lf 12913288357932668928030) (lf 1008892087498440732)) (node (node (lf 117108257235091) (lf 6493992586751244533782) (lf 117108257235091) (lf 117108257235091)) (lf 1531963) (lf 202317723713584) (lf 1008889886931681304)) (node (node (lf 88521223348365) (lf 891813892295540772) (lf 88521223348365) (lf 88521223348365)) (lf 5033746499) (lf 3162383) (lf 954865383637680186))) (node (node (node (lf 872488965) (lf 13959602256) (lf 872488965) (lf 872488965)) (lf 819750800901554310) (lf 62127843418185) (lf 3514795)) (node (node (lf 1433759) (lf 91268860657676) (lf 1433759) (lf 1433759)) (lf 12953460911) (lf 193520556703776) (lf 12214951990)) (node (node (lf 10256632915856673923078) (lf 8191246163922941165590) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 1581229) (lf 991349) (lf 85769960865820)) (node (node (lf 10805829783) (lf 96768432144426) (lf 10805829783) (lf 10805829783)) (lf 14295867589) (lf 3277083) (lf 1144019866925072448))) (node (node (node (lf 13221798021) (lf 84671522357256) (lf 13221798021) (lf 13221798021)) (lf 58827831894059) (lf 14295916739) (lf 3375481)) (node (node (lf 11879456909) (lf 6493929535256949604372) (lf 11879456909) (lf 11879456909)) (lf 1387172460461703204) (lf 15168209060) (lf 105562445381696)) (node (node (lf 88520954929289) (lf 12349292570) (lf 88520954929289) (lf 88520954929289)) (lf 96114251522628260181950494) (lf 2089087) (lf 1144008871808794668)) (node (node (lf 87046201075363972919787536) (lf 891817192172601406) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 1663051) (lf 3309863) (lf 1008918474770874444))) (node (node (node (lf 106507) (lf 1071957875511640072) (lf 106507) (lf 106507)) (lf 26941055082509) (lf 1794139) (lf 3383707)) (node (node (lf 12013723795) (lf 828755799856988180) (lf 12013723795) (lf 12013723795)) (lf 105015642742935) (lf 62129856929895) (lf 9329115238)) (node (node (lf 8043492070650799079562) (lf 96767761055776) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1581121) (lf 3318163) (lf 7822257256844736544822)) (node (node (lf 8265006124671624741008) (lf 130854635290686) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1495239061920104516) (lf 3359035) (lf 17046683768)))) (node (node (node (node (lf 1204357) (lf 765696606900404250) (lf 1204357) (lf 1204357)) (lf 12148056227) (lf 14027448519) (lf 3457357)) (node (node (lf 81605370723245044590002182) (lf 828747003226963980) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 16040468655) (lf 140202833862863) (lf 819749699241558060)) (node (node (lf 117108257235077) (lf 6494019608349008805910) (lf 117108257235077) (lf 117108257235077)) (lf 1414162721943142426) (lf 974899) (lf 83570937692184)) (node (node (lf 720662262378037388) (lf 122056797306916) (lf 720662262378037388) (lf 720662262378037388)) (lf 15235326147) (lf 3293455) (lf 1053944575440011322))) (node (node (node (lf 1409392645) (lf 6272523563778688778248) (lf 1409392645) (lf 1409392645)) (lf 1368201) (lf 123709085573325) (lf 3391851)) (node (node (lf 1140957193) (lf 7305703363693911605260) (lf 1140957193) (lf 1140957193)) (lf 1466419) (lf 123709957996704) (lf 100064887242806)) (node (node (lf 6715326495144419672198) (lf 6125039693076896153626) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1417373) (lf 8121147495) (lf 810742498980167724)) (node (node (lf 12819095707) (lf 107763548586026) (lf 12819095707) (lf 12819095707)) (lf 954875284410613892) (lf 3490077) (lf 15033172040))) (node (node (node (lf 188423) (lf 6493992579054663139336) (lf 188423) (lf 188423)) (lf 129204227498147) (lf 981901281160872082) (lf 3506553)) (node (node (lf 11879587985) (lf 6272586620770541846548) (lf 11879587985) (lf 11879587985)) (lf 12416622771) (lf 61030076604459) (lf 14228185172)) (node (node (lf 720660063086346376) (lf 7674737332057157451802) (lf 720660063086346376) (lf 720660063086346376)) (lf 140200686117039) (lf 140204310388959) (lf 864790092555223092)) (node (node (lf 123708011454623) (lf 13289062470) (lf 123708011454623) (lf 123708011454623)) (lf 129206509478091) (lf 3457325) (lf 1144026463994839116))) (node (node (node (lf 1155211) (lf 111059801817096) (lf 1155211) (lf 1155211)) (lf 11879686315) (lf 1558295504352788506) (lf 83571943604235)) (node (node (lf 7748434236364146507923) (lf 107762072190996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 9076653869361651925158) (lf 62129856897071) (lf 702645112806801432)) (node (node (lf 1286173) (lf 7305766425083811184672) (lf 1286173) (lf 1286173)) (lf 175926222913568) (lf 3547567) (lf 918834387595395126)) (node (node (lf 2885984291) (lf 111063962566726) (lf 2885984291) (lf 2885984291)) (lf 112713566560397) (lf 3506491) (lf 123153356292192)))) (node (node (node (node (lf 1335431) (lf 11006812196) (lf 1335431) (lf 1335431)) (lf 1351813) (lf 14966972619) (lf 3359067)) (node (node (lf 1433745) (lf 6272613637970259607564) (lf 1433745) (lf 1433745)) (lf 16040452263) (lf 1008928926708908190) (lf 1008900883591462956)) (node (node (lf 7822122132367603810436) (lf 96767089967126) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 105015911276715) (lf 13651122103079349665842) (lf 819740902141902876)) (node (node (lf 6375612447) (lf 12349390886) (lf 6375612447) (lf 6375612447)) (lf 14161633475) (lf 3211543) (lf 116561118134336))) (node (node (node (lf 9463472261) (lf 76974940848136) (lf 9463472261) (lf 9463472261)) (lf 1351817) (lf 114912791199888) (lf 3285391)) (node (node (lf 2214731785) (lf 1071957875780075532) (lf 2214731785) (lf 2214731785)) (lf 3959873587) (lf 1925347) (lf 1008908580172857402)) (node (node (lf 819742003734659206) (lf 7305631313796454940698) (lf 819742003734659206) (lf 819742003734659206)) (lf 35738356244527) (lf 7986798647) (lf 94566053642284)) (node (node (lf 14966841503) (lf 12349472816) (lf 14966841503) (lf 14966841503)) (lf 13356253318) (lf 3244321) (lf 123153356161096))) (node (node (node (lf 1237127) (lf 91268592222216) (lf 1237127) (lf 1237127)) (lf 6862972516324592599178) (lf 12544308434414017740820) (lf 3375485)) (node (node (lf 1543675923) (lf 6493974571253223391252) (lf 1543675923) (lf 1543675923)) (lf 1499191) (lf 1630361895557480490) (lf 1106032)) (node (node (lf 828750302635262088) (lf 7305649331493499338784) (lf 828750302635262088) (lf 828750302635262088)) (lf 140200551833775) (lf 140204243271870) (lf 123157382692916)) (node (node (lf 123708011454621) (lf 999913478834339920) (lf 123708011454621) (lf 123708011454621)) (lf 129207314800843) (lf 3375413) (lf 116556286443604))) (node (node (node (lf 1155085) (lf 6272559594774731063308) (lf 1155085) (lf 1155085)) (lf 11879686285) (lf 122060489244874) (lf 1105931)) (node (node (lf 29139004497941) (lf 5903651740395191353366) (lf 29139004497941) (lf 29139004497941)) (lf 12416639157) (lf 140203773485231) (lf 837753101628162072)) (node (node (lf 18143888187405) (lf 7453376406470775062560) (lf 18143888187405) (lf 18143888187405)) (lf 106115691389089) (lf 3227913) (lf 981884782378696758)) (node (node (lf 12013887651) (lf 122059750096976) (lf 12013887651) (lf 12013887651)) (lf 112713499443340) (lf 3350935) (lf 128650914431082))))) (node (node (node (node (node (lf 155653) (lf 720652914045222924) (lf 155653) (lf 155653)) (lf 29140078338053) (lf 7449747535) (lf 3506497)) (node (node (lf 81000833945388945089052676) (lf 6051207673089068548108) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 3154468903) (lf 69825498701915) (lf 83572212826136)) (node (node (lf 83417800140907063963435012) (lf 7305631311597431685142) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12416622745) (lf 139654017433774) (lf 918817894920978456)) (node (node (lf 10805813403) (lf 91270471270436) (lf 10805813403) (lf 10805813403)) (lf 106115288670369) (lf 3244301) (lf 864793391090106426))) (node (node (node (lf 1597587) (lf 11812118576) (lf 1597587) (lf 1597587)) (lf 11745419427) (lf 1712209) (lf 3408225)) (node (node (lf 1302663) (lf 90169349013516) (lf 1302663) (lf 1302663)) (lf 62125695672337) (lf 1843297) (lf 12080701492)) (node (node (lf 30238650343447) (lf 107762206408726) (lf 30238650343447) (lf 30238650343447)) (lf 1532077) (lf 1859763) (lf 954848890963263516)) (node (node (lf 6375596055) (lf 108862791794726) (lf 6375596055) (lf 6375596055)) (lf 117111747289283) (lf 3162395) (lf 105561170165824))) (node (node (node (lf 13221601413) (lf 82472499068936) (lf 13221601413) (lf 13221601413)) (lf 1400875) (lf 6107586627) (lf 3482023)) (node (node (lf 5436219409) (lf 114358605185036) (lf 5436219409) (lf 5436219409)) (lf 12282388643) (lf 1859781) (lf 1008911878707740736)) (node (node (lf 18143619751945) (lf 7305676349792728727578) (lf 18143619751945) (lf 18143619751945)) (lf 69823350956079) (lf 206716307161204) (lf 1008900882584829996)) (node (node (lf 53330676293657) (lf 114361021104176) (lf 53330676293657) (lf 53330676293657)) (lf 44535120453641) (lf 3211559) (lf 954875279242330188))) (node (node (node (lf 10268778629) (lf 7453277314084833198088) (lf 10268778629) (lf 10268778629)) (lf 26941055131685) (lf 117112082825364) (lf 3506557)) (node (node (lf 12013707411) (lf 828752501322055700) (lf 12013707411) (lf 12013707411)) (lf 105015777091735) (lf 130857655943338) (lf 119856096542810)) (node (node (lf 120409073901723) (lf 7305676353091263610912) (lf 120409073901723) (lf 120409073901723)) (lf 9371810785588751483038) (lf 3187075) (lf 1053941276905127988)) (node (node (lf 8264866511433774596240) (lf 108864402407486) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 8634058123378647646346) (lf 3522869) (lf 983142)))) (node (node (node (node (lf 548899) (lf 792714906129793044) (lf 548899) (lf 548899)) (lf 12148056227) (lf 7449731143) (lf 3293511)) (node (node (lf 7527046280383705464964) (lf 82472767504396) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 7449600047) (lf 123710025195727) (lf 85769960259591)) (node (node (lf 117110136283283) (lf 7305649325995941199894) (lf 117110136283283) (lf 117110136283283)) (lf 34638576050203) (lf 202317723467824) (lf 1008889887468552216)) (node (node (lf 10805813397) (lf 1071957877390688292) (lf 10805813397) (lf 10805813397)) (lf 13356277955) (lf 3211535) (lf 12483231802))) (node (node (node (lf 1409359877) (lf 5534653800828964536328) (lf 1409359877) (lf 1409359877)) (lf 1368229) (lf 62128917192781) (lf 3424615)) (node (node (lf 1695903) (lf 7305676342096147333132) (lf 1695903) (lf 1695903)) (lf 12953460909) (lf 123710025113761) (lf 1008906381149601846)) (node (node (lf 10256632915856606773254) (lf 111060741341206) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1581213) (lf 958549) (lf 1053928082765594652)) (node (node (lf 12819112095) (lf 891813892698193962) (lf 12819112095) (lf 12819112095)) (lf 117111747289221) (lf 3293467) (lf 112158239719496))) (node (node (node (lf 7231862348606289805445) (lf 6493974564656153624584) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 58827831861283) (lf 14295916691) (lf 3408249)) (node (node (lf 14026940557) (lf 828744804740546580) (lf 14026940557) (lf 14026940557)) (lf 1387172460461703188) (lf 61029808136231) (lf 1105992)) (node (node (lf 88520954912905) (lf 7305793443383040573466) (lf 88520954912905) (lf 88520954912905)) (lf 106115691372719) (lf 1720444884563640414) (lf 819754096281436212)) (node (node (lf 123705863954589) (lf 12752191550) (lf 123705863954589) (lf 123705863954589)) (lf 58829979623499) (lf 3162411) (lf 112158239932492))) (node (node (node (lf 221195) (lf 104462731952136) (lf 221195) (lf 221195)) (lf 1351106279510458404) (lf 52232909840411) (lf 3408255)) (node (node (lf 14161207443) (lf 828759098391920660) (lf 14161207443) (lf 14161207443)) (lf 135802505322663) (lf 69826572574827) (lf 128652189565034)) (node (node (lf 8043618172539944263818) (lf 8781442900588476366880) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 35738356162593) (lf 3416479) (lf 837769594302578742)) (node (node (lf 8265006124671490523280) (lf 108864805060676) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1495239061920104460) (lf 3391803) (lf 9371954915616207143002)))) (node (node (node (node (lf 1335429) (lf 792721503199559712) (lf 1335429) (lf 1335429)) (lf 1417381) (lf 14966989007) (lf 3490125)) (node (node (lf 1187979) (lf 7010456379322219577356) (lf 1187979) (lf 1187979)) (lf 11745452199) (lf 140202833862815) (lf 837764097751072812)) (node (node (lf 117110136316053) (lf 7305676347593705472022) (lf 117110136316053) (lf 117110136316053)) (lf 12819325099) (lf 811091) (lf 774704905868115996)) (node (node (lf 2214846491) (lf 7010555472807673069606) (lf 2214846491) (lf 2214846491)) (lf 13624729795) (lf 3195157) (lf 102262635364410))) (node (node (node (lf 2483134469) (lf 6493884492663606050824) (lf 2483134469) (lf 2483134469)) (lf 12416589989) (lf 123709085556881) (lf 3441003)) (node (node (lf 2214731789) (lf 96766418878476) (lf 2214731789) (lf 2214731789)) (lf 3691421747) (lf 15101198496) (lf 864793392096739386)) (node (node (lf 711652314142883974) (lf 6272613645666841002010) (lf 711652314142883974) (lf 711652314142883974)) (lf 864793395117523100) (lf 8121147447) (lf 819749698234925100)) (node (node (lf 14966579355) (lf 7674737340853250474026) (lf 14966579355) (lf 14966579355)) (lf 56630151028807) (lf 3522845) (lf 835656))) (node (node (node (lf 319495) (lf 90169080578056) (lf 319495) (lf 319495)) (lf 129205167038635) (lf 1744981) (lf 3539321)) (node (node (lf 14027071633) (lf 828747003763834900) (lf 14027071633) (lf 14027071633)) (lf 12148170901) (lf 1630363545429098570) (lf 116557561659476)) (node (node (lf 828750302635278484) (lf 108861986488346) (lf 828750302635278484) (lf 828750302635278484)) (lf 140200686117023) (lf 140204310388927) (lf 98964100153396)) (node (node (lf 106113677893785) (lf 999907981276201030) (lf 106113677893785) (lf 106113677893785)) (lf 120410282221763) (lf 3178801) (lf 14228062292))) (node (node (node (lf 1269899) (lf 114358336749576) (lf 1269899) (lf 1269899)) (lf 97318390292621) (lf 122610245066955) (lf 94567060045835)) (node (node (lf 1220629) (lf 108861583835156) (lf 1220629) (lf 1220629)) (lf 9076653869361651925142) (lf 69826438324327) (lf 774702706844860440)) (node (node (lf 18143888236565) (lf 7305793446681575456800) (lf 18143888236565) (lf 18143888236565)) (lf 12953575609) (lf 3383707) (lf 8043735279319965663286)) (node (node (lf 2886000675) (lf 114362497499206) (lf 2886000675) (lf 2886000675)) (lf 114912724033677) (lf 3522875) (lf 128650914381926)))) (node (node (node (node (lf 1597575) (lf 11141029926) (lf 1597575) (lf 1597575)) (lf 11611185285) (lf 16040714443) (lf 3473755)) (node (node (lf 1695889) (lf 828750301761896460) (lf 1695889) (lf 1695889)) (lf 16040583343) (lf 1144037465621479582) (lf 94566053412871)) (node (node (lf 7822230220957885309074) (lf 891813891356016662) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 105015911276699) (lf 2023651) (lf 837755300651417628)) (node (node (lf 2080595991) (lf 1071957877524906022) (lf 2080595991) (lf 2080595991)) (lf 15235375299) (lf 3227927) (lf 954868682172563520))) (node (node (node (lf 10000343173) (lf 6493920521460625080328) (lf 10000343173) (lf 10000343173)) (lf 1515697) (lf 123159329751184) (lf 3309935)) (node (node (lf 3288473609) (lf 7305766414088694906892) (lf 3288473609) (lf 3288473609)) (lf 12282405043) (lf 1859779) (lf 1053944576715079738)) (node (node (lf 1253401) (lf 87971265249306) (lf 1253401) (lf 1253401)) (lf 69823350956091) (lf 17114783927) (lf 918828890037256236)) (node (node (lf 1318945) (lf 1071957878195994672) (lf 1318945) (lf 1318945)) (lf 13826056326) (lf 3277089) (lf 1144037459110920264))) (node (node (node (lf 1368199) (lf 6494019600652427411464) (lf 1368199) (lf 1368199)) (lf 8633913991695816810634) (lf 1531287650685190164) (lf 3391869)) (node (node (lf 1812111379) (lf 828750302298767380) (lf 1812111379) (lf 1812111379)) (lf 30239992635415) (lf 131407411962059) (lf 983047)) (node (node (lf 1269787) (lf 90170691190816) (lf 1269787) (lf 1269787)) (lf 140200551833759) (lf 140204243140798) (lf 12080431156)) (node (node (lf 106113677861009) (lf 14899675230) (lf 106113677861009) (lf 106113677861009)) (lf 129207314768067) (lf 3391797) (lf 1053958869091172436))) (node (node (node (lf 42333143965709) (lf 828743704692031500) (lf 42333143965709) (lf 42333143965709)) (lf 11611185293) (lf 122060489244826) (lf 123154362793995)) (node (node (lf 46731190542357) (lf 7305604289999667413014) (lf 46731190542357) (lf 46731190542357)) (lf 101717107974297) (lf 139654017663182) (lf 864774699392434200)) (node (node (lf 1279039888305635348) (lf 7674737335355692335136) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 106115691323553) (lf 3260681) (lf 100063612026934)) (node (node (lf 15235113123) (lf 130855843250256) (lf 15235113123) (lf 15235113123)) (lf 114362968211596) (lf 3375425) (lf 1144042956669255786))))) (node (node (node (node (node (lf 286725) (lf 792710508083281932) (lf 286725) (lf 286725)) (lf 10773132750418740527108) (lf 5302214727) (lf 3522881)) (node (node (lf 81000834017446539126980612) (lf 6272568601973985820684) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 4228243499) (lf 69825364451407) (lf 774704906874748956)) (node (node (lf 83418980732527781374738436) (lf 87970996813846) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12953526425) (lf 62129856716849) (lf 954846691940007960)) (node (node (lf 10537361557) (lf 93469494558756) (lf 10537361557) (lf 10537361557)) (lf 869299194036617376) (lf 3260685) (lf 102262635036730))) (node (node (node (lf 1597603) (lf 1507445) (lf 1597603) (lf 1597603)) (lf 12282290339) (lf 62127843434569) (lf 3440993)) (node (node (lf 1433735) (lf 6272640659568023879692) (lf 1433735) (lf 1433735)) (lf 62126769446929) (lf 53332689952801) (lf 1008905281637974068)) (node (node (lf 84022336846697872777953286) (lf 7674737329858134196246) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1532061) (lf 1728691) (lf 10469965852)) (node (node (lf 6375858207) (lf 114360350015526) (lf 6375858207) (lf 6375858207)) (lf 13758931139) (lf 3195163) (lf 1053947873974894656))) (node (node (node (lf 11074183301) (lf 6493947543058389352456) (lf 11074183301) (lf 11074183301)) (lf 58827026571307) (lf 6107586579) (lf 3359091)) (node (node (lf 9731940489) (lf 122055186694156) (lf 9731940489) (lf 9731940489)) (lf 12282388627) (lf 1859749) (lf 105562176798784)) (node (node (lf 88520954929301) (lf 96767358402586) (lf 88520954929301) (lf 88520954929301)) (lf 69823216705591) (lf 25233924212) (lf 94566053888044)) (node (node (lf 87045020344130017658339344) (lf 122057602613296) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 44535120437257) (lf 3227943) (lf 13691191372))) (node (node (node (lf 10268844169) (lf 96766150443016) (lf 10268844169) (lf 10268844169)) (lf 26941055131661) (lf 117112082825364) (lf 3539325)) (node (node (lf 14161191059) (lf 90169885884436) (lf 14161191059) (lf 14161191059)) (lf 105015642841255) (lf 129207784521898) (lf 123154362990688)) (node (node (lf 120409073868947) (lf 7305703374689027883040) (lf 120409073868947) (lf 120409073868947)) (lf 9371810785588483047582) (lf 3195139) (lf 98964100481076)) (node (node (lf 8265006124671624773784) (lf 114361960628286) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 8634058124478159274122) (lf 3424567) (lf 15704457322)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9933070356) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1351843) (lf 7449862223) (lf 3408201)) (node (node (lf 7527046286980976582794) (lf 6125012663782550487052) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 11879702699) (lf 140202833862875) (lf 85771236081692)) (node (node (lf 117108525703317) (lf 90170020102166) (lf 117108525703317) (lf 117108525703317)) (lf 1414164371814629418) (lf 958563) (lf 83570937610264)) (node (node (lf 10805813389) (lf 108862657576996) (lf 10805813389) (lf 10805813389)) (lf 13624713411) (lf 3244303) (lf 981886981401952314))) (node (node (node (lf 2483101701) (lf 5903588682303826657288) (lf 2483101701) (lf 2483101701)) (lf 1450151) (lf 62128917192777) (lf 3457383)) (node (node (lf 1695919) (lf 7453250294686092181516) (lf 1695919) (lf 1695919)) (lf 12953460881) (lf 15101313232) (lf 100064618741814)) (node (node (lf 100615582834835) (lf 114359276273686) (lf 100615582834835) (lf 100615582834835)) (lf 1482925) (lf 958517) (lf 85769960947740)) (node (node (lf 14966595743) (lf 12349423658) (lf 14966595743) (lf 14966595743)) (lf 13758931077) (lf 3375389) (lf 116556286296136))) (node (node (node (lf 1105927) (lf 87970057289736) (lf 1105927) (lf 1105927)) (lf 90067113590792198824411146) (lf 14698569923) (lf 3424633)) (node (node (lf 10805715081) (lf 82473304375316) (lf 10805715081) (lf 10805715081)) (lf 11363716796102272647188) (lf 13208400242012121219110) (lf 112158239719431)) (node (node (lf 101715631349909) (lf 107762474844186) (lf 101715631349909) (lf 101715631349909)) (lf 106115691372703) (lf 1720444884563640382) (lf 837768494790950964)) (node (node (lf 106113677910169) (lf 13154844740) (lf 106113677910169) (lf 106113677910169)) (lf 58829979639883) (lf 3244331) (lf 1053954471044661324))) (node (node (node (lf 352267) (lf 107761266884616) (lf 352267) (lf 352267)) (lf 1351106279510458380) (lf 1558297154224275482) (lf 3473791)) (node (node (lf 12013756563) (lf 96766955749396) (lf 12013756563) (lf 12013756563)) (lf 135802505322647) (lf 69826572574823) (lf 9060679792)) (node (node (lf 8043618171440365453450) (lf 891813892027105312) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 175926223028272) (lf 3449251) (lf 864791192066850870)) (node (node (lf 1335331) (lf 122058944790596) (lf 1335331) (lf 1335331)) (lf 114912724082885) (lf 3440955) (lf 119854821326938)))) (node (node (node (node (lf 1597573) (lf 891800695001890848) (lf 1597573) (lf 1597573)) (lf 12148056197) (lf 16040730831) (lf 3424597)) (node (node (lf 1187975) (lf 7305604284502109274124) (lf 1187975) (lf 1187975)) (lf 12819226795) (lf 140202699612319) (lf 954857688062918700)) (node (node (lf 117110136283269) (lf 93468555034646) (lf 117110136283269) (lf 117110136283269)) (lf 12819325083) (lf 811059) (lf 810733702887145500)) (node (node (lf 2214846487) (lf 96768163708966) (lf 2214846487) (lf 2214846487)) (lf 14161600707) (lf 3227925) (lf 1144016568390189114))) (node (node (node (lf 2483200005) (lf 7305541231908302716936) (lf 2483200005) (lf 2483200005)) (lf 1450149) (lf 123159329751244) (lf 3457387)) (node (node (lf 3288473613) (lf 891813890684928012) (lf 3288473613) (lf 3288473613)) (lf 3959857203) (lf 1859683) (lf 12483354682)) (node (node (lf 819738705199775878) (lf 828750302701420570) (lf 819738705199775878) (lf 819738705199775878)) (lf 1564735) (lf 8523800679) (lf 837764096744439852)) (node (node (lf 12819095703) (lf 114360618450986) (lf 12819095703) (lf 12819095703)) (lf 98531217785703672605851654) (lf 3178785) (lf 983112))) (node (node (node (lf 581639) (lf 6272640657369000624136) (lf 581639) (lf 581639)) (lf 129204361715875) (lf 1531287650685304900) (lf 3187075)) (node (node (lf 14027202705) (lf 7010456383720266088468) (lf 14027202705) (lf 14027202705)) (lf 12416622741) (lf 1630363545429098538) (lf 14630838362)) (node (node (lf 828746454143238280) (lf 114359544709146) (lf 828746454143238280) (lf 828746454143238280)) (lf 140200551866543) (lf 140203773386943) (lf 918833288083767348)) (node (node (lf 123705863938201) (lf 13557497930) (lf 123705863938201) (lf 123705863938201)) (lf 129206375243971) (lf 3211569) (lf 981901275053113428))) (node (node (node (lf 1400971) (lf 122054918258696) (lf 1400971) (lf 1400971)) (lf 11611234445) (lf 122610245066907) (lf 100064618266635)) (node (node (lf 29139004465171) (lf 114359142055956) (lf 29139004465171) (lf 29139004465171)) (lf 9076626847213796245654) (lf 110621361578709332299202606) (lf 810731503863889944)) (node (node (lf 18143888236557) (lf 7674728328156437577760) (lf 18143888236557) (lf 18143888236557)) (lf 12953575601) (lf 3178761) (lf 954863184614424630)) (node (node (lf 11476967587) (lf 130855172161606) (lf 11476967587) (lf 11476967587)) (lf 114362968260804) (lf 3244351) (lf 8053981286)))) (node (node (node (node (lf 1204363) (lf 11409465386) (lf 1204363) (lf 1204363)) (lf 12148056197) (lf 14966972615) (lf 3490139)) (node (node (lf 1302667) (lf 7010483400919983849484) (lf 1302667) (lf 1302667)) (lf 1450033) (lf 9371954918371161129118) (lf 94567060668460)) (node (node (lf 7822230218758660702340) (lf 12349259798) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 105015911211163) (lf 2023635) (lf 864776898415689756)) (node (node (lf 4228112411) (lf 104464745218086) (lf 4228112411) (lf 4228112411)) (lf 1613893) (lf 3277079) (lf 12885884992))) (node (node (node (lf 13221568645) (lf 828743704423596040) (lf 13221568645) (lf 13221568645)) (lf 1450121) (lf 123159329734800) (lf 3375473)) (node (node (lf 5435957257) (lf 7674737324360576057356) (lf 5435957257) (lf 5435957257)) (lf 12550840499) (lf 1859747) (lf 102262634921991)) (node (node (lf 18143619768341) (lf 7305649328194964455450) (lf 18143619768341) (lf 18143619768341)) (lf 35738356211759) (lf 17047675062) (lf 954857687056285740)) (node (node (lf 35736342732825) (lf 7305766433879904206896) (lf 35736342732825) (lf 35736342732825)) (lf 113263053914246) (lf 3195173) (lf 8053899336))) (node (node (node (lf 1630343) (lf 93467615510536) (lf 1630343) (lf 1630343)) (lf 8633913990596238000266) (lf 117112149942421) (lf 3416479)) (node (node (lf 1812127763) (lf 7010483405318030360596) (lf 1812127763) (lf 1812127763)) (lf 34638307581975) (lf 131407411765419) (lf 1106040)) (node (node (lf 50031738724379) (lf 7305658338692754096160) (lf 50031738724379) (lf 50031738724379)) (lf 7084410014100092207262) (lf 140203706269886) (lf 128654940913716)) (node (node (lf 123708011454617) (lf 15973417070) (lf 123708011454617) (lf 123708011454617)) (lf 8043708269824413548682) (lf 3424565) (lf 116556286525524))) (node (node (node (lf 42333143932933) (lf 7010429357724455305228) (lf 42333143932933) (lf 42333143932933)) (lf 792728653582860428) (lf 122060489179290) (lf 702645113813434392)) (node (node (lf 46732801155093) (lf 84672461881366) (lf 46732801155093) (lf 46732801155093)) (lf 12953526455) (lf 139654017663150) (lf 83570937364504)) (node (node (lf 1279038238836817932) (lf 108862389141536) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 12953526449) (lf 3293449) (lf 1144014369366786102)) (node (lf 8338730055520019054755) (lf 1695823) (lf 3408193) (lf 139646433427568))))) (node (node (node (node (node (lf 548869) (lf 936825696159399948) (lf 548869) (lf 548869)) (lf 1315075282931302404) (lf 7449731147) (lf 3547567)) (node (node (lf 6346382602072256233604) (lf 6493929530858903093260) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 4228243495) (lf 12913153249393756454942) (lf 10470088732)) (node (node (lf 99516071190675) (lf 6272631657866327261206) (lf 99516071190675) (lf 99516071190675)) (lf 864792845495992472) (lf 202317723713616) (lf 10201530392)) (node (node (lf 10537361549) (lf 96768029491236) (lf 10537361549) (lf 10537361549)) (lf 5033730115) (lf 3293453) (lf 918836586618650682))) (node (node (node (lf 7158066364012550996100) (lf 130854232694894) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 12282355879) (lf 53331750395977) (lf 3490145)) (node (node (lf 1695879) (lf 7305658327697637818380) (lf 1695879) (lf 1695879)) (lf 11215908654132681342992) (lf 193520556818512) (lf 98965375615028)) (node (node (lf 10256524826167014998022) (lf 108861718052886) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1581237) (lf 135255098540210) (lf 1008892086491807772)) (node (node (lf 10805829787) (lf 122056931524646) (lf 10805829787) (lf 10805829787)) (lf 14295802051) (lf 3244315) (lf 105561170247744))) (node (node (node (lf 13221666949) (lf 828747002958528520) (lf 13221666949) (lf 13221666949)) (lf 58827831877675) (lf 14698586323) (lf 3252619)) (node (node (lf 10805715085) (lf 5682272796012252938260) (lf 10805715085) (lf 10805715085)) (lf 1482805) (lf 1613989) (lf 105562176946240)) (node (node (lf 84122774184073) (lf 891813891624452122) (lf 84122774184073) (lf 84122774184073)) (lf 96111964126363120197550110) (lf 3113076) (lf 94566053969964)) (node (node (lf 87046200935750735069642768) (lf 130853695766576) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1477224663142154308) (lf 3260711) (lf 981896877006602316))) (node (node (node (lf 684626317392527492) (lf 12349145096) (lf 684626317392527492) (lf 684626317392527492)) (lf 24741897609229) (lf 14295793812) (lf 3359103)) (node (node (lf 10403111059) (lf 91269397528596) (lf 10403111059) (lf 10403111059)) (lf 105015642841239) (lf 1957999) (lf 9060614246)) (node (node (lf 6862900449933387776138) (lf 7453277327278972731424) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 9371806279240076607646) (lf 3252619) (lf 1144013269855305780)) (node (node (lf 8265006124671624773776) (lf 122058542137406) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1679437) (lf 3522871) (lf 983152)))) (node (node (node (node (lf 1106053) (lf 792716005641420822) (lf 1106053) (lf 1106053)) (lf 11611185315) (lf 14027448523) (lf 3195211)) (node (node (lf 7527046286980775231620) (lf 6272586616372495335436) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 12819243183) (lf 123710025195679) (lf 810742499986800684)) (node (node (lf 99516071190661) (lf 91269531746326) (lf 99516071190661) (lf 99516071190661)) (lf 1414164371814629402) (lf 958547) (lf 1053925883742339096)) (node (node (lf 10537312397) (lf 114360215797796) (lf 10537312397) (lf 10537312397)) (lf 14161584323) (lf 3260687) (lf 102262635282490))) (node (node (node (lf 4630585349) (lf 6051162634893771505672) (lf 4630585349) (lf 4630585349)) (lf 1515687) (lf 62127843385361) (lf 3359083)) (node (node (lf 7600842271574581133446) (lf 93467883945996) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 864788446912544912) (lf 15101313184) (lf 100063611633671)) (node (node (lf 100615985504407) (lf 122055857782806) (lf 100615985504407) (lf 100615985504407)) (lf 1482909) (lf 8523817079) (lf 1144000075715772444)) (node (node (lf 10671579287) (lf 1071957877793341482) (lf 10671579287) (lf 10671579287)) (lf 14295801989) (lf 3440925) (lf 14630469704))) (node (node (node (lf 73735) (lf 6272631650169745866760) (lf 73735) (lf 73735)) (lf 90068884478223274941366282) (lf 14698569875) (lf 3449251)) (node (node (lf 14026940553) (lf 6125012668180596998164) (lf 14026940553) (lf 14026940553)) (lf 1387172460461588500) (lf 1925227) (lf 112159515148364)) (node (node (lf 6789122479188201341064) (lf 7453376403172240179226) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 140200686117047) (lf 1720444884563509310) (lf 105565196386356)) (node (node (lf 123705863954585) (lf 936857586492899398) (lf 123705863954585) (lf 123705863954585)) (lf 99739700883462732043010058) (lf 3309867) (lf 112158240014412))) (node (node (node (lf 614411) (lf 108860778528776) (lf 614411) (lf 614411)) (lf 1351104630041640972) (lf 1558297154224209946) (lf 3539327)) (node (node (lf 14161240211) (lf 12349243412) (lf 14161240211) (lf 14161240211)) (lf 7010591510958326464662) (lf 62129856897103) (lf 9329115248)) (node (node (lf 8043618172539877081226) (lf 12349341728) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 175926223028256) (lf 3482023) (lf 12214403126)) (node (node (lf 2617548835) (lf 130855037943876) (lf 2617548835) (lf 2617548835)) (lf 114912724082829) (lf 3473723) (lf 119854821408858)))) (node (node (node (node (lf 1204359) (lf 10738376736) (lf 1204359) (lf 1204359)) (lf 1482917) (lf 13893198023) (lf 3490133)) (node (node (lf 1302673) (lf 84671790792716) (lf 1302673) (lf 1302673)) (lf 16040452267) (lf 1144037465621479630) (lf 11543830572)) (node (node (lf 6641530511650192507012) (lf 7305703369191469744150) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12550758555) (lf 679987) (lf 7822239228152575868956)) (node (node (lf 4228128799) (lf 891813892429758502) (lf 4228128799) (lf 4228128799)) (lf 15235342531) (lf 3162391) (lf 918839885153534016))) (node (node (node (lf 4630814725) (lf 7453115184498247565320) (lf 4630814725) (lf 4630814725)) (lf 1515685) (lf 1008921229322190992) (lf 3539307)) (node (node (lf 5435957261) (lf 12349177868) (lf 5435957261) (lf 5435957261)) (lf 3557187603) (lf 7181492323) (lf 12483387450)) (node (node (lf 819742003801809030) (lf 7010483408616565243930) (lf 819742003801809030) (lf 819742003801809030)) (lf 35738356244535) (lf 8523800631) (lf 864785694508711980)) (node (node (lf 14966579351) (lf 891813893100847152) (lf 14966579351) (lf 14966579351)) (lf 113263053914246) (lf 3211553) (lf 17046683720))) (node (node (node (lf 1122439) (lf 6494001586253917896712) (lf 1122439) (lf 1122439)) (lf 129205167022243) (lf 1531287650685304852) (lf 3219847)) (node (node (lf 7674638256168252833928) (lf 6272613642368306118676) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 828761849185206420) (lf 1630363545428901930) (lf 15033491552)) (node (node (lf 828750302635278472) (lf 8191291202118238208026) (lf 828750302635278472) (lf 828750302635278472)) (lf 140200551866527) (lf 140204243271902) (lf 954862085102796852)) (node (node (lf 123705863938193) (lf 13960151120) (lf 123705863938193) (lf 123705863938193)) (lf 129207314784459) (lf 3309873) (lf 1008922872817385556))) (node (node (node (lf 1663115) (lf 130851011411976) (lf 1663115) (lf 1663115)) (lf 11879686309) (lf 122610245001371) (lf 112159246352395)) (node (node (lf 46732801122323) (lf 122055723565076) (lf 46732801122323) (lf 46732801122323)) (lf 9076653869361651826838) (lf 140203773485263) (lf 819738703118647320)) (node (node (lf 15944730714125) (lf 107762877497376) (lf 15944730714125) (lf 15944730714125)) (lf 12953575585) (lf 3211529) (lf 12214796342)) (node (node (lf 11476983971) (lf 122059347443786) (lf 11476983971) (lf 11476983971)) (lf 114362968260748) (lf 3309887) (lf 139646433427558)))) (node (node (node (node (lf 1597579) (lf 1071950177655177258) (lf 1597579) (lf 1597579)) (lf 10846928735012479320070) (lf 16040714439) (lf 3318163)) (node (node (lf 1433739) (lf 7305631306099873546252) (lf 1433739) (lf 1433739)) (lf 62126769446959) (lf 1144037465621381278) (lf 94567329103916)) (node (node (lf 7822230220957683957892) (lf 7305766419586253045782) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1581243) (lf 2023603) (lf 85769960620060)) (node (node (lf 6375596059) (lf 107763280150566) (lf 6375596059) (lf 6375596059)) (lf 46734143692867) (lf 3293463) (lf 981890279936835648))) (node (node (node (lf 10000375941) (lf 81372987424776) (lf 10000375941) (lf 10000375941)) (lf 1515657) (lf 1728595) (lf 3408241)) (node (node (lf 3288604689) (lf 108861046964236) (lf 3288604689) (lf 3288604689)) (lf 12148170915) (lf 15772442819) (lf 102263910498362)) (node (node (lf 13745439023113) (lf 7305658335394219212826) (lf 13745439023113) (lf 13745439023113)) (lf 35738356211743) (lf 206716307161204) (lf 11543707692)) (node (node (lf 53328528777241) (lf 107763951239216) (lf 53328528777241) (lf 53328528777241)) (lf 44535120453701) (lf 3227941) (lf 128650914381896))) (node (node (node (lf 9739988966106397196292) (lf 7010555456314998652936) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 8633913991695749628042) (lf 14295908548) (lf 3441021)) (node (node (lf 10134659219) (lf 7305631310497920057364) (lf 10134659219) (lf 10134659219)) (lf 11437512784544503578662) (lf 130857656139978) (lf 983051)) (node (node (lf 85231410240267290920763402) (lf 91270202834976) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 9371810785588751548590) (lf 1148553160883421374) (lf 12080513076)) (node (node (lf 123708011454609) (lf 107764890763326) (lf 123708011454609) (lf 123708011454609)) (lf 8634004080183119200394) (lf 3473717) (lf 14630715482))) (node (node (node (lf 42334217805837) (lf 81373255860236) (lf 42334217805837) (lf 42334217805837)) (lf 3288719403) (lf 120410617757850) (lf 10201653272)) (node (node (lf 29139004465157) (lf 6493974572352735019030) (lf 29139004465157) (lf 29139004465157)) (lf 106115288719513) (lf 131407344681134) (lf 8265060162915189489688)) (node (node (lf 1279039888305586188) (lf 114359947362336) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 12953526433) (lf 3178765) (lf 100063612108854)) (node (lf 1351717) (lf 5436465223) (lf 3440961) (lf 792708309060026376))))))
set_option maxRecDepth 524288 in
private def p15729 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x195e2bc805e838b064c0b9802b03891956302836e87230e441c785268c9f017c5218a248b9b16fc2e64649850218ee05a803304d218ea323c6130cc1190e06f813285ef063404342ef85de147c17b412b834a04aa31dc06914a9161e03485868aff01a42bf45c980a617222e0c5330c91158e05985c080ab01542b14639832a199a126c06d049918d61438a3a8c57065453a4061832a2912027c04f00c1017e027805e82bf01ac0af421f80a6087a042c0690109093e036824e82c301ac0b043b580aa0ed2040c0690101049e028812682530144094412580a204921e7c06f079d020e03480828c5310ac1f442cd8a5a0b32165c52d05950b3e29682ce88b714ac22d44598a56116222bc52b08ad1516294854488ab14ac22a46078c9e18aa2f2c64f0bc916fe32385be8b2b191c2ca45898caa16222b0c6550ac1181630386048be7181c2f945e38c0e178a2d9c6070b65189e31486268c3b18a430e46178c52185a309c6290c2516c631485b08c5f190c31a462d8c8618b2308c6430c211886334862e8bf317e4310461f8c3e18ea2ddc6390b75003632b800c8b7b195c2de45478cca151a330c6630a8d15963308546801b159400645618ac200320e2c0b9009e0712525c05314dd289606e80511495286e2968a5e941b01d451243dd80ee0f72047c071011d022e038808a87bf01dc1ef43e380ee0f8a114c05b0451097e03a825e84b301d412c425b80ea096a1ddc0751419097603a825c82630164098413980b204e2033c05700cd02260388088810f01c4043408d80e20232099c059026505a6039816882cf01cc0b3416d80e605b21dcc05d07710ede02e83ba87270e4c1db49fd80b627f20e2c1c500bd182e25f80268beb037c09ac0590269174632185d08b3f02ec305413780b204da242c19d00a60b7453343498956286a095c58d025612142cf85f506910ef602e83bc94f309a410245f781a610e22fac61f0bed17162e286470be928de0d085a68b4719542d14587850202d451b82650b0d29de03480b504d200cc0404a7581b204f40924a0f80ea283a50bc03d142d0886029822094e7035420980ae8aff15fc0424a71855202ba304c6090ae929be1418a368c1f195c30743e180ee0f821f2c07707c928ee0ce806b147529b620984a0947f0b742d34a3b81ba0b742c64091947e02422c4c5890121172651d82208b0f02042c385c894af013c016805e948b050405c82810b4f013c2d3861f0b92087c00480051489169e027857d0b3e295a2cdc59b0b4d291e0068091148e15922e7c61f0b9d29ae0da82f094d301640db81328aff15fc048458b8b1602422d2c30b012216940af41c5949a0712533c0dd02490936185824c94cb0a3c1b14a6380da093232ec66b0bd719742f54a618b9e161e30f85868cb7077425945418a8218562a3864b0cba196a2f4c6150bd11936327864c8b2316440484a5f856a0b2a2fdc36d0bf617a252ec2b5059314b4164436783620d9a324c529056a0c3c2f486690c92150252dc415015d15a606285688b9719542e54a598c8e1712526c5b90af3191c2bc460b80a6182a2c6c051012216340954a218cd217a2508c0ab06cd191601d8a208c1700ac02f45818cae160228cc5190a8e284432245c1832605d404880830aff162432a857e8ad301c401c80868ac717042e485630ad215d43058a4d00c10b8e0da805905c604da52bc05f0006049252ac08114a70a9c2c086570ba9294603b8a4f881e02ba50fc58d0121163e2c780908b37191c2cd458d8b36191c2c6458f8b1e287c09245d78ad2175a526c0070769165e32a85968b8f01442e3466780a200b405c814100be024433385748b5318e42d44a4194821702525c19b0249292632a85c08c13195430445a58b4a291e32b858a8b6b16d40e34a3f947e16420b5c07302d5171e06e8567812216342b3859b024d16762ce86390b8d2916092805f1487165c520c6550ae9164e32b8592947301d451c4a3f843e28f62b485c8946328c431746318cba18c251dc5c9012215a42c84a39852a096a51bc1f3043d174e15380910ba6199e32a85888c8314242b7c56f0c8115ce29785730a99179e519854c82df01cc0b74361883a12b21afc36101520d7a2b8c5710bcd15ce33385730c9214fa51ac06502ad284e298853e82f705740bd45db8cba176a32fc65f142528ce3338a318ae6196632c85468c4715ac31145fb8ae617ea2a7c5370a9d18562b985fb06dd15b630a856d145f197c2a345dd8596105e2a384170bb928b61b785fd0ad715ac32d85468b5f16bc515c64f0c2918663348618945316bc513c64f0bb9289614a82588c4b0ea41fa443d894e19343278624886b10d404d843c85bf14dc1a082de9447004401183b09443015c066814b00cd287e31c859c882f193c32f43b780ba105c1db4a1d81ca114250dc41303d706b424c41e583d6025c0f24a198702285606882ae893701dc1c68a14892f126c0558496942f015c0678066942b0fb420783dc843b151c1b6865b0cba17f2108c21d0422009a509c5290a8d28463348658941f0a5c12d4a0d83ee0962505c3cb09ad28262a385d10c861982503c3cb08e1281633486668a8714a4299854294071124225802694030a8428549ff85720cdc18649fd83ee0a4c114426b854209aa29fc5290a7d1f26214842d0f91) (ReplayFast.packedGroup 6 0x21044318833032a01bc20280b30252217c18a8313108a216c2e3c2830b8d1a4e47b82d5014a08ec00c823707e6015c00b800f0752047c19882590d261b644ba46938d2a1a4c347852b15992b8e1328269109d1b6636c86c105421a5a4bac83310a2099c42d464980ae21d20f4c973078625d20f1c0a3012a01740a681e303d205c40c483690c9222fa570c05d00b6268a47bc05d11ee23ca045c3f301152b7e16d86d691ef2b6c47b85a915bb0f0c47a48f795b60f0c47b88f500b2015c25588cd11c205440a0867e95b7015c41f4ad9864e0cac08b45638766088221ec06b0ac50b6e530843d0db908260f7802d01720504030805f05b615dc16585bd04112b5e02d89a50502016449680a3012a04ec0a0897f03c607a40b8818906d218ec4614ad5923a05044b7443d887a151249cc32302cd225644a893902ee227a44ac17902e62252569c13f0cfd237e02e8059120604fc46f4ad187ae137a094c2dd050e04a2565c05700ba21ba530c42d0db128ee1bc81e88b2307bc2c84a318146005c0b4832502dd185605280a30c2913d602d805710b2013443b8a31051213d230ac37306c9013e29486150a8900160058005009d28c602e805710ee132c43749e58146017402c892d13e60b7426589e50cc627ea480c90d10a605044ad48db80b6016402b8859121e05044af411d802e003c08c832f0239232e46d81410286232a46dc8db027e240249bc0a3012a07a419581e28b9f0db42d5c6050cdd16a605380950875164614085c880ab015411040c583de0a241104039807203140334585802a006c00f802508c7280c2314475871a0f720b0c0db02ee0582185c53b0ab1093623a816e80130c2c132824d02be000c0048590849b16ac2d485cf0b0a093400280808b2309fc530405180a2068c2c849338736149a0a2c145026523e6075813891af0ebc02284c8830b061409048d183be10cc25845f18836136c1cd83de88db11b42f8461b8c5e186a467c6210bb11b4e02c805703ba0542236c61d08d91ade29d834f0ab51aa622384ab08f629d4551464787ae0fe2314c6470c5114e627484b709a51466021808e896b14b446843118d6e1aa446b82b9096a01dc03a83110b2a1baa188c69f048e233c371831102ba23e225ac6a911ae0ae4369852b126612d437586e90a7212dc28c44b580ee01d427284b50a3214e4374493380ee01cc21f844108fe1b8a498c4290a0d235e35886a98a861aa2469c1dd02a5231e03b80750b29224e563864a90f7236c469817510f5223632585db143521f628484e70ab121e643c887d0616231a30fc2b3059513d627a861f0b212206440888d05ba224a463c07100e6231c43e48d1882e297244cc07700e6123423e487980ea234443c817502ee235a43cc8d100e201d443c81731131233e03b8073119d23e6195868c919f111c23f48c7919e0b7446388f902f22202467c07100e624c446781791119237621188118aca15bc283431180ea01cc188881114752356123831109aa17be31785ee8c8319042b248d180e201d4039888f126605e4468489d9462135243ec07100e615c643e857085c314cc170487d90fa23740bb889c8ae3235449b453f8bc62b2a170c2e10a7e15c43294acf88760fda566c2b50bb92a3e00e809d027115b65478a2e88ab15b422a4acb8ca614fa46ac8d502f2224a43ec17302ea21f2564c17711412b1e296856a958b091c32c8a21061907e60fc81fb0a4d022e045833101112b0e02981ef0ac12b0605a80bf10592afe0f78204957b06c418e8166939314d42a649b7835602ba2c6c0d1083f06b4057437b883e0eda0fac1f504b10a3e4b689b7139206ac147837b06b9037606e819b0b19150e29486150a85298e150821c94c3099453048a584fe0a044524a61810229845314abb833603740af456780a2159a2cdc59b024d2ae613281f314c52ade0f8826714c5287e0d780e7027104a60ca8a1f02512ad60d8831d052a0d722ffca270bfd0486070816682370484008811a956713ac2a64ab18a5a1962557c44708bd2ab62b6845888b715b422d4aab8a5a1592554c5650ade142a045c0cb01152a9e15985e305912a9629184c89547111c2304aa1888e119254fc21705ad2a762b2862f09b12a6e15d82d695330ea426445ed8bda289c50d4a978a52150254aca2b0bd92a4e25c84de95230f5c23c4a8f9456115a546c4bd0976009a545c44708f1072e0eb81cb015d2a26150826c8b5b28842d645b38b66151a543c52d0cb20ad45108310950b0ad41884a8388560faa304c41b09fd101e220847086cf0a5418e8366876b01bc2038588809f0ed4304804e937f0f044df4a8180e6124424680af002e05a253fc1af01ce059a53ec301027129ee0d082dd024929d607081a70302059a537c16702d603bc23c409180d6014c143819d0121182e0da81328b4b130430543978a76155a1cac397072a149a142c06d050a16922cec2dd090a167410f4a6785ba0364525859d0249297e1c883b0948310441de45cd83de295c520821e849f07c412785cd040d295606f8138883b10741db459589721392081c081020616542c14a4d949a071a522c2b50619290e16c835c9477288432c45b58b1216d2512c29b0a0519a60c780868ccb19941ae466786120d721c5c41f07160ef2332c29b0aad198e2aa829b06c9)) (q (ReplayFast.packedGroup 6 0x10ec5658009028602e4015806d0cae16e2036c4a3159600240a180b90146017402d8059002e071c0b8817900da229c44a888902ce0c5418b88bb14ce22aa036c171012a003c04483f307de02540b8800f010e05cc0a180b90056028c02e805b00b2013400b827504f60c8c0b3894f127a250c4a5893f11f60e1c52b80d900da15da0f9c32504b101b603681f30019078e0a8867e831f028c00b8183062a059a0c5c52108c9048e0a08a4d00bd02161348084823b060c0f04051848e27fa01bc4ed06822722017c47d08d61b52004c0090902016c02c8057023a062c01b8123031e2b2c204886510e6210c42c80c3050219e411b805110a628f40f7821f05ba21ac25680a3012a00bc0a68a3a831f00dc0c7805d15c2120402c89f31382249c2008281046e263425681e312fa129433d8638831f00dc240805b00b20f0c4d2892d138608dc001898f095a2b5a0c5c0090902016410485a903161924466418b801209c408e818f041216a413b8481014602540c588ed000604ec0a08185046e23840f088e50662063434b826910fd09de240805b0c92239a138c009041216a4240805d0c9223ca001c409009a068c33c80bb050216242b385750006017a104c18f00ba047402d805713a20f044e684c70481063e02b88670b522b6c004818b890219220c2c37f095d047608e823b11dd048e02e8adb15ba23ca08ec009023a08ec01b411d853a120405380a50146025402e805b00b2047411d843b095e06ec0c5838114320784138832304ee09e409d8a750246246c4cb8989135622d44a3802d03de0a0c058864f0b3a0b64147412380b60164204891d133222dc4d68949034601a405885c6823b08ec24080a7014a025402b8017001e10ec257818b14321a1c1968323023e1aa453a86b50daa0574423403780ba063c4e883c313ad00be02b884d10e6129436b400991ee2b7c01b802f0786002408e823b13ad0476052809500b2015c00b800f023a08ec0ab812315b20aba091c017001e0cb41988116817f08ec4e64009806e00bc1e188f715be00242ea89d6801323dc56f8037005e0f0405280a300b6016408e84af001225dc4e68923133e26fc05c8141032a01841408a3f05b2277c30a837306ba155418a831313de25344d8840b099601ac0f985c8801323dc56f8037005e047402d8059002e003c05f8905123a246448780b905aa08dc140890d005a048c2bf888b04d20024192853f022d002602c857f1116016c4878281014a028c0268019030a096447e8915032605d42c380090d0a0b64490832b06b9048e02c805b121e07bc05c80a3009a005c00783230662061408b88fd027601ac0c98a570aea29242b18588817f23dc56f8037023a0b6c02d80bf137226544b482d5046e02e40a08195130e00b40f78a570aea15dc2bd85cb0b7a16ec0e381c906d2048c1308206824705c402d89950afe0ccc459830902ea251418b89a905062ada05fc8f715be00dc08e82db00b602ec05f899912be236c11b8195130600b402f857b0b76071c0e4836906d626740918323062a15fc4a081751151048e05280a300b606141ae894105b2193a08ec4ab0ba6276a05fc037005e02fc1f383ed023a0fcc1308209024601bc460411d806e00bc05f83ed11ee15fc1d9802f11ee029c05280a300b2015c00b800f0032130c1d4811d02ae0b541be811f064a0964272830109fe1a441ae83b50d5a1b9c16e84cb13d10ed615086a10d661b144468a128767029c04a86730872082614083e707da048c45b88a1118208dc20286391145048e14080bb00b2013401480850b0615e452c805f15aa050411b895b03de0ecc091821e805f23dc56f802f00ba17544e8402f806e016402e892715be23dc33484ab12fa050405c89d105b608244f5802f00be016402e8927095625f40ca81410172016c4d180a7014a028c04a804d003615d42bd85bb038e07240b8836904762704140806106d60b644f183650cc6123454089f512a60ed40ba89f1117e0fbc1ee420980b201744938adf11ee00dc33484ab12fa016c4d189d108460e7411b83c7131a18342ed823b04122702348c6ed05421b1a347c24313fd0df616a8017001e0df2334c05d13a619262e984ae8c6b276c11d89c4806f2b7c47b8037031e175625985d3829a005c00782d50316045a0c7c05710cd00de02b8867006e02fa094c5bd0ba902fe04a80a7087100de56f88f70c9212ac05280a300ba016c02c8057009a005c00783e7025208dc437884310b22134429886d032a00dc11d8865050202fc16a83b310720fbc0c7857f10e2045c1308329064601bc20283010ba60d741b5886a87670a040f78269076515fe04a800f0cd10ece2bf80850766160c52c822086fb0cac182811682530fcc1f683e715be23dc32484ab0146017402d805900ae08dc094831f0d1e0dcc1be818510be218442b884b1082218c4198845080a02cc31a468f86d20ca434780571582029400c82590ce61a4434988530066294c042469380b6015c140827f10a91a4602b8ac100ba016c02c804d106a20b441b882b114a065420285d28d1f029402b801904c20964571882f04c620c2094c8f707e60fb456f86490956005c007823b05aa1a4c1928323022e04ec36c81288a7f1a3c180869d0d2214cc29f861e8253017402d805900ae013443088571096) (ReplayFast.packedGroup 6 0x243c1e08923046e24340f783c3125a08ec48c82810116222c05880f3024624ac1c4840500de00ac026813b0b3e15d42c48019033e2a8c51888fc805f016402b88428037160c2df82068033013436886790ac20c0c07b86a2801f188c254400388a2149a000c00901b2018402e80f300b600041e1813f001e000c4d280190da608ec4e180bb0b3e0a042ba8597149208dc4c785cd03de0b64110805f13ca27e200cc00115a60022001c009000204fc079805900ae000c0f1401782f205cc44b40038002002409f8003002e19fa001c00f09560024000813f00ba0f0402d899f13da02fc00189be802f0024079800f0da612ac0dd84a300ba000409f80d9009a048c04580170346102402f86dd0cf21b042d085f90a8a121c24486530c0a0dbc1b8834106860cec05d812a802f0174004802b00c2016c4d388c513ee18d403483890b3e15d456182371321003e36e8009000204fc02e83c301e6016402b86d70cfe15140a886510376189c2544001801203cc02c8057005e078c017806100ba002402b800f10e60efc1ff886d0062005c053800103420064435400181b2015c02681250b1e1664034806f0002164c41c887107e2006a00cc0570336063c424401780ae017400788730172018400480d9005e0ffc00b805b10b20294051809505b20b7443583650a9212b433180191502212403580dd0336030c43240dd84760182061c05710ee030c28284f48033018400480d9005e015c007887300ba0ffc00b80188173015c007887314c21b5a018c05b00ae21641408030814f015c06180318476219200bc05b00ae2164026838306f22194435828101860b740d0858f0ce20bfc33a400f80c20dfc02b805d01460254004802f001e079c0538437031a20e40b883e7084606ec06c801710ea0d2423481831092066c2cd8160802f002401880d900be1b5c36085990b02020c05a83710952189c301400f81b2028c04a8057002e003c25184ab10ea068c204805f0cfe16840ea85f90d0e121c2348169109205dc235883910e20fbc044402f80ae018400480f30146025409d813d109a00bc1bf81e108ce1b4407e832f0d4500be004806100ae04f4426837f00ba015c00480f300c204ec09e884d005e21cc051809503c200660b883ff00b6015c42c80d9014a028c0268019031a060c19883251072212412c8069016e066c42e8283050a0374521886a805f015c0518095024621c449b84ab10ea06140f08183005e2122030c00900ae018405c813f10cd02e602c891c80c3015c00480f300b2018202fc1a3024d0176565800900b2017402f891b027e015c079806182aa19fa02fc05d0476270402f8009159600ac02e8095001e02e409f810515c2167c2bb85bd046e26340f7820704c20bda00dc0950036003c04483b102e20182091c01b001e0fb424d8aa30761041605c813f00560174570859f0aee16f411b898d117e07bc13482068173017402c892681170254007808a810309a40f782810c7602041b485830b7e296455f821f058e0b64183408184d20202036c2a106e1017e02e805f12da01b411d896480db002402e805900be240c06c805b12ba25b40798acb11be028c00b859f050215d42e5859714f625c403681710172227c44a8abd02ce258c1848ab881730024565805f00ba25b4036817100b2240c06c80f311be016c4ae859f0aea165c53d857d0bae0a0405d8095001e021c13082a706de181402e88150a8d01b602e80591206036407988df00b625742cf85750aee16f42c98581017600ac082845300da25ec05c897307420e7c041889f046e2564561806f0cee0fbc4bc40b980ba006c00783b107ce0fcc041889e80db016c02e895d0176029404a801b001e006421183c503d2131c1d8895907ce07bc0418207113e0984131808703e6258a030c4530209017e03684b300da2b2c0048143017200ac07980a50146017402d827500c2048c03c817904120644119867d14c226844a883050602017c327857505ba168c4f086671575048e036827500c22b2c0048143017200ac05280a300ba016c02c804d00be15d42bd85970b4616ec0c38123134224944a8862b02e62aec0e2848505b20c241b4835d13c1048e5658009028602e4015805f0aea168c02e805914c21a04182830306021b0c35286ab0dca0acc09188fb05c2064c06d8173066e057a091c143017200ac02f85750b2e025402e805b001e03640ca812302e205cc043893f064629ec2e086b8830f01b413a8061159600240a180b900ba082444a88bd032a29840e34061959600240a180b900ba016c0c38209032a09c445e88a714c21a0411d88b100c20b641828277050228fc45d4277814a028c18a835c84eb01b45658009028603cc02e805900ae273c0a78a610d0109c60048179030e08240ca8acb028602e401580a300ba016c00b823314c226841388167062e0c544d989e1050628fa138c05b00ba26840ca8143017202940518019064a0cc4195825913660a0c51f85a714862782119c1950172048a104c00900ba016448d89251112298410441878146025400b800f030e24e40434209814a017402c801902f21a24192833104b21a64489826504ce245c119890a80db029c05280a3012a017402c806d032a064c0cb8199123623ec48f892914620dcc18a8363091a10ea036c0a7012a))) (q (q (ReplayFast.packedGroup 6 0x54411f81528a031c9c08087d6894f1c8c07e8714854f0d6c099427f85e20bd40da85010265081e23f805708f104a601f808e81770ea422f402d817609fc0f8802d04c60a9c0948204810b0d1415c830c8017129c04285ca800f09a400580070b8616f410340e581c2039423d44a782f2172a205c51d094d001620580048ba700bc27f84210ab5173e4ff83370bf5173625680d3095d172e44d8173112102160bb8934803700cc134801b0109172643381411239171e43281411231170601081168b7f12e42b08a7283f307e412c431d83620c7453745bb883211d22dcc1b708c2112c09945b381aa10e22d7c097015610e218bc40f062d0c3e15c830e835f06cc0b34143836e04da09ec143027a20ea0bac1750066020a073c0e7035d16ae1c6839e8b530f5c23f448b891a11ea0e2c48b038a11e21cdc52108f611fc1cd839e8b4f10641ee45a39406117a2d0c34d0709167e1018a5c8b3b0bfc0e98384809301242a6459b834e01cc0698a4e89bb069c0b341fb84b609640fd84de819313740644143828605044644599897213822cbc33906d9164e1e484de80030004365458f856a0c3a0c3c101059104160c584c8816b13740c34085816a0212058c0df02090206058808088b714ac22d456d81f615b22c4c047144604622c3c03b00cd16160808a1a8763011c1d8452982f628a450d435183be0d42092c52902490d4e22080fb08ae16bc0bd435186a60d440574583891a12c2165c2cb0a6115fe4778867027e2472185c33b06150fe6038807707f115f61c98a4107e904f60a1813d10810bce291851b05e515ee25e820d0a5f08940fe44378a5e10da2bcc1b906c514ce29987a88aef233c26a457584c60db22b3c3a70b09153603b854c8ac7158c4d488b304ce261a2b1c56304c609a44574563914609944c2428d851a096a2b0c28d052213822aac28d04b106be0d78132826306bc07381308a9f06c40b7454d871a009a1f1c3e309760e34264454b8a96238441f81411199152e2a58843028624122a5c13d027e213227dc4fb0e610e661cc83dc8a830bd430582f08a7f0a4c3ef4431812e10c20a3c52d028d13d627a87488a671e5419b87808a630cec1b744a99302279c1b589c4890f121c254450d856a2b12280c2f509fb03ac29344fb8e9a091c3b144f58ff6091c3ca44d9857e0b0401342c585860b12255c1b702ad0b16162802689531e0c1a2876c894f1494178449d93fe1e22244c78d13fe1de2243c34106761daa035c06b036e0bba071c0e301ca149a242c2c505e111562148aa888a711341ef44378a6a1f8a219c5ab0a9910c604d84a0882f0d045198144881311043e94405886610c405744018c36281a1ffc4b709a90fce1f4846087e30e8c23243ef8542173a1f4c0f305910f1e1508a01078e0db2165c5ff05950ef61e583e8872b0e541de43eb88520fa21f0c52b0ad90d961b2847e878f15bc30043c581d604d21dfc2a10c810eee1e58538876b13a417043b38136127a1cfc41907bd0e5e1828158870f004c01283b081870f2c06142dd80e201dc04980a1159d0a1e48e899910ce26e447789cb050e0b7409f80bb146d0e0e54b852f0a6614c43be437d82660bba1bcc4bd041a13221b9c4b709d213521b2c419093d0d5e25e81fc8347068c1fc43438cb218645034317871a0f7a189ca330a950c2e2e7854c85ef10ac03f83ea85c30a8428442db807e021a167c52d0b650b2629685dc8527120c3f0425f8a5a097a147c34104390a1622087de85071104139427b818e021a10fc52b043d058e0b1835708f609e628e855a84ef07fc091427581520782139c52b08a909c6020808e84df0774257426d873224ca12fcaa70a8d093620d80ae81bb01fc06e421f8cc2105c16586170a2e1162104c0cb011107ce0ff82c882cb113c0b2847a83d3103c1ef41e38caa19ba0e3c3ed081e117c224844707c9071620784ac83470f9420783fa83430bf4177419f94ea12ba0cdc1b106c50656310863c832714dc1a0854c83230e6c1f2418f820206362968acc830f106c14b81868187030c286850f09b2186c23840c38cb22a7430c80c28147139c051418784be00941f241698b6605fa0b0c53509da152a045c08b02ad057e10d84c8828f14a42958756828b13b44e4412b834e02ba093c5eb13fd049629885408247105c167400f885a003a08fc65d0a99032614b8500810b00cc042402b819200aa082c1a9028903de1a0854e80bf06cc02f40ef85260eea06eca0904dd03661f083df088e0e34232400589960012061c51308e102fe2108297015d02e621584a6814f282413640a5869e0c2a051c3350615025606382f6811704dc52a815880df032c046405588360a5c26e84fe800b001402a406b884206e42aa849c808b011408f4017802e2b2449d40619196219a02fc0ef0499017601d80df028e046202cc44708f5015e0d98120809b0d8c1cb835c806312fc1ea84de805f13ec05684fc805709cc00cc043010d002601e80668003016402e8001005e0f0c49685a900b2016c000805d00120184017890f00ae0f0c49683c1124608ec48c808b111602c401580f3003224bc2558151120a08dc0bc80811219006624084af005e01641e1892d0782248c240818504762464045888b0146025411b890d04d200640f083310d2d006602c805b005e) (ReplayFast.packedGroup 6 0x1176293839108ba0ec21b1c09f06c513f62468583082310442ad439780460f7a06fc15701be13f20acc1dd072d037e0ac80df02ad06d629085230a3603c40db81b50ab51d962a785828ddb01fc3764211889608423b1c6cb1545040e24681028deb10c425841038206156a376c0fb10fd1b9e2cc859509ee0f72372c0e302311b7622586d88cef19dc23c46d98432083401346c38d461b0a36bc34b05dd12f625d84bd0d751b5617f834d025e0bba0f3c09b0156079a352c53b06b61a92369c05908321b2a368c1fb09c51b2e22382068d8f1a8c29343b3812e0eca362c4470a4d0d0e0ae8342889f00ec232444d889a113c1ef84dd08f91aee08a86ba8757112435182050756119a361c20508c11b0635b842101491aee08580268d73077c17dc2fd055a0e1210ac21505f51a260ee868889071ebc24187b08d6b044c55146b3838205a603f81688c2b124c30a45d38ba615620cfc4471546122c246819e8147028c1df46ad81d20bba2d7c5af096101362ae81ab0099153e04d80ab03c1017e02f854f0ab51a96249855a8a9f2a2c2a74195848e13a41b9819505c1171e2e3896888c70ab435240018002118a05fc001017d04ae000812a8cf3000433c4677800219da102c0010409135600084d4883f000420f46ab80022942024c001009117b600085ec8c57000431546a980022a32352c00114e116fe00085be8b4700042d1435180020d422cdc0010b351536000854c89b3000426c440580021012162c00105891636000858c839700040e5421180020842057c001015d009e00080268d47000450146a1891a2a42229c48d0916114c23e469d94de11f234cc47d065629ba34bc4e7077d115e24684ac838b123406980f50a3a0712187c53b01a502560ae8457152a0c3a021c0430129150e2a1876e8d2b0ebc46b84648d27023c28c80410c350c761eb863b063a11f226dc48d0a42146c23c84db0d21169600085a481a70004246889901a61a4624685568d0b1a140364689860a0e12343c48d095d1a16300856f05c10e8e1d1845e81d303a4099468188d20f7233fc52d145d15d619b857513fd19f625b830c852f149423041f989be139414b81f88cf70574543412b80e604aa1b1c09d06420d8a282c9f30a0a270233cc5270cef113c22680268c9f1dfc3d383370f2518362ac84a0835b12cc0d684ac898312e413140d38ab612bc06984ac87ef02ac1ee42cb8e22193c3c987a70eca0b2c3fe431b89820944270417781de28e417840bf80ea02fa081c1b10636183206dc4830f6d014e06d817702050036029800c83c7078c0a2405780be015c230401987ee00641fa440182ba100233ac3310e490fa615a83e908cd19ce29d848d0ab519c603282408ccb02ec2908a988bab12e42ea4353837e0d4a2f4c15d08db0cdc2f48664882306ac329436188220d82220c15d088211b418746698b9a0784257466788820992253c667094e03ec07c87568ccf1c1437881010de9193e32787108ccb0cdc18742cb837a0b2a2f7c3d707ed0e6e264861b073508a64fe8229053216620b9c1730a61163e19d858e81db03b40b642058212044401340d381a60812266c5350999176e18285ee87db103c1f6418987a6176a0bac0b302e9032620d80c8811306240444163892a058a331c1170236011c55744f1853e13c4284464789da20422b6c8f914aa1182279c22709fd0ade557831715150996295856c840b105431540f58b9a10e42564069935e22e413289ba80a7014c3fa84f30ff1014e27584ed0fe500363fb87fd09d21fea003c1ef00a609a401980690b86001c2c085bd001a29dc10282b701ea0b22266c4b709e61332153c53b05e20a9c17a45ad87ae081c2278119008e00fc323426389ca137c14b850280f301e41318884859b0ad4166417b82ba06f419b817b0b5a0c3a200c3cb0802134a1ffc4f307fd19760a088388caf059c0b681b308f101e603c8263120e09a448846558026008408c4275813209d2063c0c70119194e332855a8c07091c1b945ef83b628d226ac3030226118429284490896180a186c4d50bde0c32104c03f04110226063803f011100c6012825904ba0a5c01842fb85760bec08782d68ca310a4408424d8046005408b405b80ee016c14c824c883f01dc20c841e8c9f1cb407c87648c9308b41c24169900605a22e4c5c912dd190627485068c7b091c042449f8372127a129c25309c918ee1eb84e489a306f4150896712d613444b046398196021a31ac5230a360bc2315c29b136d188e0178503083613921f6c3ed08710c0618083848c3712e426445ed81aa17b230bc5570a36137a2f6c29114b513f60da813881d303a427e431787da0c5a299c5ed0b1d002e005887a890f121c29942638c2e099c13188868c2f220c13289088c2b073c257460d81da059a2c3c0cf0b0d182e193832b0235180e10882d682a3056453e81508b9f0a842e74457888203ec22b4071848e01dc038807500e601fc456888f0796057435d45ff87520fe22fdc50309c50b2e15a82ca843b14b410e45dd8bba17ec4178263106517ee132826710a10c4604f809d06220d722fcc07700ea13922eec831109e09a442d418b8752062c54c45db804611340d7c47f035e11e20afc3af02bd175e25e820f153117561098a9888670cec21985308b971c2c215870282a7)) (q (ReplayFast.packedGroup 6 0xc8411f822f047608dc1ea837b08c2000a03cc4e700aa154c3ce813d000b06b42ee80790fce050400281f78df20cdc37b413d827a1cd42368732834704fc0dd819103461cdc0d6c2330de5068e09380e283231cb4327857081c7038c3cb412785420b84043863f0df2049c37b413f827e1cdc39a87330e2617a43a0413f827e1f3c3428796827f038c09ec6850fcd038e38e876d0f061e7c03f81f8810f04f446c884b027e23fa01fc1a3007e18e404383f50136064206ac53b0a4e11441c182dd0a5e009a023c21705f22a6c29d83f1065e130c3d740318aaa10c43d581ac8057011c29380e30062089421981fd08a2168c01580d50bdd066e10b82f915360f54023832f0642066c0898107070e01743fc419b8576085c17c8a9b07aa12e422e853b008e231c19783270b12066c1d386bb0e02026c03381f6872313dc27c88c70b2a27f41f7809700ca04e41c843ef803202bc30a843a87230fbc0ab41f982ba22020bcc3a70d75000e1818037064e288c09a817903f2071400185550aa216ec26f40038722000a0fcc5250a3e07e41c6810307ba16ec055865282f310d40f2854b0a86109c39186d30906197447a897f10e605e4040455581ea02ac33445318aa2169c26f437d84b213e4549436386c600c2178c2bb065e0bd453582f083372a6c08581150b4a0aec1978321064e111c3fd86bb044a07f412a819b06fa0bbc0db8a7f00b100c62d28031004d01760778a0d0aaa0174177419b833615e423d44f58ce202ba1b1c09d06c617e409982f289b7042c08a83b7804e0e441db42f185760bc41938a9b064229942194487905a0a34532863503f90d6629d8359044e0bc2219c2f500bb017412043ef942a09021e3c42104c50f0e27682e085030a041c1c6730d4a12342c783590c121a72140c53b05761a94246858f1132136c34e867900aa082c29741c5806e0a040e2803686db040c34380d305ae0d7e28e8a7509150c763b987690e2e05742384281891a136c350831d04f1070e0e181bd0e4d06fe0df81ef03861c9a0f7c6fb037e1c7205ec6fb03de1cda01bc4ab06060c9c05e804f006e1c443d3877f0ffa14dc1908793001a0d7c2194037865e0c9c25580bd06420c0c196804f090e0a041e18383028a19bc302836d054200da1e1c04f0f4a1db427a84eb0a6e047a1c1c04f0ef61e8c3a2834107dd078e29583be817b0c9c2558303064202f41c187f50e221e9c3bf87fd0f2614d40f1835f837a0cbc3964269897207f43fc41e38a6210cc2fe84e70bd61a3c2cc40bd864e0c841af83d5097209a4255823f045e08ec1c18487017a1ea4002832d0e9102f619384ab06420e0c11d8303065e078a002c2a1078e0db44c9885f137a180405e83c30ade001417041e38f3a121c1af832d006e0a844108a62806f1d1438984ed006e1bdc2de8732806f0d0401b81e30cda06f42b782e10de516f60de868489eb013c3d2876d0e6e18f43c1438b8fb61cf43c4877500a21e6a140c04f0e921e543fe87a90f0213d42e74233837a1c4a07dc0fb0e7900a60148179046509a61c9838b09bd07be140890104d2171a0e0c1c10de1031609a854a80671c8c32e848303de03142e185bd0da600cc53c46d38dfe20e223ac05908e906b60d681e10965168e2b082ae876f04542d1436186c20eda255c32706420d7c3e389ca811712ac0454645875e1b4a14bc29705ad161e08986450b0d183e11487a100c609020fbc0ad01361f5c15781f7048116de30785b68b0f161c25947f38fb61fcc3c443d5842e186a018c03107a920c604c809b0a0520be22d8774902b0a1455647f7850a11623d1c04f001a1fdc3d181930ef508863e482208f43186c2a681f8837f06fc0de87a083831c2c0e086fa8fc3013c3f047c7809e121a3b8c7210f0e1dc43e3817b0f2d0af615e84d9006220523fdc0230ff520b60548097055d20ae14283e0902b148c1ea84d8900709643eb47fb87b606ba3f7c45b0fa51fb624b87ec87ab0f54272436586ca11ea3f6c53f13b5199e394870d0fb2199c3f643538e5a1f743f787930e220d4c3f8453f8a7e1fa23dcc2470e351bfe37f88c28f57104c21c47098e3e1eac3d686fd0dda1ce2380c47504c5197643289c307862702140c88b0cba2282110c7c10f5610ac3dc40c5818a088414089c68dff0f0c45f4427884e1c2421486fe86f70e4c1bd8a92884f109c216870081b7125c06d47f98c3615342ca47d78c4613822a1c5430df9036e06d89da8f77138427180770b491ebe02386e48e47214c4c783c31319120e42c89a30786269208cc023002a046206dc4830f5e036c3dd47058286156a1f2c3e51399003e39187050fae06fc40b800e8fe7091c39e47b7884e1f3a312c0ad142112f600684bc87cb219c1e089d08197032c0c5405f8896017a065c5ff0752159c0d180410002175c043809b01960f94312458f8a761a420b9c58f02e6286a3d8c5ff03162a6408481110d511e3610b8aa50ef908462ff81130421086e0c583a90bae086c000477d86062a7a3bccab50ab90eae2ff85d7075602ea3b7c5ff075202ec1bc83aa85130ea4550421187520fc4144821108c91b4e1d384d8897b00bc4ee43f1953217fc25e818a8207147c081428988920fc2040c0290101001614480048b7f231c2df46cb8d960f7c05581210da5040e29281030915) (ReplayFast.packedGroup 6 0xf4001832d002e0c9c002813b009e0b1c10b877d0f3a1f9c28f8523058203b400984c90a32021c03c87c9086a00a44c788f512fe230c4da8955006a02cc133805280f3004c30a813902aa08f403c40878f7a1ce43d687bf09d2078a01ec017065a0014027807109a9005e196819b002d00a60f380f0802f005c001832d000a0c9c10b84b907aa1df41c38a230a4a147c30785a3105a08f40688150802f00141ea88c70c8a1df2002c017000a000c04b4005800a005e00b804f064e0cb40f280f30252021a002c327065a0014027801703ca2a8c38380890ad2023c00880c4802f001401e832701b1001600b80f3005214ec01e832d00060aec0bb8005009e03ac1a9882b026a1fcc40e40eb809e00f4014832d00e2005c29d80030576042c08a82a7044a0eda038c6eb0d1a1afc34f86cf00e21b8a04bc217153500a600b8005064e013c0798707065a1e7409480eb012d005e00b804f0e0e1c943e9828504c9005e0028003065a0c9c0f2804f0f3a1cfc383872503861f1403f829704e2226a002c32d007a00140018029002d038e41587d28127085c027822d00f3158c39f402981e6013c3f380fb0269005e193804f042e0b5c54d851f0f3a1f9c07d8078800b0cb410b803d0006013c193801705762a6c29d86a5021605dc1f182a7044a136c04981e10009005e01e800301c617d4193804f0252085c2c38555092200a42e484b30b66005a014c0f3024e00a2071c21700060a5a01ec0e305a6038c16082bb057e149409f8103035e01dc1ed8027009e0c9c1ea803d027904fe19680e3057e147c0da83d50dce0e342ca40e381c6000c10b83d50b120b5a071c13f065a013c193814101e604a40cf81e5010f020439f80870e4a038c3e24141827e000c16b84c7154104fe09f8141023207120a0c13f065a04a40798327009e12e40dc83d50336025c22e85310aaa079404080eb010d04fe0018a9e826f28b40d1864e800b024c04f82af000904d641586590faa1f6c3e187d90c420eea07dc52b0fa503c60f5841081d71dc40f2872501c7070c0b4408981121f1439281c31142238403f80fa81b31a1c246854f089a114c23c839709b902f60de872481131cdc38e87970dda1e6a014c49104ea163401440878de61c0c37886b30e1502060f280bc80f306b42b581a3066a18fc1b5887c80bf009c04f83110ba5000e16a80028067022410484b28053153c09480f314ea00a42298096805309d412d8562802f1c4437986fb0e061bc437e82a1085201fc4028aa88027283c51c855880070cb41978002800b027c050868d0d061b2434f86eb0dde13fc26840038642000c11f82f9006e0c0c0278327058e0b44002801303f204f450f814301d611ea009c23b002e0d4c0f280130e7e208c40b82a103dd005e0f287e7002608fc117823b046e04141f1851908c22034411881b10322024400851d00be005c0404005847e08bc11d8237000a00a424680d3095e031c13a8079009900a611f822f047608dc01487e7010e15540a0841d092612441a481bb018e09d41ae84ff027e1c242828483099600ca002c005091a2a8454583a701b207a43b24005894604142618567075e0ee40028029010e112c0784087828604dc0d485ae805305ac0d381b30b5d001628c813502da00a40fe802706221ba437586ef09d20012014c16d026a146412d8a3904ea064401480e30e6d00a628c8233010e00a40fb81ac8053202c4078813100a00a43ff423385421cfa001c32d000502f605e8736836306c40d6ca63035a28b20e2c3b107a9004e3ce85470ad6181431f873f002628020dcc3a707a906d612c8a0d015202b427c81b4836306c40d141b58c1a157a0d8c1c303ed068e2a38a2d0c0a01b439a83370e6505ee1ea826907620e1c1c6837c824f1a3434186bf0d621b240bd86e2817b1c743cb81ef02d1025e39b87350de61ccc389817b0e81004e2e581c300d9000e117830305f2013c1938321065e0b540018093013a2a3c188868d0d7e1ac40f088788007049c001801105f20c0c1908327006e0cbc027823f05aa02f409a80130d2207e2009c1270006004417c830306420c9c01b832f009e08dc11f82d5017a04d400982d109f209640d1852109ca11cc3298097011a012c1f684fd03f1068e29385f1035d049e001823705aa08fc19783210a360c9c02782f9060600dc11d822f002202f409384e10a3a08cc246813d826a07e2093c51d0aa201e423d808d012e059a05ec0150026049c05e85570ab2169c50684e2817b12e405e4127802a146c29880bd0c2e138409e855c817b005400984f909ee09641ee84e48007000c05e82f9060600dc193832f024e0b5411f804f038a07e205ec00306420be401b8327017a155c2ac81b906ba02b414a84e109c612fc1ee40bd85f200dc0018303017a049e1718704817b0be401b84f709f2139c190832f0006049c04782d505a208fc117823b046e0c0c0278327072a02f4002835d0346149c1cc84e4834706d42d240058f3a001409f412782d606c40d9855a817b0c8417c803709f20964010832f02da090c27382d5047e08bc11d82370606013c19381a306ba06ac3f380bd024e1cfa119c77908f507e60f281418a961c1a03cc51d0aa211ec23c815b143e0e4c03c413d941a0a541ae802507ed000e197808f05f2146c28e82d5065e)))) (q (q (q (ReplayFast.packedGroup 6 0x117c1d3820482af14840af86a2828b1064258413f8d861a8c06ac3a708bd031625c813f0c3502c611c84c881531c7c394872d0e5e1c842768650810f045c321802102a9004e18f8093075202a40098379001a00bc296825d09f6207a02cc0930a5a004c3f384370a5a0da416c85650c5a18bc2b7816b00b2003418985e7034a021c3de89310f95021e0ab87bf01aa1f3202cc4b9007a12e429685650ade18442a385e300b21ef438687290f1e1f2c06280f9059a0e740b440598cb228142b2856f09da191c0a281610a12108c19a8481053a12c4177840b01f604cc07380b100420164043416b8e721cec06a87448027024c1d480a9002600343f387e9086e0c4c24088d105b623741fd40a987520de418f80930972200c0aa80a90c86119a0b4c1ff0c35055e266837302ae171452541578c060dcc122834682ab00f436b880282a712e43eb4151896e2272020c04104f5038e035853b063e0cac07180c301b3036433286dd0175052625c8ad081c7111c25c86c501c61a54162414187b21b4209fc387100504f639581010fb504e639e81010e2504de17984e4826b1c4c07c86f2824f02941a7812705f6011a035c6b70d820d3c05281eb00d61262043c08708c9049e24a86b6823303c4545406b8c9201aa08ac5210a4a09fa089c12f039e055a087c2210fe21edc3e040bf95222b4431d85a9076606cc05f410b888e0d92049c34f0d821a9435c8093015d041e1a786c10d4a118c344410387a21b4207dc1d10b4103c61e384de8053107c01440ed866a1a22049c34f0a76029417e84f9044e024c356408b860a077432d826f0826022c075c0cf0871038e22387fa81b311241d140c7815a1302037c51900de031c094808d15421bd206ac4ed1261032e2a68676818b24c41f584e70b25030e3b18aa3155e0e34365409785fe025a05ec22d0c6902ce137865b0ec629b204bc089048102562428a6905dd024e17e851b0a460d3c1ac85d2811f0774180408985fe0e140a481a0810313c41274079849a1b2a039c1dd02a501760e681db00b901c61eb8ad104a6098c21080ab0d3900661eb8ad104c620c420a801880bf0f242738a9280bb231c023405381560f7a023c4f909ee02ba01fc43513ad00de121803187921652015c4b70801004e14480ca801f1cfc03f87c4800b1a1c1af80d280070c841978005006e013c00182f90979000e002800f0006013c1ea839d00a5000e001803705f20cb41938113021604541b1820b07e1003e002803705f2025a002c32d001e004c10a8005000600fc0c482810062044c08382150a760aec0018327042e0b7435484c9005605dc06a403f809e003c018811301e6038a018c01305761df40074013801e0c9c0028003009e085c108801301e6043c0838031007e0db416e86a909920e7422d882f0f121f643cd87dd0fb61fcc19b82b909d219f201fc4b907ae0e445684031801e000c1088327042e013c009810f020e00c426483f90d5100c6079839d01f600c45178547145617cc3fb838a80630e743f3873f01f603cc3ce8a2f0cc2151c1df8a2b0c3a17cc2738a930b320f2412184890812116424e831c8027000c10b877d0f1a149428f8523057e0b041d283ad0f42017a007c2170026001454d80f305760d6429d83270006013c1f8805d0ba60d6c32182f5007e079416e800f0fce0c9c0f2803104621722018c04f0de600c437e400f86a620ac00787ac807f004c00282bb0a76000c02e8a9b07e204641c18a1d0a4e011c01f405d842e0fc41ea84b9118e0e941d686e500ba0b5a018c003042e0fc4027832703ca00c4007852b0cb218843f1878b0c061f9202ec52309b20eb42644031842e0fc41ea85ad075a0af416b4013800a013c19387e7104a004a002c32d046e0012009c79d026e06b405e81f6800b0c0c19382f9009e00143f3823b0f3a1cfc150882303610016001830307e20be4027832700260d84002879c8027034c24686870a3a19a40d3847a800b08ec11787e7000a0a843338823132a270426583be800b1ccc39a87130e7a1cdc3798741066e0252001c32f064200140098003095600c402e82150576085c3be810700e601e452f405d8d6a004a029c0f30fdd00c601880050026000c255832d0576085c0cd82d7025219542c4825d09920e6c28d80e101261502018c089022a042c0098003000a12ac196821703361b2c1d380728027085c00180050956013c009832d011204a40798031073a13241bc851b00ba024c178403180a61f4a009c217000600140448013064e12ac08a81130216013c1968071025203cc15d86a9099205e4018822503fa14fc24b81e50102121c51c84a88113000c00280970955004e00180050025021e40180ad0e0100f611282271005004e255832d03350016196803d000a004c0898107021e021c29d82bb009e297c10b8073099201c43544087864e013c01e80050026044c083810f01e6085c0718079010e01ce1cd84c900e61aa2043c39d14be20bc22d82b10fb61f643cd87890fe61f7425b84e9066e0c3203cc51d0a36132410383870a99014e2958814807b0cb40cd80050026041c089810f042e12e41ea81c5070e0e3c11487a10a3e05ea009c00500260aec3be401782ba030a009c005002e004c10b877d0a4a147c29182c1099206bc1c683df0b5600a620d85568027) (ReplayFast.packedGroup 6 0x142c1df845501821094273828b0f8a162c2cc8a930292160412183c90fbe09ac05381ff02ea2a6420387d280eb055c0af846080df14b413b40678c061f8a032c2b50a5a28bc51381f300bf10ac30d839d0c52017c408405d8eaa1c5403f873080b7016c326865f0dbd016e2a286de80ab013c253404d80ea01dc04f80a10bf501260df81c0808f111c536404580061d6a014c32b04de196c5368029038e030a011c56b0cd617f451785e506820a3c1b782a50045010e2ff821a808317fc06c403b85961cb2014c32b0165008e159819301ee097c16f840d03321642008c3cb02ba14a42998a1b032e177c2ec85e10c5e186451085b1140e11bc542817d0a26110c2228249049601f403d84d3081a291a007c00f0e4900163438899091a004400281d70302122c23e851d009200a402e4005802200140088003091a039401d889902c6034c28e84790916198c25685cd029a166c1aa855d0046011c02d82b7008a0902008c30f0021008e068848d0ab6157428e829108f2106c021401180221234011847d08f2069c28e855b062a194a011c011091a0104348855d0a3a122c55a859900aa008c18a804c8047075400180ad06aa1374011806f07bd0156246804100221574348851d091606ac02a80cd02390156008848d008215740d586910a3a122c0018307156a166402787e3143e115c2cd86690afe0d5419886f30df61be438781950e21010620d8041008612342e6404391321234095862b04f2122a020c41b009213e428e848b00820cc419184dd004600f41ef40418836012428e848b091a13e428d851f0532015402085f7095901060018011113212341e98183066605940208065062e1b6426440418082010c2644065913212341fd83ad019608341ab401180f2123434381d9063e074434e889906a215740ef80af0ab6147424584dd002229d4148805b0d6e0774032818500ce0a1a03cc48d063e02ac03c8583081e1a6203cc0ab091a0c7c0ec869d08360ddc2ae40718a5a1982037c03d066501ae080821e803300643a540658262050c1e2847a80bb072c024c48d0d220a6c2ad403b8076052c0018116807b0c8c109803d0f62013c0018048807b013c02e84c30976084c198857d0cca000c08d84a7007a23bc47888f3047e0f0441f405d809e084c54c80030646012633a803f8f161f4c0c78760807b0c8c33a87530f5a063c3c240398072151a018c537007d00b6121803108e10086296889d0a2a0b2200cc71902021dd2005c469092d001e19488c70006000425c88c7003a0bf418f8369009200f400586d500420834161857b04aa019400381d302ce05ec1ec8019021600b2003c3fd058615ec12a837903da008425c803d06f604ec16c805d092e05bc03584e7016a001c4eb899912de27544a487ed13b60304252846b012215cc3f5406b892e2a4c081849b009e01ba02ec25500ba0502032c46309e9017623482550192140c00380f102320ff41c389d113ae25bc4ea89db07ce0304252838903320f3c2db81c88093231c00e82fd014a01ac02e812680170bf400e837b09720c7c0aa803d100604b4097834b018e15842ce8097081602240b3804906ca002a00ec003003a231c000401d918e0774194801d069a0d2c1a7831f00ca12cc3688415106202ba016c02d018901960ee84b300ca0074176834d00e20bf4173826d025a0ba419580030696103c20280eb07ba090425c86c5008a0562032c01d069a01c40ee82fd06560ca41a5834f00ca176c35540658962106425080af07ae019406b8129029d01c61ba801d85fa0c7c35c8329003a077404782a900f2041c038812f08c6021c36886ab0289021e2f68421096101e603a8077017a139200ec2fd0006000403a801d00ee0274099813680e30bf418f81a105e600f2037c53f021e2762034c1390e61016612385771435012e3d981250f6900fe31e8345023d00e630285e30be605ca00cc071003100b62ca80c703e9004e296812280170f9406d4007882a140a000c04f05fa0004195811b02f1000617e802d022a016401f831f000200e411e823902d60ca419580990136077c06788310dea12c40098069000e039c03c400785b2119400584c308ee098c0fd800d133626bc4dd898b1172001c525403f85fa012c01f40598a760d3c04a86b680971fb425e84b9017d000617e802d00960ca418f80930656004c03780690152083410c8235098a131c07d8001010e097402c40a985fa0cac0378115063e090415480a901ce0a3407140e78972200c34a85c081530dd41c082ef01ce002a034c0a90a5a1c52016c231005a182c027832b00d200b2071c02f001a26bc4c588b904ce1cfa034c2fd00960ca418f80ef0126089c116822b01f6004c0378069075e130c043862302ed01a630d8059805e05da025c2fd01b200fe087803e805b0bf401688ef009e0cac253402d809e0cac071832901260894116802d05ca0bac115818b00de012c26183af0d8d012e0258000805b0bf40718329063e03bc049822706d20e1402c822b02a60414017800d008621a44dd898b00d226bc09a802c80b30bf441e88eb05fa038c04987e906520c7c07788e906d208ac47180590059038e17e8aa301c605ee02787ec81c70bf40714179894e23ba0bbc00d00d21cfa08ac51d022905ae0338009089d0586296850c82bf)) (q (ReplayFast.packedGroup 6 0x19fc5138585065602fa002c00500320c24001813d025e050c29686610c26013c05f8059001e032454183c90cc2184c023803700ad0166194800880a7014c04a404f86560022015c33101910026001813d005600241f480188057001400c812f056a0b240798aab0c22050c2158009073a026c1de8065022d00260018005028e19843138143001204c408c805f00d2022421f80b9016a18a2004c003000a128c0a180770012045c0a385650ade1904022400980320ad400482c9010a00460018331009d0026002814300ca0062002c143001201c4008812f0662045c02280050796000c00c84e90a7218bc55585650186143c015401180061d6403881170a5a01142748080801301c408b801900060024008875900ce043a008c0c9010e001408b8019048e14b45558ac7150e05842a385d10c5e17f42f180171416135c095812d079a0ce4544806d0b3e10f2004c045002201c400481170032043c0018759056a13a425b805911aa03cc0ad832b02d602f42b38094802301c400481170032043c0018759048e004431b85f3150a057403f401789d20112008c11701620062004c0190006045c0028011048e0024098832b002e030a004c0190012286c2ef862f0163180c02240118012001400c8003018a04cc0a680110656048a038c0710fc1020603b881080e3000c09e804501620014038801902c60984267809f031a12d4555867b01fe15bc04040b1816201c603887e080ff0cac0934071918e01fc03840b18006013a039c325027d00660a180b10192021c0978019013e14b403940b3809e045a013c449004d011e01b804705ed01ce150807280af02f402b80b281630c8c09f409581620e7c04a40a5860a0002042c135020204a2029c0e10cae014c09040398646049409b81030a5a00e407240718116000202fc119011209ca01bc56500be18440ff82f7006e0372034c0890505009e01382570f76139402ac41b0d01013e04f80710279011e1e58116804b040c08287c714c5000618f8003004a00040018009027a01a416440258012056418f818d01b5006618f813e80130cac00180090032077402a40198656011c00c8101017d0066001800906560154027831f008e0564061811d00fe00642578025000a1204248844108c603b2027c003027a0cac0018047014a0c7c1958101019a00240018329028e15943178085022e013c1ff8044810b0cac0018009028e151c2f9801d00320d1404285370486179c2738598814b035c08080ca80e7025c554404780120512012c49304dd0026004826f02ce0cac0018024801303cc0ba80a5008e059c03981df03a2119c23080090a3a1484074857e80e703cc0528173008f196c2308073008d02961958491092605d407980a502de15b446940a582ea03cc052834f003a13cc205846082eb0dfc079830502e7059c23384b3095e285c2dc854a82df000c012816681f3035c07c80ca813702f42304031813600c202bc0bd00ae117c2d580b0817300143ac875f090202e2025c425009505b6217804a82cb10b4025415188d205b204ac47b012902c623f8094813b0f6404a401f891e025200ac09d002a007a047c4b9016100c606b8117023a00c408d8165022e0474267809b01ae1d7c022802f0a6a0544413808f05fa047a02ec52d00ba201a034c2b50566038a027c04f00d105ae02785008133013c04c4093809e024a012c04f0049019e027806680bb013c02e4071809e01c2030c04f00c10066027801882cf013c383400f809e003a024c04f009100fe027803e82cb013c27d403b809e00ea0b1c04f0ce90036027800c82bf013c1494159809e1a9a0aac04f0d5d053e027868a829b013c34d4149809e1b820a2c04f0fa5050e02787e68283013c3bb413f809e1e2a09ec04f0ec104e60278782826f013c3d34135809e1f0a099c04f0e7504c60278754825f013c3e2412d809e1e5a095c04f0d9904a60278720824f013c3934125809e1cb2091c04f0e25047e0278750823b013c3a6411b809e1d2a08cc04f0ead045e02787e4822b013c3b64113809e1d1a087c04f0e85042e0278736820f013c3a44105809e1ea2081c04f0ff903ee02787d081ef013c3ca40f1809e1fa2077c04f0f0d039e027873481cb013c3c940e3809e1daa06dc04f0d7d036602786bc81af013c3b340d3809e1cca068c04f0efd033e027871c819b013c38d40cb809e1cba064c04f0e7d031602787308187013c38a40bf809e1c9204dc04f0ece026c3af40bd888e0252014c113005102d61e480b388f20252054c29f0b2d01a603487f309f604043dc813c814315ac2a384b50bfa17cc2ba409f8f3a15143258003158e1d3a002c005012900963b080f90e49007e012801f027d0276126856680e709bc0db8072813713ac3ae40798b0201e204cc4ed0fc5025e214804a8037006c0bf4095809e1f7a049c7950f2613ac3c8400180060002047c2a10615008e29684170045019e29685650c5e019a043c04f010d02261d0804a810f000c3b0407d841a088c1204045808a01f43f1407f820e024a03ec8930a89016e164851707c1004602d80108047016c011407b80b616d203cc05b0b1501de027810e80c301840a78706805b288430c815d005a2a12038c73f0fce016c25c82a1043a14b42a3860500da065c2b2856f0ba201c430e86db0096) (ReplayFast.packedGroup 5 0x8e2eb81570175007600280fa8033000c00e8019019204f429685650ade050c02280050786280404b80fa803b000404f400d80120ad41f9400780020cec04f40018002006400240018002001c00c802f001a10d403b89fa803301040044001800e002405280010cb609bc2098019011603ac002831f0051001e0048041000d0066004876f0001001e00c8007003a022a003c00700ee001421a80450006008c15582ad065602340134023800a01dc21a804d0032011400180250046074c1948693004f017407886470285008e0118019060a0e140028625015602b4004853d0972054c18c82570a4e081405e844b004e23e40318060804b00240118005009a0064182802503b60734057802b013608140a5807c8057001434080c6804b001400c8305070a037c24f8005144a00242cc808f15260d9c23a4019800a0114000843500ee20a407880190285008e004844901a9005e05e80528013021c004831f027e005c15a8145030e02fa00cc4ed0101005e1958008801f011400689c88013050c0048087001e033c3cc8019002d00260078025029e021c004813b0a5a151c2b586050c7e00ac091802314c500ae0b18025802e021c0a28019820201ac1ce81690025005e00780bf0006051c08b809f007e0c8c00b83bf0191004604b8810801f0044198800300e600641928143001e0b640648031056a045c1238045001a12dc301830d11aa18cc3188a270c0e18fc52e82010a12141c1da82a30096041404884cc80330c940a18171003204e41988003023a002409d814701ce03642b58a630bfa18fc011c06d032e01142788a0101820594025807a8033000c0a383310286196431080190216011430180b28033000c0a38143001e00ac0518a62801f0c9401a87c70032003c1988047004600dc0684023801e00d419881410f8e011c2968023004a041a023c52d026e045408285370132179a01ac019001e00d40688137066200de089852d014100d604f800f0a5a006432c8621144200d4198803700a2032201bc0b101a500d6007852d0aca174432c8a210ad618fc00283e702e2045c01a8155006e090c5438a45033a0ce4023833101a60a8410180a714020efc05b8083080601e2023c26b0662034a01bc52d0662034c34b8598806b14b42a385e30cb228842b585fd066e097c4ff861f0152298c01a824e8033003c09c80e5003205c419880e7001204ec07180d90a5a01142b5821d077e2aa42fe833d067e13bc0b2816d00f60dc200cc2a10662039a007c00f064a000c08e400f80060cc408f811b0ebe051c19b8a63018900260b3814501fa016a002c019000600140048145027a))) (q (q (ReplayFast.packedGroup 3 0x15ac31f800d01ca03bc04980970a0d00360028549027a14b42b5866b0676003a005c1490006003400c8001001610d403b8331009207944bf400b800a15240068009086a01dc00b809b02be002c4fc4017801a01dc00c832300120434084801d074e081401180170636139c09e852d1022050a011c077086a00142a480190646057c005815112ae058c0ae813e803b002408881090d5203cc09e806f0991003600c80230011001600c8003001a00f4002400d804a00640048323019603dc09e802702ce0eac006801c804f006409e832301ee009407c818c801b0024296800d156210fc05e8343005a045a012c3310031) (ReplayFast.packedGroup 2 0x10dc2768011000e179a008c019000a13b4007813d0a5a0c8c00880ee800f001c002400f801200642ea800d803200142a4813d0a5a00041918009022e00341f38331008600e4079856b09d6004c1678021031a0b2431f866b0a1207c409c80cd0a222acc1b5801a801b000404f8019000a152409e852d0646)) (q (ReplayFast.packedGroup 1 0x3425c800b029200540008075041e0c6c12884e500aa027404d80f50066007c13e85bf0ac216342594001800200142a48019064600ec09e852d008a) (ReplayFast.packedGroup 0 0x300320cc400780090032)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15729 : (runProg 6 (evenMask 217) (s15729,get4 s15729 0) p15729).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 43] [57] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 23] [57] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 43] [57] 0 0 (by decide))
  have Z6189 := (m.poolC false [10, 23] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 43] [57] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 43] [57] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 43] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h44 h46 h54 h61 h64 h84 h94 h107 h108 h114 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u50 := (R u114 Z2560 114)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u114 (R u84 Z2696 84) 114) 116)
  have u120 := (R u116 (R u114 (R u84 Z2705 84) 114) 116)
  have u124 := (R u116 (R u114 (R u84 Z2707 84) 114) 116)
  have u100 := (R u116 (R u114 (R u84 Z2708 84) 114) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s15729 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z6013 u44 44) u108 108),(R u1 Z4 1),(R u1 Z4 1)⟩,Z869,(R u7 Z1986 7),Z3617⟩,⟨⟨Z268,Z6901,Z268,Z268⟩,(R u7 Z1135 7),Z2401,Z4022⟩,⟨⟨Z459,(R Z7192 u28 28),Z459,Z459⟩,(R u84 Z1428 84),(R Z2875 u120 120),(R Z4856 u120 120)⟩,⟨⟨Z679,(R (R Z7483 u44 44) u108 108),Z679,Z679⟩,(R u94 Z1646 94),Z3373,(R Z5508 u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6497,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z940 u20 20),(R u71 Z2023 71),Z3757⟩,⟨⟨(R u71 Z326 71),(R (R Z6942 u44 44) u108 108),(R u71 Z326 71),(R u71 Z326 71)⟩,Z1197,(R Z2453 u107 107),Z4262⟩,⟨⟨Z492,(R (R Z7261 u44 44) u108 108),Z492,Z492⟩,(R u126 (R u94 Z1533 94) 126),(R u121 Z2961 121),(R Z5010 u124 124)⟩,⟨⟨(R u7 Z722 7),Z7613,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1723,Z3430,(R Z5636 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6753,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z1017 84),(R u57 Z2089 57),Z3829⟩,⟨⟨(R u7 Z343 7),(R (R Z7023 u44 44) u108 108),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u121 Z1271 121),(R u121 Z2551 121),(R (R Z4434 u43 43) u107 107)⟩,⟨⟨Z551,(R (R Z7328 u44 44) u108 108),Z551,Z551⟩,Z1560,(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z5290 u124 124)⟩,⟨⟨Z774,(R (R Z7714 u44 44) u108 108),Z774,Z774⟩,Z1822,Z3498,(R (R (R Z5705 u100 100) u120 120) u124 124)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z6832,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1076,(R (R (R Z2185 u108 108) u110 110) u122 122),Z3877⟩,⟨⟨(R u65 Z418 65),(R (R Z7078 u44 44) u108 108),(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1364 u28 28),(R (R Z2767 u118 118) u125 125),(R (R (R Z4616 u43 43) u107 107) u124 124)⟩,⟨⟨Z621,Z7423,Z621,Z621⟩,Z1602,Z3317,(R (R (R Z5388 u43 43) u107 107) u124 124)⟩,⟨⟨Z805,Z7777,Z805,Z805⟩,Z1921,Z3569,(R (R (R Z5800 u43 43) u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z6085 u44 44) u108 108),(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z888 u20 20) u50 50),(R u7 Z1995 7),Z3642⟩,⟨⟨Z295,Z6910,Z295,Z295⟩,(R u7 Z1148 7),(R Z2426 u43 43),Z4094⟩,⟨⟨Z470,Z7204,Z470,Z470⟩,Z1447,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4886 u120 120)⟩,⟨⟨Z689,(R Z7524 u28 28),Z689,Z689⟩,(R u1 Z1672 1),Z3382,(R Z5549 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z6673 u44 44) u108 108),(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z969 u115 115),Z2042,Z3763⟩,⟨⟨(R u71 Z330 71),(R (R Z6967 u44 44) u108 108),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u84 Z1213 84),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z4336 u43 43) u107 107)⟩,⟨⟨(R Z518 u43 43),Z7275,(R Z518 u43 43),(R Z518 u43 43)⟩,(R u126 (R u94 Z1541 94) 126),(R u62 (R u57 Z2966 57) 62),(R (R Z5049 u115 115) u124 124)⟩,⟨⟨(R u71 Z736 71),(R (R Z7639 u44 44) u108 108),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u114 Z1755 114),Z3446,(R Z5652 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z6775 u44 44) u108 108),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1038,(R u121 Z2117 121),Z3858⟩,⟨⟨(R u71 Z363 71),Z7042,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1310 u28 28) u30 30),(R (R (R u114 Z2611 114) u118 118) u122 122),(R Z4464 u124 124)⟩,⟨⟨Z577,(R (R (R Z7358 u28 28) u44 44) u108 108),Z577,Z577⟩,Z1579,Z3211,(R Z5312 u124 124)⟩,⟨⟨Z783,(R Z7734 u28 28),Z783,Z783⟩,Z1871,Z3505,(R Z5736 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6847 u28 28),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1088,Z2295,Z3881⟩,⟨⟨(R u65 Z427 65),(R Z7108 u28 28),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1384,Z2826,(R (R Z4704 u115 115) u124 124)⟩,⟨⟨Z647,(R (R Z7440 u44 44) u108 108),Z647,Z647⟩,Z1606,Z3326,Z5421⟩,⟨⟨Z809,(R (R Z7793 u44 44) u108 108),Z809,Z809⟩,(R (R Z1945 u46 46) u54 54),Z3589,(R (R (R Z5816 u43 43) u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6245,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u114 Z899 114),(R u71 Z2010 71),Z3675⟩,⟨⟨(R u7 Z317 7),(R Z6922 u28 28),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u71 Z1165 71),Z2435,Z4194⟩,⟨⟨Z481,Z7227,Z481,Z481⟩,(R (R Z1472 u30 30) u61 61),(R u57 Z2941 57),(R (R Z4901 u120 120) u124 124)⟩,⟨⟨(R Z700 u110 110),(R (R Z7561 u44 44) u108 108),(R Z700 u110 110),(R Z700 u110 110)⟩,(R u65 Z1695 65),Z3388,(R Z5582 u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6719,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u116 (R u84 Z1006 84) 116),Z2058,Z3803⟩,⟨⟨(R u7 Z335 7),Z6985,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1235,(R (R Z2504 u110 110) u128 128),(R Z4364 u124 124)⟩,⟨⟨Z540,Z7294,Z540,Z540⟩,(R u126 (R u94 Z1546 94) 126),(R u57 Z3020 57),(R Z5206 u124 124)⟩,⟨⟨(R u71 Z745 71),(R (R Z7663 u44 44) u108 108),(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1760 u100 100),Z3456,(R (R (R Z5673 u43 43) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6795,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1056,(R Z2131 u107 107),Z3863⟩,⟨⟨(R u71 Z368 71),Z7056,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u94 Z1315 94),Z2735,(R (R Z4554 u43 43) u107 107)⟩,⟨⟨(R Z594 u108 108),Z7378,(R Z594 u108 108),(R Z594 u108 108)⟩,Z1588,Z3254,(R Z5350 u124 124)⟩,⟨⟨Z794,(R (R (R Z7750 u28 28) u44 44) u108 108),Z794,Z794⟩,Z1900,Z3531,(R Z5752 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z6870 u44 44) u108 108),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u94 Z1104 94),(R (R Z2320 u46 46) u61 61),Z3895⟩,⟨⟨Z436,(R (R Z7148 u44 44) u108 108),Z436,Z436⟩,Z1389,Z2832,(R Z4749 u124 124)⟩,⟨⟨Z652,Z7454,Z652,Z652⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z3339,(R Z5462 u124 124)⟩,⟨⟨(R u1 Z817 1),(R (R Z7819 u44 44) u108 108),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1957,Z3595,(R (R Z5850 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z6385 u44 44) u108 108),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u114 (R u84 Z906 84) 114),(R u71 Z2018 71),Z3733⟩,⟨⟨(R u71 Z321 71),Z6934,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1174 71),(R Z2449 u107 107),Z4226⟩,⟨⟨Z488,(R (R Z7244 u44 44) u108 108),Z488,Z488⟩,Z1484,(R (R u57 Z2948 57) u61 61),(R Z4964 u124 124)⟩,⟨⟨(R u7 Z714 7),(R (R (R Z7593 u28 28) u44 44) u108 108),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u65 Z1703 65),Z3424,(R (R Z5608 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z6727 u44 44) u108 108),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u116 (R u84 Z1012 84) 116),(R (R Z2079 u100 100) u120 120),Z3823⟩,⟨⟨(R u7 Z339 7),(R Z7000 u28 28),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u57 Z1248 57),(R u121 (R u114 Z2538 114) 121),Z4394⟩,⟨⟨(R Z545 u107 107),Z7300,(R Z545 u107 107),(R Z545 u107 107)⟩,Z1555,(R u57 Z3033 57),(R (R Z5256 u100 100) u124 124)⟩,⟨⟨(R u71 Z751 71),(R (R (R Z7693 u28 28) u44 44) u108 108),(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R (R Z1815 u100 100) u107 107) u115 115),Z3471,(R (R Z5691 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z6814 u44 44) u108 108),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1070,(R Z2161 u46 46),Z3873⟩,⟨⟨(R u1 Z389 1),Z7071,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1341,(R (R Z2744 u54 54) u61 61),(R (R (R Z4610 u43 43) u107 107) u120 120)⟩,⟨⟨(R Z598 u108 108),Z7404,(R Z598 u108 108),(R Z598 u108 108)⟩,Z1597,(R (R Z3259 u125 125) u128 128),(R (R Z5383 u43 43) u107 107)⟩,⟨⟨Z800,(R Z7760 u28 28),Z800,Z800⟩,Z1911,Z3563,(R (R Z5781 u115 115) u124 124)⟩⟩,⟨⟨⟨Z247,Z6889,Z247,Z247⟩,(R u94 Z1116 94),(R (R Z2342 u110 110) u125 125),(R (R Z3939 u43 43) u107 107)⟩,⟨⟨Z452,Z7173,Z452,Z452⟩,(R u84 Z1422 84),Z2866,(R Z4824 u124 124)⟩,⟨⟨Z663,Z7468,Z663,Z663⟩,Z1638,Z3353,(R Z5486 u124 124)⟩,⟨⟨(R u65 Z854 65),(R (R Z7843 u44 44) u108 108),(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R Z1975 u110 110) u118 118),Z3613,(R (R Z5869 u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6041,(R u1 Z5 1),(R u1 Z5 1)⟩,Z881,(R u7 Z1987 7),Z3618⟩,⟨⟨Z269,Z6903,Z269,Z269⟩,(R u7 Z1141 7),Z2404,(R Z4044 u124 124)⟩,⟨⟨Z461,Z7195,Z461,Z461⟩,(R u84 Z1434 84),(R (R Z2876 u115 115) u120 120),(R Z4857 u124 124)⟩,⟨⟨(R u94 Z681 94),(R (R Z7497 u44 44) u108 108),(R u94 Z681 94),(R u94 Z681 94)⟩,Z1649,Z3375,(R Z5519 u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z6517 u44 44) u108 108),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z944 84),Z2030,Z3759⟩,⟨⟨(R u71 Z327 71),(R (R Z6955 u44 44) u108 108),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1198,Z2454,(R (R Z4278 u43 43) u107 107)⟩,⟨⟨Z499,(R (R Z7268 u44 44) u108 108),Z499,Z499⟩,(R u126 (R u94 Z1535 94) 126),(R u121 Z2962 121),(R Z5019 u124 124)⟩,⟨⟨(R u7 Z723 7),(R (R Z7614 u44 44) u108 108),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1743,Z3441,(R (R Z5645 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z6760 u44 44) u108 108),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1023,(R u57 Z2100 57),Z3830⟩,⟨⟨(R u7 Z344 7),(R (R Z7027 u44 44) u108 108),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u121 Z1276 121),(R u116 (R u114 Z2589 114) 116),Z4442⟩,⟨⟨Z557,Z7336,Z557,Z557⟩,Z1562,(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z5296 u124 124)⟩,⟨⟨Z777,(R (R Z7723 u44 44) u108 108),Z777,Z777⟩,Z1825,Z3500,(R Z5715 u124 124)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z6833,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1077,(R (R Z2186 u108 108) u122 122),Z3878⟩,⟨⟨(R u65 Z421 65),(R Z7085 u28 28),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1373,(R (R Z2769 u118 118) u125 125),(R Z4644 u124 124)⟩,⟨⟨Z641,Z7427,Z641,Z641⟩,Z1603,Z3318,(R Z5413 u124 124)⟩,⟨⟨Z806,(R (R Z7778 u44 44) u108 108),Z806,Z806⟩,Z1922,Z3570,(R (R (R (R Z5809 u43 43) u107 107) u115 115) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6125,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u84 Z892 84),(R u7 Z1996 7),Z3649⟩,⟨⟨Z296,(R (R Z6913 u44 44) u108 108),Z296,Z296⟩,(R u7 Z1149 7),Z2429,(R Z4113 u124 124)⟩,⟨⟨Z476,Z7208,Z476,Z476⟩,Z1461,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4887 u124 124)⟩,⟨⟨(R u94 Z690 94),(R Z7530 u28 28),(R u94 Z690 94),(R u94 Z690 94)⟩,(R u65 Z1689 65),Z3384,(R (R (R Z5557 u43 43) u107 107) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6714,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u116 (R u84 Z1000 84) 116),Z2044,Z3787⟩,⟨⟨(R u71 Z331 71),Z6975,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u84 Z1219 84),Z2489,Z4342⟩,⟨⟨(R Z519 u43 43),(R (R Z7279 u44 44) u108 108),(R Z519 u43 43),(R Z519 u43 43)⟩,(R u126 (R u94 Z1542 94) 126),(R u62 (R u57 Z2971 57) 62),(R Z5052 u124 124)⟩,⟨⟨(R u71 Z739 71),(R Z7645 u28 28),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1756,Z3447,(R (R Z5661 u100 100) u124 124)⟩⟩,⟨⟨⟨Z87,Z6782,Z87,Z87⟩,Z1041,(R u121 Z2119 121),Z3859⟩,⟨⟨(R u71 Z364 71),(R Z7043 u28 28),(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1311 u28 28) u30 30),Z2632,(R (R (R Z4478 u43 43) u100 100) u107 107)⟩,⟨⟨Z583,Z7370,Z583,Z583⟩,Z1584,(R (R Z3232 u61 61) u64 64),(R Z5325 u124 124)⟩,⟨⟨Z788,(R (R (R Z7737 u28 28) u44 44) u108 108),Z788,Z788⟩,Z1879,Z3517,(R (R Z5745 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z6852 u44 44) u108 108),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R (R Z1098 u30 30) u54 54),Z2310,Z3882⟩,⟨⟨(R u65 Z428 65),(R Z7118 u28 28),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1385,Z2827,(R Z4716 u124 124)⟩,⟨⟨Z649,Z7443,Z649,Z649⟩,Z1614,Z3331,(R Z5429 u124 124)⟩,⟨⟨Z810,(R (R Z7799 u44 44) u108 108),Z810,Z810⟩,(R (R Z1948 u46 46) u54 54),Z3591,Z5822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6305,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u114 (R u84 Z903 84) 114),(R u71 Z2012 71),Z3677⟩,⟨⟨(R u71 Z318 71),Z6923,(R u71 Z318 71),(R u71 Z318 71)⟩,(R u71 Z1167 71),Z2437,Z4198⟩,⟨⟨Z482,Z7231,Z482,Z482⟩,(R u94 Z1475 94),(R u57 Z2945 57),(R Z4935 u124 124)⟩,⟨⟨(R u7 Z707 7),Z7579,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u65 Z1698 65),Z3413,(R (R Z5584 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6720,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u84 Z1007 84),Z2071,Z3805⟩,⟨⟨(R u7 Z336 7),(R (R Z6988 u44 44) u108 108),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u57 Z1239 57),(R (R (R Z2506 u108 108) u110 110) u128 128),Z4370⟩,⟨⟨(R Z541 u107 107),Z7295,(R Z541 u107 107),(R Z541 u107 107)⟩,(R u94 Z1547 94),(R u57 Z3022 57),(R Z5220 u124 124)⟩,⟨⟨(R u71 Z746 71),Z7668,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1771,Z3458,(R (R (R (R Z5675 u43 43) u100 100) u107 107) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z6802 u44 44) u108 108),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1058,Z2136,Z3864⟩,⟨⟨(R u71 Z369 71),(R Z7058 u28 28),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u94 Z1320 94),(R (R Z2740 u54 54) u61 61),(R Z4584 u124 124)⟩,⟨⟨(R Z595 u108 108),(R (R Z7379 u44 44) u108 108),(R Z595 u108 108),(R Z595 u108 108)⟩,Z1589,Z3255,(R (R Z5361 u100 100) u124 124)⟩,⟨⟨Z796,(R Z7751 u28 28),Z796,Z796⟩,Z1902,Z3545,(R (R (R Z5759 u43 43) u107 107) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z6874 u44 44) u108 108),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1105,Z2332,Z3907⟩,⟨⟨Z440,(R (R Z7154 u44 44) u108 108),Z440,Z440⟩,Z1390,Z2836,(R Z4782 u124 124)⟩,⟨⟨Z653,Z7461,Z653,Z653⟩,(R u94 Z1633 94),Z3341,Z5465⟩,⟨⟨(R u1 Z823 1),(R (R Z7823 u44 44) u108 108),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1963,Z3596,(R (R Z5864 u115 115) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z6433 u44 44) u108 108),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u114 Z909 114),(R u71 Z2019 71),Z3738⟩,⟨⟨(R u71 Z322 71),(R Z6936 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1175 71),(R Z2450 u107 107),(R Z4245 u124 124)⟩,⟨⟨Z489,(R Z7250 u28 28),Z489,Z489⟩,Z1485,(R u121 Z2955 121),(R Z4977 u124 124)⟩,⟨⟨(R u7 Z716 7),(R Z7596 u28 28),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u65 Z1704 65),Z3425,(R Z5615 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6737,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u116 (R u84 Z1014 84) 116),(R (R Z2081 u100 100) u120 120),Z3824⟩,⟨⟨(R u7 Z340 7),Z7002,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u121 Z1265 121),(R u121 (R u114 Z2541 114) 121),Z4408⟩,⟨⟨Z546,(R (R Z7303 u44 44) u108 108),Z546,Z546⟩,Z1557,(R u121 Z3057 121),(R Z5266 u124 124)⟩,⟨⟨Z758,(R Z7696 u28 28),Z758,Z758⟩,(R (R (R Z1816 u100 100) u107 107) u115 115),Z3472,(R Z5692 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6818,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1073,(R (R Z2162 u44 44) u46 46),Z3874⟩,⟨⟨(R u1 Z392 1),(R Z7072 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1355,Z2757,(R (R (R Z4613 u43 43) u107 107) u124 124)⟩,⟨⟨Z599,(R (R Z7407 u44 44) u108 108),Z599,Z599⟩,Z1598,(R (R Z3260 u125 125) u128 128),(R (R (R Z5385 u43 43) u107 107) u115 115)⟩,⟨⟨Z801,(R (R (R Z7763 u28 28) u44 44) u108 108),Z801,Z801⟩,Z1914,Z3564,(R Z5784 u124 124)⟩⟩,⟨⟨⟨Z262,(R Z6891 u28 28),Z262,Z262⟩,(R u94 Z1119 94),(R (R Z2344 u110 110) u125 125),Z3947⟩,⟨⟨Z453,Z7181,Z453,Z453⟩,Z1423,(R (R Z2872 u115 115) u120 120),(R Z4836 u124 124)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z7469,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,Z1640,Z3355,(R (R Z5501 u115 115) u124 124)⟩,⟨⟨(R u65 Z856 65),(R (R Z7845 u44 44) u108 108),(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R Z1976 u110 110) u118 118),Z3614,(R Z5871 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6057,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z885 u20 20),(R u7 Z1990 7),Z3619⟩,⟨⟨Z270,Z6905,Z270,Z270⟩,(R u7 Z1143 7),Z2415,Z4054⟩,⟨⟨Z462,(R (R Z7198 u44 44) u108 108),Z462,Z462⟩,(R u84 Z1437 84),Z2888,(R Z4866 u124 124)⟩,⟨⟨(R u94 Z684 94),(R (R Z7508 u44 44) u108 108),(R u94 Z684 94),(R u94 Z684 94)⟩,(R Z1657 u128 128),Z3376,(R (R Z5530 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z6553 u28 28) u44 44) u108 108),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z945 84),Z2036,Z3760⟩,⟨⟨(R u71 Z328 71),Z6959,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1202,Z2463,Z4286⟩,⟨⟨Z514,Z7273,Z514,Z514⟩,(R u126 (R u94 Z1536 94) 126),(R u121 Z2963 121),(R (R (R Z5027 u43 43) u107 107) u124 124)⟩,⟨⟨(R u7 Z725 7),(R (R Z7623 u44 44) u108 108),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u114 Z1744 114),Z3443,(R Z5648 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6768,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1027,(R u57 Z2102 57),Z3833⟩,⟨⟨(R u71 Z361 71),(R (R Z7031 u44 44) u108 108),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u121 Z1277 121),(R u116 (R u114 Z2590 114) 116),(R Z4450 u115 115)⟩,⟨⟨Z573,(R (R Z7349 u44 44) u108 108),Z573,Z573⟩,Z1566,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R Z5305 u115 115) u124 124)⟩,⟨⟨Z779,(R (R Z7727 u44 44) u108 108),Z779,Z779⟩,Z1831,Z3501,(R (R (R Z5723 u43 43) u107 107) u124 124)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z6835 u44 44) u108 108),(R u84 Z184 84),(R u84 Z184 84)⟩,Z1079,(R (R Z2187 u110 110) u122 122),Z3879⟩,⟨⟨(R u65 Z422 65),(R (R Z7091 u44 44) u108 108),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1378,(R (R Z2770 u118 118) u125 125),(R Z4666 u124 124)⟩,⟨⟨Z644,Z7437,Z644,Z644⟩,Z1604,Z3319,(R (R Z5415 u120 120) u124 124)⟩,⟨⟨Z807,(R (R Z7787 u44 44) u108 108),Z807,Z807⟩,Z1923,Z3575,(R (R (R Z5812 u43 43) u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z6153 u44 44) u108 108),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u114 (R u84 Z894 84) 114),(R u7 Z1997 7),Z3653⟩,⟨⟨Z297,Z6919,Z297,Z297⟩,(R u71 Z1158 71),Z2430,(R Z4116 u124 124)⟩,⟨⟨Z479,(R (R Z7211 u44 44) u108 108),Z479,Z479⟩,(R (R Z1469 u30 30) u61 61),(R u57 Z2935 57),(R (R Z4896 u115 115) u124 124)⟩,⟨⟨(R u94 Z692 94),(R (R Z7548 u44 44) u108 108),(R u94 Z692 94),(R u94 Z692 94)⟩,(R u65 Z1692 65),Z3385,(R Z5564 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6716,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u116 (R u84 Z1003 84) 116),Z2047,Z3789⟩,⟨⟨(R u71 Z332 71),Z6976,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u84 Z1225 84),(R (R (R Z2501 u108 108) u110 110) u128 128),(R Z4358 u120 120)⟩,⟨⟨Z522,(R (R Z7283 u44 44) u108 108),Z522,Z522⟩,(R u126 (R u94 Z1544 94) 126),(R u62 (R u57 Z2972 57) 62),(R (R Z5054 u120 120) u124 124)⟩,⟨⟨(R u71 Z740 71),(R (R (R Z7648 u28 28) u44 44) u108 108),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u114 Z1757 114),Z3451,(R (R Z5670 u100 100) u124 124)⟩⟩,⟨⟨⟨Z88,(R (R Z6789 u44 44) u108 108),Z88,Z88⟩,Z1044,(R u121 Z2126 121),Z3860⟩,⟨⟨(R u71 Z365 71),(R (R Z7049 u44 44) u108 108),(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1312 u28 28),(R Z2635 u52 52),(R Z4545 u124 124)⟩,⟨⟨Z584,(R (R Z7373 u44 44) u108 108),Z584,Z584⟩,Z1585,(R (R Z3233 u61 61) u64 64),(R Z5338 u124 124)⟩,⟨⟨Z790,(R (R (R Z7744 u28 28) u44 44) u108 108),Z790,Z790⟩,Z1885,Z3521,(R Z5748 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z6859 u44 44) u108 108),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R (R Z1100 u30 30) u54 54),(R (R Z2318 u46 46) u61 61),Z3884⟩,⟨⟨(R u65 Z430 65),(R (R Z7124 u44 44) u108 108),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1386,Z2830,(R (R Z4722 u120 120) u124 124)⟩,⟨⟨Z650,(R Z7446 u28 28),Z650,Z650⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3333,(R Z5441 u124 124)⟩,⟨⟨Z811,(R (R Z7812 u44 44) u108 108),Z811,Z811⟩,Z1951,Z3593,(R (R Z5830 u115 115) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6321,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z904 84),(R u71 Z2013 71),Z3710⟩,⟨⟨(R u71 Z319 71),Z6925,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1169 71),Z2443,Z4214⟩,⟨⟨Z486,(R (R Z7234 u44 44) u108 108),Z486,Z486⟩,(R u94 Z1476 94),(R u57 Z2946 57),(R Z4950 u124 124)⟩,⟨⟨(R u7 Z710 7),(R (R Z7584 u44 44) u108 108),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u65 Z1700 65),Z3415,(R Z5586 u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6724,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u116 (R u84 Z1009 84) 116),(R (R Z2077 u100 100) u120 120),Z3806⟩,⟨⟨(R u7 Z337 7),(R Z6994 u28 28),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u57 Z1242 57),Z2507,(R (R Z4386 u43 43) u107 107)⟩,⟨⟨(R Z543 u107 107),(R Z7297 u28 28),(R Z543 u107 107),(R Z543 u107 107)⟩,Z1553,(R u57 Z3029 57),(R Z5233 u124 124)⟩,⟨⟨(R u71 Z748 71),(R (R Z7678 u44 44) u108 108),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1788,Z3469,(R (R (R (R Z5678 u43 43) u100 100) u107 107) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6806,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1062,(R (R Z2157 u44 44) u46 46),Z3866⟩,⟨⟨(R u71 Z370 71),Z7059,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u94 Z1326 94),(R (R Z2741 u54 54) u61 61),(R (R Z4590 u43 43) u107 107)⟩,⟨⟨(R Z596 u108 108),(R (R Z7388 u44 44) u108 108),(R Z596 u108 108),(R Z596 u108 108)⟩,Z1594,Z3257,(R Z5371 u124 124)⟩,⟨⟨Z797,(R (R (R Z7755 u28 28) u44 44) u108 108),Z797,Z797⟩,Z1903,Z3546,(R Z5766 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z6878 u44 44) u108 108),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u94 Z1110 94),Z2334,Z3915⟩,⟨⟨Z446,(R (R Z7163 u44 44) u108 108),Z446,Z446⟩,Z1391,Z2850,(R Z4797 u124 124)⟩,⟨⟨Z654,Z7463,Z654,Z654⟩,(R u94 Z1634 94),Z3351,(R Z5471 u124 124)⟩,⟨⟨(R u65 Z843 65),(R (R Z7829 u44 44) u108 108),(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R Z1971 u110 110) u118 118),Z3609,(R (R (R Z5866 u115 115) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6477 u44 44) u108 108),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u114 Z910 114),(R u71 Z2021 71),Z3739⟩,⟨⟨(R u71 Z324 71),Z6937,(R u71 Z324 71),(R u71 Z324 71)⟩,Z1182,Z2451,(R Z4246 u124 124)⟩,⟨⟨Z490,(R (R (R Z7253 u28 28) u44 44) u108 108),Z490,Z490⟩,Z1487,(R u121 Z2956 121),(R Z4989 u124 124)⟩,⟨⟨(R u7 Z719 7),(R (R Z7601 u44 44) u108 108),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1712,Z3427,(R (R (R Z5623 u43 43) u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6738 u28 28),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u116 (R u84 Z1015 84) 116),(R (R Z2082 u100 100) u120 120),Z3826⟩,⟨⟨(R u7 Z341 7),Z7017,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u121 Z1268 121),(R u121 (R u114 Z2542 114) 121),(R Z4413 u124 124)⟩,⟨⟨Z547,Z7313,Z547,Z547⟩,Z1558,(R (R (R Z3069 u107 107) u115 115) u124 124),(R Z5275 u124 124)⟩,⟨⟨Z770,Z7698,Z770,Z770⟩,(R (R Z1817 u107 107) u115 115),Z3489,(R (R (R Z5700 u100 100) u115 115) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z6825 u44 44) u108 108),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1074,Z2171,Z3875⟩,⟨⟨(R u1 Z398 1),Z7073,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1358,Z2761,(R (R (R Z4614 u43 43) u107 107) u124 124)⟩,⟨⟨Z609,Z7416,Z609,Z609⟩,Z1600,(R (R Z3261 u125 125) u128 128),(R (R Z5386 u43 43) u107 107)⟩,⟨⟨Z803,(R (R (R Z7765 u28 28) u44 44) u108 108),Z803,Z803⟩,Z1919,Z3566,(R (R Z5786 u120 120) u124 124)⟩⟩,⟨⟨⟨Z265,Z6892,Z265,Z265⟩,(R Z1125 u118 118),(R (R Z2345 u110 110) u125 125),Z3974⟩,⟨⟨Z456,(R (R Z7184 u44 44) u108 108),Z456,Z456⟩,(R u84 Z1425 84),(R (R Z2873 u115 115) u120 120),(R (R Z4847 u100 100) u124 124)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z7470 u44 44) u108 108),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R u94 Z1643 94),Z3357,(R Z5502 u115 115)⟩,⟨Z859,Z1977,Z3615,(R (R Z5872 u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6081,(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R Z887 u20 20) u50 50),(R u7 Z1993 7),Z3620⟩,⟨⟨Z294,Z6906,Z294,Z294⟩,(R u7 Z1146 7),(R Z2423 u43 43),(R (R Z4086 u43 43) u107 107)⟩,⟨⟨Z469,Z7203,Z469,Z469⟩,(R Z1443 u124 124),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z4874 u43 43) u107 107) u124 124)⟩,⟨⟨(R u94 Z686 94),(R (R Z7518 u44 44) u108 108),(R u94 Z686 94),(R u94 Z686 94)⟩,(R u1 Z1666 1),Z3378,(R Z5540 u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z6565 u28 28),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u84 Z948 84),Z2041,Z3762⟩,⟨⟨(R u71 Z329 71),Z6964,(R u71 Z329 71),(R u71 Z329 71)⟩,(R Z1203 u20 20),(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z4308 u124 124)⟩,⟨⟨(R Z515 u43 43),(R (R Z7274 u44 44) u108 108),(R Z515 u43 43),(R Z515 u43 43)⟩,(R u126 (R u94 Z1539 94) 126),(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5040 u124 124)⟩,⟨⟨(R u71 Z733 71),(R (R Z7627 u44 44) u108 108),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u114 Z1746 114),Z3445,(R (R Z5650 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6769 u28 28),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1032,(R u121 Z2115 121),Z3854⟩,⟨⟨(R u71 Z362 71),Z7037,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1288,(R u116 (R u114 Z2602 114) 116),(R Z4462 u124 124)⟩,⟨⟨Z574,(R Z7355 u28 28),Z574,Z574⟩,Z1574,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R Z5310 u120 120) u124 124)⟩,⟨⟨Z780,(R (R Z7729 u44 44) u108 108),Z780,Z780⟩,(R (R Z1839 u44 44) u52 52),Z3503,(R Z5730 u124 124)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R (R Z6844 u28 28) u44 44) u108 108),(R Z189 u100 100),(R Z189 u100 100)⟩,Z1082,(R (R (R Z2188 u108 108) u110 110) u122 122),Z3880⟩,⟨⟨(R u65 Z424 65),(R (R Z7103 u44 44) u108 108),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1379,Z2825,(R (R Z4698 u115 115) u120 120)⟩,⟨⟨Z646,Z7438,Z646,Z646⟩,Z1605,Z3322,(R Z5417 u124 124)⟩,⟨⟨Z808,(R (R Z7791 u44 44) u108 108),Z808,Z808⟩,Z1924,Z3579,(R (R (R (R Z5814 u43 43) u107 107) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6189,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u114 Z897 114),(R u71 Z2007 71),Z3663⟩,⟨⟨Z298,Z6920,Z298,Z298⟩,(R u71 Z1163 71),Z2431,Z4190⟩,⟨⟨Z480,(R (R Z7223 u44 44) u108 108),Z480,Z480⟩,(R (R Z1470 u30 30) u61 61),(R u57 Z2936 57),(R Z4899 u124 124)⟩,⟨⟨(R u94 Z695 94),(R (R Z7557 u44 44) u108 108),(R u94 Z695 94),(R u94 Z695 94)⟩,(R u65 Z1694 65),Z3386,(R (R Z5579 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6717,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u116 (R u84 Z1005 84) 116),Z2049,Z3801⟩,⟨⟨(R u71 Z333 71),(R (R Z6978 u44 44) u108 108),(R u71 Z333 71),(R u71 Z333 71)⟩,(R Z1232 u120 120),(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z4361 u124 124)⟩,⟨⟨Z525,(R (R Z7287 u44 44) u108 108),Z525,Z525⟩,(R u126 (R u94 Z1545 94) 126),(R u57 Z3019 57),(R Z5056 u124 124)⟩,⟨⟨(R u71 Z742 71),(R Z7651 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u114 Z1758 114),Z3454,(R (R (R Z5672 u43 43) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6794,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1046,(R u121 Z2128 121),Z3861⟩,⟨⟨(R u71 Z367 71),Z7055,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1314 u28 28) u30 30),Z2719,(R Z4548 u124 124)⟩,⟨⟨Z593,Z7377,Z593,Z593⟩,Z1586,(R (R Z3234 u61 61) u64 64),(R (R Z5343 u43 43) u107 107)⟩,⟨⟨Z791,(R Z7749 u28 28),Z791,Z791⟩,Z1893,Z3524,(R (R Z5750 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z6865 u44 44) u108 108),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R Z1101 u30 30) u54 54),(R (R Z2319 u46 46) u61 61),Z3886⟩,⟨⟨(R u65 Z431 65),(R (R (R Z7133 u28 28) u44 44) u108 108),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1388,Z2831,(R (R Z4724 u120 120) u124 124)⟩,⟨⟨Z651,(R (R (R Z7449 u28 28) u44 44) u108 108),Z651,Z651⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3335,(R (R (R Z5445 u43 43) u100 100) u107 107)⟩,⟨⟨(R u1 Z814 1),(R (R Z7814 u44 44) u108 108),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1954,Z3594,(R (R Z5835 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6333 u44 44) u108 108),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u114 (R u84 Z905 84) 114),(R u71 Z2016 71),Z3713⟩,⟨⟨(R u71 Z320 71),(R (R Z6928 u44 44) u108 108),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1171 71),(R Z2448 u107 107),(R (R Z4218 u43 43) u107 107)⟩,⟨⟨Z487,Z7241,Z487,Z487⟩,(R u94 Z1481 94),(R u57 Z2947 57),Z4956⟩,⟨⟨(R u7 Z713 7),(R Z7590 u28 28),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u65 Z1701 65),Z3422,(R Z5606 u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6725,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u116 (R u84 Z1011 84) 116),(R Z2078 u100 100),Z3809⟩,⟨⟨(R u7 Z338 7),(R (R (R Z6997 u28 28) u44 44) u108 108),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u57 Z1245 57),(R u57 Z2518 57),(R (R Z4388 u43 43) u107 107)⟩,⟨⟨(R Z544 u107 107),Z7298,(R Z544 u107 107),(R Z544 u107 107)⟩,Z1554,(R u57 Z3031 57),(R Z5245 u124 124)⟩,⟨⟨(R u71 Z749 71),(R Z7690 u28 28),(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R Z1813 u100 100) u107 107),Z3470,(R (R (R Z5679 u43 43) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6807,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1067,(R (R Z2159 u44 44) u46 46),Z3868⟩,⟨⟨Z386,Z7070,Z386,Z386⟩,(R Z1338 u122 122),(R (R Z2743 u54 54) u61 61),(R (R Z4594 u43 43) u107 107)⟩,⟨⟨(R Z597 u108 108),Z7389,(R Z597 u108 108),(R Z597 u108 108)⟩,Z1595,(R (R Z3258 u125 125) u128 128),(R Z5380 u124 124)⟩,⟨⟨Z799,(R (R (R Z7759 u28 28) u44 44) u108 108),Z799,Z799⟩,Z1905,Z3550,(R Z5772 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z6880 u44 44) u108 108),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u94 Z1113 94),Z2336,Z3931⟩,⟨⟨Z450,(R (R Z7167 u44 44) u108 108),Z450,Z450⟩,Z1392,Z2865,(R Z4811 u124 124)⟩,⟨⟨Z657,(R (R Z7464 u44 44) u108 108),Z657,Z657⟩,(R u94 Z1635 94),Z3352,(R (R (R Z5479 u43 43) u107 107) u124 124)⟩,⟨⟨(R u65 Z849 65),(R (R Z7837 u44 44) u108 108),(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z1974 u110 110) u118 118),Z3611,(R (R Z5868 u115 115) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6489,(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z938 u20 20),(R u71 Z2022 71),Z3756⟩,⟨⟨(R u71 Z325 71),Z6939,(R u71 Z325 71),(R u71 Z325 71)⟩,Z1191,(R Z2452 u107 107),(R Z4248 u124 124)⟩,⟨⟨Z491,Z7258,Z491,Z491⟩,(R u126 (R u94 Z1530 94) 126),(R u121 Z2957 121),(R (R Z5000 u100 100) u124 124)⟩,⟨⟨(R u7 Z720 7),(R (R Z7608 u44 44) u108 108),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1714,Z3428,(R Z5630 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6744 u44 44) u108 108),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u116 (R u84 Z1016 84) 116),Z2083,Z3827⟩,⟨⟨(R u7 Z342 7),(R (R Z7018 u44 44) u108 108),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u121 Z1270 121),(R u121 Z2550 121),(R Z4416 u124 124)⟩,⟨⟨Z548,Z7325,Z548,Z548⟩,Z1559,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z5283 u43 43) u107 107) u124 124)⟩,⟨⟨Z771,(R (R Z7708 u44 44) u108 108),Z771,Z771⟩,Z1819,Z3491,(R (R Z5703 u100 100) u124 124)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z6830,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1075,(R (R (R Z2183 u108 108) u110 110) u122 122),Z3876⟩,⟨⟨(R u65 Z415 65),Z7075,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1363 u28 28),(R (R Z2766 u118 118) u125 125),(R (R (R Z4615 u43 43) u107 107) u124 124)⟩,⟨⟨Z620,(R (R Z7419 u44 44) u108 108),Z620,Z620⟩,Z1601,(R Z3263 u125 125),(R (R (R Z5387 u43 43) u107 107) u120 120)⟩,⟨⟨Z804,(R (R Z7772 u44 44) u108 108),Z804,Z804⟩,Z1920,Z3568,(R (R (R Z5794 u43 43) u107 107) u124 124)⟩⟩,⟨⟨⟨Z267,(R (R Z6897 u44 44) u108 108),Z267,Z267⟩,(R u7 Z1132 7),(R (R Z2346 u110 110) u125 125),(R (R Z4014 u43 43) u107 107)⟩,⟨⟨Z457,Z7191,Z457,Z457⟩,Z1426,(R (R Z2874 u115 115) u120 120),Z4852⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z7479 u44 44) u108 108),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,(R u94 Z1644 94),Z3372,(R (R Z5506 u120 120) u124 124)⟩,⟨Z864,(R u7 Z1984 7),Z3616,Z5985⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15729 ok15729)
