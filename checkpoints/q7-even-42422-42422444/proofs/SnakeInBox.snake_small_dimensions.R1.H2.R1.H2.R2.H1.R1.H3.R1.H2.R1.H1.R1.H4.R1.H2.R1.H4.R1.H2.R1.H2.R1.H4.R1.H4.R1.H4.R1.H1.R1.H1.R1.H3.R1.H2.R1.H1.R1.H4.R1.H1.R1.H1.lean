import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s43197 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244301) (lf 6272586620770541846548) (lf 57349)) (node (lf 121506572230797) (lf 98963563118603) (lf 121506572230797) (lf 121506572230797)) (node (lf 16711688377) (lf 837764095402262572) (lf 16711688377) (lf 16711688377)) (node (lf 8120885273) (lf 1117019159478976598) (lf 8120885273) (lf 8120885273))) (node (node (lf 1188963496839159814) (lf 3359035) (lf 8560081973902582349860) (lf 1188963496839159814)) (node (lf 56628540203047) (lf 112159515082828) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115557171377) (lf 98962758090804) (lf 106115557171377) (lf 106115557171377)) (node (lf 140752589668572) (lf 1103478675661520916) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 2214731789) (lf 3342697) (lf 2214731789) (lf 2214731789)) (node (lf 26941055131685) (lf 8633778871607937433624) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107132035269) (lf 1116994970223034426) (lf 128107132035269) (lf 128107132035269)) (node (lf 58830516477995) (lf 1103496269055787046) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 47832446984211) (lf 864776894657298443) (lf 47832446984211) (lf 47832446984211)) (node (lf 12148170915) (lf 83570400722968) (lf 12148170915) (lf 12148170915)) (node (lf 7449731143) (lf 1117019164847833190) (lf 7449731143) (lf 7449731143)) (node (lf 2007221) (lf 101164196823048) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1204357) (lf 3211543) (lf 7674728321559367811092) (lf 1204357)) (node (lf 6375596059) (lf 1035927978913873974) (lf 6375596059) (lf 6375596059)) (node (lf 855787295844221098) (lf 9150503889449974857772) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122610379350219) (lf 1053965465624068192) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 1400971) (lf 3547567) (lf 8560199074089963962416) (lf 1400971)) (node (lf 12416508069) (lf 123154631229526) (lf 12416508069) (lf 12416508069)) (node (lf 15235326147) (lf 8264979114614571089974) (lf 15235326147) (lf 15235326147)) (node (lf 57731139018789) (lf 1103490770423824406) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1204243) (lf 3449251) (lf 1204243) (lf 1204243)) (node (lf 792728653582860428) (lf 819738701776470040) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 99740291179273090748661770) (lf 918839883811356736) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 925741) (lf 1103503966308384816) (lf 925741) (lf 925741))) (node (node (lf 18143619768329) (lf 1116978478823964700) (lf 18143619768329) (lf 18143619768329)) (node (lf 101716973625493) (lf 7822239228152575868956) (lf 101716973625493) (lf 101716973625493)) (node (lf 12396716465226540220432) (lf 1008918473428697164) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1153058410315284712) (lf 7010429357724455305228) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 2483101701) (lf 3178785) (lf 882790193923620890) (lf 2483101701)) (node (lf 53330676293657) (lf 102262098051083) (lf 53330676293657) (lf 53330676293657)) (node (lf 1564735) (lf 94565517000748) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 1103472077786349576) (lf 15101305045) (lf 15101305045))) (node (node (lf 6346382602072256233604) (lf 3211601) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15637881009) (lf 123152013983755) (lf 15637881009) (lf 15637881009)) (node (lf 117111747289283) (lf 1035927976699150390) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805324288167) (lf 1103512760925143066) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 29139004497941) (lf 837753102634795032) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702695) (lf 1053952274168889368) (lf 11879702695) (lf 11879702695)) (node (lf 8634058124478159274122) (lf 9150593972437638709312) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411994799) (lf 1103512763341062206) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 32437673631771) (lf 954857688331354156) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015777091735) (lf 9150503880653881835548) (lf 105015777091735) (lf 105015777091735)) (node (lf 1008921229187940496) (lf 1053958868151484500) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577847487) (lf 7305604284502109274124) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 13221666949) (lf 3309867) (lf 909828290133966874) (lf 13221666949)) (node (lf 15235113123) (lf 123158724870151) (lf 15235113123) (lf 15235113123)) (node (lf 12819325111) (lf 954873084245606452) (lf 12819325111) (lf 12819325111)) (node (lf 123710025195679) (lf 1103472078054785036) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 1187979) (lf 3490139) (lf 1187979) (lf 1187979)) (node (lf 90068884532267570048622602) (lf 136348770959460) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12027736550504854511622) (lf 954873084648259642) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 62129454243941) (lf 1103478676735262756) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 117108525703317) (lf 83569594793995) (lf 117108525703317) (lf 117108525703317)) (node (lf 91882494649641645491191824) (lf 9150539907251877609496) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 121510062301325) (lf 119860189937750) (lf 121510062301325) (lf 121510062301325)) (node (lf 811059) (lf 1103509466014089296) (lf 811059) (lf 811059))) (node (node (lf 8043618172539944263818) (lf 819754097288069172) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115288719541) (lf 1035913683048103964) (lf 106115288719541) (lf 106115288719541)) (node (lf 1098999269653364932) (lf 1053958868554301524) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3195139) (lf 7453232280287582666764) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 548869) (lf 3162383) (lf 7453178241490100633620) (lf 548869)) (node (lf 990878240020267148) (lf 837769590141796363) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1531963) (lf 864785693971841068) (lf 1531963) (lf 1531963)) (node (lf 8120967193) (lf 1008926170010091610) (lf 8120967193) (lf 8120967193))) (node (node (lf 10268844169) (lf 3522875) (lf 8781442903887011250214) (lf 10268844169)) (node (lf 10847144912193109417990) (lf 116557561380948) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1153027620231151800) (lf 9150566944242804670516) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6913040483) (lf 1103490770289606676) (lf 6913040483) (lf 6913040483))) (node (node (lf 3288473609) (lf 3309935) (lf 3288473609) (lf 3288473609)) (node (lf 3020251149) (lf 774702704563159064) (lf 3020251149) (lf 3020251149)) (node (lf 1044949476249747652) (lf 8634085135074296856634) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 129207851638955) (lf 1103478677137915946) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 84023517546408279781031942) (lf 954848892238331932) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282388627) (lf 1053925883205468184) (lf 12282388627) (lf 12282388627)) (node (lf 14966989007) (lf 8043735291414593568844) (lf 14966989007) (lf 14966989007)) (node (lf 8121147447) (lf 828753600028393480) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1335431) (lf 3326231) (lf 828747003898052630) (lf 1335431)) (node (lf 10671579287) (lf 864793392365174842) (lf 10671579287) (lf 10671579287)) (node (lf 855786745484361882) (lf 9150539918246993887276) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245066907) (lf 1117019159478976612) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 80999653353768227677749252) (lf 3260741) (lf 1071984267011932264) (lf 80999653353768227677749252)) (node (lf 11879637129) (lf 9060614230) (lf 11879637129) (lf 11879637129)) (node (lf 14161633475) (lf 9150449851752004452406) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616135) (lf 134700509429786) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1812127763) (lf 3416479) (lf 1812127763) (lf 1812127763)) (node (lf 1433647) (lf 837753099346460696) (lf 1433647) (lf 1433647)) (node (lf 120410416455883) (lf 8265096213702441074752) (lf 120410416455883) (lf 120410416455883)) (node (lf 1957999) (lf 134703329247300) (lf 1957999) (lf 1957999))) (node (node (lf 2214797333) (lf 819749693805658123) (lf 2214797333) (lf 2214797333)) (node (lf 9002857884217955877012) (lf 837755300114546716) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 114912858317001) (lf 1035940071327170636) (lf 114912858317001) (lf 114912858317001)) (node (lf 1153058410180968632) (lf 7674512144379207122956) (lf 1153058410180968632) (lf 1153058410180968632)))) (node (node (node (lf 4630618117) (lf 3326241) (lf 6272640667264605274138) (lf 4630618117)) (node (lf 87046201075363972919787536) (lf 105558888153099) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 11732417495893935505438) (lf 1053936878321745964) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14832803997) (lf 134702523547656) (lf 14832803997) (lf 14832803997))) (node (node (lf 7527046286980775231620) (lf 3342673) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1044936280432230564) (lf 1117015862219309152) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 117111747289221) (lf 981884781841825846) (lf 117111747289221) (lf 117111747289221)) (node (lf 127008828350631) (lf 134701985955872) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 46732801187861) (lf 918817895927611416) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226795) (lf 918817892639277080) (lf 12819226795) (lf 12819226795)) (node (lf 44535388921869) (lf 1116998268758032448) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911023) (lf 1103503967650562116) (lf 16040911023) (lf 16040911023))) (node (node (lf 85231410240267290920763402) (lf 981879282806915083) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015642841255) (lf 8634031075386093895708) (lf 105015642841255) (lf 105015642841255)) (node (lf 6107619411) (lf 9150566961834990714964) (lf 6107619411) (lf 6107619411)) (node (lf 140753999085758) (lf 747674506507845644) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 188423) (lf 3244337) (lf 101166210138144) (lf 188423)) (node (lf 55528894341157) (lf 13422878832) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819292319) (lf 109963243290676) (lf 12819292319) (lf 12819292319)) (node (lf 14967070879) (lf 1103486371706159116) (lf 14967070879) (lf 14967070879))) (node (node (lf 1695889) (lf 3244383) (lf 1695889) (lf 1695889)) (node (lf 129204227498147) (lf 1117019160485757030) (lf 129204227498147) (lf 129204227498147)) (node (lf 127007486189767) (lf 918836585276473402) (lf 127007486189767) (lf 127007486189767)) (node (lf 1621357445551800420) (lf 1103490771363348516) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 99516339626117) (lf 83571944325144) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953460911) (lf 1035911484024733720) (lf 12953460911) (lf 12953460911)) (node (lf 990906280989769868) (lf 13422690390) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2007267) (lf 5460866824533992112136) (lf 2007267) (lf 2007267))) (node (node (lf 18143888236565) (lf 864790088797028363) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115288719513) (lf 1035913683719208988) (lf 106115288719513) (lf 106115288719513)) (node (lf 1098999269653250196) (lf 119854284357718) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3350935) (lf 8560081960708442816524) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286731) (lf 3293455) (lf 101165002129428) (lf 286731)) (node (lf 990895282651824268) (lf 918834384642424843) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1414164371814629402) (lf 109962706321452) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1549304248956256280) (lf 1117012562409193562) (lf 1549304248956256280) (lf 1549304248956256280))) (node (node (lf 7379382255801213173892) (lf 3309887) (lf 909828290939273254) (lf 7379382255801213173892)) (node (lf 15503515811) (lf 116557293060180) (lf 15503515811) (lf 15503515811)) (node (lf 1597507) (lf 1053941275965554740) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 134700240994326) (lf 15504007331) (lf 15504007331))) (node (node (lf 5436219409) (lf 3391859) (lf 5436219409) (lf 5436219409)) (node (lf 3020201997) (lf 9150359763266782461976) (lf 3020201997) (lf 3020201997)) (node (lf 1044949476249747592) (lf 102262098395194) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 129207784521898) (lf 1103503965905731626) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 711652314142883974) (lf 85770967482396) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1482805) (lf 774704905331245084) (lf 1482805) (lf 1482805)) (node (lf 16040714443) (lf 9150539935839179931724) (lf 16040714443) (lf 16040714443)) (node (lf 2040055) (lf 5534689831825006821388) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1597579) (lf 3277083) (lf 882806692101259286) (lf 1597579)) (node (lf 14966579351) (lf 102263641784378) (lf 14966579351) (lf 14966579351)) (node (lf 12685107357) (lf 1116987273641639980) (lf 12685107357) (lf 12685107357)) (node (lf 999920078253867162) (lf 1053968764158951526) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 112709673787525) (lf 3227975) (lf 112709673787525) (lf 112709673787525)) (node (lf 15637733513) (lf 1008926169741606923) (lf 15637733513) (lf 15637733513)) (node (lf 55531042086981) (lf 918834387058524214) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808136231) (lf 134702523695130) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14161191059) (lf 702645106632753163) (lf 14161191059) (lf 14161191059)) (node (lf 7449485359) (lf 864774697110732824) (lf 7449485359) (lf 7449485359)) (node (lf 129207314784459) (lf 1008911876090413120) (lf 129207314784459) (lf 129207314784459)) (node (lf 61030076833839) (lf 134705074077790) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 101715094462613) (lf 864785690750451723) (lf 101715094462613) (lf 101715094462613)) (node (lf 65425170161703) (lf 864776897878818844) (lf 65425170161703) (lf 65425170161703)) (node (lf 114912724066449) (lf 1035940071998275660) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007261) (lf 5682272791614206427148) (lf 2007261) (lf 2007261)))) (node (node (node (lf 9463472261) (lf 3227943) (lf 7010528444612839030810) (lf 9463472261)) (node (lf 2885984291) (lf 105559827677195) (lf 2885984291) (lf 2885984291)) (node (lf 12953575611) (lf 9150404814656219037748) (lf 12953575611) (lf 12953575611)) (node (lf 53332690034775) (lf 1103492968507588616) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 647185) (lf 3178841) (lf 647185) (lf 647185)) (node (lf 1044936280432214152) (lf 128651921014884) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 954873085387358340) (lf 1035927976699265078) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 135805189808295) (lf 134703462531104) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 86321931657363) (lf 954846689523597323) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040583343) (lf 918817894384107544) (lf 16040583343) (lf 16040583343)) (node (lf 44535388872717) (lf 112163608625228) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856913457) (lf 1103496271203270726) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 120407194837147) (lf 94564711235595) (lf 120407194837147) (lf 120407194837147)) (node (lf 135802505322647) (lf 85768618557468) (lf 135802505322647) (lf 135802505322647)) (node (lf 14698569923) (lf 1008922872280514644) (lf 14698569923) (lf 14698569923)) (node (lf 2105593) (lf 882782497342226444) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1237127) (lf 3375413) (lf 111063023042592) (lf 1237127)) (node (lf 12148056227) (lf 112159514869836) (lf 12148056227) (lf 12148056227)) (node (lf 175926223028272) (lf 918833286741590068) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510338081) (lf 1103496267310956556) (lf 6510338081) (lf 6510338081))) (node (node (lf 1302663) (lf 3440993) (lf 1302663) (lf 1302663)) (node (lf 129205167055019) (lf 1117021359777448042) (lf 129205167055019) (lf 129205167055019)) (node (lf 1035941177416278150) (lf 8265096210403906191418) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 136904835915977) (lf 1103509463061299236) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 6641530511650192507012) (lf 774704900767711243) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953460881) (lf 8486484142194890063896) (lf 12953460881) (lf 12953460881)) (node (lf 5436465227) (lf 123158724903008) (lf 5436465227) (lf 5436465227)) (node (lf 2023635) (lf 5534689829625983565832) (lf 2023635) (lf 2023635))) (node (node (lf 1279039888305635348) (lf 954862086377865268) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 136901614297241) (lf 7084360466799689891884) (lf 136901614297241) (lf 136901614297241)) (node (lf 52232641470535) (lf 1053965465221333078) (lf 52232641470535) (lf 52232641470535)) (node (lf 3178761) (lf 8560199054298754662412) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 548899) (lf 3227925) (lf 999880487445200916) (lf 548899)) (node (lf 4228128799) (lf 1008906378532012043) (lf 4228128799) (lf 4228128799)) (node (lf 105015911276715) (lf 918828887755554860) (lf 105015911276715) (lf 105015911276715)) (node (lf 1558297154224275482) (lf 1053965465221365856) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 352267) (lf 3408193) (lf 1071957877524906022) (lf 352267)) (node (lf 127005875298467) (lf 1117009264881107028) (lf 127005875298467) (lf 127005875298467)) (node (lf 5570617411) (lf 9150620987438333214772) (lf 5570617411) (lf 5570617411)) (node (lf 7047258211) (lf 1103478675795738646) (lf 7047258211) (lf 7047258211))) (node (node (lf 11879456905) (lf 3252619) (lf 11879456905) (lf 11879456905)) (node (lf 95119232770189) (lf 810731503327019032) (lf 95119232770189) (lf 95119232770189)) (node (lf 58829174317131) (lf 9150639005135377612858) (lf 58829174317131) (lf 58829174317131)) (node (lf 876621) (lf 1103489672657010736) (lf 876621) (lf 876621))) (node (node (lf 1253401) (lf 1053928084040663068) (lf 1253401) (lf 1253401)) (node (lf 169328347742228) (lf 810733701544968220) (lf 169328347742228) (lf 169328347742228)) (node (lf 1712209) (lf 112157702930508) (lf 1712209) (lf 1712209)) (node (lf 2023607) (lf 6124985642184786214924) (lf 2023607) (lf 2023607)))) (node (node (node (lf 7158066364012550996100) (lf 3391773) (lf 747682203089240090) (lf 7158066364012550996100)) (node (lf 35736342732825) (lf 1008908580441292858) (lf 35736342732825) (lf 35736342732825)) (node (lf 12685058221) (lf 1008900882047959084) (lf 12685058221) (lf 12685058221)) (node (lf 15101305051) (lf 1103463281693196296) (lf 15101305051) (lf 15101305051))) (node (node (lf 95118293049477) (lf 3162443) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416491657) (lf 119854284357643) (lf 12416491657) (lf 12416491657)) (node (lf 11953940565910645915652) (lf 954863184077553718) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 135805726957799) (lf 1103492969715548186) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 12013756563) (lf 774702708119928856) (lf 12013756563) (lf 12013756563)) (node (lf 4228243495) (lf 109961364029464) (lf 4228243495) (lf 4228243495)) (node (lf 129207314768067) (lf 1116998268757917760) (lf 129207314768067) (lf 129207314768067)) (node (lf 13503521126143398363182) (lf 1103490773108179006) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 828746454143238280) (lf 918828887084204043) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015777091763) (lf 109961632677916) (lf 105015777091763) (lf 105015777091763)) (node (lf 8265082710607389065360) (lf 1117004865827897420) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17249001711) (lf 6125012663782550487052) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 10000375941) (lf 3162411) (lf 8191120065332397817882) (lf 10000375941)) (node (lf 12013838499) (lf 105560632983563) (lf 12013838499) (lf 12013838499)) (node (lf 12953575599) (lf 864790090273521716) (lf 12953575599) (lf 12953575599)) (node (lf 12913153249393488019486) (lf 1103512759717183496) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 385055) (lf 3342681) (lf 385055) (lf 385055)) (node (lf 58827831877675) (lf 7517011979) (lf 58827831877675) (lf 58827831877675)) (node (lf 56630687948871) (lf 1035927977370370102) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076843046387410583718) (lf 134705744511008) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 117108525670547) (lf 981868290979348504) (lf 117108525670547) (lf 117108525670547)) (node (lf 62126769446959) (lf 954846690597830680) (lf 62126769446959) (lf 62126769446959)) (node (lf 114912724082829) (lf 1008922878186094676) (lf 114912724082829) (lf 114912724082829)) (node (lf 7583965233) (lf 1103496271471706186) (lf 7583965233) (lf 7583965233))) (node (node (lf 120409073901723) (lf 94565516541963) (lf 120409073901723) (lf 120409073901723)) (node (lf 9076653869361651925142) (lf 8486484144393913319452) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5704818709) (lf 116555749556308) (lf 5704818709) (lf 5704818709)) (node (lf 17249018049) (lf 7453223273088327909388) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 9739988966106397196292) (lf 3522869) (lf 1044946171204288544) (lf 9739988966106397196292)) (node (lf 12148056197) (lf 1035940073541779532) (lf 12148056197) (lf 12148056197)) (node (lf 106115691421881) (lf 954862083760619572) (lf 106115691421881) (lf 106115691421881)) (node (lf 123710025212113) (lf 134700106776596) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1695919) (lf 3457383) (lf 1695919) (lf 1695919)) (node (lf 8633913991695816810634) (lf 136348770959472) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 110514274869385) (lf 1008908577555529786) (lf 110514274869385) (lf 110514274869385)) (node (lf 136355080093896) (lf 134702523793446) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 7822230220957683957892) (lf 810733704162213916) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3959857203) (lf 1008889886931681304) (lf 3959857203) (lf 3959857203)) (node (lf 5302214727) (lf 128656283091044) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 675614713043927048) (lf 1728691) (lf 1728691))) (node (node (lf 86322065875085) (lf 981883684142137396) (lf 86322065875085) (lf 86322065875085)) (node (lf 12416622745) (lf 9150395803058917769260) (lf 12416622745) (lf 12416622745)) (node (lf 8120885333) (lf 128649974808662) (lf 8120885333) (lf 8120885333)) (node (lf 3293449) (lf 6051207677487115059220) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 90117) (lf 3260685) (lf 6493947549655459119124) (lf 90117)) (node (lf 103914386137229) (lf 98965375549492) (lf 103914386137229) (lf 103914386137229)) (node (lf 136902151184537) (lf 837764096207568940) (lf 136902151184537) (lf 136902151184537)) (node (lf 8120967253) (lf 128650377510998) (lf 8120967253) (lf 8120967253))) (node (node (lf 10268778629) (lf 3391803) (lf 1044936279626416164) (lf 10268778629)) (node (lf 10846928735012479320070) (lf 1117004866834595916) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 141300197695665) (lf 98963563397172) (lf 141300197695665) (lf 141300197695665)) (node (lf 1153045214564942032) (lf 134702523645972) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 3288473613) (lf 3162479) (lf 3288473613) (lf 3288473613)) (node (lf 26941055131661) (lf 702645112269930520) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912455598217) (lf 981886980059775034) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407411962059) (lf 1103503965637296166) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 84022336846697872777953286) (lf 918820090991050763) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12148170899) (lf 1116976278525476888) (lf 12148170899) (lf 12148170899)) (node (lf 7449862223) (lf 128656283140202) (lf 7449862223) (lf 7449862223)) (node (lf 2023543) (lf 936823494652723208) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335429) (lf 3227927) (lf 7674755343157132083220) (lf 1335429)) (node (lf 4228112407) (lf 100064618741814) (lf 4228112407) (lf 4228112407)) (node (lf 855787295844221082) (lf 954857684774584364) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610379350171) (lf 1117015860944175200) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 1663115) (lf 3178821) (lf 909831590682116158) (lf 1663115)) (node (lf 11208532105) (lf 9060515926) (lf 11208532105) (lf 11208532105)) (node (lf 13624729795) (lf 837769593765707830) (lf 13624729795) (lf 13624729795)) (node (lf 6778560549) (lf 1103492969447112726) (lf 6778560549) (lf 6778560549))) (node (node (lf 1543675923) (lf 3539321) (lf 1543675923) (lf 1543675923)) (node (lf 846773498580123788) (lf 8633895965198249279512) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 99740291233317385855918090) (lf 918839884616663104) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 827469) (lf 1103509463866605616) (lf 827469) (lf 827469))) (node (node (lf 2214797335) (lf 810742494416699403) (lf 2214797335) (lf 2214797335)) (node (lf 9002857885867424759972) (lf 819740900799725596) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 101553901350691461298487312) (lf 8634085144969901506636) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 9445854497302812360888) (lf 7231790286609372577804) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 4630585349) (lf 3211553) (lf 891797393312579610) (lf 4630585349)) (node (lf 87045020344130017658339344) (lf 102263910432826) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 35738356244535) (lf 1116987273641754668) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305037) (lf 1103473177297993736) (lf 15101305037) (lf 15101305037))) (node (node (lf 7526974222789667537028) (lf 3244369) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 15637815433) (lf 123154362925152) (lf 15637815433) (lf 15637815433)) (node (lf 117111747322053) (lf 1053942375477067830) (lf 117111747322053) (lf 117111747322053)) (node (lf 128108608413863) (lf 134701180551200) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 46731190542357) (lf 837753102903230488) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819243183) (lf 109961364242456) (lf 12819243183) (lf 12819243183)) (node (lf 1679437) (lf 1035933474257403968) (lf 1679437) (lf 1679437)) (node (lf 16040943823) (lf 1103490773510832196) (lf 16040943823) (lf 16040943823))) (node (node (lf 32437539397651) (lf 94567060389932) (lf 32437539397651) (lf 32437539397651)) (node (lf 101717107859607) (lf 954848888681562140) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728595) (lf 116555749441620) (lf 1728595) (lf 1728595)) (node (lf 16577716415) (lf 7453178237092054122508) (lf 16577716415) (lf 16577716415)))) (node (node (node (lf 13221798021) (lf 3326251) (lf 1044936278955327514) (lf 13221798021)) (node (lf 8338730055520019054755) (lf 123158725189728) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12819325103) (lf 109963243077684) (lf 12819325103) (lf 12819325103)) (node (lf 15101321423) (lf 1103475376589717516) (lf 15101321423) (lf 15101321423))) (node (node (lf 1187975) (lf 3539291) (lf 1187975) (lf 1187975)) (node (lf 90068884532267569981440010) (lf 126452897808486) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 98531217821735768159698950) (lf 109963645730874) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500755045) (lf 134702523777060) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 99516071190661) (lf 83572212662296) (lf 99516071190661) (lf 99516071190661)) (node (lf 11216124835161333678096) (lf 981868287690981400) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 121509793800333) (lf 123158724870230) (lf 121509793800333) (lf 121509793800333)) (node (lf 679987) (lf 1103512764549021776) (lf 679987) (lf 679987))) (node (node (lf 8043618171440365453450) (lf 819754091852234763) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12416639157) (lf 1053928081826021404) (lf 12416639157) (lf 12416639157)) (node (lf 1098999269653364884) (lf 9150639019429028773972) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3227907) (lf 828755799320117260) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 155655) (lf 3211535) (lf 738671705165398036) (lf 155655)) (node (lf 990895282651873428) (lf 837769595577647158) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 34638576115755) (lf 9150449846254446313516) (lf 34638576115755) (lf 34638576115755)) (node (lf 1549291054145634328) (lf 8486511200076538052698) (lf 1549291054145634328) (lf 1549291054145634328))) (node (node (lf 110511187435657) (lf 3162431) (lf 855785095410728998) (lf 110511187435657)) (node (lf 88859811120685952352403462) (lf 981901273039798283) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1153027620231151792) (lf 1008905279289163828) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7181492323) (lf 1103492969312894996) (lf 7181492323) (lf 7181492323))) (node (node (lf 5435957257) (lf 3342703) (lf 5435957257) (lf 5435957257)) (node (lf 26941055082509) (lf 8264916047727113371672) (lf 26941055082509) (lf 26941055082509)) (node (lf 936859236700815496) (lf 1008908578629353530) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 130857656139978) (lf 134702523826218) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 100615582834835) (lf 85767678558219) (lf 100615582834835) (lf 100615582834835)) (node (lf 12550824099) (lf 1116976278525575192) (lf 12550824099) (lf 12550824099)) (node (lf 16040730831) (lf 8265096220299510841420) (lf 16040730831) (lf 16040730831)) (node (lf 7986798679) (lf 6494019600652427411464) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1597575) (lf 3162395) (lf 7453178242589612261398) (lf 1597575)) (node (lf 12819095707) (lf 109963645501451) (lf 12819095707) (lf 12819095707)) (node (lf 12953559227) (lf 1008900880974135340) (lf 12953559227) (lf 12953559227)) (node (lf 122610245001371) (lf 128650377511012) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 81000833945388945089052676) (lf 3342661) (lf 8560199081786545356862) (lf 81000833945388945089052676)) (node (lf 15637815463) (lf 9329049686) (lf 15637815463) (lf 15637815463)) (node (lf 15235375299) (lf 109963377410102) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616103) (lf 1103472078994309146) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 10134659219) (lf 3383707) (lf 10134659219) (lf 10134659219)) (node (lf 3288719403) (lf 837753100285984792) (lf 3288719403) (lf 3288719403)) (node (lf 129206509478091) (lf 954868680830386240) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129856929895) (lf 134703463465030) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1677893641) (lf 819749699509993516) (lf 1677893641) (lf 1677893641)) (node (lf 9002857885867424645268) (lf 900825489059872796) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709085573325) (lf 1053954470105088076) (lf 123709085573325) (lf 123709085573325)) (node (lf 2105589) (lf 8191020978444014092300) (lf 2105589) (lf 2105589)))) (node (node (node (lf 2483200005) (lf 3195173) (lf 828753601236353050) (lf 2483200005)) (node (lf 87046201075363972785569808) (lf 981890277923356683) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 11732417495893667069982) (lf 9150638997438796218412) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14832738461) (lf 1103486371437723656) (lf 14832738461) (lf 14832738461))) (node (node (lf 139275) (lf 3391829) (lf 139275) (lf 139275)) (node (lf 1044931881714614408) (lf 126452897726564) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 954875284611965122) (lf 1008906378800791606) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 135805726941383) (lf 16443179040) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 83417800140907063963435012) (lf 918817891967762443) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040452267) (lf 8265060162915189489688) (lf 16040452267) (lf 16040452267)) (node (lf 5167996997) (lf 1035933474928508992) (lf 5167996997) (lf 5167996997)) (node (lf 1076488969238724782) (lf 1103509465208782916) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 85232590831888008332066826) (lf 981879286095626284) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015642841239) (lf 954848890426392604) (lf 105015642841239) (lf 105015642841239)) (node (lf 14698586323) (lf 1008922871475208276) (lf 14698586323) (lf 14698586323)) (node (lf 140753998954686) (lf 765688905285763084) (lf 140753998954686) (lf 140753998954686)))) (node (node (node (lf 319495) (lf 3260721) (lf 936839987327189024) (lf 319495)) (node (lf 10773132750418740527108) (lf 13422911600) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7084410014100092207262) (lf 1117002670831239220) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1008928926708908190) (lf 1103489670241091596) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1302667) (lf 3277151) (lf 1302667) (lf 1302667)) (node (lf 129205167038635) (lf 128651921064042) (lf 129205167038635) (lf 129205167038635)) (node (lf 927851487757353094) (lf 918836586081779770) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1621361843598311524) (lf 1103492970386636836) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 117108525670533) (lf 83570400100363) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953460909) (lf 1053925882802651160) (lf 12953460909) (lf 12953460909)) (node (lf 990904631520952460) (lf 136352864600150) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007251) (lf 6051162634893771505672) (lf 2007251) (lf 2007251))) (node (node (lf 18143888236557) (lf 918833285130780683) (lf 18143888236557) (lf 18143888236557)) (node (lf 136902151184567) (lf 9150620974244193681436) (lf 136902151184567) (lf 136902151184567)) (node (lf 6376054855) (lf 1117012562409111638) (lf 6376054855) (lf 6376054855)) (node (lf 3416479) (lf 909828289194442764) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548875) (lf 3326223) (lf 855765297221861396) (lf 548875)) (node (lf 1302559) (lf 954863185621057590) (lf 1302559) (lf 1302559)) (node (lf 1414162721943142426) (lf 1035937877001551916) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1794139) (lf 1035947768579670106) (lf 1794139) (lf 1794139))) (node (node (lf 1138699) (lf 3326271) (lf 936849888703545382) (lf 1138699)) (node (lf 12282355879) (lf 116554944118795) (lf 12282355879) (lf 12282355879)) (node (lf 4765294659) (lf 98963563511860) (lf 4765294659) (lf 4765294659)) (node (lf 15772442819) (lf 1103472078725873686) (lf 15772442819) (lf 15772442819))) (node (node (lf 9731940489) (lf 3424627) (lf 9731940489) (lf 9731940489)) (node (lf 97318390292645) (lf 7822230218754297856024) (lf 97318390292645) (lf 97318390292645)) (node (lf 1044949476249731208) (lf 1116994970223149114) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1071985919098699946) (lf 1103509463463952426) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 819738705199775878) (lf 85768618082315) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 29140480991253) (lf 9150359765465805717532) (lf 29140480991253) (lf 29140480991253)) (node (lf 14966972615) (lf 1008918473160179788) (lf 14966972615) (lf 14966972615)) (node (lf 16712130791) (lf 5682263784414951669772) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1335443) (lf 3293467) (lf 891813891356016662) (lf 1335443)) (node (lf 14966841503) (lf 102260353220619) (lf 14966841503) (lf 14966841503)) (node (lf 12953559221) (lf 981879283478380588) (lf 12953559221) (lf 12953559221)) (node (lf 999920078253801626) (lf 1117019159479058534) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 95118293082253) (lf 3260743) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416589989) (lf 119853479051275) (lf 12416589989) (lf 12416589989)) (node (lf 11953940565911115702338) (lf 954863182332723254) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 108203214782563847118798886) (lf 1103486372645683226) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10403111059) (lf 702645114081869848) (lf 10403111059) (lf 10403111059)) (node (lf 3154468903) (lf 864774698050256920) (lf 3154468903) (lf 3154468903)) (node (lf 120410416439491) (lf 105559827857472) (lf 120410416439491) (lf 120410416439491)) (node (lf 13503521126143666995246) (lf 134705745166440) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 101715094462601) (lf 109962706608172) (lf 101715094462601) (lf 101715094462601)) (node (lf 11437512784544503578662) (lf 9150449837458353291292) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123709085556881) (lf 9150621000632472748108) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007229) (lf 828744804203675660) (lf 2007229) (lf 2007229)))) (node (node (node (lf 10000343173) (lf 3260711) (lf 7305676349792728727578) (lf 10000343173)) (node (lf 2886000675) (lf 105562445217856) (lf 2886000675) (lf 2886000675)) (node (lf 106115691372719) (lf 7527109350565335220276) (lf 106115691372719) (lf 106115691372719)) (node (lf 12913153249393756520526) (lf 1103496267042521096) (lf 12913153249393756520526) (lf 12913153249393756520526))) (node (node (lf 253963) (lf 3211609) (lf 253963) (lf 253963)) (node (lf 1400875) (lf 128649974808587) (lf 1400875) (lf 1400875)) (node (lf 954875284410613892) (lf 1053942375477182518) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9076870068535266394310) (lf 134703730999328) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 99516071190675) (lf 954846693215076376) (lf 99516071190675) (lf 99516071190675)) (node (lf 8781505959783715651750) (lf 9150503878454858579992) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436448781) (lf 112163608723532) (lf 5436448781) (lf 5436448781)) (node (lf 62129856716849) (lf 1103503967784779846) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 102814874558611) (lf 94567328940076) (lf 102814874558611) (lf 102814874558611)) (node (lf 135801968320663) (lf 1053928081825906716) (lf 135801968320663) (lf 135801968320663)) (node (lf 14698569875) (lf 9150593983432754987092) (lf 14698569875) (lf 14698569875)) (node (lf 2105569) (lf 891789696731185164) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1368199) (lf 3391797) (lf 127555697704992) (lf 1368199)) (node (lf 99517413499043) (lf 981896874993221643) (lf 99517413499043) (lf 99517413499043)) (node (lf 175926223028256) (lf 918833287546896436) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332689952801) (lf 1103509461450686476) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1695879) (lf 3514795) (lf 1695879) (lf 1695879)) (node (lf 129205167022243) (lf 136347495825415) (lf 129205167022243) (lf 129205167022243)) (node (lf 1035941177349128326) (lf 954865382295502906) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16712016103) (lf 1103512761596231716) (lf 16712016103) (lf 16712016103))) (node (node (lf 7822122132367603810436) (lf 774704907143184412) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 864788446912544912) (lf 1008889886126374936) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5436465223) (lf 123158725001312) (lf 5436465223) (lf 5436465223)) (node (lf 2023603) (lf 666607513789169672) (lf 2023603) (lf 2023603))) (node (node (lf 1279039888305635340) (lf 98965106901044) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12953526453) (lf 8264952087519248678956) (lf 12953526453) (lf 12953526453)) (node (lf 65427317907527) (lf 123152819290198) (lf 65427317907527) (lf 65427317907527)) (node (lf 3211529) (lf 8781559983183671934988) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277077) (lf 828753600833699860) (lf 77978150488493595035746308)) (node (lf 6375612447) (lf 100064618643510) (lf 6375612447) (lf 6375612447)) (node (lf 105015911276699) (lf 8265060173910305767468) (lf 105015911276699) (lf 105015911276699)) (node (lf 1558297154224209946) (lf 123152819322976) (lf 1558297154224209946) (lf 1558297154224209946))) (node (node (lf 614411) (lf 3440961) (lf 8560081977201117233194) (lf 614411)) (node (lf 127005875364007) (lf 1117009265149542484) (lf 127005875364007) (lf 127005875364007)) (node (lf 13356277955) (lf 1053941276368257076) (lf 13356277955) (lf 13356277955)) (node (lf 6778806309) (lf 134702523662358) (lf 6778806309) (lf 6778806309))) (node (node (lf 14026940553) (lf 3375481) (lf 14026940553) (lf 14026940553)) (node (lf 97318390243469) (lf 9150395792063801491480) (lf 97318390243469) (lf 97318390243469)) (node (lf 50032947060803) (lf 1116994970223247418) (lf 50032947060803) (lf 50032947060803)) (node (lf 876589) (lf 1103490772168654896) (lf 876589) (lf 876589))) (node (node (lf 18143619768341) (lf 85770967580700) (lf 18143619768341) (lf 18143619768341)) (node (lf 101716973740181) (lf 810733702350274588) (lf 101716973740181) (lf 101716973740181)) (node (lf 62128917192783) (lf 1117004865827684428) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577781943) (lf 6272559594774731063308) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1089541) (lf 3440925) (lf 765696601867157530) (lf 1089541)) (node (lf 53328528777241) (lf 102261292744715) (lf 53328528777241) (lf 53328528777241)) (node (lf 12685058205) (lf 9150593961442522431532) (lf 12685058205) (lf 12685058205)) (node (lf 14832853205) (lf 1103464381204840456) (lf 14832853205) (lf 14832853205))) (node (node (lf 112710479093893) (lf 3195211) (lf 112710479093893) (lf 112710479093893)) (node (lf 15637880997) (lf 119856096477274) (lf 15637880997) (lf 15637880997)) (node (lf 11953940565911115702276) (lf 9150539923744552026166) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 131407277777095) (lf 1103496268250480666) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14161240211) (lf 810731504870522904) (lf 14161240211) (lf 14161240211)) (node (lf 7449468967) (lf 1008916277895102488) (lf 7449468967) (lf 7449468967)) (node (lf 8043708269824413548682) (lf 981890279399964736) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13503516619794991923246) (lf 1103492972131467326) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 101165338640520) (lf 918828891312324652) (lf 101165338640520) (lf 101165338640520)) (node (lf 101717107957927) (lf 1117002669220626460) (lf 101717107957927) (lf 101717107957927)) (node (lf 941365585509941392) (lf 1008922871206690900) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17248936159) (lf 6272586616372495335436) (lf 17248936159) (lf 17248936159)))) (node (node (node (lf 11074117765) (lf 3195179) (lf 8560054946807259938842) (lf 11074117765)) (node (lf 15235063971) (lf 116561655005191) (lf 15235063971) (lf 15235063971)) (node (lf 12953575583) (lf 8265006135112823734324) (lf 12953575583) (lf 12953575583)) (node (lf 12913148743045081579550) (lf 1103463281961631756) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 647199) (lf 3359067) (lf 647199) (lf 647199)) (node (lf 58827831894059) (lf 9329049700) (lf 58827831894059) (lf 58827831894059)) (node (lf 12027664488512300269574) (lf 1053942375879884854) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9076870068535266164902) (lf 134706147213344) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117110136283283) (lf 1008889885857349643) (lf 117110136283283) (lf 117110136283283)) (node (lf 62126769446957) (lf 8486457120597125791768) (lf 62126769446957) (lf 62126769446957)) (node (lf 121509793849541) (lf 116561655136340) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129454063665) (lf 1103509465611436106) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 120409073868947) (lf 94567329038380) (lf 120409073868947) (lf 120409073868947)) (node (lf 9076626847213796245654) (lf 1008892085149630492) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1531270608053633044) (lf 1117009263874310228) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17248821441) (lf 8560027917512914272268) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 9739988966106397196292) (lf 3359031) (lf 828753601907441700) (lf 9739988966106397196292)) (node (lf 99517413499013) (lf 1053954472319729740) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115691421873) (lf 954862084565925940) (lf 106115691421873) (lf 106115691421873)) (node (lf 141302345490641) (lf 1103472078591655956) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 7600842271574581133446) (lf 3178857) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8633913990596238000266) (lf 7822122132363240767512) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107132035271) (lf 102261292974138) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925227) (lf 1103486373450989606) (lf 1925227) (lf 1925227))) (node (node (lf 7822230220957885309060) (lf 819740897712504843) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3959873587) (lf 9150593950447406153752) (lf 3959873587) (lf 3959873587)) (node (lf 6375989323) (lf 13422690404) (lf 6375989323) (lf 6375989323)) (node (lf 1108019663920054450) (lf 828744803935240200) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 103914386186389) (lf 98965107015732) (lf 103914386186389) (lf 103914386186389)) (node (lf 16711622837) (lf 819749696892747820) (lf 16711622837) (lf 16711622837)) (node (lf 5839167513) (lf 7517012054) (lf 5839167513) (lf 5839167513)) (node (lf 3326217) (lf 828744804740546580) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 155653) (lf 3293453) (lf 828747003763834900) (lf 155653)) (node (lf 121506572181645) (lf 1116991672695062580) (lf 121506572181645) (lf 121506572181645)) (node (lf 16711622809) (lf 9150422824656682041388) (lf 16711622809) (lf 16711622809)) (node (lf 6510256153) (lf 1117021358502264918) (lf 6510256153) (lf 6510256153))) (node (node (lf 110511187370117) (lf 3440955) (lf 828755801064947750) (lf 110511187370117)) (node (lf 10847144907794593103878) (lf 116557292945492) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 869299194305118384) (lf 1116991671688151092) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 140752589668560) (lf 1103486372243030036) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 5435957261) (lf 3244399) (lf 5435957261) (lf 5435957261)) (node (lf 3288703019) (lf 9150287705672744402968) (lf 3288703019) (lf 3288703019)) (node (lf 128106595131529) (lf 981886980865081402) (lf 128106595131529) (lf 128106595131529)) (node (lf 131407411962027) (lf 1103509463195516966) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 84023517438318590189256710) (lf 954848891969896476) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550856883) (lf 1035911484695953432) (lf 12550856883) (lf 12550856883)) (node (lf 14027448523) (lf 136352864600176) (lf 14027448523) (lf 14027448523)) (node (lf 8121147495) (lf 6272631650169745866760) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1597573) (lf 3277079) (lf 8191291198819703324692) (lf 1597573)) (node (lf 6375596055) (lf 1116992772206690358) (lf 6375596055) (lf 6375596055)) (node (lf 855787295844155546) (lf 954857685714108460) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 121510733373595) (lf 1053968763756265572) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 1155085) (lf 3195205) (lf 1044939579503476798) (lf 1155085)) (node (lf 15637733541) (lf 6711590923) (lf 15637733541) (lf 15637733541)) (node (lf 14161600707) (lf 9150422830154240180278) (lf 14161600707) (lf 14161600707)) (node (lf 13134550210374361710628) (lf 1103496267982045206) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1812111379) (lf 3187075) (lf 1812111379) (lf 1812111379)) (node (lf 846771849111306380) (lf 9150404799263056248856) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 99740291233317385788735498) (lf 9150503900445091135552) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 827437) (lf 1103512762401538096) (lf 827437) (lf 827437))) (node (node (lf 1677910025) (lf 810742500255236140) (lf 1677910025) (lf 1677910025)) (node (lf 9002857885867424759956) (lf 819740901605031964) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12396716473473078771728) (lf 1008918474234003532) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1153058410315284664) (lf 7305577262904345001996) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 1409392645) (lf 3244321) (lf 909811792090497050) (lf 1409392645)) (node (lf 87046200935750735069642768) (lf 1116994971498381370) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 35738356244511) (lf 1035922479812231212) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101304989) (lf 1103475376321282056) (lf 15101304989) (lf 15101304989))) (node (node (lf 7527046280383705464964) (lf 3260753) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 15637880969) (lf 123152819290123) (lf 15637880969) (lf 15637880969)) (node (lf 112713432342661) (lf 100063075024950) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407143526599) (lf 134701314785312) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 46732801155093) (lf 864774695634010123) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040468655) (lf 1117002668952191000) (lf 16040468655) (lf 16040468655)) (node (lf 44535388921925) (lf 1053947873035321408) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943791) (lf 1103492972534120516) (lf 16040943791) (lf 16040943791))) (node (node (lf 50031738724379) (lf 94563771711499) (lf 50031738724379) (lf 50031738724379)) (node (lf 135802102669479) (lf 8265096193911231774748) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839167571) (lf 1117009263874195540) (lf 5839167571) (lf 5839167571)) (node (lf 16040845503) (lf 8559982881516640485388) (lf 16040845503) (lf 16040845503)))) (node (node (node (lf 1105927) (lf 3178801) (lf 7453340374375221149722) (lf 1105927)) (node (lf 1351717) (lf 13422878820) (lf 1351717) (lf 1351717)) (node (lf 12819325087) (lf 1008916279774150708) (lf 12819325087) (lf 12819325087)) (node (lf 15101321375) (lf 1103478675124649996) (lf 15101321375) (lf 15101321375))) (node (node (lf 1302673) (lf 3162463) (lf 1302673) (lf 1302673)) (node (lf 129204361732267) (lf 126451354222603) (lf 129204361732267) (lf 129204361732267)) (node (lf 113812943986883) (lf 109963645845562) (lf 113812943986883) (lf 113812943986883)) (node (lf 66528037642343) (lf 1103486373316771876) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 117108257235077) (lf 1035911486239457304) (lf 117108257235077) (lf 117108257235077)) (node (lf 11879702701) (lf 1008889885857857560) (lf 11879702701) (lf 11879702701)) (node (lf 990906280989769924) (lf 13422592086) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1666396739890462770) (lf 1103509466953613406) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 8043618172539877081226) (lf 837768490630152203) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 101717107974297) (lf 85769423978524) (lf 101717107974297) (lf 101717107974297)) (node (lf 1098995421161226388) (lf 1117009263874408532) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3252619) (lf 7453250294686092181516) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548871) (lf 3244303) (lf 747678904554356756) (lf 548871)) (node (lf 990895282651873420) (lf 864791188308672523) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 34638576050203) (lf 954873083708735532) (lf 34638576050203) (lf 34638576050203)) (node (lf 1549304248285167640) (lf 1008926170815397978) (lf 1549304248285167640) (lf 1549304248285167640))) (node (node (lf 13490069641) (lf 3244351) (lf 882806693175001126) (lf 13490069641)) (node (lf 11745419427) (lf 1008922873824018516) (lf 11745419427) (lf 11745419427)) (node (lf 1153027620231119024) (lf 1008905280094470196) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15772475619) (lf 1103496267847827476) (lf 15772475619) (lf 15772475619))) (node (node (lf 3288604689) (lf 3482023) (lf 3288604689) (lf 3288604689)) (node (lf 3288703013) (lf 774702705502683160) (lf 3288703013) (lf 3288703013)) (node (lf 8560226109437932765320) (lf 1035930175722520634) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 130857656139946) (lf 1103486373719425066) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 100615985504407) (lf 981870486713761803) (lf 100615985504407) (lf 100615985504407)) (node (lf 12550824083) (lf 6641602571436743295004) (lf 12550824083) (lf 12550824083)) (node (lf 13893198023) (lf 954875277900152908) (lf 13893198023) (lf 13893198023)) (node (lf 7986798647) (lf 1044936277747367944) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1204363) (lf 3195163) (lf 101165136347158) (lf 1204363)) (node (lf 14966579355) (lf 918836583665713163) (lf 14966579355) (lf 14966579355)) (node (lf 12685107381) (lf 94564711579692) (lf 12685107381) (lf 12685107381)) (node (lf 120410684874907) (lf 1117021358502264932) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 81000834017446539126980612) (lf 3162439) (lf 8191291225207982391364) (lf 81000834017446539126980612)) (node (lf 12416508041) (lf 136348502523990) (lf 12416508041) (lf 12416508041)) (node (lf 8338874188302428700867) (lf 109963377508406) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 1103473178505953306) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10403094675) (lf 85771235328007) (lf 10403094675) (lf 10403094675)) (node (lf 3288719399) (lf 837753101091291160) (lf 3288719399) (lf 3288719399)) (node (lf 120410282221763) (lf 954868681635692608) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856929871) (lf 134703731900490) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 2214797321) (lf 837764092583575563) (lf 2214797321) (lf 2214797321)) (node (lf 1499191) (lf 864776896133988380) (lf 1499191) (lf 1499191)) (node (lf 123709085573321) (lf 112157703045196) (lf 123709085573321) (lf 123709085573321)) (node (lf 2105565) (lf 8559955859918876213260) (lf 2105565) (lf 2105565)))) (node (node (node (lf 4630683653) (lf 3162407) (lf 6494019610548032061466) (lf 4630683653)) (node (lf 1335331) (lf 1008911876090232843) (lf 1335331) (lf 1335331)) (node (lf 11732412989545260630046) (lf 1116987273641852972) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 8265136760400524181660) (lf 1103489669972656136) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 253969) (lf 3490133) (lf 253969) (lf 253969)) (node (lf 1044936279761125512) (lf 126450683117579) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 7822338331541218279556) (lf 1008906379606097974) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 135805726941351) (lf 134702925594656) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 83418980732527781374738436) (lf 918817896196046872) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819226791) (lf 918817893578801176) (lf 12819226791) (lf 12819226791)) (node (lf 42336231399437) (lf 1053947873438023744) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211025) (lf 1103512763743715396) (lf 7584211025) (lf 7584211025))) (node (node (lf 85232590957989897410068490) (lf 1008900880973791243) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015642742935) (lf 9150539909450900865052) (lf 105015642742935) (lf 105015642742935)) (node (lf 14295916739) (lf 8486511196778003169364) (lf 14295916739) (lf 14295916739)) (node (lf 140753462083774) (lf 101164465258508) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 581639) (lf 3309873) (lf 107764488110112) (lf 581639)) (node (lf 10773348923200854310916) (lf 136352864723064) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1581121) (lf 918833285802065972) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 1103490769752735756) (lf 1843297) (lf 1843297))) (node (node (lf 1433739) (lf 3318163) (lf 1433739) (lf 1433739)) (node (lf 102816082649251) (lf 128650377510923) (lf 102816082649251) (lf 102816082649251)) (node (lf 8486430125394151096454) (lf 9150503897146556252218) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1621361844068098150) (lf 1103496268921569316) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 117110136348821) (lf 1116976279532273688) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879686289) (lf 83570400608280) (lf 11879686289) (lf 11879686289)) (node (lf 990906280989720716) (lf 119860190019674) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2007219) (lf 6272523563778688778248) (lf 2007219) (lf 2007219))) (node (node (lf 15944730714125) (lf 954862086109429812) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416639129) (lf 1053928082228723740) (lf 12416639129) (lf 12416639129)) (node (lf 6376054807) (lf 123152013983830) (lf 6376054807) (lf 6376054807)) (node (lf 3449251) (lf 1044936278015803404) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 286739) (lf 3178773) (lf 891794094777696276) (lf 286739)) (node (lf 2214846491) (lf 100064618528822) (lf 2214846491) (lf 2214846491)) (node (lf 105016045559979) (lf 109962706419756) (lf 105016045559979) (lf 105016045559979)) (node (lf 52232909840411) (lf 1117012562409291866) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 106507) (lf 3350935) (lf 999900283486847014) (lf 106507)) (node (lf 15503581351) (lf 1053958870366240852) (lf 15503581351) (lf 15503581351)) (node (lf 5033730115) (lf 1116991671688265780) (lf 5033730115) (lf 5033730115)) (node (lf 15772442787) (lf 1103473178237517846) (lf 15772442787) (lf 15772442787))) (node (node (lf 11879456909) (lf 3473779) (lf 11879456909) (lf 11879456909)) (node (lf 97318390292621) (lf 810731501582188568) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663051) (lf 1035930176393625658) (lf 1663051) (lf 1663051)) (node (lf 925803) (lf 134702523875376) (lf 925803) (lf 925803))) (node (node (lf 819742003801809030) (lf 85771235917852) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 169328347856932) (lf 7527082315773431414812) (lf 169328347856932) (lf 169328347856932)) (node (lf 16040714439) (lf 112156897624140) (lf 16040714439) (lf 16040714439)) (node (lf 16712130743) (lf 666609712812425228) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1597587) (lf 3326235) (lf 1044936278686892054) (lf 1597587)) (node (lf 35736342749213) (lf 102263910219834) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953559213) (lf 1008900881242652716) (lf 12953559213) (lf 12953559213)) (node (lf 990912328639266970) (lf 1117021358502314090) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 112710479126669) (lf 3293511) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879620745) (lf 119856096378970) (lf 11879620745) (lf 11879620745)) (node (lf 11953868503918561476612) (lf 8265096208204882935862) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 128108608643271) (lf 1103489671180615706) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 12013723795) (lf 774702707851493400) (lf 12013723795) (lf 12013723795)) (node (lf 4228243499) (lf 9150449835259330035736) (lf 4228243499) (lf 4228243499)) (node (lf 129206509461699) (lf 1053947873035206720) (lf 129206509461699) (lf 129206509461699)) (node (lf 110620845065368920025317422) (lf 134706147819630) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 84122707067016) (lf 109962706640940) (lf 84122707067016) (lf 84122707067016)) (node (lf 11437512784544503578646) (lf 954873082634993692) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709085524113) (lf 1053954470507790412) (lf 123709085524113) (lf 123709085524113)) (node (lf 1810621) (lf 693631310576697356) (lf 1810621) (lf 1810621)))) (node (node (node (lf 11074084997) (lf 3309863) (lf 7453250302382673575962) (lf 11074084997)) (node (lf 11208532131) (lf 1053947873035026443) (lf 11208532131) (lf 11208532131)) (node (lf 106115691372703) (lf 837768494254080052) (lf 106115691372703) (lf 106115691372703)) (node (lf 105784551419033653416149022) (lf 1103503963624030216) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 385035) (lf 3227993) (lf 385035) (lf 385035)) (node (lf 32438747504683) (lf 128652189450340) (lf 32438747504683) (lf 32438747504683)) (node (lf 954875284611965060) (lf 100063075139638) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 9076870068535266394278) (lf 134704133701664) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 117108257235091) (lf 83571944112152) (lf 117108257235091) (lf 117108257235091)) (node (lf 1450033) (lf 954846689658306584) (lf 1450033) (lf 1450033)) (node (lf 114912724082885) (lf 116561655021652) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584161873) (lf 1103509465343000646) (lf 7584161873) (lf 7584161873))) (node (node (lf 120407060603027) (lf 1053936880133685292) (lf 120407060603027) (lf 120407060603027)) (node (lf 7010591510958326464662) (lf 85769423863836) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 981901281160872082) (lf 1035944469373681748) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2105537) (lf 6272631652368769122316) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1630343) (lf 3424565) (lf 936856480001851424) (lf 1630343)) (node (lf 12148121765) (lf 112159246549068) (lf 12148121765) (lf 12148121765)) (node (lf 1441187619047604256) (lf 9150503893848021368884) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6510223393) (lf 1103512759985618956) (lf 6510223393) (lf 6510223393))) (node (node (lf 1433759) (lf 3391845) (lf 1433759) (lf 1433759)) (node (lf 6862972516324592599178) (lf 136348502524016) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912455614661) (lf 954865383100809274) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257865) (lf 1103475378334548006) (lf 15638257865) (lf 15638257865))) (node (node (lf 7822230220957885309074) (lf 810733703893778460) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1466419) (lf 8486511163792654336024) (lf 1466419) (lf 1466419)) (node (lf 6376005711) (lf 1117015866312949856) (lf 6376005711) (lf 6376005711)) (node (lf 1859795) (lf 6051198663690790535176) (lf 1859795) (lf 1859795))) (node (node (lf 1279038238836817932) (lf 98961818288139) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115288703129) (lf 810742497637990444) (lf 106115288703129) (lf 106115288703129)) (node (lf 52232641372183) (lf 1117015860944044118) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227913) (lf 5682272796012252938260) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1106053) (lf 3326229) (lf 7453250299084138692628) (lf 1106053)) (node (lf 2080595991) (lf 100062269456395) (lf 2080595991) (lf 2080595991)) (node (lf 105015911211163) (lf 918828888695078956) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558295504352788506) (lf 1117015860944076896) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 1155211) (lf 3506497) (lf 1044936280029069354) (lf 1155211)) (node (lf 8486322024707295297670) (lf 123154362794070) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13624713411) (lf 9150639001836842729524) (lf 13624713411) (lf 13624713411)) (node (lf 7047258181) (lf 1103486372377247766) (lf 7047258181) (lf 7047258181))) (node (node (lf 14027202705) (lf 3408249) (lf 14027202705) (lf 14027202705)) (node (lf 103915728511117) (lf 7822239225953552613400) (lf 103915728511117) (lf 103915728511117)) (node (lf 58829979623499) (lf 109964048498752) (lf 58829979623499) (lf 58829979623499)) (node (lf 925797) (lf 1103492971191943216) (lf 925797) (lf 925797))) (node (node (lf 13745439023113) (lf 85769423388683) (lf 13745439023113) (lf 13745439023113)) (node (lf 99517816152213) (lf 9150395794262824747036) (lf 99517816152213) (lf 99517816152213)) (node (lf 62128917192781) (lf 981896875664425036) (lf 62128917192781) (lf 62128917192781)) (node (lf 2039929) (lf 6493920523659648335884) (lf 2039929) (lf 2039929)))) (node (node (node (lf 872488965) (lf 3490077) (lf 792718200034033690) (lf 872488965)) (node (lf 53328528777233) (lf 102263910334522) (lf 53328528777233) (lf 53328528777233)) (node (lf 12684992669) (lf 1035922479141126188) (lf 12684992669) (lf 12684992669)) (node (lf 14832853197) (lf 1103466580228128776) (lf 14832853197) (lf 14832853197))) (node (node (lf 112711552835717) (lf 3342667) (lf 112711552835717) (lf 112711552835717)) (node (lf 15637717129) (lf 1117012563684425818) (lf 15637717129) (lf 15637717129)) (node (lf 112713432342723) (lf 1008906378532274230) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407277777063) (lf 1103503964831989786) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7748434236364146507923) (lf 810731505138958360) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449600047) (lf 109961364144152) (lf 7449600047) (lf 7449600047)) (node (lf 8634004080183119200394) (lf 1008911876358930496) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943847) (lf 1103496270666399806) (lf 16040943847) (lf 16040943847))) (node (node (lf 101165338624136) (lf 954857688062918700) (lf 101165338624136) (lf 101165338624136)) (node (lf 101717107957911) (lf 918820092602056732) (lf 101717107957911) (lf 101717107957911)) (node (lf 1008921229322190992) (lf 116554944135252) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17248936127) (lf 828747003226963980) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 13221601413) (lf 3244331) (lf 8781415875692177211418) (lf 13221601413)) (node (lf 11476983971) (lf 116561655423060) (lf 11476983971) (lf 11476983971)) (node (lf 105015911309487) (lf 864790092018352180) (lf 105015911309487) (lf 105015911309487)) (node (lf 123710025195727) (lf 1103466580496564236) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 647215) (lf 3391835) (lf 647215) (lf 647215)) (node (lf 90067113590792198824411146) (lf 136348502524004) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12027736546106338197510) (lf 1116992771199991862) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076870067985174806694) (lf 1103473179177041956) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 86321931657349) (lf 1008889888743620632) (lf 86321931657349) (lf 86321931657349)) (node (lf 11215908654132681342992) (lf 8634031073187070640152) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 112713566560397) (lf 116561655234644) (lf 112713566560397) (lf 112713566560397)) (node (lf 974931) (lf 1103512764146368586) (lf 974931) (lf 974931))) (node (node (lf 6862900449933387776138) (lf 1116987274648551468) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9076653869361651826838) (lf 8634085118581622439964) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 117112149942421) (lf 1035944470044786772) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162371) (lf 8781388846397831544844) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1188959098322862084) (lf 3408183) (lf 7453250307880231714852) (lf 1188959098322862084)) (node (lf 810742502000967812) (lf 112159246647372) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 106115691389105) (lf 9150539922645040398388) (lf 106115691389105) (lf 106115691389105)) (node (lf 1153045214564942032) (lf 1103473178103300116) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1187857) (lf 3228009) (lf 1187857) (lf 1187857)) (node (lf 8633913991695749628042) (lf 8264843990133075312664) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912455614601) (lf 1053944574500323386) (lf 114912455614601) (lf 114912455614601)) (node (lf 7181262891) (lf 1103489671985922086) (lf 7181262891) (lf 7181262891))) (node (node (lf 1237015) (lf 837755296490422283) (lf 1237015) (lf 1237015)) (node (lf 12282405043) (lf 1035911484024848408) (lf 12282405043) (lf 12282405043)) (node (lf 7449731147) (lf 136352864600164) (lf 7449731147) (lf 7449731147)) (node (lf 2040053) (lf 6272586614173472079880) (lf 2040053) (lf 2040053))) (node (node (lf 121506572230805) (lf 98962757812235) (lf 121506572230805) (lf 121506572230805)) (node (lf 136901614280857) (lf 819749697698054188) (lf 136901614280857) (lf 136901614280857)) (node (lf 8120967255) (lf 136347495727190) (lf 8120967255) (lf 8120967255)) (node (lf 3178765) (lf 6051225691885624573972) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 286725) (lf 3326221) (lf 7305604288900155785236) (lf 286725)) (node (lf 846763051944411276) (lf 1116991672963498036) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9150449853405433594008) (lf 864785693166534700) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 8120868889) (lf 136347495825494) (lf 8120868889) (lf 8120868889))) (node (node (lf 13490004101) (lf 3506491) (lf 828759099599880230) (lf 13490004101)) (node (lf 10847144912192639614982) (lf 116554004594699) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 9445602264933595545776) (lf 981883682330198068) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 140752589652176) (lf 1103489670777962516) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 2214731785) (lf 3285391) (lf 2214731785) (lf 2214731785)) (node (lf 24741897609229) (lf 7822194189957278826520) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035209) (lf 1008908577824047162) (lf 128107132035209) (lf 128107132035209)) (node (lf 131407411765419) (lf 1103512761730449446) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 84023517546408279848181766) (lf 954848888546885643) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12282388643) (lf 9150620972045170425880) (lf 12282388643) (lf 12282388643)) (node (lf 14027448519) (lf 954875276960628812) (lf 14027448519) (lf 14027448519)) (node (lf 8121147479) (lf 6493992579054663139336) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1204359) (lf 3293463) (lf 6272586621870053474326) (lf 1204359)) (node (lf 6375858207) (lf 864793387331960843) (lf 6375858207) (lf 6375858207)) (node (lf 846779546229620890) (lf 954857686519414828) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610245066955) (lf 126451354222692) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 42334217805837) (lf 3227973) (lf 1071965575314260038) (lf 42334217805837)) (node (lf 12416589991) (lf 128652189450326) (lf 12416589991) (lf 12416589991)) (node (lf 15235342531) (lf 864791190724673590) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 1103509462121775126) (lf 1892455) (lf 1892455))) (node (node (lf 5570207763) (lf 3219847) (lf 5570207763) (lf 5570207763)) (node (lf 846773498580074636) (lf 7822257240352062128152) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 113813212455107) (lf 954868679890862144) (lf 113813212455107) (lf 113813212455107)) (node (lf 630829) (lf 134702926594110) (lf 630829) (lf 630829))) (node (node (lf 18143619751945) (lf 819749699241558060) (lf 18143619751945) (lf 18143619751945)) (node (lf 9002839869819446395028) (lf 9150404801462079504412) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12396716473473078755344) (lf 9150593979034708475980) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1121531563521933496) (lf 7453151215494289850380) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 2483134469) (lf 3277089) (lf 7453223280784909303834) (lf 2483134469)) (node (lf 87046201075363972919820304) (lf 954868679756480523) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 96111964126363120197550110) (lf 9150620983040286703660) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832804045) (lf 1103478674856214536) (lf 14832804045) (lf 14832804045))) (node (node (lf 7527046286980976582794) (lf 3293521) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 828759099600830600) (lf 1117015861950873696) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 117111478853765) (lf 1116992771199778870) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407143526567) (lf 134701583253536) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 29139004465157) (lf 109961364430872) (lf 29139004465157) (lf 29139004465157)) (node (lf 11745452199) (lf 7822338305145354944536) (lf 11745452199) (lf 11745452199)) (node (lf 5436448843) (lf 105560633278528) (lf 5436448843) (lf 5436448843)) (node (lf 16040911055) (lf 1103496271069052996) (lf 16040911055) (lf 16040911055))) (node (node (lf 50031738740763) (lf 94567328825388) (lf 50031738740763) (lf 50031738740763)) (node (lf 135802102669463) (lf 954848889621086236) (lf 135802102669463) (lf 135802102669463)) (node (lf 6107603027) (lf 981901274516242516) (lf 6107603027) (lf 6107603027)) (node (lf 140753999085790) (lf 8781343810401557757964) (lf 140753999085790) (lf 140753999085790)))) (node (node (node (lf 73735) (lf 3211569) (lf 8191264180520473935898) (lf 73735)) (node (lf 55528894275619) (lf 126457260073062) (lf 55528894275619) (lf 55528894275619)) (node (lf 12819292335) (lf 109963243192372) (lf 12819292335) (lf 12819292335)) (node (lf 14967070927) (lf 134702523580428) (lf 14967070927) (lf 14967070927))) (node (node (lf 1433745) (lf 3211615) (lf 1433745) (lf 1433745)) (node (lf 102815948431523) (lf 126453166243942) (lf 102815948431523) (lf 102815948431523)) (node (lf 127007083520195) (lf 109963645943866) (lf 127007083520195) (lf 127007083520195)) (node (lf 66528037642341) (lf 1103489671851704356) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 117110136316053) (lf 1053925885017407512) (lf 117110136316053) (lf 117110136316053)) (node (lf 106114751783085) (lf 83569595301912) (lf 106114751783085) (lf 106114751783085)) (node (lf 936861435992506508) (lf 128656283091030) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023669) (lf 1103512766159634536) (lf 2023669) (lf 2023669))) (node (node (lf 1286173) (lf 837768496066019380) (lf 1286173) (lf 1286173)) (node (lf 12953526455) (lf 1116978477548732444) (lf 12953526455) (lf 12953526455)) (node (lf 9003002017000365523092) (lf 119853479051350) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3318163) (lf 8560054939110678544396) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155659) (lf 3260687) (lf 765693303332274196) (lf 155659)) (node (lf 8117414155484147122316) (lf 918834388602028086) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1414164371814629418) (lf 109962706206764) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1549304248956272664) (lf 119854284439642) (lf 1549304248956272664) (lf 1549304248956272664))) (node (node (lf 13490135177) (lf 3277119) (lf 891813892429758502) (lf 13490135177)) (node (lf 12282290339) (lf 1008922874092453972) (lf 12282290339) (lf 12282290339)) (node (lf 1153027620096901296) (lf 1035926877187637300) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15504007363) (lf 1103509461987557396) (lf 15504007363) (lf 15504007363))) (node (node (lf 5436088337) (lf 3359091) (lf 5436088337) (lf 5436088337)) (node (lf 3288702989) (lf 774702706307989528) (lf 3288702989) (lf 3288702989)) (node (lf 1044945627757707400) (lf 1053944574500438074) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 130857655943338) (lf 1103496269324222506) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 6715326495144419672198) (lf 1008892084880637963) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 6863008549520194945170) (lf 774704904525938716) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14966972619) (lf 954875278705459276) (lf 14966972619) (lf 14966972619)) (node (lf 7986667575) (lf 1071957875511640072) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1335435) (lf 3244315) (lf 828753600967917590) (lf 1335435)) (node (lf 12819095703) (lf 954865381221548043) (lf 12819095703) (lf 12819095703)) (node (lf 12685107373) (lf 94565516886060) (lf 12685107373) (lf 12685107373)) (node (lf 999920078253867210) (lf 136347495825508) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 81000834017453136398098442) (lf 3211591) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 15637880999) (lf 136348770959446) (lf 15637880999) (lf 15637880999)) (node (lf 1613893) (lf 918834386253217846) (lf 1613893) (lf 1613893)) (node (lf 65428391780423) (lf 1103478676064174106) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 12013707411) (lf 702645113813434392) (lf 12013707411) (lf 12013707411)) (node (lf 4228259887) (lf 7822284261949826400280) (lf 4228259887) (lf 4228259887)) (node (lf 129206375243971) (lf 9150539929242110165056) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129856897071) (lf 134704134553680) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 84122774184073) (lf 837764098019508268) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638307581975) (lf 864776897073512476) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709085556937) (lf 1117004865827799116) (lf 123709085556937) (lf 123709085556937)) (node (lf 2105533) (lf 8781316788803793485836) (lf 2105533) (lf 2105533)))) (node (node (node (lf 4630814725) (lf 3211559) (lf 828755800259641370) (lf 4630814725)) (node (lf 2617548835) (lf 105562176782400) (lf 2617548835) (lf 2617548835)) (node (lf 106115691405495) (lf 819754095744565300) (lf 106115691405495) (lf 106115691405495)) (node (lf 1826911) (lf 1103490769484300296) (lf 1826911) (lf 1826911))) (node (node (lf 385041) (lf 3539285) (lf 385041) (lf 385041)) (node (lf 1044936280432230536) (lf 126453166162020) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 918844288368394372) (lf 9150593966940080570422) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407143297191) (lf 134703328296992) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 83418980840614172431630340) (lf 954846692946640920) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16040452263) (lf 8633995044390051610648) (lf 16040452263) (lf 16040452263)) (node (lf 5436448837) (lf 1116998268758130752) (lf 5436448837) (lf 5436448837)) (node (lf 62129856913489) (lf 1103492972668338246) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 102815008792731) (lf 1008900883859898412) (lf 102815008792731) (lf 102815008792731)) (node (lf 135802505322663) (lf 1008892084881113116) (lf 135802505322663) (lf 135802505322663)) (node (lf 14295916691) (lf 8634085149367948017748) (lf 14295916691) (lf 14295916691)) (node (lf 135255903944894) (lf 855760899175350284) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 1122439) (lf 3326257) (lf 108863999754272) (lf 1122439)) (node (lf 11611185315) (lf 954875276826345483) (lf 11611185315) (lf 11611185315)) (node (lf 35738356162593) (lf 8043699249423435006004) (lf 35738356162593) (lf 35738356162593)) (node (lf 6510338129) (lf 1103492968776024076) (lf 6510338129) (lf 6510338129))) (node (node (lf 1695883) (lf 3342687) (lf 1695883) (lf 1695883)) (node (lf 129204361715875) (lf 128652189499498) (lf 129204361715875) (lf 129204361715875)) (node (lf 1035937878814244998) (lf 954865381355978810) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1621361844068098148) (lf 1103503965503078436) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 117110136283269) (lf 1116976279800709144) (lf 117110136283269) (lf 117110136283269)) (node (lf 106114751766673) (lf 1116976278525362200) (lf 106114751766673) (lf 106114751766673)) (node (lf 1695823) (lf 119860190117978) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 6493884492663606050824) (lf 2023651) (lf 2023651))) (node (node (lf 18143888187405) (lf 954862082686615563) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622839) (lf 1116978477548830748) (lf 16711622839) (lf 16711622839)) (node (lf 5839052823) (lf 1035951066443415638) (lf 5839052823) (lf 5839052823)) (node (lf 3383707) (lf 7453376395475658784780) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548883) (lf 3195157) (lf 936830091722489876) (lf 548883)) (node (lf 2214846487) (lf 981884780365135883) (lf 2214846487) (lf 2214846487)) (node (lf 103916399583387) (lf 7822338316140471222316) (lf 103916399583387) (lf 103916399583387)) (node (lf 1558297154224275530) (lf 1035951066443448416) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 221195) (lf 3375425) (lf 1044936279760633894) (lf 221195)) (node (lf 15503646887) (lf 116557293158484) (lf 15503646887) (lf 15503646887)) (node (lf 5033746499) (lf 1035926877858742324) (lf 5033746499) (lf 5033746499)) (node (lf 1053968771877191842) (lf 1103475377260806166) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 14026940557) (lf 3539315) (lf 14026940557) (lf 14026940557)) (node (lf 103915460059301) (lf 810731502521712664) (lf 103915460059301) (lf 103915460059301)) (node (lf 50033081294923) (lf 1053944574903140410) (lf 50033081294923) (lf 50033081294923)) (node (lf 876645) (lf 1103486374122078256) (lf 876645) (lf 876645))) (node (node (lf 819742003734659206) (lf 1053928081825431563) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 169328347856916) (lf 7822230220953321111580) (lf 169328347856916) (lf 169328347856916)) (node (lf 16040845519) (lf 1053954470104973388) (lf 16040845519) (lf 16040845519)) (node (lf 2023655) (lf 6051198665889813790732) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1597603) (lf 3375389) (lf 738675003700281370) (lf 1597603)) (node (lf 18143888220177) (lf 981886979388424203) (lf 18143888220177) (lf 18143888220177)) (node (lf 12953559197) (lf 8634085127377715462188) (lf 12953559197) (lf 12953559197)) (node (lf 999919527894007962) (lf 1103458883646619656) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 112711552868493) (lf 3342663) (lf 112711552868493) (lf 112711552868493)) (node (lf 15637815461) (lf 1053962168901124186) (lf 15637815461) (lf 15637815461)) (node (lf 11953940561512599404548) (lf 954863183272247350) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 128108608643239) (lf 1103490770692259866) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 14161207443) (lf 774702701744422923) (lf 14161207443) (lf 14161207443)) (node (lf 7449468971) (lf 954873082366558232) (lf 7449468971) (lf 7449468971)) (node (lf 129207314800843) (lf 105560633163840) (lf 129207314800843) (lf 129207314800843)) (node (lf 13503521126143666798638) (lf 1103489673596534846) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 101165338640532) (lf 918828891043889196) (lf 101165338640532) (lf 101165338640532)) (node (lf 11437512780695877238806) (lf 109961632579612) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1008921229322191048) (lf 9150639015030982262860) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 140753864720572) (lf 6051225687487578062860) (lf 140753864720572) (lf 140753864720572)))) (node (node (node (lf 13221568645) (lf 3326247) (lf 7674611231267590848538) (lf 13221568645)) (node (lf 11476967587) (lf 105562176880704) (lf 11476967587) (lf 11476967587)) (node (lf 12953575607) (lf 9150422829054728552500) (lf 12953575607) (lf 12953575607)) (node (lf 12913153249393756454942) (lf 1103509461182251016) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 647179) (lf 3277145) (lf 647179) (lf 647179)) (node (lf 32438613270563) (lf 9060614244) (lf 32438613270563) (lf 32438613270563)) (node (lf 1630279) (lf 1116992771199893558) (lf 1630279) (lf 1630279)) (node (lf 8781695141208057757862) (lf 134705073340448) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 99516339626131) (lf 981868287690473483) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737416622125) (lf 8265096191712208519192) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510062301387) (lf 981901280421822548) (lf 121510062301387) (lf 121510062301387)) (node (lf 7584161841) (lf 1103512763877933126) (lf 7584161841) (lf 7584161841))) (node (node (lf 120409073885339) (lf 94567060602924) (lf 120409073885339) (lf 120409073885339)) (node (lf 9076653869361651925158) (lf 1116978477548617756) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1744981) (lf 1053958868151599188) (lf 1744981) (lf 1744981)) (node (lf 17249018081) (lf 7010501415318493364236) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1122313) (lf 3506485) (lf 999906875724562464) (lf 1122313)) (node (lf 11611185285) (lf 112159514984524) (lf 11611185285) (lf 11611185285)) (node (lf 175926222913568) (lf 954862082821095476) (lf 175926222913568) (lf 175926222913568)) (node (lf 1585320401457250336) (lf 1103464382010146836) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1695903) (lf 3359079) (lf 1695903) (lf 1695903)) (node (lf 8633859947400709554314) (lf 136347495825419) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147973) (lf 9150539925943575281722) (lf 128106595147973) (lf 128106595147973)) (node (lf 16712016073) (lf 1103478676869480486) (lf 16712016073) (lf 16712016073))) (node (node (lf 7822230218758660702340) (lf 810733698323546123) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3691421747) (lf 8634085116382599184408) (lf 3691421747) (lf 3691421747)) (node (lf 7449747535) (lf 126457259802724) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 828743704423596040) (lf 1859763) (lf 1859763))) (node (node (lf 1279039888305586188) (lf 981883680853491723) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 136902151184565) (lf 810742498443296812) (lf 136902151184565) (lf 136902151184565)) (node (lf 6510272597) (lf 126450683117654) (lf 6510272597) (lf 6510272597)) (node (lf 3260681) (lf 675621310113693716) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138821) (lf 3162391) (lf 7453367392674450538516) (lf 1138821)) (node (lf 4228112411) (lf 100064887078966) (lf 4228112411) (lf 4228112411)) (node (lf 102816351084699) (lf 918828889500385324) (lf 102816351084699) (lf 102816351084699)) (node (lf 12765570287405265141786) (lf 1035951067114553440) (lf 12765570287405265141786) (lf 12765570287405265141786))) (node (node (lf 1269899) (lf 3522881) (lf 909828291610361904) (lf 1269899)) (node (lf 11879637157) (lf 123151745466379) (lf 11879637157) (lf 11879637157)) (node (lf 14161584323) (lf 1116991671688364084) (lf 14161584323) (lf 14161584323)) (node (lf 7047258149) (lf 1103489670912180246) (lf 7047258149) (lf 7047258149))) (node (node (lf 936845489248239752) (lf 3424633) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 846773498580123812) (lf 819738700836945944) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 99739700883462732043010058) (lf 109964048597056) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 925773) (lf 1103496269726875696) (lf 925773) (lf 925773))) (node (node (lf 1677910037) (lf 1116978478555529244) (lf 1677910037) (lf 1677910037)) (node (lf 103916265447573) (lf 7084369465202851627036) (lf 103916265447573) (lf 103916265447573)) (node (lf 12396644407632502292496) (lf 981896876469731404) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 206716307161192) (lf 828743704692031500) (lf 206716307161192) (lf 206716307161192)))) (node (node (node (lf 1409359877) (lf 3522845) (lf 101165404782618) (lf 1409359877)) (node (lf 53330676293661) (lf 102263641997370) (lf 53330676293661) (lf 53330676293661)) (node (lf 7084401006900703232156) (lf 1053936877919043628) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 14832853149) (lf 134699301470216) (lf 14832853149) (lf 14832853149))) (node (node (lf 112711552966797) (lf 3178833) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416589961) (lf 123154362826848) (lf 12416589961) (lf 12416589961)) (node (lf 117111478853827) (lf 100062269718582) (lf 117111478853827) (lf 117111478853827)) (node (lf 135805324288199) (lf 1103509462390210586) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1220629) (lf 819738704125280280) (lf 1220629) (lf 1220629)) (node (lf 11879702699) (lf 1035937875659374616) (lf 11879702699) (lf 11879702699)) (node (lf 8634058124478226456714) (lf 1008911877164236864) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407411994831) (lf 1103509464806129726) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1269787) (lf 954857684640038923) (lf 1269787) (lf 1269787)) (node (lf 105015777091751) (lf 918820093407363100) (lf 105015777091751) (lf 105015777091751)) (node (lf 1008921229322158224) (lf 1035944469373567060) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16577847519) (lf 7231817308207136849932) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 11074183301) (lf 3260715) (lf 7453277323980437848090) (lf 11074183301)) (node (lf 12013887651) (lf 13422878806) (lf 12013887651) (lf 12013887651)) (node (lf 105015911309471) (lf 9150449850652492824628) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101321435) (lf 134699569905676) (lf 15101321435) (lf 15101321435))) (node (node (lf 81605370723245044590002182) (lf 3440987) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90068884478223274941366282) (lf 136347495727115) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12027736550504384708614) (lf 864793390553235514) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1908841) (lf 1103475378200330276) (lf 1908841) (lf 1908841))) (node (node (lf 99516339658901) (lf 83571944226840) (lf 99516339658901) (lf 99516339658901)) (node (lf 11216124826914795126800) (lf 954846691403137048) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 114912724033677) (lf 1117009269243183188) (lf 114912724033677) (lf 114912724033677)) (node (lf 974899) (lf 1103503968455868496) (lf 974899) (lf 974899))) (node (node (lf 8043492070650799079562) (lf 1116987274916986924) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9076653868811560468630) (lf 9150593952646429409308) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510330671253) (lf 9150621005030519259220) (lf 121510330671253) (lf 121510330671253)) (node (lf 3187075) (lf 828753600296828940) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1188963496369373188) (lf 3424567) (lf 8560054952304818077732) (lf 1188963496369373188)) (node (lf 1368103) (lf 112157702848523) (lf 1368103) (lf 1368103)) (node (lf 141300197744817) (lf 1008905279020646452) (lf 141300197744817) (lf 141300197744817)) (node (lf 123709958095056) (lf 1103475377126588436) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1140957193) (lf 3309929) (lf 1140957193) (lf 1140957193)) (node (lf 1417261) (lf 702645111464624152) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 102262098280506) (lf 128106595147913) (lf 128106595147913)) (node (lf 61030076604459) (lf 1103490771497566246) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 47832447000599) (lf 837755301926486044) (lf 47832447000599) (lf 47832447000599)) (node (lf 12550840499) (lf 1053925882802765848) (lf 12550840499) (lf 12550840499)) (node (lf 6375989319) (lf 126457259884646) (lf 6375989319) (lf 6375989319)) (node (lf 2007253) (lf 7453178234893030866952) (lf 2007253) (lf 2007253))) (node (node (lf 103914386186381) (lf 98965107114036) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953526425) (lf 9150404810258172526636) (lf 12953526425) (lf 12953526425)) (node (lf 6510272537) (lf 126451354222678) (lf 6510272537) (lf 6510272537)) (node (lf 3195149) (lf 6125012668180596998164) (lf 3195149) (lf 3195149)))))))
set_option maxRecDepth 524288 in
private def p43197 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4748cc521d8a8616f290dc8af1177249c45d519981420cfc07d453f814614fa404c06701be202449287f100fa001c8b848b181be46640c2480d81be2024406892512321fc4458807b0012136a2a0c0a30a814866039834101f5020604091c704912eae2378baaa42f0ebc8be5215875e4702903d2070a81484e01e80aca423471442e520f821215e43f2520d8ae2019c24b84dca417019c26e5209917e1682903c02b01f5204e40980dea40b037c40489250fe201f2901c06703420612900c6ff0a4947fe33990daa3fb471446147e580ce1f928fdc80901bd45c68b88284922324a44888764a3e7019c8f951f9a38a21a28fbc10723eb019c04051f3808201e28f8c1a1020e0cb48be51ef80ce010c03d51ed88de0d8a8f5c6730b4945f603391a311da21541418015000e45f28d1c0670ff2209c8d15197a32e0a22447c907111d45fe06f917f049147a6411882ea307006c06f91830fc121864768860a30b02848c248a79232229a8f3c2570645479609591cc916f225445b483391da20ca8c9d19301bd202e40580dea1b7037c2d290db1011478e8e38242a3c3019c07f80a900f6477e8e28800a3bb04a40c142dd881a0b728edc5c90ca218628ecc09905b9220e4948882a3af208c42251d59192225440351b790c223b44025149813a045418d91b6923f247c44d47e78fce2322580cb01028205145e44b0196ba052458048dd92522372440d1491101247e490891e9023204406f48cb9252232a884c379072d216642c910906b91fbe23887ef1101474e14f83d6a2ab45541ca51d186f20e5240bc817124e1fca8e7c58b01f51fa608987e8a2cb03940759164a39b01c411783c1031d46fe1bc91bea397037c8c1885aa393249442c4851923221428e3c845238b24643fa51c38342090a8e0c06901be46640c451bf872a44f420851bd925622028ddd1550f3d46e642d919d06bd455e1bc8873a2ae1e7a3f5c7eb04ca21cc1ca47ff924e1ffa8b4d16906bd46de02d80c0a36b249c42d5197a32e21428d3c06b234d46ce10a81eb01be02ac8c9c809124a1ff2426c10306160d7a3f4c09d00a203023f3c0df0fd2204a3efc84d10aa1f7c3f387f1116a464a8d8c80d01bd1f9606f8809101a1f7c3f287f11162464e8c9807ca35f037c26e880d235b246445851ab90aa23b445a51a990da0d7a8d3c2530509469624b85f509c5468e03c800503054686054835d233f1ffc8cec92710cd466e051858501f546568ca80de9047246441151999046465e48c880ca32b203c87d818290db1f9c43651938012137240fc925103d46460348041020e06848c7c07922cf037c8b387f09063241c418518d915a21028c5d10b06b945e68bc884ca31308740c15187924a2132416c9271059461612b82fc915b24944565183924e202a8c0c841048945fe8b3884083c3027c0f04825904a241c429517d830601e48bdc81f22f324943f85177908645d64938816a2df02848b750ef814643ba8b9c7e710a945c642a80df0fce20428b7c34905f1079604f81e4a2db094c14141e5826607928b5c35d22d3037c4329167924a20228b2c0590181458e38a8c4ca2c3027c0f2515f8efe130c32385e0a27b44f44405121886e192c890515d8efa1bc43d0515b816a15b28acc1c503e1455e1cb9155923a454e49488728fdb247c3f6889b08e145461aa8470a29f04fc1cb514d8ec60e5a44bd0f300711fbe3f78896a297171c30c51498fde225c239514788e60ed48a2c89710f724ac43d51438efa0dfc1fe83a4a28308fc239513f8b92186289dc42d227521d643a84730fda226a89ec92b10e144ee1fc9134a2730ddc1cb5137811e144289ac77f06fe059c1d251338c7a1eda898c17f0769244e489876491b7236c4958836a25f1e443e4512d827604e43bd512b9256236a894c8db1256246a893c83b224b248443a4697806600d434b512384c20d2c17b5121816a0832862c7692189447e21b87b6a23b0d2417a48f1868e0bda2e0c91f124223c22dbc5b701d2170288dc423084e028412b834905ed0c5e12b831705e944661ce812f02e1436625190d8a22f028c2c684a30a8144563c083f308660e8a889c12b02e144468888db3a2261b843738db2a22736e43718db0a22336bc6d686e51b5133b66748ced0dce33aa3d4c7d70f51443e0038001065a0a14886c35f22172134884c92510c9441e2178426a20b1e443d351038b2608c4335488b924a222a880c7d521ff10d43db44eb80ea13aa87ec8b321f7241c41250f989da1afe35a86bf0ef543de216837f074543d607780f3007143ce12c825b0ef543c603a858d09d543be2c78540a1db31342178d1aa1d7165c07d50e982621752873c6430ad143963c987a6a1c715c42d148e5924a2392870c6430ad9437e3be87910f4943762cf88ad21b7249445f427382a609cc01c50d98146163429d467b8cf619e43db50d18146127486850d78b0e01d427a849b09d94356037858709fa13b2869c06f0236140c04850d18aaa161429d50cf8b0e13f427550cd8ed6432e32590c9887a1eda863c76b218b10dc861c64b0f6d43061a582f8a17f097417a48f5925223d285ec6cf216142ee2d685b501f542e609d81dea16f42dc6e885f91be542de2fe86031b8542d62e685cf007142ce1bd8443081d42c612e8347053942be32885c90c2d) (q (ReplayFast.packedGroup 6 0x4ba612791f325cf45e414152e586fa0e8a971c4f709d94b862ba88f2a5bf01c411780fa890312043db52dd807a154496dc07b25b3477c05552d78462063a96ac06309a54b4e1a28372a5a31d0c3e352cf81fe00f403d52cd866e46c2965c61303994b26119846aa58f191c3db52c5868608cc91d52c3846643aa960c17302f604bc1d152bf8d1a1c4295ec6750b3d4aee24984daa57304ac0cb51e3845e01c48f152b78d4e13b295ac24501564ace3ff8842a56313ec16752af8b2613ca875c35121d54ab62c984f0a557206440052a9a3ea4a9e8fe859ea54b19d4951d1f52543471c122529f8b2613aa94ed1c500f546de08681ef008a46da94dc379081d4a668e8913d081d4a5e2a880aaa52b191c2f151b7860646da949c58709d54a4633a8244a51f161c2dc4617910e238430b528d822e08142b080c2a51700dc26752898efa1eda0a5d1bf0295475e33885ed048a475c0c2510d865a1aac3a8910d05094a1e2fa8188a30323cc8c0520991e64822942c5d9029947a60c291e903954a0e388869504f94a0624d84f2a4ff094c8c391c905060b8c1d6927d881211aa93dc6a709e549e603e9277a2f2488293ad1c500f949ce3c0877d080d49c63f18870a4df1e443d0526d863e0312935c49309b949a62c384f2a4cf08bc932c12b031d2c3638e8b0ca4c70d44930c59501f5497e3de870ea3730cac8dc82dea4bb126c27b84d0a4b722fc2cf5259806604d41d2827ca4af012c38e826ca4ab207c8c4523f881211b42355223a38a47d2909c1170abe0312908c49b09a1483e019827ca36f02a48db82de90b30264180825110b1482e908807ca407128424f877aa403088447951fb80f645ec8c451f18fa2437a8f6c87b10e146860818047061646828f5c2ff04f90f760d0918887ab0f543b983dca3c346ac26e516d80d645b2040c067010121661958858a31700948c551a1812a46828c9c095232545c60359170a32f01ac8cb51b3820246ca87cc07521f1469604d920e8fbf01b43ef5191842e4642139c16304e50b7604c82dca20b042c2cf492b8aea47aa494c32f23d9249e04d9200924b026c91149218b06196a48cc57b2349245e04a91e0922b1df4882491380ea48fa486c2172405242e10b91f0921315cc9054907812a484a03ec06700f901fe033807e80f7019c03d428380d60a0a056c09501590b7e04c82de8397025c0e541cd812e073226fc06d09bd137603684dc8153025405445218136148226dc06d09b5138e03684e289c301b4270428780d60a1a145c06b05150a260358288831301a40c4418580d206120c3c069030d060e03481828a3f026c28f45238136148a055c095015502be04a80ae85c70264171452581361492170c09905c1240e490891290ff248443f4839925220e200dc919003523f648c88fc91ab246446a481992322062479c92523f51f7649287dc9173249448148a1924a22e244fc8a1113d2226450888890f3228443c483f914220fa470c8f311c1233647988cc907b23cc41e48f9921a23e23f1c92b0fc523de49588f6912b22544854901912a2402477c89511dd236644a88d89193225446448ab912a22aa476c8ed121123fe47688fe91d7241c47548d7920e235a423c907108d1f8649387e0914b249c452484b924e212a3b2c9170ec9243e48a87648fc7243c3b2401b8fc6006a3f0c7e100351f763ee801a80f3041c0338078a44301ac9105189825201a48c441c9842a0722915c5872455450e2169142a26b10b489a51238142448a478c0a111e14476050911c8f531df43d450e58efa439288cc05f22310c5e0508316a19f01d4867453b814614ea064c09d0191031604e80c4874f1e041d343a98f020ea285ec073217914f6051853c853b01cc14e42fd81420bf217ac0a105e90bde05082f685f3028417c50bf814242fa17dc0a105f51e863be87a08bc71dfc2f144ed80ea13b20c7c071031d06560388194832f01c40cb409180de0242061c09d0185030604e80c0818f0274063419380e2064a0c8c071032117a63bf85e88bcb1dfc2f245e18efe17822f3c77f0bcd0e963c083a487571e041d543a38f020e8a3d1c77d0f451e9e3be87a68f4b1df43d250b9813e42e20efc09f03bd077604f81dc83c7027c0f144ef80ea13ba278c07509e147960d891e4a1ef1e0487b50f1894643c2858c0732161494e3e987b6a3c70d448e7485990b20b7a03cd1e300f149460d682448393025c09281e90391020633a8080a49f1a4c01c524d8ce209223fac55f0b750c163fa891910d20d74390836284130c148ce420784121ed4103519d865e0434237835c90b7467442d51dd843e01ac1d791dca497126c267518b806e09f2279c07509e52246411888c90ab468c419c8ed112112364198854890b12343d78484917b225445e482b924a20aa8b6d16d05b2462a924c09502060c2c02380a8a48f00d42695245813e08b491d5243806e134a8e5d1cb05c5430605090c0a1a7015c869480fa3560a16035828481bf203c06f524180d60ebc8cb523f823a48f62c380faa477047491cc58901f5464e8c980aca46f0da407d481b920e206a91ac7530b4148ce2378242a46302648e0522f915a1fc2916c82d115d48ae03984fb0d8613c2914c5430b75489e25e850ca44b475c1245223892e48028cbd19701bd4886199916ca43f) (ReplayFast.packedGroup 6 0x3eda16ac3ff07e60b54016801f02e2262416c809d081a07147e7847d08f2146c16b89f88a37254c4cc8aa7152a17ec4b342d7838a00b400f817105fe02740178959028209f455a8269201607ac7cb42d5805a007c0b8898905ae0b5416c940d01460274050809f0a3610344bc81c51f9e1c3c38887c50eea18dc55d451b805a007c0b8898901460274049809f13e224cc320864714f63f0c7d88fb5276e01a410b819b12ba253449e823d028e146c4a989588a37145c28d918294f70c0c18381ef207a0acc81b49f1813a027c7c98303060e400c1598ffc92f325e431e872714f5266605180a1013e18d431987750e261f543e2848a93130284a0f898903d607b48074989a83e02740508f9b03d23f2a4bccab71331254e051809f0c764002499c93312f224f40a4895292f3050c0a089f0926724cc4bc8145131126863c7913092df29144b7942b1342071455e942d0c7218ec54dcac9153617dc557542d948a25bca1589a1038a2af4051809f0c6618d455785cb153617dc32f8ac8a85710dc1ff83f325dd233e3bf87b690f321e446752ef813a00b400f809f25dd25be04e802d003e027c4b789a1086e0ffc1f992efa5de081aa14c09d01420c8a800c5cb0c69281e04e80a1064925bea14942b03ce0274016801f0142027c1ff83f312de05c450381411f263ff41839000a857079c04e802d003e028404f83ff05660fcc4b78171140e05047c9900306064002a14c9df013a0284a1489df086a027405082b3064550a61b58320a84f1f543e550138872404aa12c435013a0284a0454238e422be255dc72115755086390872515b5507e04e80a1013e3eec81d81ef2001507601e933d8af24cf2a0dc0a1013a1ed4a0449958e4a2652a0cc71f0e3a29da55bc1c5156d50261b5832295ab2b5438e871715dd2b5656a871515b5404e13a83249f9f502480981ed1f9d505e441887ca6f31e049bc54158b7e15a2483c03d00f6477c48351ed8f120dec1cb91ed0769504e21b8488a823027404f86450419503e3c4837b0886451aa06c02d01d6065a9cdc4352735502e4d78721148550260f481eb1f41501e8bd8182a80b01740624311a2a60c441cc540384be09843bd540181320cac40853ffa70e10f406153fd8af2125c271921b0a494fee08e85bc8fbb01ac12787dca5c7126c97153f98afa125c35884e2a7ef04a445853f5813615ec47953f38672089c8d84d898bb215146c453f182c60eaa9f7c66f0cb141de337867520ed4fb608a831501894fae115841d03b94fa62ca84f0a7cf161c2dd53e5867e0c4c9f1c25705e94f8602a8090a7bf1b9c6bf53dd8dca1b8c6bd53dba77a03ec04f8426a7b315242a28fa2a7af19149295325a64a136a9eac1a51f214f4e30788d90ff54f462b9933909c14f3e18091d8a79b1bfc98353cb807a152405553c98c2a147a9e3c05f02ed4f16367829ca7871f5c3db53c18dfe14829dfc02104f94a160269284a77b02841a480faa7771c3488b53b98bb2182a40bc5d9102e01ea9dbc12302523e4a40bc81702994ed609c9160916301a445853b380c600e29d8c7d30f8d4ebe1b78435016e0c8a42dc32b06ba216c8ec53ad8656094418082dea757160435484dca75308a40998196a71316349c453a7845610741a4846aa74b107488e53a3822a031244dd12511354e86325939f817e08429cec48f258a1a1a9cdc36b091d4e660af83a4a72f09d41d1539582ce0fd41d253938c821eda9c8c6410bc105ee09681dc82eb05ec0108174a71f172c8af538d8b9617829c5c1170b794e2625184ec89ab02fc19344cb8996009426a5387822e03129c2c05d0aba127426653838c76172c2f1538186fe109a9bfc5cb0bcd4df61fa83aaa6f7023c0de537988661eda9bbc885224a44229bac2eb220d4dce31e85310c5d4dc631f81d70c612b960478512959b2b94566536f82d6179a9b6c42f0f6d4dae48f8472a6d305b41d4536782c2178a9b2c5c90c3d4d8e0a481f4a6c30ffc247535f8a621da4385535da37a20da9adc2eb0e192b9638e8ae4a6b30bac210535786f2104a9aac25705ed4d4e1b584868f871f0c2115351812e02549a7c23f03e54d362e3861ca69701ac45a91ad22e646c40088284a693026c2be88f2a68f192c890843701f64d1604e820ca6871ed42b2490f8c7a18d247cc6b311f2243a9a0c05d01854cfe29f8541093a438299ec4972677137499cd22f00f94cde03485f5123243f40c4533583de02a2223c32f08de111a999c0432663042403e532f8d1a1c2a996c32f08de20444198446a657040c2a6804901594ca63228210a64f010c26e9325a45e01ea991cff30d623fba990c6390c86077c01080c2a63f0144061531d868a162c3a5531b845204cc0ee53198c5242e2342c74f0d521cd233fc6850f5a19fa959c0a92566091298bc13906fe077298ac46f043201e2989c19126230fb40cb530f84460ebc0c1530d837a063a985c49b253d4c260ee81e1027618ba983c30104a246e2982c7f100f94c0e020807ca49f1a5492752fda5fa24aa980c035025e04c427992ff8d8a1b2c3bd52fd8e3e167a97dc6490f6d129e25384a50ef54be621d83a2a397026419a840d23954bde3218564a5eb1ab403f92f3a2f20a128eec3af23ba209414152f18b0e13b2977c1770c920832976c31d04061fa2975c7270155))) (q (ReplayFast.packedGroup 6 0x13c35084b6a96304cc8e654af8d2614bc38554ad84aa0a72a55c2eb063d52a621b94a78faa122286dc75b21b5529618a805d0181374e2fd85ff0c02374a54ec0570a0a0242546ca9d151a17f45424a9d8c0617e454e54a38d12515e37194570f3d49a63589268a943192c108548383de520aa4fc6470bcd5276309866aa93718ac0ef4317882a0c5aa4cc217021a22c2a4bd1d910c25002a4ac3ad274d524e2ea877aa9231f4c343548f8ee21de41ef548d90460612a45c225291317d40c254878aaa4344a42d3830999520e18580a8a903088ca29547f834e00fc10b8078a8fb08d41ae5471842e041ca38547983de51e2a3dc09904a61f82a3cc101015551de2a680aaa08701140809042a8eb1ab4196810d2696138c0098019284151ce1d7890aa8e30684950d2a100f551be3f8807aa8db0c2c0564483875a465a240c48309011f9e3f385a2a8d7093c14154698862077aa33c109065a23cc45887f1000a01eaa32c7af0d01518e1299170a8c31aac95f51a78666469aa2fc73d265d5176083803d23f5516e3c49459a37644e2561d2a123e52afe55f8ac2a8af1f8c48d5455916646b487d91b1001e06124bac78112e946ce04b91b2a8a70ce490b46dba2a60e6236bc6db0ede1b5a4a0cf95042e3e4249dc93b22122502955c01309c5410e0f792aa9fa7514c82181ed1fa5514e0f781e91f81514640f8182a89f14c4385544d817e15b2a25c24f2841512624b851ea7ef08749fb544793ba28141348adca55702ac955814ca88b0fbc48a533b8032001c99d54438a86134aa20c04300f650fe25b943d914a1fca55fc71d157d299638e8a649eef01c40378f768f47299438e8a6887d71e541f587a2a64f124c993543ba4e20e52a1cd1f1080a1e82531d1f906bd1e863c887d10f421bdc4a38a5f0bfe298aa1bc40123e150d620291f0a867068c7bd4f779ff650cc7bb807100de066c7bd543380e23fec0378f809ff750cc0d081a71ff550ce808819d20594e8614588250311430e21e93a092eb10ec861492f92ea24baa18c63f0f6d50be4b4871d12bd50b607980e30b7d50ae039807108ae0f52a13c7f71166136c004807aa8471c1c38486d2888f08642235421865a45c23efc7df0509451e10e821f228d507e8a28472a82b1dd43bc8262a8170bf417b8385267f10bc21152f397a217f45ed52bf849e49a619d8284a48f137406e8284a307167c898d275118543fe02881130121439e012802b006200dc85a85e4a07b43d427650378b2a13b2814c73f0d1a1b4a807c55d2017127429d50058f321f22801c331020646c2800c62922c13ff621890c29feb18540e64fcf844e0cf42264fcb843a04a40c44fb589561dea7d8c62b21b136c6199828a9733018428884ce95ff088c0c44ac98e321c5c6d64abd8fa61a0255dc43d041a4ca455bc12d22c12ad638c8b50955736c43918e269383164438184ab0a79185e3e987850f0e1e243c18cc515522aac6ff86171bd2197c3e587c708ce11a43a3873d01f6380c31c87870e3236642d9867c8c2f1e143c38dff0f1233143af875d156e1104233846908c233fc55a864f0cc61f144e0868d0ebe1d7430b49c195562aa407d89c119fd2ad65558aa90fa61e0c3e387471569185e997870d0a2a0b4c30b840e9383380c38c8d9913821044553caa7110d2ade3c387830f0a37fc5558aa90fa61f2c3e486650cc61d2455ac73d01f6380c38c8d990b66380c309871b185e02dc99f90e6938316cc30981c517aa02d499f89c0955f2abc55a8aff028a2f1a55ac14102922d62557cb171732050c63c498580e201bc0da492f925e253c0a4893a92eb2abc4ba814513092abe0a1814113d92a9e4708618952b186453dc8db03e528f621587b694731e5c3e34a358fb643fa505c50f24d2144a4fcc5cd099d27c6322868293cf1e6422b9426939f14c42b549cb8706056c1d449c7887a02fc19149c18c8616cc05a85689377008492349b58146028495f47d9a10a424437f90988f471f643d149ab92660274050836b04ea0c824d2c27507552626979807c9267502c49989892846277a4ccc43307452656051809f0c7e18ca4c4c7d905aa437a4bfc0ef01c2028c04e941492e71f6437b87a292cf16bc343495d81460274018801f12fd24e632585689267508416a8939138225744b9809d005a007c04f8603139e1f6c4998967086626940bc814912df404480281eb1f3d259e4e78643131125764a68603139d24e64d582d5281a25744a989cb013e24e44b38973038a26548144967929a18244e7495d8376023c4da493d811e06ea499c96713750b56a06840112de0b5449e942513560ffc49c89330c0e2702499c3f307fe24cc4a989cb07e626941ff8939013e25cc4ae8141038a3fd44cac17f138d2626051809d0062007c4b387b713761dfc4bfc56b0ad216bc2684979898616fa4b3c72313a524f6200896f14161e24521893d123a1e7c3738a3c927b10044b78a0b127a25fc8a983ff07e6250c4f3896386ee05041cb495d805a007c4acc3ff07e605c249ec94d147218241ff894285ab10044b782d51279253621b9410927b0ffc4a1860114690b561ff83f305aa24ce21b92ee8a3715f416bc73911da204216ac995005a0ffc00f83f302e20bfca06809d005e027c4c482d513e229ec7d88fb5033624f413e896304d2) (q (ReplayFast.packedGroup 6 0x3ea6accd591aea17e46b155e189d61b5aaefc3ff037557762c7859118915766037807501c603ccaec55db89120acc24555d98b7a1432aebc6490bd15756211842501425722ae9cb110bfe30c2ae8c09f01421092ae7c6090bfa2ce2ae6cb3b0c02358aae5c0e90cd557261c5838d0071571e04f809d041d57162288488ab872dac28e8b48aab355642b555c186961f22adfc0f90cd556f60a69177048956ee3ea84510f9556e624e853ca29b453430c558bab161c6c8b155ab8c9256aa8a7c5c30ec6453aadbc6d90daa56d62ca84eaa29f453c2f355b3870a118421155b1870a118421055af913211da9c6c63b2719562e71a8721189531263e8958a987f312438e8721187d31267158725189156b602c80c0ab5705842f455a985521b5aad3c79b0d221deaad2c059022a0302ab2c3852aca04b421355a3884e108c1a482f6923f08fc48f55a18eee1082acfc63b0b96018c02f85e68fdb1fb43cf559d870a10a2acdc5c51bd5456e325915aab3323b445a557f852e55faacbc603199555961c284272aca077aacac7670ed21b4aac9c5f51f55564647f88b491ef23dc48d478d8d121e34938558f86ee1e343f1515188824542ac6c1232931562e3c887c6ab13561c61455718f0a55c2ac3c2692b0b0ddc1ca4fb589523ed2ac1c5f90c0637b2ac0c76b0f6d55fe3cd94ee986f1c9461b557d80b6030aabdc7190e2e3632abcc355063d11d641f889f047e10bc8838421037e11049a78475014a0d541914da3aaf238643918da2aaf31c6438b8da0aaef1c6438b8daeaaeb0b4498f8326aae7161429e55718dc61e7aab7c4610f321f2aab6d14d0bb555ae251858d0a7955a638b8deca9e353c43e555678bf22f3aab2c38508be1082ab1c71718f155869b1935d29e9557e38a8ad8aa6754cc9a6555d8c8e15542c285e10b9a172c2a05529886a54a2aadc6e718d155662a085850ad9555e3048b3ca25344a430e555587ce0f52a85d50b0e2e1c546bd550b9b061c746bc4aebaa162baaaa9c7d12a0d55460df9356aa9f00d40128176aa9b00cc8b0554b8ec61872aa4c5b101f54f0e3be93c2aa8f1f4c51c55458faa1f1aaa0c59106965502aa1c7970db9550617e80370a8154fe3018d72a4e30ddc9389138aa7b0f64a9dc2290266077aa9cc5fd1aa954de0a4823f2272226e44d8476a4130444904491f88ee247c3cf5535a24a237aa99c8db26c554c63b387b6aa5f53640dd552d86de0c9aa95d357227a4742378c6dd0daa1bc4275552986d60c9a68bcd170e3a343aa8cc5af0cf9542e38b95189a9b542c6a655278b621316262856caa4b37e4a91c71d1c0554865f781491bc9547e8929138aa3b220c8594bbb9776546e3738bb8aa331c5471755178c0635f2a8ac9fb0e3a27faa89c71d1bc1544637a86d6aa1f023c0da550d84ba0d1c17e550b8e3a3512a84c0e701ca0bf401981dcaa0f1e443e55505847e353aa81c6030bee35aa5aac5fd16a942b6703871d1bf941de5b3871d16d941d638a871717c9409638a87171c35406633786751dad405e38a87171bb12fb65f1871d17d92bae71a871d1c592b4656887150e2e2b5a568cad10e3a2baa64dcc9b0cde19d483b85d92031326e64d90ad0ce241d264ecc950e2e327264dc5d9204a19c480b4c919936324438a8c9299371c7438b8c9aa307042c8c14abb8c8a2aea959c10125654c36118930ca3af086c8eb52a582164a928e5c21f239502060858080a4b304ac92c54e9809a53a2a80c10b298d520e0869482a84f042ca135003812a400a9f9c06b27e549460839250a7df15d49f753d182164f4299bc225266d1a162c08684a3bb0ce48ee53018b2a4c028dbc32b236d43ae04e90eaa8db011ca36547b80d651ea7fac2211fe9273e31e89cea7bf1b8c9ef5297820a4a5a990c64526414cd60229334a5bb041496e42dd866a0b72495c10f125524a60868928924f15f449349258af22492490c227124124660368918a9ef18fca7b54b78ae252daa7fc22d29354e6621d9398a94b0454a525479808a51e2a26c64b28992576321895ca72b10cc9ca53c5869e4f129ffc11727fd53b63ea94eca9d70dfca755001845a400218bc349062d49be3e8926ea63308b498c528d80b24a32891c705224544be3e8912ea17f0d1c85f54fd80b609f2a7dd4f5147553e635887dea9ef075c31954f5812e02649ab54f38b2e0d2c07d54f18ee61082a77c38507ad1bce3798914a9db115c80254eb885a1082a74c5d9029d2036406800300264c92a73c7770db153960d09452a9c745e403d54e18ef20f6aa6fd17b00f553760d3803f2629536e24984dea9b3065495c81bca9af045c06354d586024672a69c59106961c1c3a547dfa6761f7a6d8c2531b6153463e987ca9c4b017c0bc4db58dce1b946864dab8dce1b947124ac9959236d438f871d1b5536d65648e2b0e4636d2564c7151591533632085e29ff73feca668f7aa99f2e045a884b116bd53367fd81a31f01446e21383132235532e6338d5b02922eda6c0c6e10dce3602a64cd7d27ba35da48bc03d122d400609d9000a1d701bc08990eaa98f19d42d254c5904a061aa61c24f06720a0a98fc113263d5306029812b035e05caa5fc5cb0c6152f6116817aa9771a4401c54b989364a4aa5bc4950a8a147a81bc6bb206d52d608d8507012123c612e88f0a967) (ReplayFast.packedGroup 6 0x3eab8bc579092e136ab8ac4f526155c4e092821503954b6e2a692da84c30be417a82610e155c46338821b24a15c3e09994fe902f00fc40b570d843a0612943c225250d5c2e24997098bb212d2a5fc63b297d5c1e3ea9705886e5bae3bf92fa8f432afcb7589550f4218245565539888254e2b81c3e72855511637b9444ae0324d43908968adff130c4a456eb957e50e4b7585fd12d919de346935a8b83143c28586df0b321e7c2e08676a6e3130c69747c38ee61dc40eb937108621f0ab7eca1b0e3a288ab7dc43108455be62c0824f23c15bde383853cadeb1c7455151db838a476ab79c1492271447e31f911e92932524391895eade30de420856ef8df61d2ab76c71d15b95bae2ff8abea60b191c2f047e386f21f8a3eec0410fba4c12b74c63b0f6d5b9e2fa9324adcb0dec22183b2adc7030c1935359885e4d62563d35b05d65682546ca8d153217dc56356e18696500ca05569788720df41f283a4aa33190ca8c5483808a520aa13c19b284d55de3ea9576accf02fcb33566f887659bab25c63f2c954d9e3249366ac4b1bd4b1249f18fb627c2aa0c7072a8143ae11990eaa95710bca55546d820651b299ac1012669541e3e8950683ab18fc0ea55af885a5a5a996c7950fae1e9294ec19f2539146e04d851aa32b01a48ca5147842a451a93fc219265945b6199927e85b70b6c8b64ac3820e2b0aa2ac06928a9478635891e124d1509e10b9694a7ef214c3fb807b000e0a12992c1a1284e43ec4868017000a4c9244dc09727ed015602a88968623226c884430f861e0c44ad7436786de0d9c07d48cf8fa6233ab6fc6410d0d541e3c887c706a2541ab6ec43d2c6d4e5e21c9396adb71e5c3a487c8adb317240e28618a1bf1f4c86f56d788721eda266c06109995b563e2867eada74564893d12722115b4666d871d19a54dae9b5879e8a5314a431753938fa64e4aae2c45b08b203eaabbc42b2b8936deabb8e350e3e36daa96c0b32a595b3e38690bf0db94d1604f9344ad9b0274051856aad97027c0518634ad93062c1ed56c78ee21dcc09e55b78f360a5cadb56c582260312b61c7770ede0f62b60c28f04c55afe41687f2ad7b1b343bd56bb886e4ca2b5cc79b0db15ade044811ead6b1924ae3816125dd5ace108820d025a4f1ab58c06102ed5abe01c81d32ba95ab60b08681040e40042f156ab8c12362ab54c3c70ef55a9e8418fed060e4272ae9d5d318755a960b09382ad47027c0508426ad431ebc108554daa9a0bd2449c0a311255a7e1198422acbf110c20841d583aa597ab4ec33f068a1c32b4dc33f05e95a661148190a52f012494b569786fe0e92702c2290266063a6f5c22b22c114766f5851d1c09224e24e80388e6f1cdc44a8892ad2b048c0c256938dfe0b7ab48c4a90a755a3e1ed83d72d1b08bc0c8487590ea0e52b45c1f903795a262fa93f6ac6b06441ea559bac6a566c6e441d183a218c2ae7c79b2cf21deaae6d5cf2b995a1e1ed9685826e1deab41d67907ad5a060ab8038acff0e041c18038acf30e1cb3c521380ba484ab3ec231037559ee0c581b4acf30e2401c56778b1216e2a33c06b28cd59d60d692a4ace7272c1d4838100712cc60b683aa965f2cbc59856718c9242d401c81590bc524e605f8938acdf057c1d5566d8ef20f5a406c06d101959ae09781310ef559a61c483d6accf192c2b556658c7e18ba650c37906ee3282b31c25323955986059820c957703ec0598abaacbf174c318565d8cc219fab2dc5c90c3959468e488409a5f2a0c38f8af4966359446974b2f965e17e459786071661596600e802b00de01d4269850a96bb2d742fc860716d5595e3008b5e965f349c3008b2eacab357c5a285fb1ad5594e6f28b8b0bf6381ab28cd390bf62cd2b1fc02d2c7d308e61185f90c0e2c22611cc230c022c1a5aecdc10c022d72607cc0d0bf2303a6abcd570bf23582b26d38f2c99593e6148c310bf62c4264bc6e30dce325ab26c645098616bc8af85cd0aca43bc33f564b83ae18d2b24c7710bc1591e3a987e6ac8b15148c15207893613ba6cdc591240d147628e8d9aac871f6c9bc5641ac4e0e8ab1fc01f02ee571ab1ecc4d04d2327ab1dc8bb118145763c987d722b958e62188465039e108ab1bc645278558d62e385c91b89570623195c1084116ae2d985ab01f558ce32485e2ac632dcc3008decac5f17f43048b66ac5b17f46de54bb8d1e52eab15c1d7084558a626085e6ac4f09c413c8038ac4b1e6c14b868f09ce1b62b11c4e90db158868ea859ea92f0caca4b561f82221d4c1989168ac3b181c2fc8b6490f321e42ed55edabda21c2b0dc5890cd550ee1bb943aac171f44a83960b0cd5586605d94a0a40f028c903561786ee58560a28396ac2706fc105520f80be483ab08c0332bf530fe61f87150e361c5c62047a587e21e92b07c3fb2c1b1bdc48a560b8fa244bc2cb9506ac1306c41055607898656aab02c58f0cd5580e2c88fb50a8155262d49548a4c301d49305601806e1752affc6f724dd57f625384f2abf7082c10695f980b205daafbc5970cd557d609b8192abe71e5c3e455f181ee16f29ccc3f9273157be8ba88aeabdb44ac30c55eb8882554aaf4c05d041d579e15086d8abcb163c29e55398c9e1f2aa81c3770f120eca6accd592a0654e46af55e380de06ea6b1d5c908410bb6014826305da)))) (q (q (ReplayFast.packedGroup 6 0x3fc75752a59cd639bc27b97171cd93abe05592491d5d39767758ee72e2e13dc72e4eaf9e323c7428084f72e2e15247a84b978f6604fc3d882111cae38fc71b82bb058207bc72083271c8e0c2c5c8871d171d049e047813f037a0fb40da81991f7e00fc03f87f30ffe45d409393a91fa22e5c09292851d5e3d5476c8ba1042a4a947b04eaf8dea0aec16097631cbb39b477492491e352e8627a84fb1e95049e09f808f037a0fb40da93a91fa2066401f807f0fe63efc047813f037a1ffc5cb87b30f62084409385d9174239cc7358e5f0a0208549528e70974300fc07f92eb122d2e5e7548ebf1cba0aec16093351d560c2c7574127807e01fc3fb88d70fe645d43f888ad1f7e04fc3bf87810c1a2e845cb8bc7029a1e243cf8017024e246c26f86892b1d60763be8781192a05245f3581bae2e124424e84db0ae63d62af4c7b10f661dfc24e900b09a618acaf45819915a5c5c79658179cae13dc72658159ba21c746e55813821647bac08c77d0f0232143be877f1b8a05245eb580f8f124daa6f1c7171bc5545e6b895171ab5603615f81b6b0171dfc90858099afa601e38e8d84b00b1df43bf8ddeb0071b945c04dcd9b9a18245ad4b758c06181c5ba5801979a05145ce57ff8c06181c5bc4ddf9bb637943708ddeaffb181c5c24e298e3a38a2bfdc31f187d5fde3bf97f72ff31b943738dd4afef1dfcbf9cdd90dc637725f5cbeb0dc22fbabf5c71d193d3efe3be90ad1f7e35943738d689f7f04fcbf986070c0617643d887b30f561dfcbfb808f037a06d41f693a904162f3c34097eb12ce08c40cb80211376030c7268fbf1cd6245c3908bd4afef2d9c3738b6cafeb5efc0de81b507da4ea2bf9c77f1b7a1b9c6e157f18c0e2d9abf7c7b10f6603ec08a8210afdb045c0898510afd71ec43d597e98b6a1a1a63fc04d2e1503be3d8876b01de5b2c3354bcf8efe1e045e78c7f029236ea62cc77f0f02349c62c814917595f9e346870cafcb1a3439e870cafc704b4a7f54eb863e4544a755579888642cc23882d32af14bee3bf843d25f54a661bc9298895312a43138540afc359ac01c568787ae0f6c117968703215f7e3ea843508ae4d4abeec4612afd5f6e48794bd0c5d5f6639e86d2a517008c94557d78dea0b32beac059019146fe0e291be97e72dcc38e8b7897e31cf4a764b8d97e22e3411f8bf2a9ef14c4a7b57d385920b2c0478406ad3f08b4b4f57d18f2e1cf436a4f8382123e0a844c33706660cac8444f83821a04447c157cf8ce6091abe6c06702120cac06f51a188de0cbc8d051f9a3f247cabe5c6e717c15ba63bf96e8ab7b048c10b95bc97432bec5d08bb507da4deabe4c6390c8a077abe3c7b506455cd63249734ad8b0144b6257bd80c21782bd5c2eb084a10843bb813929fe1c4281fd7bd207e5eaabe2c059270d5f0e09681310c615f0632485e6a5cb0f8c97257bf8f661ec410557bd83de5eaa700c1ef03d23ee25c3ce01170e17ec6ef57bb86720a22b36c7712cd95ee6356975ea0b7026404b905aaf6f1c1c17b54f98b0253e2a13c5ef284d50fe02184950a9a50fcbdac0ff00f95ece10c810f10255ec63a585970f955ebe1a582fcaf5b161c27847efa166110c3f751e18faa57143e550418c8e17a27e8cfd11d5207bc72e4fd183da07a472f4fbf9f7e07b40f48fd09f7f3efc0f79040a00f401c7d24fff9ffe3e6280ac4570909401e80a81eb200d40362c091e09fff3ffc0f5900ca3c3124c8f057ab9f9a07a47de503f83da40fabd4c24710d7211c4355433835a50cabd3c03d01515e960948184af4759ac0b857a18252072abcfc74105de1c32bcec43704195e6ea0182f4af33163c315900aa61308ac20e9308af2f163c8055795842e068403c5793a80644728fcd1f906b95e462f78184af1f16142dd517f865e45fabc6c33911e55e2e2f7860aaf1313d4a5c5787892e15e426e4c118e421c74608578581ca03dc2dd57838fb619040de8681036a178c1f482312f0304dc0cb577f8b0a56e2bbec37b08215dee11681dcaef308c40ca577790da24a2bbac099012e3eea42dc2510602216a42ccf9d1f2e21647cd5225842e48940c1577383363e7abb8c24f05095dbe2af931eaedb15542dd576b9156201abb4c7d70d0d4a460879290ad3304ccb4c511380a6444abb3c05302ed5d9670b8dd50c0638a2bb1c58d094613cabb0c6ab257e215c48086e8aebf4d2c26e975d802600648b8575b8e421c6c39a5599ab321cd2bacc5830e755d5e298890eaeab18e432f8630aea704ac0c95751845e0652ba7c10914c601f2ba6c34f29595d2e031924304f95d26ba18c21183e1b9c60e57478ae21682ba2c06304f95d0e36f926eae8359fc01c815307495cfe21683a8ae7b1f5422b8488ae771dd4318863509565792b9cc58f0a75593e611964e91cf19540e5882d11cd5cde323856cae6b42d42f0529b85a64a6ab97c4332e5d5cce29c862eae631b3c287572f87c24b929a7c37b269e110c41b91bd08215cb60318892a71715649c555eb8c9e57ac239572b8c2a412ab94cd3d0c0634aa91ac11124695c9e0fc81dea40b019c902572582220d7c2d088c910dd5c8e01f812503d2041c0e596bf00f55c862a294b2ae3f08942f69694ae3b15fc95d571b8ae617bc95d5239823601bc1199238a777128c88b93bb0d1a13cab8cc0a1068e) (q (ReplayFast.packedGroup 6 0x8ac07d4b8d887a2e3283bc42f20ee0b9c6b150778072076caea501985d610bca55900d864a04540614fbf887209d418f4f838dea43c27afc7b10f561a1a7a4c3510e193d16295870a9e87325c64786e5192524fe3bf8781142624fc0a289e09e4b042c0848f1e9dfb486436a4287849e0a1a76dc58f0b2e1c2a760c78923765612125c07b238e092a5cbc8ad11a12e361b3848a8097012c5cb8b8d028a41da75ed22f2e2d3aee5c1871d17153abe2ac81172f1d3166088835c971b1df43c08b8d179f5fac64a4b8d8f02181c5c68b1681931dfc0648b58972f1dfc6de871d1b85020e3be877f01052e363c081278e3a2c62064c71d16bd020e6ed871d1bc9012e02583ff1f7e04fc79981bd07fe1ecc3d582c3091d012e7df804b0192020c093980b0efe134424e8b8d09221df45cb86f9057a0ac416186a71dc63be478a8f2b1e5a093c1968579050a46ac2714b979f7e012c0648083024e602c3bf84d1093a3ccc5c6c199058a0afc15681b31eaa3d6c7918ed91e0a3a9c04d8579065a5632093c04b1f7e2e347a582c51e51012e0648fbf0efe049c62c8ebd0332049c064804b179e316403f87f1230e22b43be877f0df20abc15d82c10d4e3abc5cb86a71e863bf477386bb1d765dc275ecb971e953aee19d832d1e493ade19682849d5f536c27084df1dfa037400c828498b3012c62c877f0996157c2aa8543033201fc3f887f3115a1ffca5c8eb728f23aba75bce6d2e2e39ba62cc7b10f561df43bf86871ab12f3e09380c9009606647df8b8d0efa1dfc7998f290df2132c3538bcf1e564f4403f8f2f0fe21554c0c4bcf8d4e602c35d86c300ba018c79a8ef91cce3b8c95f80ff29c52e360648b8c972f176440741278192049c7268b8d8bb21dfc407cd5d0e3a356a093c80f1c8203243be8fbf1cae1be4353877f0996150c72482af0582390c723832d049e0a1442788570ffe22dca368e3700ba049c92e8e4e901f3efc2a7ce5707630aec72441278efe536c26f8e4d09221342025cfbf0efa1dfc01d8007007e0114026804b1cae393471b8e410df249749c282a5056e1a9c7278e511c86391c2bc832d101e1382064c13f011e06f45cb82bb019200fc0258e408193023c0cc813f036a06f41f6940d024e2e5c15782bb058203241d88fbf0dea2e342a7850b0efe017462c84d3179e3adc33a8f511ca6606c75cd22f00fd3ade0478199027e06d40de83ed281a049c5cb82af05760b0406483b11f7e1bd45c6854f0a1631643d887ab0d0e3622755ce1d1d531c747114d8998b6326e6d0871f1c35316e391871d1b49153e3d887ab0d0e13dc2a798171d9e3b9c7a485c104362b0a5c6c7b10f561a1c09f81b50efe12bc2ec850b0a9e60542e0d01918b63b521d8c11709f614042e0804d076117067268ecf1dfa3c647a18107065a53e4a6e8f4d23c63cda1d8c5d90762393c768807f020e1fcc40b88a5002e12d439184b88763176408b84930762150c2ac84b51d56228c03f88ad2e2e39421d8c3b100fe38fc7218e411c8e093c806810d1cb2478c2c58e4b0b7a0864237866d0486182c46c884887631fc43fb88ad11ae4aec305856f05db19b42de40c9811e04fc0de8127172e0b0415d82af0dea0fb40da940d033203245c681170a020bb47688ecf1d923b1471f8ec30bb20134084832d049e4034974807f1db61fc43fb91e3115a235c766971d0c1618341d885c085db045c0f3940d00e21da43b6876b03d2326c2a185a90ab212b46c48229263604cc176803900763aac03f8e4d1ca2393c75497171d6b22b44514eab8fe21fcc45688a51d523d0cb8b8f449d531764b8584b5092a3d3a6c4ceb51c7a3adc026970b287a01fa64dc1170f66535c06182ff063e00ec9d48eb51d5a3aac1278c9b00fe38f264dc7f10ff222b44368c9b2e2e3ae4a69900d1d812e36047813f037a0fb40938b970dea0aec16080c9036a06643bf850b171a08c462c89bb032d326e78d8eb7233a4e9c79c4c59979e150c2ae8c591c8e394c7288e4f1f0619d42b990dd2e2d316601f807f0fe222b462c97171ea219d42b8918298b33d3c7ac86750ae6460a5e7c05d0efe3b4471f803f00fe1fc4456971730364bac7694b8d8f621eac34381e718b22f3c11f90191da9032609f81b50f621eac27b84fb0d0e153c06497630ac9153e3d8876b22064ea4bb186348193079c3d8876b019218bca9d854f03d2316c71e8eb91d763af475a803f0aea59122a7c7b10ed618bc3bf8ed71d9e3b4c7548ed50c2a3622064c7b103ce1dacab590d90c624c6ca5580c900762e3476b8ecf1c7e3b5480c85750a9e460a5c6c7b10f561a1c3bf8b8d302a316e33886751ebd2e363d887ab0d0e079c09f87810bb2052464d8f19171a32341ad8c5a972f023c09f81bd07da06d47df8ed9172e07a49d48ebea5d7157426952a58a1e1444bf68e5d8abe4d025cbc1991f7e023c72b803f00fe1fdc4238fbf1db2395c09f81bd07da06d43bf97f5275260445e18ebf0c0608549284127811e04fc0de81991f7e2e5c01f807f024e1fc43f988ad0ffe397476c8e731eb6041ca3c81ef2e2e4b6c2a48f5517423d8272ec1991f7e023c09f81bd07da2e5c01f807f0fe61ffc3f888ad024e1ecc3d88211036a0aec1608e5d27523f42757ced12e2e3b4a72ec03f0efe39742ec8bc70e3a2f2a72ece5d254a) (ReplayFast.packedGroup 6 0xa748c883351f420f241e795fcb0473e5408c8f690342085c04c8067023a3ea407e93250bea47cc7d587f1238a23ccc44833730463e82c57c03701d213cac56c5710ae662ae7d397631f4962a604c81a1042e0ccc8c894530aea15dc7d098231f55629e0cc81a1031e3e4291fc32b060247e491f91d8b0e317d4c3858a58fe2628e8fa98a1835a3e528ffc57523fd627e07e8fa9023662767ca8f69313706b48fa58998aee3ea2a2ec41d200208cc1a48e5b04ba543485f9899278a42c4235932f22023ec4325945cb133164c72d83c9079e1dec36495fcb12f3e7c1508f96b12b1bec17e426b80de213c42991b5109643ec0c38185075e001409493b71f3e3e8404f82b904564ef47cb80fb1f360d0c1358f9cb12761047cb589180de046407d588f881262360f381dcb117086419788f2b113026419a91b0b10f0214c445883a2f20a2290fc32d06663e7490f8f9a810b396c0428fa9310e3e841e583d12d063e942c0923906a23ebab41c4a7219d02160d980710ae615c42bb8fa51f4e3ebc05184a32ec643c4c41879b0d9e0214b415889837a0f0c7cc8f6903320eb4068856f1cb606f41e383bd07823e84c438fa90ae63e948fa95fd0fe21a9cc44588783160634c43811b15cd621e0c6807103320eb4068856f1cb6606c7b481bd07860f1c1de8f99310e3e94afe84a70d4e4a4c27a8fa323de1fc4c44d1872f75621e06880dd0ade15e42c08fa71f5e028c07d834b1f36094c141917923e9621625190ceb10715bc05185730aea15dc7d28fab1f5e128c275808b258562067cf83c31f314ece90193b2b0ff01cc72d91f300f63e5c01d8255008600e49018fa2b0fb3e7c1e18f90b0f70f347cc587984620642c3bd81f1f5961d60209866b0e7010499e5871832e3e42c37c5771f5d564e9619592a47315fc91c8faab0db0054141586b85863e72c34c5eb1f55619e085807cb0cb3e74c31c2bf1f3d6186088875b0b4960a64328fad303e60a47b4585f86020d7ac2ec3c31f3d5646354940d27565644374585b8d521bfc2f593fcb0b3163c2545857831a0f62c2ac3bf1f3d518e04c9462b0a73e6c9d38f92b09b0a248cb9187000651bac21d84d308561463588581235a214426e984f803249a2c26c11130970ceca7c58499f465dfe2aa977ea47315e42b98fa71f52028c91c58398d56469c42b8895308e1bec37f8fa73072445ac23c7510d560cb439942f98ea21aac19698470132025c0088f9b1f264434142841d06920bfc42b82f9112a1bec39a5847865a01ac8b88811289645a4126825311da3e5c17f8f9b0e6a0c5c9d2911d0df61064ad158458d5626248ee58439ed2610615c8f9eb07f089c10f8fab0c563e4ac1cd839307b3e4cc1dc2151f2960e631598379f5660d610d8f94b0673e5408f821925863e824c4c00300222622c18c09b0ae2202290bcf9127aa485ac17c43129415d6e2378fa090cb1d4c198811110ca0d7c3548573305e2414bad582f8ea60cc4088886506be1aa447e982d8e4a1ba2432c6a906621d4c2b9886511721ce2342cf9d06620444a7c8f990d0a60ae1508f9e8d0b3e74c148fad066215cc0888f97008201f43f887fb117223243428719246960a6198811129f23e64c13c2af1f3d60967ca821527523e4ac11c7c51f5d60869348fa4b03f0b147cf581b83663e7ac0ccacf0e9e1d447d48f9d0686244ac0bc6b109261604271426b84a20c0413591d930234ddcb7857a9a33a11bc10c97a8b017105421e911cafeb0c6c90957ed89ee40dabf5c43d0166084281fc6070c12372a4b7d03f12dd40b67c081a520593fde0d281ab035a3fda8e1c1072385441e2179106afb3391c2378e4a98431c8c61041d18c7e0742bc7c64b0ac940869ec9020a0475e3c811854d1f515e3e2a885451f4d44c608591312b8d5dee24993aaaee3085c2f78186a98f15cca6357478aee3c1aba1cf671eaa1ac4782490781fe241ab85c05902f14bae02e877f25d559de2a295c70dfe230445d8520abab01840bc52eb893a4baaae3c5452e8d490e3bf80232485477619d88089eaf093c8ee4f07821616948fe807a9dff3bfc35586ad1ead3bfe78386a91dfd5636458945529c7005c26d5107a20e08ac210545d845a188c0f04561822e1584b3b543b827207729a9c6a11ab54c460d0945c8ab7156c3109796a00f08fc8ac4af98f1250ea547c16d151d2b9e0de931103692a8614b82ce951f10ec32495c695132a242fc860315412a2654485fd151d2b3e8038af915ce2b6c3728ace95cf2b9c57c5013813a02848094ae78dc61b9c57349ab948626aa803c9b515a93f4e3b987770da52be6ba18af89f9310f49774f878142027c1c2910683db07b47e44f6fa9c64d4a7b6cfd3200d3dae7b68f871ed60c047b74f8786060c1c7c354e7855a1b6257ccae10e3a2be2a71c45106d624caa6ec0ed01d624cc23554db8ee6539aa1ec17f1ff150367cb86a11f45502605180a10e214e060f58244a6a702740509353126610d4a0453538142027c577522d886a4d4a7c5c2970db21ddc1eb4f858142027c217842485ab028404f83e705aa2bbe21584249487028404f842d2701246648c922d1fe9276e4ed8aef05b2290a7b6cf6d1f0a0c2c7c553858f2e1a34bec438f806e00d41c7525d84ea59ba487c0350ba2243cbbd862ea35710bc18a8343084e))) (q (ReplayFast.packedGroup 6 0x764c0f8f6883b321547cc806b042607647d6924d1f4208bc11582332e1a3e547c88f93276e3eac08380972b26519c7d293f71f3e0b04a5c8f9d1f460cb4021918ea7ef160c2bd8faf27ee3e9aa33d24d1f4208ac7c980971f2a041c1198fab045e3e449db970d03b23eb442a8f99042615fc2fa948b28ce43ec7ce87f723e663caac9c50109f63e8c7d2804329be522a926c1d91f5a4934c2153f7894640da926d8a131e23e447ca810704623eac109846f249a6284c788f911f2a041c1148f93012e08c47d588551f320ce403582131082211c47993f70afe1a9cac98fa4b1eb46743908928b1e3628442a8f99075e0ce40ec8fad1f2a041ca3992e931e163ce15b8f96b1e33e5c15b8f9c83b30764a10c1071f290766a1088551f32084c0ec8fa50d5a5d7c19c8fa12e1a5224c76d17b23e90766c5081d8ae1b08bc9ea41d983b23e9c04d9421263b21547cc98ef1f5647d43f891c5103e4fcc7d0822f04563e447c985ed276e5c320ecc8551f3263bca10821321e213d4c508fa323ea010c3f887f30ff220ac45288ff308a3ebcc758333065a3e6c7ce870703b24c72c75d8a110aa3e640358213231e025c7c98229045663aac22c33b3089076635384f51f4655ac88b85430b5e155c0ec8257281a1bacac184ba83b3184c10980f505fa0bdc20481d91f2618c40e6877902524cfc1178f90b14b1a3438386d4a84363b47d780d131de3eac2bf8fa528426292c77c8551f32084c11882331f2253947d058ed81a2037442a8f990426160c7d58231046663ae90b8fa0b1c7037442a8f990d5a15fc1448fab046208cc7c897b7875e3e82a10d1871056207c06e88551f325edc35391a7050a0a247cd824d002a638c7c883af1f4208cc7ca94211f55638e10980f701ea08a41188f931f5615ec7d384a30e0e4b2e17e854108124b2abdbc0d110aa3e6410997b71f42564c7d582311f225396a728f94af6f08cc7d595938af65d8c7d34855b1b66284c6b8855113704347ca4855b1da084c07a8f9f055a0abc1508f691f5a3e5c03398eb31c61fe47d5886d10aa3e8419793f51f4e3e5423794d5233a632c7cd82ff1f5e0974bdb4855b1da207c42a8213045e08aca448f91276e3e9444d81851f5e564c9e25489842608bc11582331f224edca448faab1db1fc4c7598dab1970cc4c6558ebb1ae63a608491f490ab60ac7cb98d7316a3da402083ad021201ec3f8881f31a23e7c15783c310aa3eb2c68c22f04563e54c688f90b1cf61547d058e58aea4812c35d86b1f59638e118823310ab3e4442a8f94b1c362847b482131f2a068c7c88f9f04520ab415f82b91f263e647ce8f97012e01ac19c846f021a0c348b558df91d622cac6ec2af1f3163562fa84e0913763547ca889b0342636ec5a8f68b1ab62d47b498d531b306847ca58d5b1aa3e52c6bd8cd1f39635642a9839b04e3eb244dd8b504663eac2c1822b1f263da4083983911352156c668854b1a30f747c94855b1a23ebc7b48fa1042603d47ce832f31a60eb442a58d39ed23e84237832f020e60ac7cb804123f20bfc1808f9b04ba42f485882f71f4a1a9c383933d1f4d63467b481071f4263347ce8751125221a4c1591c5319f47cc7cb58cd854e3e7a42ac10708de215422558cb8ea20d8ac1ccf69019e0cf41988fa11f3a08bc11582331f2a3e449db8fab03420a7c7cb804100f61fc440f94218bda243244dc5ed1135498e03a8acf01f64ef41a683431f363e647ce809904a6498c08498392841632619d856f0e713ae63548eb909c1631e085920489531c34254559384ba3e6c12a8f97005e00a4c6386cf27a2564c7d258c7806e630c2f78fa4b187165427943c9866e3ebc1958f9d27a20f22a56c0dd019e0ca40398acf092e630c35390b1053a52b47cd80331f2e0cac0208f9d00fa1fc445684db318a3e442fa83c925863eaac62c22f032d630e067933d0082625ac60c32f067a3e747d7811d0b164862c5fc571317b125429058bb85563e72c5cc34f0b2a1d2ac5bc4ff1f5956467d184932b210ac615482b11f3a21947d658b5855a3e7abb0cf97281a5d82c21cf9d27430b047cf5263959e1ab43558fa524c63eba16bc3471f3602641a08f9d069e3ebc0348329022215dc3a982d68517088c03483af274246c48e08851002a0a2a9d0c00f00224e82885c75302220ca41a683491f323e6cc218f97234e442cc2f58b38132094ca104fcb86520d041a18f991f42094c1d7828b104a3f2a904c753241162c610b821930473e44a80c3cd1f414f463678fa50d7a3eb407e80e901ca039c07093d11ed2046cc488fa91f2a3e743ad832b06020d7c43788c9298d4f4612882650d9e3e9435e8fad0d4e03f4074804100fa4cf43f887f30ff23e9c8e493d1109621b47ce832b06024eb4136835f0df650343ad849d1f52155429e53d1823a3ea49e885730aee3e943678faea7a33e5408e8fa901fa039402086a70132396ca808fa527a2608c19a83371f423ebc36386cd31523e44c57c5f5315b1f147d558a9879a065cb42c1352d09608e033919111e63e4410a82191f263e841e693a8aa033e5408e8fa90082619c35387f10ff6461c46498231f321b3c3618faf1f5a1d3ca80582384a20ccc1425179a2f201f21e4c11d1f5262b407e81191ed204747d48f9531523e6404c80e901ce396cc118fa5315e) (q (ReplayFast.packedGroup 6 0x1f04339986b026e174c7c8854103423e9c8f996bf1fe961ae35380dd019e396c3bd92ff1f4a4cf48c18fa70a862702c34cf9906723e8419d8faf315a3e641998f9b06763ebc3838fa70df60ce47d096e7083a3e4c204832d1f3a03540168329308662447b48f9501ba048430a8ff5105e20d48e288bd0a4a618e004931cadcf3e641968f9d01aa00b4194984331223da419c8fa1004e3e5407d921f1f520ccc7cd833b1f5e037406780350066396c17e911d06de11ac1c487c530661cf47d5813731863e44b738fa4b0873e6419d8faf0b223e9c2cb8fab004e487c7d483331f360ce47d080dd01b20ca409080330e860bf4204841d1f2618547fa883511de195c3398f94a43f0cec7d780d50b16487ac19c7c10e0a1deac0dc7c70ede1c2abdbc21b23fd2256355833b050a215c44a98c8af0b13ec949575b842e3e52ba3c06900d661ec7c857218aee16042be8fa91f4a3e9c0518912ae1b3e5410b83ad01fa03847ce80d500ee068408f8f9f077e3e84c60846f089622348e282a1319d5aa60d08217024200149db988d00f15a4e19a8f9aabc3088c03483130fe2003c4798339065e635c7cc55a98082564e14f8f96a9bf22dc7d186750626035472d94df1f4a01b42b994c709265c6c95d92bd0ea613747c885eb0a863ebc3538fab1382534c3e28f9b1f42026410c846f31162104124819903225de47cf8389026e5aa2a6fc67529723eac2ba892b30c21d4c7d68faf298b1aecbb154b99f4619d4a6284ff29723da47d78043035a1d4cba354c58946163403a86750626166406a8fad0a261d6cc3085a70aee150c7d7956b31861d0404680faa97319d418985990b2a01d41aa84ff0d764b8c7b4811f1f4606b48f787f70ff6211c46494b3014660cc961975b049152ce18985991f4e408c2b8859ea8c3165406a834531222b3ca3054558d5a0b147d64b3f9f32093c7d2926910ae22dca2a986903322cfc7d483131f323e94127926910ae23247ca94c70ea61d3cc35546185863eb2a2ac5810d621382a06c345239d4c7608392fd835a01ea953c2c32b514a7e19b9692982702641809168967f046c2c4826b1f4a3e5403780d5303e3eb456780fb30c63e740868b3f0f8a0d3c1a58fa11f323e6c10c846f0d5a469c4298847049219b42df4b3f9f5a3e947d786a91f3a01bc08d80d5159e03ec1948b3f2e320a8c14a8f9b06423e5c1808c12967f3eb47d28faf0d5216047ca8f9d021a3e6436b98412ebe2cfc164821703663e42920d45509b509aec3b929f09463e9c24d8fa3092209ac7d48567204615c47d483131f2a19d42cf88c3114e52cc7cb82b51f3a1d6c6a9426ba53e009408d809104d6606c7c8426ba53e126c06a90e700de164c018811b01f60ca401280911f2a05f40db82b9057e0ffc202940d1f3a34746be8d5b08de3e842fc87c51f5e3e5410b82ad05723e647cb826b28c148963e28fa0a1ab0ebca6297ba90ab45cc6d842819f2207660d18f9481ab07647d4831301aa15d47d5828131de3da2140c8551f3207647d480d50aea3eac1198fa104623e441d78f95045a4edc189867503464a9c91240d583b23ea418982131f2a03547d0822f045608cc7c893b71f5619cc0d185ed030a20a446492fc81ab07647d48313050243547b480d51f2a21547cc806b04260ce406f884724823e441188fab0ce64a9cc708248a54f11bcc32524190aa3e640ec8fa9062603541098339248103560ec8fa9062621547cc809701aa3e4c114822b045a3e447d08fab0bda0a2a86acf9503b23ea418988551f32435404b8003001e3e4c114822b1f223e840d094df261d43567ca81d91f520c4c14088551f32084c86a8fad31de20247d583391f425c348fa87fb119247763aa892aa1ab3e540ec8fa9062643547d288551f3203dc8ee8faf0d764b8c7d1931d06720ccc7d08f9b04665c34a698fab23de408c33992a6a63b07647d48313050221547cc8213101147760ec8fa906260a0442a8f9904264772189c10f1f290a0635390d51f4a07647d488551f320a047b48f95263a13fc27c8fad1f461aac33a8faf297243547d2976303b23ea442a8f9900d6084c07a8fa7204612542cf88c3118222fc45388bb11e65c842908333065a3e5c37d8f9b1f3a095c18982f6a63b43547d280f709e10a0698e88551f320ce41408fa12e1a63b4c68531db1424c7400198eaa973026404d8f9b2913534c7d353f780f6002426e50d583b23ea42b990d51f2208a47c98097042621547cc806b1f2a043c1178fa10672037c47582311f5617ac9f7524d858a5dca86acf9503b23ea42b9810f0cea435441488c90b3e1c7ca6350d5834621547cc977129125eda0ecd0d51f3a0764c318f68a1ab49347d681d91ed23e5442a8f9904260cb408690d509fa140c7d28fa30d5a124cbaf98e30afe215c7d588b70462137c9f0c5ef1f2143560ec8f6910aa3e6407b80e50b7e5e14336864321aa4f849fb8fa11f3e0ae40d98f971f22519e1d794c2a7ef08cc55e53e183323e5408688551f320cb410980f701ca214c423824908de3e7c7d081b304663e447d585ed04d5435607b80e50b7e5e1432188551f320cb49268fad03b23da407a90d301224f84a068023004a00ec7cb824f21aa0a14427884b04da0bfc1808f9b05ee15ac3838faf2bc21d4471350d58d4e1ab486a8fa4a49b) (ReplayFast.packedGroup 6 0xf047cf42378da23e6411b82dd1f3615bc03581331f26025c04485251f4a164c2c685951f563e9c7d782210c2a4d2437f88130fe222f424145258da23e6411b82dd1f3615bc03581331f26025c044885f1f5e165c2c88fab1f4e088430a8497102622f437e852490bf094c2b781331f26022493486b110ae518c45b822123963eac24b858f1f4d08de3688133026e0c4c2778fa90b12161431b8237047b50847b442379f260c4c7d485851f4e16247d586150b0e3ebc7ca8207021a3e7411b82c30dad08de7ca810d1f3a3e641898fa90b0e3e943588bd9047a08dc15a8e0b16e23e5c2d68b3e85bb087c7d082dd1f3e0f04c1242dd8ade1b447cc806b02663e4c04b808901be20448d88813106245cc8d688bd05ba3ebc42f858d1f4a1ac4c2791cb8ade137242fc1331f26025c044856f0da23e6403580df1062204c45e82dd1f5e46c48d6812100663e9c8e582fd08123fd442f51cb9f4e3ebc2b78097011201ac40988bd236247148d686fb0906185442fcfab0b263e94358849709b9120e2b78035004214942918497092a150c7d28fa3099e13e4c4e42dd8ade048401985950b2e16447d28fab1f4e18547fa84972dc1087e3688f9900d604cc7c98097026a022409080330882087c24184ef2dce20c416e856f0b2a165c2c888131f4a3eac7d388bd0c2a3fd424b840d10be149216ed6e71062120c27781331f2611043688f99026e04d40198e5b05ba1a9c97f8fa527a2472c7cd53d1843e0224090803504a61034a3191a7039a15e442786131f4e46d42a086fb05c5472e39e93d085bb00d4241986b09de04cc7c980970112087c3688f9900d604d409b93f71022218422080332cc64f447cd825305ba1c6c8e5566380d6396c37d87bf0ef61c14b31586b890613bc0998f93012e022410f86d11f3201ac01a8135026e4fdc40988bd2dce20c4220812100663eacc358fa70c2a3fd42068f9b27a21becc3bc525092e61a2c35cf9330d661ce2a0853d0c7a18c2c35c06b0df61c1cb31d6631f354fde9fb8fab0afe61a6c618fa4a7ef396cc618fa527ee15e47d356e7890613bc0998f93043e1b447cc806b012e04dc09a80891cb6037cb7385730ae23e947d392ff2ec55b9e24187f702663e4c10f809701121b447cc806b09de037c016802701aa15bcc4f80faa7ef1d2c490c7030f7e1dea277c027005a035407e831301f6162c7d4448382663e4c3688f99004e00b406a8faf090603f418980fb1f52161c2c485851f4a3eac7d386150bd613ba42fc6fb27a23e6a277d3f931be2482241cfaf2dce04cc7c980970112087c3688f9900d6616c40988bd102223b401a84831f56217c35886ab1f4a3eb4bb184ef2f0a3e9c27b8fa90c2a52dc7d1485f81125d6437d885e8907616c01a92af1f4a3e7c3688f990d6201ac0998f93012e022410f91b1238a46b42419779033206cc9fb8f6889071b447cc86b102663e4c04b8089043e120ac2dc5810afa62aab73c7972dcd217e0998f93043e11043688f9900d604d4044803310bd5b9e3538faf02663e4c10f84410da23e640358137026a02240198e5b0ef61a3442fd3d11f36094c206885f05c61bfc7d394632d2700d4013802d01aa15bc2bb85810a7a3ea47d295492525217e04b80890242217c8da8831101607342c0857d0c263e9488b8fa6a7a30bf499f82f68da3617436852a78b020ac47b4868505561f943548fac8da304dc09a80331cb60a749538fa50d931b24368877aa54f396c09b813500660a743638faf0d4e04cc7c9808909ae4f44c5a8f692dce5a4c1108fab0b1e16247d38fa9254e1a12b73c581024200cc18981091f523e742c2858905563e9c7d58fad092e185426e985b115e3e6c41688bb1fea5b86292840931295a4e72d86c7316a3da47d785810d4e025c3f253d19cb604dc09a8033053a1b1c7d78027005a035407d93d11ed20ac408d8fa8a7a300b401380d501f603f472d8137026a00cc14e86c71f5e160435381331f26025c044983b0fc910561528f96811300cc72d8329082a5a4c7d796e7053a02247c88135026e1b1a044c02d0652009c06a93d12d263ebc01984152dce0a7439f80fb0d7a3eb4b708fa501b20484c3480891ed26364bc84089855a0aa408d808d01123e547ce8fa92ee61d6c5a15869865200cc20a96e7053a1a9cb708fa501ba20a445b85ef09c1610e7d4811b1f2a3da40d091f4adcf1054c668f9d065e639a953cfa5053a0a7c35392a71f2e61cc7b456e1882a5afcb498faead7f00d4b5e5693ad261052b5ec6cf318548f6013802d023648f29e8c41527a23ebcb49c33131ad502eb5e8188a7a31054194812100664f442ca85970b223e947d58fa728160a741d696931f2217d494396bda1fa5c5ab49c033082a0ca4a05829d1cb604cc09b83d3079a3e84b709692a8171d1c9e8c4150652009c016803301aa03eca0582fd1f361d2c9e89896a81700b41948027082a00d40108e5b2b92502c3a586c78d8e5af2a05c035005a009c01095c9081210541948121006604dc2e9813b1f2215047c98fa728161a9c3678fa52d7e2464c5656bfa67e23c4214540b853a1184a05959c882b033c1948121006a0084013802d01aa3e6419d8339065a0ccc7d78fa11f3a3e6c90f8fa9308662447ca8f692dce1024ae4841d082a3e4cc34911b1f2e1f143a580411f56))))) (q (q (q (ReplayFast.packedGroup 6 0x23408d826b1f5215d47d5451b9f2a04dc0d18f90854704dc9ea82a301a247d2151c44d026e3e441518fa90aee15d47d78fab0a363e64705c3af24490a8e01a856f0242036c09b8f910fe2207c0c284eb00ee113406a84fb1f5a17b47d58b711f3a0a8c2da866b036a4e0c9378bf30bee17f45b042a38ff221b43f8918701a215bc140844d004e00b406a80fb1c163e64367834d2e323ebc7d08f9b3196110c1514e0b85021a9c22681371f22009c06a83af234e3e849de8f9a96e304dc7c88027005a03545b84281806a0a042794b71a58a04747d09219075e3e6242fd8ed03091bf604490b11f3602649024281826e3e4404481210ade164c2c685871f563e9c7d4822501360c4c37e828111611bf609b8f910b2617b47d5444d826e3e440448121089a15bc2c9858d0b0e3eac7d38fa9044a026c18985ed2381113601a844d09d507660ec826a889b04dc37e90fb0fee2dc47b4885f1f3211347ce93d51b63226c8fa4bd989ea4f548f78fa28a3715dc28d444d81aa11341a097210a35217e5b88f690dfa43ec3fb882722e60224447885f1f3a03442264b718dfa20a4464802d09fa13e47ca8fa91f4619d4a5994df1f3a1134a30986e90bf022442f807c911f4cc442fc00705051bf609b8f912eb604dc7c8812103b2060a276c989232d113609b8f9100d202240908035089a0d141a08343067e3ebc7cc8fa11f36088c04c84ed23620c4c7d484eb09f63eb43558db122e613f44138f6927aa4c3a226c1371f2202240908027005a035407d989101fa3da47ca81a1042e060c8ca90fb00061fdc03d42a385463e742268525b19a3e6228dd6bf1f5d113609b8f91044602640348089075e146c2b785930b2a037c7d58faf111e3f3a151c1371f22088c0348089006a0a8c7cc83af089a15bc2c9859528023eac37e8fae85470a8c7c9813b027204dc7c8822300d200cc72d86c90a4a03e42b785930b2a0a74a008fab1f5e0eb437ec8331f9d149672d82a31f2604e409d86c90df9146e09b8f910446022401a83af089b13b4446844c89db214493d8db08547048409b8f9104460a8c0e686130a3613b47cc83af006a13cc3538db110a6223c2238f948a37164c2c68fab0c2a3e9a276c09905a613b409b8f91044601a404491b1238a3e7c15682a11ed24c0c7cb44ed806a15bc27686cf09e513b62b78faf0afa4eec7d342a3826e3e44111809900d202244178831238a037c11b8f9905460d3c7d785771f5204dc01a90cf1ed212369ea91f4854715bc01a8027005a035407d84f30d9e3ebc2bb989e846f20bc4288253043f0ebc1414137806a08dc7d7813730d2087c11b8faf069e3e64151834b1f36094c04483451f3a0a143568fad06a23e847cf81331f26103444d82bb1f2e13b442d42a3843e08dc7d7834f1f3201ac0998f9306a23e841a58f9b081a094c1a28f9d1136146c07c80970112048401a884f10a246d441691b105c607342bc86fb054504de10f82371f5e0d3c7cc834b1f36094c1a28f9d11360d447d080f902663e4c09b81350112396c35392ff1f4a4f442468284846f087c11b8f9d067e0d047cd8f990a4a213c42f86a7234d217e292884f043e08dc7ce83411f320cfc7cd82533042087c07c86fd806a13ca292c1331f26087c11b8f9d06863e8419f8f9b081a0d047cc82530a3603e40448121006a46d441682e3039a1bec37f82a38c2615047d34237846e3e641518f6900ce04cc7c9821f1136146c04b8089052a616c8d891c5314513b62378f94854704cc7c9821f046e3e641a68fa1068e3e6c2068fa11f2a11bc44d885b05463e5a11bc89b0a36087c07c81331f26025c01a82371f56160c2928f690e763e9437e86a70d5662dc27646fd91361bf239dc89b0d621bf6a2598928da3202490298450d4e010c7d692e31f4508de44d8089006a008401980d5046e15dc2c0857d30b63ea47d28fa70d4e5c54c4297851f463da47d6875126665d843f887f9230e21b4144835f075a0bfc0ca8f9f07f209f211bc27f00d6226c28d821f01f204cc7c98097026e04d404480350042396c408886d22e608dc7d085251ed23e5449487510ea63eb47d482bd0a0e52d47cb90f9167d149628d806b02663e4c04b80892362087c07c80350a4a61447d2452589e61a9c4044237913603e4073834905f23e6c7d68253303e49a47b482371f49146e099983c846f035472d92631f5a1afc279421f9f2a146c7d2821f1f4e14947d786d1006a08dc2bb985b2d263ea434697852fa108de0998f93042a1bf410f8fa70a4a3ebc016802701aa08dc07d80fd0da23e6403580970112048401a803301be204441888ed28c61cec7cd86fb25951bf628d8fa5043e1ad67d386a72ec5146e2928faf005a009c06a823701f603f43688f9902663e4c04486b10b02146a10fc5251f5e00b401380d5046e03ec07e86d11f3204cc7c980890afa087c7d286b10a373e5410a975e843f14947d7802d004e035411b80fb01fa087c7d086d11f3201ac0998f93026e04d404480351cb613cc35387970ef61ad47d698193076146a292c02d004e035411b80fb01fa087c7d086d11f3201ac0998f93012e04dc09a8089024200d40198e5b0f821f143bd8fab0442120c7d3857b0c2a037c4098831117a3fd4204852505fa3e6ca3186a70e95149637d868d30ed120e381987285bb) (q (ReplayFast.packedGroup 6 0x22401991c13112004c7cd84e3068e1a9c14e879907b1146e226826b1f4a048409b8f91250e20a445b82811f3208942fa8089054e3e7426d889b00264702226c2811f3204dc7c8822504d63e942fa8089075a63347ce8f9f11360ab41508f691f2e010403e87fb0dfa481445b86a725550a067ca82811f3a09ac7d2851b1f5e1ac409b8f9101123e7c362810708991b1611285f5046d146e1408f9d068a0be428d8f9485f307347c980350066026404d8f9b05f23e9a28dc2811f3a0d1427781371f2208941358fa50bea022409088b103425dcc226c2bf1ed10a0609b8f91044a09ac7d285f50112048444d82811ed23e54a3a8fad0a363ebc226924d11611136019809901363e6c7d3844d0cb71c1cbd7451b913604dc7c8822504d63e942fa808908f31ac411b444d839a3e4c1358fa5026e3e440908409083a3e841d792871122111a140c89b026e3e44112826b1f4a17d40e68f93011200d401982370d623ebc140809901363e6c7d3834b05f3164438382fd03b61502140c1371f220224112826b1f4a17d409093d5116108de9a5975d09c507360e682f91f5e0a047cc81371f22087404b826b1f4a02240908027005a03541a284ef046e03ecc48811d1ed23e547d481a10ae65a248ca8e0b1f5508de17c8faf026e3e4410e809704d63e9403480890ade16442cb88131f4e3eac45b8236839b0be47d781371f22087404b826b1f4a01a40448f9d1136113440988b7039a16442cb8fa71f5608de24b85f509b507367ce889b026e3e4410e8089012e01a4226881311de202c8da82811f3208dc7cf83af1f420eb40e682f91f5e1f147d5851b1f360a047cc825304d63e9409b8f910bea0be47d7821d011200d406a8e5b0f7a196c32c86130c2a3e9c2a0853b0df60b8c204846b08f23e543db86730aae3ea228dc26b1f4a04dc7c882f91f5e3e7411b82811f320ebc7d087c51f5617d444d821d0112025c034844d102623bc01a865b0c2618547d387070a81113609b8f9105023e6411b83af1f420be47d7826b1f4a15fcc5642379f3a07341408f9904d63e9409b8f91046e3e8422692391ed2242c7ca444d9f3a08dc7d0889b05f23ebc09b8f91043a025c1358fa501120484c5791c0846f073444d82811f32146c1358fa5026e3e44013802d01aa15bc2b980fb1f52046c7b494731f29073644d82f91f5e0a047cc81371f2208741358fa50112048401a80f906a20d2c7d08f9b075e103411b851b039a15e43098fa70e8a150217cc2811f3204dc7c8821d04d63e9404486b10b0211343658f9d11361b141d782f91f411b2e226826b1f4a0a047cc86b1026e3e4419f8f9b0bde3f2a226c26b1f4a0a047cc86b1026e3e440908027005a035422686cb01fa0c4c44d82a301f63ea47ce83af0b1216147d08f9f1f563e9c23e927d12311b2e1358fa50b020a047cc86b1026e3e4410e809700d20224408881322e622dc36286cb1f3a1cec9348f690032001c271817f231d1b2e09b8f9105023e647cf826b1f4a160410e8089012e01a440891730d620acc95f8f968d8b09ac7d28581026e3e4410e8089012e0a047cc86b1232d11361358fa50b020a047cc86b1026e3e4410e809701120eb48cb82a384d63e9409b8f910242009c01680d501fa0c4c07d8fa90b1216147d593371f4d0a061358fa5026e3e440908027005a00cc06a8281054603f4189889b1f523e741a09219281a48ec14e85851f5e3eac1d682ab1f4e3eb4354933685470a0415181371f22087404b826b1f4a02242268faf1f3e0abc1568fad1ed21aa43f2444d812e04dc7c8821d01120a04151826b1f4a0484019834f053a0eb422642a384d63e9409b8f91004e00b401980d50ade16042bf85731f5e3eac7d4834f24760a7407d811b2e1a3da2140c1bf026e09ac151982705010a8e3658fa9037e0a8c1a686c5026e3e4410e826b1f4a0484013802d01aa162c07d8f953086046c3f88f69103e0684bc846cb837e0a8c1a686c50d4e04dc7c8821d012e09ac7d28069011215cc95388131f5e22dc364d8d531591b161358137113613bc7ce82ab05010a8e15198388a3709ac7d281371f22025c10e8121011211362f791c0854706fc1358fa5026e3e44013802d01aa1b7c140834f09de0a8c2b7857301f63ea4c21811d02363e543f88f9d1ed2207c1ee81a1075a634a151c13704d606fc36f8281069e13bc35381371f22087404b826b1f4a02247cf82ad0fca3da2140d6c71fa61b4c3ba813c84d704dc7c880690112396c14086a704d60a8c7cc86cf0d863ebc7d6844d1f26025c10e851b102223b4c668f9d0ea21ce228dc28105463e6414a8027005a035407e831301f6161c7d4444d827204ec36442a3826e3e44bad802d026e3e4422683af1f42022414086a704d60a8c7b482f9075a03547cf851b1f3a11f44898fa90626518c7cd93a71f26025c404451b85463da413582810d4e022444d898910110be61a183491f3a3e6c44d94628547113409b8f91219e3fd406a828104d604dc7c88f95042e0a8c91e8fa906261a9c72d8f9f057e0ae41628f9d1f2e3eb4a2582f9012e3ebc7c986cb0d8a44b2151c6a706860a541a48f9d1f323e6c44d98b284d70a8c7b4844d026e3e4428d826b219f3e841d78ff5b16a3e62135c2a31ed215bc01a8027005a035413580fb06a23ebc867989884d7) (ReplayFast.packedGroup 6 0x61fc1e98f908d0b0684c3e451b84323e5200cd187115a49a400c93aa89df0cb444d808901aa471442891f5111e06649ea83ad031d138e7c88223242d11363fd88c90fe222842b892e31f464f6424a92350a425bbc7d7444b80820cc444d94f900fa3e643f880732392035419893ad29f23e6cb8c8f98879f1aec37c42099f3e3eb4c6e8fad067e3e747cf8f9511360354035832d058a0aec7b48f97049e06b497491f3075a1fc43fc91c9230e21b4142820931ea1a9c7d087c5247e3eac7cd82a3291108261a8834b1f4208247cd428184320a021e6c49b2fd90cfe9d08fac85f322cc45b90fb0ff6522c002807e8517472417c828b1f350be62be98bb04ba026c044835511360be415290b1079a5d1c7c888f3043a3e4c9f593a530160c9a17cc09b01aa396c36186b70d823e9403688f331522502145c6ff051662ea158d1611f250a2e9d6841484d713ec7d68acf09ea3e8c7b4806700ea03547cc921f04d63e9c1458faf039a3e7416793330fe20ac47d08f951136022406a82192626485a158c0d509f63eb45678075039a3e7444d8f95315a0a8e10d93f4851709ac7d3809b00ea3e6490f8f6909ea3e8c27d8fad159e161c06a857d051603ec48980fd059e1b447ca8219042e08547d08f911f260f049d4428b9f5a3e64355857d092a026c7b4804301aa039c9318fa105163e6c19f8f9d11364ccc36887f10446461c7c88289075a6092145c0d504a6469c37f884f230e46d445d87f105c6249c03f8409081a184c9ea81e51f2509ae03a8f99243e3da427a8fa3008613ec7d6826b1f5e1aac14582a31f3a0cfc7cd91a7230e1fc498e8f9485473eb47cc86ab1ed2226c99987510ff221b447f982d06bd0a2e27a8fa3008613ec7d68acf0b0e01d406a80fb1226552407e8f9d2ad601f437d87f11172611a135c4a300ea13ec7d68acf09ea3e8c7b480d5039a3e7499987f1230e0a2caa4956b0e0e09aa145cf6909f63eb427a8fa301aa2b3c03a81cd1f3a4ccc3f89187069609ae7cd91a70d4e630a11bcf6901a213d47d1804300fa1fdc42387f1230e036c06e84fb1f5a2b3c03a808901aa160c2bd8faf1f4e07347ce823730563e64135835106963e847cd921724420eb40c78f95033219c4140c46f049109ae06a84fb1f5a2b3c03a85831f5e07347ce857b1f4e034427a8fa3008601f43fb88470fe2036caa48f952ad606b433886fb0e0e09247cd846d08de45b47d04237894601d40e684fb2d7a0b2a0e6c11d281903367ca8f690342033491280d101b601cc0c4d4531f31033609b80d5019a0d1491d4137811200bc00f803101462b3c7d38fad0af23e9435d84fb207903367ca8f691f3a03342b780d501f604dc7cc87c52e1a3da406681a131a504dea399224819b0d3c1a88f9928e63e82044ce5b006a09ac7d281cd1f2604e409d80890ade16042bf85791f5e3eac7d3862b12421502044c1cd1f2604dc7c880890242009c01680d505023eac22680cd03123ebc17c859701f608dc7d4924502363e547ce8f690342526211bc0cd05023eac0c48faf05f20a8c22682b11f3209ac7d281371f2202240908f95042e4c9411b88b11ed25154bb9418984d63e941588f990d620a047d580cd0546113409b8f9101125d6c11b40cd889a0ac47cc826b1f4a04dc7c88089079e03342258faf0d620a2c7d0834306923e747cd910b234e3ea442b88b727f2605c7d390d11f45033607c844d05623e641408fab04d63e9409b8f9102420334189889b1f523e745b88345067e06247d78f9b104e1ac442a444b889a0ac47cc81371f220224090835106963e847cd8223075e48c21e7c44d05623e641408fab039a3e4c09b8f91011204843158fa701360f3c2258faf06a23e84111921488970f3c0e68f9305023eac3158fa70c2611341588f9904d63e9409b8f9101121ac414593fd1f421bfc1a48f9a879f03e422682811f5604dc7c88121019a0c4c44d8fa91f3a2dc41a2833f03123ebc7cd882111760f3a158c2811f560ac41a38f9b069e3ebc04c808906823e7444d81371f2201a41a68fa10446204c45e83cf11e6210440888332362208c07c812101aa3e54237844b11622434bb982ad1ed1112e111866b0cda09240bf844a879f07347c9826b1f4a184c31589251f4d0ac61408fab039a3e4c09d8139026e3e4404481210066396c151844d05623ebc36382f9053a0eb48e0822324490ac61e782b11ed209ac7d298cd0d0911361358fa5026e4f82158c26b05623e921e7c2811f560a8c1358fa5026e3e44013802d01aa3ea42c48f9501f6085c08d8f69034217bc1358fa501122032151c027005a035407e831301f616247d4428185023e64151889b31ad0a8e0e68f930c9e113415183ad00660a047cc834d053a396c09d81390d8e0f3c7cd80990d4e04dc7c8822504d63e940348089102622dcc6a43cfa74e1f5451c42a385023e64226834d026e3e44112826b1f4a17d40e68f93027604e404481210066396c9438829116e0a8c8e080990136004c7cd8fa709c61074353950d053a1c241e7877a854709ac7d2889b09de0a8c7ce86c51f5d11361408f9904d63e94013802d01aa113428d80fd0626226c7d48f9d281a0d047d782a30d8b1aa41558fac8a373e8428d826b1f4a048409b8f91089a4a1c41488b710460a047cc82250bea07347c9813900d2))) (q (ReplayFast.packedGroup 6 0x469c87891870fe22f6209bc3131f5600640c78f99065a226c0428f6905f2138c7d081d91f4a01d409b92c2862700640c78f99065a226c0428f6905f2138c7d081d91f4a01d406a85750b0615ec7d48faf1f4e0d448cd42f98112035418941d98112035417c80db03b20c4e0c89887032d0be60c78f990516006419680851ed2226c3ef42d78b0a0b6a145c6b10d5a08247d741d98032063c7cc832d010a3da444d8f9103b21a9c1458faf0fbe15fc7d585ef244a0ebcbdd8853230e43ec3f88aff000a4cc2145c0851ed200640c78f99065a226ca7c41d99f2200640c78f99065a02147b4889b00ce07647d786b10b0211e45669171232e23cc003817f28dd076600c818f1f320cb40428f691136082435691a51f4e534c7cd91a7230e1fc4246418f831e0d3c7d7801905163ea43a98577068e3e6c04c834d1f420ca40768073113602147b4808901aa0be47cb825530523e940ec8fab07a61a9c14d81971f22088c16b41d9810a3da40338089044e6394479803b117e076217cc09900ce0104180825100fa1fc43fc91c910da4eb48ec831306ba111439688f28517063c1a38f9b069e3ebc00c889b010a3da4c138fad0ea260ac7cb930706261bec37f88691f4e4714bbf93331f45063e03980d505f23ea48cd8fa70516063c7d2428b85f23ea403980d50b0e03ec0188acf1f5a1b0c27d92f0831f0be47d4807301aa063c7d585892e3203ec7cd8acf04123ebc37f8acf04123ebc7d68589003202147b4844b0829063e2bc809b05f23ea40398019113602147b483171f5a08247d78331031e48140208414831f02147b4808901aa1a1411382251f423e44145818f0fe206648fa4317803202147b480d5159e03ec2c58faf0d520cc4c1a91a485f301cc00c8355010a3da406a98271f5a2b3c07d82f90d6e3e944328faf0816165c2c8829d1f563e9c1d6868530fa17d4a059717000a22dc3fd986685f302147b48fad0032226c04480d5062e3e9436785930b1a3ebc7d58fa7052e0a440cb82f908990c5e35380851ed200643ad88651f5e165c2c88fab1f4e48348d688c312563e52189c32b30bd0be61128f90803300647ce42db8a025db200cc019067d0a7e2cc902322621254c33872b0fe222842904287b14e3e5200cc52500322b3c06a86ab0d5a3ebc7d2823d868a498200cc0851ed208f4038807300ea3e44a108f991f4a0a7c1438a21075e3e847cf82b31f2e093c020807d0fe222b48c38019050a3ebc06e86c8850f08f40428f6900e63e64a1083ad050e3e5c1598f9e853f02147b4823d00ea01cc7cc807128421b7ca6d829f075a1e6c1ed82b31f2e0a1e143804122f10a7e11e829f00ea01cc36f86d7010a3da47d280711f22022406a87c51f5615fcc6a9871044a22cc17c88eb0332196433687a0853f02147b480731f3201c4a108fa10672138a11ec525053e3ebc04280d505b646647cd823d234e461c3f8808531390b6e19d8acf010a3da406a80f90ade0b6c3ef8fa51226164c2c68fa91f563e9c3a79831112a088411382531f263e847cd841d27ca093c7cb42db810a08f214fcacf010a3da406a81cd068a3ea407d83130ade16542c885971f4a3e9c7d5920d013622d48d69173267a01047cb829f1f324fcc8d38fa11f361d0c9f28317083a106488d41d98072126c2518fa32b8e3e9a0d9c33123610216c329841303e3eb40d98faf159e01bc0428fa9023603540ec858701f63e5c7fa981f1f5a1d44194889b1f2a1aac1278285221a214418088691f3624a41a48fa08367607c7d68acf00de02147d4811b01aa07642c380fb11360d547ca8089069e0d2c1a88f991f363e8423798411f2e0b2442c885b05b60eb41d78f910366063a0ecc0851f52046cc0f8fad159e3e5403780d51f4a07642f88faf0b1603ec1a7834b06a23e647cd8fa1234e214443494d5312517c67d280851f52607c7d6875130823e5cac890d30a0662d459f41d98236607c7d68acf00de035435686a91f323ebc1a791ce810b3fd4c0f8fad0eb6022406a81d91f2217cc2f8886f119261840cb8085032117c67ca808912523e847cf81b323990766196889b303e3eb47ca821703b23e942b997b883b317cc2f88f95042e0cb4035981f1f5a1d6c44d8acf00de47fc7d581d9011a13e436285770ae23ebc7d392c329723e84bbb88c68d8b0cb403590da8be30cb4c0f8fad0136035c0088fa709461634c3088c310a249ec14240138ae6085c0d185ef0be2004cac645f1834617c2360c591068a62422f9c6751f2917c610b85ef248113762b9926a88173ebc2c88fa70b2e3eac24b809b049a01b4189856f0112035413f825504ba3e5c7cd832b060260d460988112362525c3ad8861235a4eb426d84dd0e0261c42f985f10bea23e47c8840b2a011ade7ce875b113616542c68faf1f4e1adc12a825d1f2e4f347cd46b78b1a3e9c2c98fab0b2a3ebc44d8089053a1a1422698da8d0b08941139822889b019c04d83310ade482490293d90076126c87a43d3b19a164c7ce84f309363e8c02184a31f4e164c189807d22621d6c3a98fad1f5e0d3c22643bb8d0a62c41d68f9d1136022406a98551f4211bc35b83d31f3e0f0c1e283bb1f2261fcb5494068d6f3e847cd809f1f26567420689431452111e1f6848487a71a14c5883ad113602242048385088e223441991c52346) (q (ReplayFast.packedGroup 6 0x1b0c7d78fad0ea20d7c17f88f10df61cca11bc01101b604dc7c8801901fa039c0428f6901aa0474b908fa91f2a3ebc2ba828903423eac7cc87c528a63e82066c011075a03347cc80db026e3e4400c80fd010a3da49ea917c819b0eb41438fa501b604dc7c8801901fa02147b4982b1f2e0a247d4811d1f2a06840c191a307764edc436922b1f5a0a2c7d786cf019a4fa411b8faa851700641448fa9023a3e747ca82871f4a1d442c189291f5651747d04289850e3e940428f690aea15dc7d58faf0d9e0f4a143c1371f2202142b985810afe3ea410fcfaf019a3eaa0ecc37f2e7d0626128923e802300440ec8f990312006404480d50132026c04b8f9b1f4e3e4c12e841d27d64e948b086252fd5076609b80851ed24f5400c80fd03b23e7410f846d060a006407e80851ed201ec1448003050d087e00881371f22087cbad8286851304dc4a04287803203f40428f6900ce23cc141c7f123e9087e09b8f91003203f40428f690132025c0698f9b1f2652548be41d9802204dc7c8801901fa02147b48f95042e45f47cf83ad08fa062404c809730a5062609b8f9100323e5410b80fd010a3da403388f30fe2626a008c1371f22006407e80851ed23e841118f9503420624c6b801901fa02147b48067026e3e447d08223002246c442888f30fe207647cc83af111d07660ec81371f223e8411180851ed2019c00c80fd002223cc3f8821f1f460a0c01d80411f2e095400c80e701c603840428f6901120a7435380391126126c7d391a51f490a0e0ec81371f223e8411180851ed2019c00c80fd0022022406a8287231d087e0428f6900860a22008c1d91f4204dc7c8800300220a0c7cb82890fe2461c10f982b1f310a2600c80fd010a3da404480d5050e01ea141cfa11f2a02147b480971f26000c09b8f910446006407e808901aa0684237931523e6079c3f881dd1116102422441d99f4207641418f988307060c8bd91f285070a0c0078003075a04dc7c88223003203f40428f691f2a0684a03807a85070eb409b8f910446006407e80851ed2019c47991b11082208c14181371f22088c00c80fd010a3da4033808901aa3ea408e8f951f3a0f74237927f1f26623c8e14283810a00642cc98cd023d076609b8f911f42088c00c80fd010a53947b441c784364fba09bc08901aa065cc4081371f4a0a2c0e38f9d065a02147b481371f4a022406a81970322621c00c80fd0fbd071e04480d5032e071c16e8fa0838f006409b8fa5011203540cb8191310e06641d680fd010a3da40e38f9906724ba47cb82830d5a0762141c01901fa02147b483391f2a086427641d9856e3eb20e3c08901aa61740cb4137811203540cb8191310e06641d6801901fa03a40428f691cb604dc7d4811d1f2a06f47ce83c307820f1c1de8f991f4257f419682190d4e613209bc08901aa065c0c89887075a006407e80e9010a3da472d81371f3a3e540de82a707820f1c1de8f991f4257f419c82190d4e13b20c7c5fd0c06349a09bc0850b3200641aa811e803307647d282db0032164cc1b4019810a3da414193d503b23e940428f690032063c7cc82db05063e441118fa1026e035410e8f93013e01d41128fab25863ebc9318fad038e3ea43a993bd1f360cb444d82e30ff221b4c2f8f9f05763e5a141c1c71f5204dc0ec8fa500ea00640c78f99065a02147b4808901aa065c0c883ad03320b8c3f8918724420a0c1448f9b000e1a9c0509763250203ec7d38fa306960a7c7d742e3810a3da46d8801885b704dc0ec8fa50032063c7cc832d010a3da444d82db1f46010c902898901361ad216dc2e31f36028409b81d91f4a01d400c818f1f320cb40428f691136019c06a82db2362026c7d3858d01f60d2c7d783130d4e2622189c1d91f4a026c7d3858d031e3e649718acd0d563eb2171c1370032063c7cc832d010a3da444d8067013246c416dc0851ed200640c784ef1f310ac60219866838f04dc0ec8fa500ea00640c78f99065a02147b4889b00ce03542c381c704122b3c07d834b1f36026415891b128c64714353933321ae3e8a158c1c703b23e9403a858701aa082456780fb06a20c5a0e3c31303b23e940e386a72f59071e16d8fa71f5e07647d2858701aa01d4189833f062e4ef47cd86ff031e3e64129813700320cb404491a7109e46d445d82e3081216ec2a185230c26071c158433f8032063c7cc832d11360b6c7d3809b010a3da409b8faf03b23e942c386d0862f146c7d043139f5e07647d281370032063c7cc832d010a3da427d84ef1f5a24143a886ab0e710b6e0ec8fa52ec6063c06a81d91f4a01d48cd801906aa3ebc16d83531f42161c09b8f99065a02147b4889b01121a9c18984fb1312138c0cb86d10f3660fcc529116862707648788fa485b707647d28587026e01d40428f690032063c7cc80d5277a498c7cd8fad09f64e2435382db234e3e8c8c3804305f31fc4998413783b23e9403a8019031e3e6419680851ed2226c06a856f05f2138c9ea8fa1277a3e6c1898fa9026e0c5c7d790d70afa3e8c7d38043271201ec27d87f11f5a461c35591a686270c4c7d58019031e3e64196889b010a3da417c84e31f4207647d280750aee15c47d78fa701464b0a18bc0d503b23e9403a81371f5e15f47d3856f0032063c7cc832d113602147b482f909c63e849de8f9b0d4e) (ReplayFast.packedGroup 6 0x43c009517d83465dc2487c10f298d14b6296890ea2f310bcbd5517781325f328b9c577246945c621b952ca2db2a3cb5a51598af251228a2c545317d2d5608e8b5496eb1f6c5ba513187e217ca896c573257519e636798b88ac319e42b0427b887209ea360c0a30d81446e08e92d2a227191cb14510d87f24972885c1af222543e61f397dea1eb1a34be850e18d225e7a86fd7f7300903be07580eea1b700f4bda50cf8b0a4e2a85ec19f2e3d42962f5971ca13b07a4b8948338fa620ca84dc0952ee9079611481e49cbb045c72e50818c8217a202ac06f00a941fe21896ae8f2715dcb0f46f18f261bc281ec785294540b632296ac9feb042499e4081835a02027f4c02124b13f6e4a1965492cf190c4b34fd3870e569a058c0b12a4d3f2e27a928e878f18ac1e3489780be225a7d7c10127013eb60b8817500c24e327d5c21d2f493ea6411885130da4c3a7d3c3032f4d3e96095968c9f47017424e855d099d3e862c2976c893f015c28190d32ede157c26784cb093e4d9a7cfc071013e08a485d4f9d883a03940738deb2a9a04b4bf5447f84564ef223dc47b08fe1eda7cdc62b21dd3e661a5870726a93e5e0d191d69f2b1dc4a704f938c8e4db27c8c3ff2aed3da61f394a69cb7095cbd74e0b8dea144a6e9c593226d373614c82629b77101486f49a186f626826d8c191265a065a6cfd7812572178a6c0c7db0c8a10dc9ce833e9aab12fc2f04d278c86494a609c7992b660e14230953c97b319143434bb1827e584a5d7c2972aa92dd6322868096e3190c9b6467d8c8219f25abc14903e12d562c585be909f213c42887ff10d251b438f884c967f14c459f4b47975e1c745d84b3f8f5a1c4438787750f7618ba59ccaff01f619a48f04aff8cce1d0caa24a298d1a1a4417e49898a625f6c2e9817300c201644e74943928618043038d5492872cdc2fc8b3892830bcc1314925a0d240bc0d08f88881b4214206908a92430b1c1a6c34d053924660e28239088645649ae977c920b0714bbe448d88ae12321d9d1450765057e0af937a8a37110428d48f991f2180c482871d1885241637b8c1091f31c7461248b58d362442458c049096a5dac055489b85161dd4bab489584ba1b52448c7db0f6d223e1b8848e911b017c166488b8ae64c92432c217048921860d4929090b706a49424859834e5c8a3b2c6890f161d9242ac5cb0a625f6c2f348538a625f6a419c7970cc61d1c3e3481383ba078c116862e818f15f4063480d894e13aa404c34d25911f960b4815729751f7e1d093c68f4f1f6c51e40d18c16234446a88ad108a136c06d80d104891cee2bf86710bd6136c5cb860a8e731e5c3e547338b0a14ea396d711238e4c72395c1a9252245dc9424701824a205a37ec57b27911b46106805904151b3699c97168d9704b40ef46c980b2030a363c711064a164480746c58cc2074235bc08f0dea0b4217dc03705ea0bec1a594ae8d6b1074800468585d610bc19246598b9a56da2f9c7950f4d17c6264949e8a4b10cc9be452386fa0f940b183a6862308e40a083108a370b4c20744ef852e5442276d0a5213a103483144e3887209d4972448d88660df4b9783e123a6121a23cd4690841113601a802502e1112e2258143028a2e6a225cbcb028231ea1eecdd307ba181c3048dba889316142ac853e888b2dd46e6418983123fa47ed83011fcd10565f78141193d0f766e983dd1be9102e2d790e087bb374c3028dc487a7367c3918e0e87931c7c88843bd877a2dec5b085f716dd0f1e1169604877b0ef4b0e8b56877b180c5aa43bb968e2d2c3018b5286a71dc43bc83d8867f1f6ca094317a86640b2189c7812dad0c16261904085c710ec9b442dd825247a216dc2eb0e210a7e01c869505e60a2e298871084f709ec0b783a885131eb42b2856b050f045c060426b88625baa12ec7770ede0f5a11bc12d2e4d06ce08681b2843f07bc8d04209886e122a0c4c18921360c1c840418986160c0c83f41378f5a5a8206ac559270e0094ab940cd821e4b82063c49527810226a6493df1b023612042c559018d00662ae9404802300440c48f9900323e8419798d6803306247cc98cd01120eb40c48f99026e3e440428f691f2a068400880dd003203f47ce811f06620cac0668faf1f363e9410490b1295a1b7c35386cd1f4e4c9ca119848811306247cc81371f2202147b48f950342004400c80fd0112035411b8f9d06560cbc7cd8fa104ba47d410f87f124aa3e4a11bc1891f32004409b8f91003208dc7cd83c92b2508de11b8fa103123e6409b8f91010a3da47ca81a1003203f404480d504ba087c7c995a923f508de00c811d1f5206247cc81371f2202147b48f950342004406e80d901fa56a403d87f12bc2514210fc41d27d64e948b0863f2fd506267cf801106723e8419d8faf0032038c90f8fa9065a3e7409b8f91010a3da47ca81a101fa06247cb91f30ff623241608fad0f8a47747d5418980220cb41598f9c819b00441978fa106563e6c1988faf065a3e64c2a90bc8023004404282370032047c0c48fa71f2a0a1c7d280cd04d643c20c4c1371f2202142be857b043d0336c4b81371f2202147b481a1046e3e74066801901fa039c06a91f30fe21fe48e4886d05123e6ca6a81891f410a263fc886d0fe222e411b8f9d019a00441438fa5003203f485890bd0d4e)))) (q (q (ReplayFast.packedGroup 6 0xf8c5348a230a1e0b0415d8a4f0e4a2b444eb94ab087255e451f49ff8e4655c448e88cb22a6284c2578a6913fe29e453e84c3152d29e60a2956c942729a403a806f0a1629f42d78a1294eb1b8c3449571123a23d438e84af0d4a1c941328923113e24744418a57149e0f8c5118ad113ae10e4abc8a3f05d653aa4b4c5db12d1284e2ed87a0941f082c9ff82068bb7295c1f685db0f4527ee38e8aca8bb729d42ed8a5700e201bc1fc89fb0dbe06d403a806f004e00740bc84c30a1d27ee52b83f9080a283c4c2813f14265bb43c4879f123a454c89c89fa942727fca2d8af493db1c7c53c45db94ae1014a0985db141e01c40378a13151a1e244f68a9728421e7c3738a90a84301c4037891d22a644e456bc13f03692a360b081b494eb2a3438e8a74951b2b5c3918a7c94eb1c7c53a44d5887a13522edca5707f2266c50785db151927ee38e89fa951b295c20285d715192b7637a850e8bb701bc03881b5027e295c20285db119b1f4c4b345db8bb617e450245dba27221dc46685c50bf22b742ed5413adda2bd24cdd6f5155126464cd871d1321503600e802702f226128bdc7d32be528568bd8faa94270fe452b4a0fa81a2854a098a251446284c2d78a0e942701d4037850b0bf2284c2618a0ea827101452b540d942a2afc2fe94391449501e4de872515214ff613a82c694af4ff403a806f062e501452b94070a1616bc4a45407862e50149fe94072dfe253a52bca57062e50144b68abf0bfa2552507c71f141d2b7654184b115b9502e10d8244a80f0c5ca0394050bf22552a03ca57062e01c403781bb12d90c5e038806f062d2a1630386011509501603895e2a80705b421d97c10ef20e92a00c60114bd4ff6038806f03760c5c4a34a57ac1a1e8a527ca570e3a293a9fcc07321ea2b429fbc7790ba24fd61798426a7df0bac9ba84250eda1ddc3db87bd26b542e62e590b8a7cb1dec20f979a988331043938daca7c344743865395ab8a529a43fc3ff111d17960b383f50bca01bc03881b88bcb059c29293950ef217942f1864707ea44d41c1887f0efe5cb44d287770ee61de49efcac927b31c2c388834b2f354f5622094a690ff0e049ca47a590fe5b923cac7950f494f463bf966b0bba225a97bd2f7263d4f36aa2846a9f87025404d8fc2a7931dec9e0c6270b1e5a4223cc47922c14bfe33992fea777160427051d58ae215242cf91d501590f7685a85e6877b0f741de51af80da16048d753b78bb21cea9c4d3890cd512e62ec804d09714e863e996daa73b1dec2e8c5d30ba200e29c5ccdd1a9e110c68d53898fa61f229c0c21725214df62bb87530b494dee8af84c30b5e54642e692af0a154da62b19340a6bb0b6c2c8935aa6971df49ad82db05d64dd421091070f7a1edc312879121721dea99cd0b71c46381c2fb8de49f530ebc8ce832f1f5221a2129c25306660b7a99bc69505d21c3242fc1a510bd4c9621782eb0645269621c89a488f311e421453138bf2595a987c5912ded4c1e05094f2a403025c90052ff8ae2043c151925aa5e308ac20d943a94c704245319332a5d31a4c34a8154a5cb1dfc96352e380de014cbf052e198861c746264b25811e1be258fc44b1606052458c4b1d963a4b8459285f9163d4b862fd8607198d2c7658e8cb30c0232ea965c5ef211d311e6238c4d0dc2310a964c5ef2e2d4afe10382110c7e37aa87ed0fd1f554aae01f8107034e01ea6bac099065646c25a2d5cd1aea17fc5a2521ba2b2486cb8b52a78faa114410442e38ef217342e7962705c535aeae68d6aa51f02fcaac4c21984236bc3938c4298431c9461052878e4a1c8cba4527f8b22402a93ec2e90d2a5b0293dc2e904c549a621e9268a4d74e442f48ae52297173c0b843b3876611ca803c141200d449e0e2888096af221c41e88e116ae19c48a55007a24e401a89ed139227a4852440c44311024852934cbe70e3a2fba931cd1d0e3a347a91cc71d2471467ea36919f10994986685871d1a0d497691e8d10a4b3323438e8c8a8a37220c28d52558e3a2e6a926c71d189d4916695871d1a5947b665b871d1971146e3d7873d200a146cbf351a98eae0d7a413c5910a75103e3c4844306f647b41cb887310e2454c43d91bd1132540cbbe847308e20cb48a38129034604340c2840f104e1b948d44f7183463dc2920c035004a05e291fcceb0e46344291ec71d0e3e33a2910c01d004e01bc91052398e46348a91acd2124631c7c6a351ff838a05248ff522b838a57b48845225838a171c553514da29a2112553caa72ef948860bc81b8a43f09bc13b803890d704341ae886b049145364118faa96c307c441d8837224a44ac8a64b1b963660040a1814118f92c6e5b08b0502922c6a90bc10729014856221977ca1ab088c86a4c6baab631aa904c71d18e5409e30396aa9efb413481d9049204e242c7be51a58e3a1c548d251ffa24e2d5a8f7ccf51752052462a51e9aa3e20ea8eeccd50e2e336a8e7d1cf17021c5c5c451d7855a0f7a8e9c0bd02e1473e38e871516fd472e5a6871d16a10cd619c83352109470e711950517dd47064e0862ea34b386471686031bad2096a8d8be4881f5df42078fab104a469a8d1c135318946863bb87730ef2500ca8697af0da9204e409863482ab05540b280389f5f08547d74859842a21628cbc0430e5946562bf98d48027) (q (ReplayFast.packedGroup 6 0x5d5a497c5310f8a1c3a448d37329ee1dd4145c63d0a620a2c98486328f4700642e8973300711e8631c865f0eea1dbc317870309010a7e00c84cf2eae076c14f4677871a0dfc0b845db8032493a2e9c153080116fe39e86768903197c9d84401803259021f0c463062f1d143e441b9968a35aa0c1c73d147103c61ff848481c718f429893730c66431c2e981dc80eb115ca5440738cbe2af2038c4c1260901be084818280cb10740f0402b8f3613ca014c01902d25a02013c12b03210076b42819080331e8c00c840114ad006600e87a10f46176c013801902ee0fcc18b401980ea1e84015801d09a616fc00c87a307c203c43258480803303c43d1836b005201d43d8876907c210dc07197bf0422006403293a50e222b42032c0e301e21e8c1b580750f620f8421b82110032176c039807100de555403281b91122293cb8048919cf23b341d7893e837300743c080f10f460dac014827d07c2079c236807300de24ea03ac7a103721e8c1f0843703ce03c42ed846d00ea01cc0378027003a0c5c1f982c108fa0f9c15981770a1a24bcaec864b294222442ac848100ca24d41d7893b9d8a390c76e80412f2924d63d180f1062e11f400e85db0f42009c1f98177037201bc03a82c10a1a24bcaec83e1086e52842ac864b090201940f3846d1d9a3a14a3f8e4a80cb01d4039807100de01947518e911cee3a8471d8e9d013615e4083803f034e08648c783391d2924be0dc806f00ea03c418b82c10a1a00742ed87a1004e1e8c1f9817707c20dac07185af018a5aea448c0f10f460dac4b24317862e22423d0c1b90f460f8421b85db00ea01bc3bf892f0f42142c33d8b74925f0f84324877f0f4603c424081b909860f8432480f10f460dac2ed807300de0074014892f04fa0b342808a750f4124be07887a306d6007407180c507c2192421b816d04210f8607887a306d60f84448892f0e4218044e1492f87c222443008aa89123176c07887a306d65c021f0c01d004e176c1f0817101e21e8c1b5807112da267c5568a05028224bc44883e7144a511ca1e48918bb62242497c0f10f460dac00e802904f922467bb896c87c31e8c1f983e10b7f176c7bb942e87c30f842ed8027003a05cc2eb87a307e6038c078836b018201d4038806f0b7e25b44ee899f155a2894536817f20663dec7d9803d21b6029c3f98a83114a130c81887eb892612d22dfc5db0f4603c41b597010c02266a0dcc0f10f460dac5348721136503ce1fa84330fb61222078c0f301e21e8c039806f07fe0b3a078c0f100ea03cc03785bf0a1e25b40dc9371153106e60dc89690c0a2afa078c0f30b7e03c43d0895500ea01bc2878073059600a43bf8641136e5d122dfc94714d903ce3d1807100de577c49786df01e206e449a941301e614043f587a10f3e246c43d891d22a61e8c3ed820908822554aeb813f254e24ec2df910913c226844f945bf8c0228c2079d4130f4624bc21b81b901e6299c3bf8649112250b2079c7a301e6038c53285be926b5c0c3d1492fa8261b7c07887a300e601bc49a826512b2503449782c714ce0f9c3f5951500de099403982c70f460f9c3cf891d22a644e4b7e4959926a099407881b912be2614039806f12b20b1a4afc027003a264249ac0f10372009c00e893512be26460b887a10c82297c28085e892bf26144ac9404926b03c400e802702f21e8c038806f126a0ffc15d892f1eea3fe40d2942e926b01c4910895481e303c449a494f8fb6123a4a4c7d5091d06e64a481b901e31e8c219878101e603c401583f3144629944a78a5d074a56bc3bc87730eee4c5cbaa895f0a764f7a4afc7a30c86590a4a7c7a30fb619049bc4949837224d6a0987a3157e24d42f28609285d24d63d183f314462afc30194068fd71e243c286f5144106e6a8a81b90fd61e8c87c96fc8fd71e8c3f583e712c91fae039806f003a00a413e82c68373504c0dc894900de01d4285878914f224748a9837712be130c49a87eb09a924d61bb87a300e601bc00e802904fa0b1c1ff894f2b0e26f4303893492bf01bc3c48a79123a454c3d18073003a00a4b2c864914fa09f44c882c707fe275c4af4a7d8efe26de88087a29323561c39189b6929f2a44b0a895e92931e2453c891d22a626441bb839512c65bcc89c8265027e253c18289851291253e3d1807300de253c1ff82c694f301d4037879f0dbe144252fc06f0f465e0c4a341b98372297c32087a314eb1f6c3434947a802251a4acc7a3004e00744ac4a5f94da2afc2fe8a5e94bb1e8c013801d0fb629940bc8433091d06e65368a6703721e8c013801d14ba2994a02817294bb29b455f860314b9299e3d18a5d07fe181c4a341b980e201bc0dc807100de3fec4a34a658fb610dc2474a4f8342066c71c4a3f8efe4e4a511c7a300e601bc1b593fc87c31e8c1f0942a92ab2a144aa85f9129d286e32687b6942718ec9bf49ff8e961f1a17cd18705f127ee2b984da93db184c0e549a78136025c81549698b5e34ba4b2ca1b0e4a269a3d1c7a312ca25a453287a312ca25a437a89fa92d329a437a8ae292cb4fe43d18ae314ce01bc03a851124de25942d789ec92cb2ba42ed89650c122afa3d1c7a324de25a4a0947a392d2504c37b87a292d325a42ed895f12d2275e3008aa292d3295c03a806f2ae224744918883113e1c744b489ff14ea) (ReplayFast.packedGroup 6 0x275e1f885e28a37275cc0389d70a361c7481549d79b02146e0a9877f0fa6190490f923b19ce35ec6c286171ad235bc2e48a57149e2614929831318d2463c1bc8a4f0f3e275c4f0891d195a146c6bf523b8e3a054c90f88cf19ca2edc6be8d6d038a25544f9923b231f1b7c0448833231d48ee0a98d650b921e1c320879f123a237430c92378c9e2af27d9cfb31b0948866b486011685487e3208072a3ff1f448f0ca57130a10bc97251ab8efe1f4c320936d14ad3e4e3bf89551f2630428cdc01d07a9463e39e918ea3330d941b680faa31f52bc275938498cf35f46338ec119551f3e3cb873d0f9d450e0e78366a177192410850b586e203ea83fc45729ba2a5a83bc437146140f632485e30bd21734267805d042140ce8b0979c9ff3198c332845914e939de218838508c258e4b15960a919f39dc0a988cf0fa209aa467c1531cee10c446790331ae63fe46c2503382a639dc21888cf0e3a3602818d1391eeb04fc8614f698e3a3dd2467c649119d39de8188e770fa23da40a950319cee1f446bd815325f63042816c467274134766728d1d1ae232ac6b28b3d1343110c120941f134140ae6b98ff98bfa35a27d9cb430c1235ca7bdc53128bd3dd66b895571af939de73b81530c923ecc0dc816126ce575c7bd81530b9a058432484cf00ba3dd41084fb39cee36027bdca57087a4e7a4b6c43d12d936066c08d7c9c0b38141054f778c9205b417185e28cb31dd432c4f69a5f6295a73bce771ed23dd621e8a569ed31f4cb7581529d4703dc3a54e7782a61f4c5078d839afa360c59e4a0f8c9240b49b381612bae1a1c340805d0abe40045074d838c0235926c0cd710bfa35926bcc4510faa56ecafb87c887eb0fd4abb4aad86e22ab26b5c3f32aed358e3229490803300649fb4d6180324f421eec01907b9354e00c93069aa300649ca4d2f80324e722e8c0190ba1347e00c92e8912f006444b42e380320b8a5c6c019243d055600c815488ff006423f4b578032360259cc01916712d1600c94ba8fcb00643f24b3f8032466a57ac01927652ba600c972c839b00640e64ae3803246aa568c01917192b2e00c9076957f0064ae74abb80325fba556c019246d2aa600c91e095470064b9a4a998032358a1b3c01906cd2a5e00c95c495230064ba04a8d803241fa449c01911252a1600c967095070064b3f45ab803216aa53ec0192ce529e600c967894eb006455d4a6d80325522535c0192c4d29a600c95c894cf00648cc4a0580324ef24e1c01927b5251e00c9346901f0064961478d80324b12201c019247509ce00c827281f7006407d43fd803242ea01cc01900710fc600c90b482a7203c4e187d10efa0fc41fe8153080635ec5dc8c690292295c5278985085e44cc17585bf1ade56c46bf85c70f1a32b2201c71d128e100a0a9c3fd128e270c1f8842d06fe290c5028d7b1ae618145a1914302a6058c38b8d830bb64d2c52b4a058e3a251c50289c2928f270c4a38d690bf636ec5a1494793861c743e8877d07e2251c608936d0c8635421fec9c30fa21df41f88ffd130a1df41f887d11ffa0ff2532c37f07f24e5a52fc5db26b528961758b3e930b1c8c4c249c3944a270a527c7170e3a360a512c9650e3a17e46c2499f8cbe4dca4b2c71d1ad1257e21692528dbb43c436e43f1901e0fc44af8d730bee35a24afc71d07e2100e6b885f71ac90fc64aa840307e110461e09750880718f403943fd928e35421fbc68d2d9d0fc640783f112be25541fb8d7b1ade339c52787d10efa10d48658d27177235cc3028b43080635a4a5386510882115c9128cac87ef30441f8895f0fa21df44aa84352196349c1fe83f70e3a35b46338bb71ae20de40e2860516ae2cf4208840327a90fde4af83f107ee47c21fec71d19c90fc6407895f12aa267c51289650fa21df486583fd14be347c6348bb9029229740e2913d16860fc46564a5f8efa1f441fe90cb0e3a3474a658c67176e071489e8cab14ba2cf41f8c3f123e1297611c91fe87fb0ff4512ca2514af1c74527c725182928966088d7a87fb1df421c8d27140a1c746b9860507fa2d0a502cd710c0a2cf41fec3fd23e1257e407895f140a602451286e7144528966bd8a25182128c622b8f68944b1f5421a836b0c0e4d8459e4a05940a601c502871d144717e46b44a218cc627c2246c799091928164af895519ca35f46bd8c11086a28146338379144232ac22b94a707d2181c59e4a2198ce1e24439813f2186532a502c7811a4e180c6b8495f92be203a4b6c0bf0649257e4af896d140a1c5c6c14a0592be27ce38e896d9af61c546bc495f9386257c4aa89c312da1c7468f89f30dbe02249c290f128bd27ce38e8d850e4a30542e389d7195a27cc6bf945f0e7a5f9c29582e509c631a41bc953f003229ac30b954710e619940a48abb177127ce38e8725182a171c4f08c690f0210e4693953e93c30de481e49d793ae1e246bf879f0e7a5f9c48e82d32a39277614b90f493af1e14344837b28ad270e6be85f91ac926f600c94a708b60d9c24749b7ae721c2a4d9c0332c01267e4b68ce493374e1486c945e93231dc4b4893c125a1261638e8d5292db1c74673496987f647c24b2cd6d12bf1c746b749598c2a35824aac9471aa61c746a849478e3e1c8c6bd493f885e4fba49dc2eb2b420b6a49ad69d022a0dca497c92f083a))) (q (q (ReplayFast.packedGroup 6 0x110423988990d3e1b6a22ac18b0dce0a6c22984551f59196636f89dd239d11560f382970f362b3c36f83ed1a8a3ddc2fc8d5d0cb253349c88165168a56dc24d96b888a70a6c0c586e7159e20942298bd508aa35a2229c453104a0f9c14d818b0dce18043a08b0288a720941f3829b03161e74188874117750c462298acf0621209614d818b0dce2b3c4128bd51f6635a2412c18b0dce209461a8601160540a62e194cc904b30d414d818b0dce20947bbc7d3205a3dda61acc3505353ece81684ee8537062c37386e30536387c2fe8dfe9c571c8c6d94df393ce165ca76429b82a6062c373829b079135c664184e30e4a30ba68ec5f918f5339e324877914f2131c9b74b799b86181c5b643c9879237cc3008b78879318242fe8b6c862f1c945c8429b8f360a5c1f68d45159e589436f808f059a2e344ee8c3e83170f246fd8ce7079237ec6b883c903161e643ce829b01121f4c0478acf0c824dec88887191f2638ac233831685370f246fd829b19cd33960ad80388537062c56786df19ca0fa414d883308ae279c242866521690f263728fb31bee0f243008b7c8793062c3728fb31bee34743ce8089011e1f4c9bd83c888a7114c1b480f0a00f0fc40aa94cc9f67062c5678833205a3ecc22b89e70cca03ec7f4c3e706e21212188c3110f6a3e4a7d9c6df13ba113c6728fad8dbe277430091ce99cb054c0c5902d0fa633947bb4f938fa627cc7c5c3fd0d0d01ce31c80729eef1e6c56786df052e58941f6808f1a8a2a841668b8d06e629ac2da81bd15ca1a1c2ef8e24912b18e434386810cc20ff214dc453053622542424f698c0217e45ac4dab870a0f7cb4c933e9b0312fc0aa48958f3622526b9c6390efe4e3c9c18fad025a59ac346973a912b0d0c1a288949a8b0e24b644ce599ca35146b98dfa9afb181c6ec4d738f3a02246b98ce69a8b33943728df703161f4c3ce80891a8a2df4372879d01121b7c3038dd50e3e444426185af22be142433e85cd255d35ce1f6808f037a05846b8c5f91bb135161f6808f037a058468ec5f91ba9339e3008b8099cb062c61acacf205a13bc0a94be38e2a375a568c66507f913be3e986451ac627cc1fe4455886e0f9c3ed848908aa114c247837107fa03ec27489f1101e13ba0c5c18b1c3633947bb48538b2e2b423a3c7490e8e03ea188c45710a5062e0c583112c5d22360ac83dc889f1c546fc431182a60fb404786030bfa06f40b08dbc83170c446738e1b1ae21b9470b844f17c6062a227c44f07ce55fa0c5c6e51c2e062c1f69630831734f464582970f3658945ed83850dbe0f6c0c58b7304720504808812b221622340b8418b959e1b7c047818b059a2e3461a4ce79a3a339a5f1c3e317c5347618886e51a3a35cc3ce80890dca1c8438a871f187a36ac888842f05d60c149c795649a3b1b7c38a8d1d07da27743048b7e9a3b5f741884be3a1ee09e4271842d0f020e1456786df0f360a5c1ed8fe908022d1425396b886233474188907517c50c461888d451c361b9470b4d458622347467387151b550c461888d0f99ce386a188c1531a3a0c442718c3e862335f468e8d0f1b020fb438a87571922473c1888d449b03589414b879b159e1b7c7b48d8115420b3461f836506da2e3407d84692cd136067b49625052e1e6c043808d14f20f5c1ed846725bd35f61f38d7d07ce34746c04f778e2a3862687c7151a1d3da6274874709dd361609583da9b03589414b879b159e1b7c3ea845713ce53b451896db1f162ebc1eb966d2cd2165c3da8231220629e407d8813016255aa6bfd6b9094e56da6bec2970f361b7c22b89e714623e2c5d7966d0f6a440c98d90f10c69148e13c85229af71c846124d779c3630d63908c349ae7180c6ea4d1d99ca1b7c4ee8d1c9adf180c6ec4d6da1ea42fcbf24d1d99ce1b942fe8df699cf17f46fd4ce58dbe386c37289dd1c2d0f963018e1a84e710e41be969707ca09cc1d14ac7885e2b1a656c12d02e532ae1f8807098cf14bc1444c11827e5f024a7c3ff129d066e0cd95bc9773190c34342e3951e0b8a5dbc43d017e192c1064b618c8228d25abca8f1eed2d0e81e80bf21752cf63ed820894f7052443943138c860c4a3a0c94d16ae2dd239fc73f0e8203ea527c73f2052163499746dd8dba4cba4f9c6650d01146e53d861c82a7146c0a949e187fe48b2429c3e9294d146e28d8a57086a214a4c2d7b10f91054e0a98d7a92ab21fc6a841538a36054c3bf89551822233e323910090a7146c3ea815325ca255228dd26310a650d44c289e118d2233c5dc8d851af6146c0a989f301121c9460a85bf149d27ce3928c15085e46ac6b98a4f05d616fcad88d7f195a1e1459e8ec093c31c744c28d7d13c2146c0a989f318223e4c175842f0b7e1f4cad880891aee35c46338785167b099448f835529552786467871d176d2616429851b2276054a429c1530a3626148ff898502a61f44429851a930b26147d98f69130b054c28d87d323c2214e7c98d7a8a37498c28d91f1080a233c0a989e116c22cf46738d7b1ae62d0c5dc8c69200e35bc2e5863b2706293c4298984967b146c8f883ef0e3a2cf25b0c9690a352cf668e89e18a36233c0a98641243e25a44f08ce716862ee46348d6f157a08e40a081c50c9e2d824f0c8cf0a36054c90f91f10e3a0fbc6728bb7167a35b46558239224d) (ReplayFast.packedGroup 6 0x10c36652bd80824c52380c1ab0e01215631e8854970f0434c4540cd84360332255c10d2f51120e255848296b72d6c5c351f9821247e28eec57325793e1610d97ce99df163caf448178356205a565cf8515952a66ae88a9899a7477438e8cd2978b10bc51f4bc380b25562594cbc50c0617f45e14b27964e17e43038b28964f2c9c3008ceea7df2c5438e90b686cb0c9c192836505f90e6e3bc839b27dd500e69383bca4771de491d9754a803018426953fd934a4e5c0b7877900e22a0a6a2c7971a894fe63bc85cf0b9a29ac1d34d45968a3512598c43b16614fde3bc93efa2264f7e1c08b030be22a0a9d1c6870779270e232846313851ce6232969f0e712a461fc8a83152110061f984330ef2173c2e68400a72b131c25f8b0307e253329b8c6452d7604b4bce52c39a2a1b8c68851c185224e52718c0770599334e38a8cd29a1f58bcb184383a382343c1c145098c8a10ec9294383a38214240a983831592113eb039370870747042848383089e14240a992c31c61489e13a8c3e95232a440198400a383054c4668ac89a97023c63d4cb58fa632d266dc31b274532d61f98cda8a1332d40a986df0a120f225ddcd470dc6352a284c641159216bc261938f177614228d0c1932ea6173ca664de19bf61b8c6ff4cdb9066470265ad1cf0c0e405c6f04c7b83764dfcc6245d387f210b42e995ae81e70fe4079952f045e577a1c1c44f02a60e0c04783f9159e1b7c5648c3f08724e5c4d2838102c62a4427392268707054c1c1844e8a4b09e40b1852487070fe43c08acf0dbe2b2461f843904ea29949cb89a50ef21ddc1c083832342058c01c832509ce12f486784ac963331ec3038b1897d32fa437297ca9777445c2b2444f996a054c22786df19b619045dd926b09862b229cac2e704c538c69de86e30e2e38c25f1c5f917a1113e9ca86e717c617e42275395a77a1c5c6f085f91c0532f63ed8966996b343c9ca4cb3996632f465a4cb38c0617f4659539599b6054c9ca8ac90986054c36f8ae507912fa65f486e317c94f6e0c58cd50dc633629eacccd0c0632e2715c6e31c552c8665f86011641253e21a836b129d4de62c4858b2799336e66d937902a5336e9ea8ac919b6343e37387151c3217f46fc4cdb8316054c6488d0f22be1c5c34c869f0b862be466d53d582a62b242d791a58f3a46949cad3950e2e4f466f086031c414ef66ec85f91bf54ece646860318f54ec63c38789197d4e863c3878919894e7e8af85cd14154e766cc87191c054e566b78e1aa6ff06f409581baa3a7130c323915f060a4e3c2e685cf23a655629bdc37719454de62d78ac8a6e342dc3738b14a6df130c2b6534b8dae1b54bc49648a68f131c02f85e8a67f0fc46aa8171007212fc1ee4d558bc635540aa5313846208bc3e553098f121e146685307a1620c7a65ec5f9197940e6011826f2dc53ffe47f86e89edb04fca874e018dc62d9a0f6cf6d0d5a3ffc70081ed20712c56ac18b1499831e1466052df87e64b7a97cd56b2efe143a961c3f9258535a681f8d68a5d34bc4115817b07494b7e0b6843b28060e94968c4c7097e2a0a962d2d104f209c4962415f87f2057a968c43b25f20eac0b48a82a58b10ec0148a8307494b0e04781670379498e02f8038a49f13a433546b787fe1ada660c7870f123302240c639090136fe6df831e89031dbc240523b8cbe4bc4a6851ffa1fe0b2a8f0c175002147064478d50a35704acc3c518f81ea56fa240c7750cbe47042404b79a6262de28aac79d0779449e33180faa177630c95787c6a16b0d14167507588d2615a81ed66b02e540b61b38435091540ae02d805f04213ece11883de888b11143728dd09f5b0b441df82ca9eef0fc42f04f698ba218ba715d7fd1bb93746bff8dd10c122d7a6e5ce1f0c063772698c0e701f216f2341c6610d0534a604783ed05a1117e30185f91b2506360c6845f07a933c667785fd19e1063e0c78d310bf234a25e2d5671789370ebb185669b7f55f41914dbd8f3211a433287ca9b573da4bf88dbc9b0330943938d8c96b736046df860116b5360630385f916d135fe2e287e29ae74e0c6c0938c9ae31c9c6ca4d6996e6180c5ac4d5b897e2a12409d4bf0b1e204a368c6d1018a5e72130c2610e1d204e2e5863b102604b431a4d4587e21dea672c7750c5d31de3bf85cb0ef531ae0da83c1037930d60aa81b497ab1dfc1f88abe9777131c28980530bd12db631787b10ef52c56b168dca9627119c07d445d88ba117c07d43db87ae0f6c22e92de960705bc6724a57893656d251ac647104a178c2f084c102a9209632385cd07e2055426485e88db735942fc8d5a8cb35ef42f145238a462c4c3008c768a4717e43038b1488ab4b7c0dd445386f209948aa43118b0e203214dc23301f5062e0c586e706221b8c6ff829b0c022e1214dc18b0dce0c44371879d01120a6c04784531bba1e743e9937b1c55114e188818b0dce1b8c2fc8dfe8623062c37384551ae23eb422a845303ce0a6c0c5879d0a460c4463584e314ad148e1f682970f36351456786df1eee31ac3c0837d0a462d146bf445583161b9c14d84550cb235a41888b790efe19043928a35185d1966300865908aa0a6c188815288ab114c1c881e7052e1e6c14d818b0dce11546b48d371eee2db40a082390c0e370c6b98de92da633fc3928c2f1b56)) (q (ReplayFast.packedGroup 6 0x10cc0a983f31356057c447833f074a023c079433f867e116422d8a9707fa28821d2c3a5244e0eaa1d2c78107e610cc4d5815f111e32d46b583ab04f20fd4535827108022a0c1d284ad0ede09d481186f6895b529c6a8903d08b2116c3318dcf0d2d0eae1fa8d6b07e610cc4d5815f111e32d43ea8781075644543b9877707023544971848706d65a6c81043f587e610cc4d5815f111e00dc01a8025080205cc4d290a7187d057e0a9868302be1a0c1fa8525086626ac54881530faa21fc2f283f3095a09d42998d5101f2149a299c5e507ea1f54219887f0a4a2a4401b83f30f02286c2e88433294e35449748532895b1f54219815307e61e0488a87790eee529c6a892e909ca14cc2568a1a8a67199c299452781ee149c54d49ff8cd627fa341c68304ea30fc4d587d508660fcc80b852510fe2a44853c6931aa214d63a18534a02f054cb0790170779408e3e093e0a02f1a0c13a84330faa4b944cc4e3589e6142a6e7c74327992fb65f68dda9b831ddc6cd8a82988336943018d8e953712f46204a8995122a6a37bc7db2bb510060a98641272a10042f043eb8dee0faa6cdc52f0e2131061448a6d1b82159a60ecdb90e4638ba258c4b11bc926664cc87210e3e1c7460e499998821c8c3928c1e92e737945c586051c45252697087138e421c94717468387e610cc3418948895b12f429384ac8d070fcc4cc877302a625cc38986830779204e71787171c691c4e1f990f713320e041b4836b05ea1e0421983ab0ee61ddcb9789ab1b9e4b8c0a98087011a1de496092d1294e116c6a892f109ca1c4c40984ad1b36405a6e7c15307e62664b97838120460b4416386f51b9d408e1f989992e5e0da421989ab21ee0e041b582f506e23544810c713187d407e390872517011c4e3bb87730e8655142c78712a02f163caa24ffba046408480f4137826e4afc2454c4ba2c6312a6f8c5952a89373e1a684849b8345242474d8b8c8e15aa6c3c0a30a5e2a426c1cd830d561ab48534d83a11e1aa484c4d67821647d229ac5350e1535361a582f49a6b1c3438780a30bb514ce29986369a5741ec7ef83072109345e63d84889a1300d4012817299a71e04521837f1a5d330e01f803d002124860838248890f2484243488f8fb6223a427c24f109e3ada630c77709592fb65f38d1319ae48947084be3aa7e357247bc8f70f3d2f265e48d2a97bb36542fc8d8c979317e469949f982c227e25a2cbe5038a383a55fcb45157d2c8e060895f8b661a1a42ec34f0f91070e0e18cd28a47565c65b41c3987e2b245f681c308721e0469341c397da318417f895f0a4606646618bdd16462f243c483830f3e246c43d891d11062f8c6e78d0906f6110c90a90b32dca0ed48a381c304a621742fc948c97c70e0c11f980f0886345a5eecbe317d92f265e4860317b92fb64af8c9106ee31845648789070621cc69a8bed029250ba69ac7890706324467ec37710e604fc5b54cc392be3532630cac90a4644341c187890f3e24748a99031192129ee1bb8a7a92bf148c4af8ac918c2318e38b8715277931860b38b6a97c729942914bd398c617e46304b899b1617f46c34b778b92563a4afc52307062ddc4af8717190217e463c495f8f121e7c48e91530e2e44e458a813f0db6257c80b96f317c52dde648878907061e7c48e9153227204fc5648b6b860a054a173c161085e5a8c173815496af110c90a81e9301d2d3e91d877a96835d8c2854b2382ce0fe44d242e787160b9c21391070d952c863d78431141d27e6322843d042202e4861936713f2575a4afc6452a1e4ea410582070f5e259c340868704624ffc01081968a47148c4af8b230c02330a4afc52312be2dac5ae85fd16822ddc5a7867d8fa6130c33e92e492bf182430386010a461e241c1879d1a6a37c46e08d67287a19048d0877f0f3e33f448e915316422f4c4b1895f19212c865ab8407192244e409f819f2bae3fec28290348a47148c38b8b208a4730fc8e78523169b1c5c6d54523a8664f7c291838317122d34a2387890f3e24748a991390e2e2aba5a6c7170f3a1c646c191d316992e26300852307061e243cf891d22a61c5c5c44523887a148c3c093d70a462d5c38b8d688a475124291838328421e243cf891d22a640c455ac7151569512621e877f27ae50e2a23c717162d50e638b8d0ea8430e0ca109438a87b1e243cf891b10f60dec22183b50346603aa1cc6072ac6181c3c4879f123a454c818957aa84350cca108152a86718243009568933b2b149a8899c96bf1dc4a684939a89a224c49c4b1f82b22e32225cb1f08962d7aa17d5131bad50b6425826ca85742c4163434186820a729a1c10f033519f62d793910f5e4d0cc2c867ca84359345644b8999022f444b18b66969f2d3c38f8b88a83f1c5cb6853df887228fa96dc0ff25b54b7e3bc93de8ba70dfc2e94683951e4b7a31cc6390d0527ce3e989f2a0ff114483f5413886a59829bec11126f93e9e07f8fa68953163c25444838eea120a8eec10f23b93e160878f849117041c445523b8ee648eaa06c7db17b135ce4a98d7280cb08ac032493b885e24ea296c63d0a5936f63e98dbc9f87025c7e151a38796468a889c5cd2225213e196884e8d8f1b1c38654078ae259da4c4c63d13113ae62c08eb895c7027457152db80924b6a473c22111cd4a7601f929ca80b) (ReplayFast.packedGroup 6 0xe6c1d38279152214b42e2871d06f517167088dfd0dee194470e439b81e6138c1cd437b9c66381c68d8de51c5e337448285c506f524165f78d1b271633744828e148def352437b8bec874f059c1828647074e1de49fb94cd12fd06e626181b8960703cc3c089cb08720e8c69383f907c60e6e0b1836d87361c741b649cb82c625222e8c39b18161c842e849a5a3e235624cfcd0b1a7e110c666485d9a1634fcb2f8ccc8ecb37f46ed85f71c3912c62588db88def344c2218cd687470e8c8f8839e8d2f30a46c880a717990dee1bd88890ec90d3614e834d10b917465ff8b111875159e6ed86051c391306332846a897b43048b787c8894311ac4c2436d86da3522208c7b528c90ea63b787b90e150e8e1fd839f82c60fd21cdcd1b1716353c66e8e071342388a1b6cb351c390b26386870f0d2614ea0c7c4112ef21f2a0b1c0f30f021e741cf84e304ea10e40e19013031e1cf45bc83a3134a0b2469394af25be2a0c0b183bc85930e7c21c827516f20e8c3bc80f309c6070c0c7945f0f2e1cf42df9013073643d49c28a4f13361a5caba836d243219a43e78a3925d20b221cdc18f064b1bd40a942c98f5a18c213dc68d0f2e1cf437a82af0db9063e1cf80f309c6070c809843904ea1e743c0818f1a4e09ec1d189a507020e6c0b181671522361c6e082c9062a0c941a0808f1ab10c9637c84bd0dee13ec2b342c9873609ec3ce8325164a0b221cdc39f031e10e43c08d2722aa063c1cf843904ea09ec1d18381134a404c581402985d252840b48029295e14bc250966684f71e041cf8439031e349c1fc85d10f3a0ef41cf80f309c6070c21c818f202609d44e5839b075209ec2ed84c1054e49ec58144c1873e063c07984e30386404c1cd827b07f210e413a83271f7e0ba485884c123fd17461fc8781073e03cc27181c30872063c693827520261e7437c82c1064e3efc05e82e922aa130632384c31eed0b261cf84e304ea0b248588fbe864b0e7c271827528563efa0c7c39f0f0210e40c793d70f3a09d45bc8b312cde0ef20c7c39f01e6138c13a843916f226942e8836d0d920c94169835521ee130466881671966063c3f7899e99a3223c260c39f0ba20db421c827516f20e8c1c087770ee6269407984e30386404c2608163152214d48cc866529a233441a0808f0b7619fa668c2c318f513063c0839f01e6138c21c939304ea2de44d285d106da1b2419282d306aa43dc3ce84c08ba32de41cf84e3087209d419385d11f7d32ae33481d098ef406402c868496f331dc1fc8b7898ef0fe41cf84390f024e4c4474c618e3a36aa619ce1b0e4636924dbd20329251efe3df89b6960705bc6558b0294471c745118d5c98631e64233829307ad2de66d5871d16f130263c387851bed2ece4a98bb28a130a1c2b2439f873e1e042848c0896832d042b24c09873e1f4c60486411332054c2618305081605bc5914c09873e30063e989991802300e4b386da98031c743928c270bf230ba17dc43b0c964d1417d439f873e2eea5fdccd50dca33425ddca1b1aee180c6128b8f8e42376250dc71d14361c943018c2696bf2d7c38e8725180510ce90a843321652d7e60087211a21267e67885f90c0633e24bacbbb0dce1b946a1439f9332191c1cf888f02ce0c144bf93f90bc524666da92c2873f26641fc839f111f343c32fc71d07910e7e32f87811a4e0e7c5b543f78f2e1cf49978c611f060fda32fc3e301e630241fc8c31184626643e981c312ea0a2c32f87a19656181c679465f980a12b46be84ad0e42223c5c78bfb123230ca145c65f0f42267c1458b5e98630fe46b483f90919308e3928c2298131e042168c091a4e266258eca4302d2055c2ed83a106fe1e043cb873d163a129caa182af0da51f0e34987970e7a129caa182a50da500663e181d700321dea19fc42d148605bc19f8b02981330c4604913527dd30c61fc8c09895a30243048a1a981318246bb4c0785760a8487a4c05980a1c846a34c0598121c746034b11980a2c444d08c30966b2e0c66b8d13134237f2219c2d3037e226a120c433166a09045ef42f7ab460bdc3654bb38bb631da213c42718721b2a59acb3508662eca6c0c4c32e6d0bde07a82f71871302e3908c0a9a8f1c946a34d6b9c5238ca622c71d0e4a1b8c6224c3d987a1c84713488f8e423094447872102862e3a6a0c4450f3d32d603080590815319e34891c098c31a3438690bf0da926ae4d582ca987310841158426963b290c014868d163930766d586e716f1305e5bc9652965f484c9944b05960a310a58ec29112812c361bf8a430d1a09d4a55935b05d60db4883873e960b1c847174a9b84ea2522522c32712910fce1f98b04944335dc50dc7250e3a30e24efc7b50f5e5fa24d5d69d06e524e6b3e952e911f407c58643178e3a0c5a37bc77918c11a5e05184a32589128601b8035094212f4292827512722d5426a42fba58a1a4c17d8d9a8d0736043918725182d1796806831e8ba34c7ca1545339b5e1c7c7174527afe6379213cc27927e10d061688341059914963888d4d0e150b664ef82d9148913065978b1d0fde2c9a256d01f161a2c3a246c71d1ba110ce11d82391a8110063708b8a87eb307438f871d1b5d0fce5bd823f16690eae8e5871f0e462e021d2c7230e3a32c219fc4c118ce4b920afc0f501ca0dca079c7d5091a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x277217dc5bf05f50a26144801901e6070c3ce8723090e1b9c6d28d23196231cc5df823f0c06363c1bb92870d3e0dec43a844319d9121e391828901e6070c24383a50f121e7c491889f0e3a30cc4cc8b09177e0dec8a0844319d5121e07982791a450a26243872305121b9c53d865f1b1d29ee2fc8d988513121c144865f8b8a2662144c0190e460a222e2c0f303860dec13a44878f3a1c8c8888019090e33043cf891d19821e74888871d074a2a44555837728b21a2409f90291221121e3ce872322220064144c71d074a2a4430b8bbf14f6363a079cc0b090e1e5c32f87d5003217144cc8ac91606517c1b594ab0e7a060c3bf80f32e720e3c1444487890e302e87c8998890f302c4cc8435090d302e32f85c5183a326a243c7d510fe0ffc243465f981626641b5865f0d6e054a32fc5c50cbd058e392816298171e742e2899921f2302c62d8c1d8c120eaa605c3ff18161be40478c1c97f7062c5fd4c1d86d60ffc1638435260d302e21a836b2ae92ffe1b5899896332a445ff46f7811e5f5a2e2cb190b8a302c37b8998975f1d4cb9247c388ae1e644f38baf29da0f9c3a282930f86466a5d7c3e7052e2ebcb3498789817302c1d5871d0e46181c6c745c598162c6460e85c498571b9c7154c21811e2e422e2c5c518172b1c4cc45c58b8a2c664a789988b8b2c6460583ab0e3e1712605c71d1633185c00c844b13322b241b594ab0d7a2c62243c36b086a54a481c931f090d2ffe6498bed8e3e31c25c8c11b0b7525061b883691ede03ea43cc69512811a4634888788a6b1a4c29a46398fb618e2254c7750951120e2c88482971f1a4c6cd40718b9a01c25c5c64124d526f621a89bc96f30064be94b618c8a082a5a1c43d16852ce608797b6925f1254a0347a394ca1e8a448c92f11212cd67ce806495c704545714b31842204b46f54b258c7e45c488094250ece2ce258ec7712cc91b4608b93870da200846f54adb8e3e36a237bc6f728322b6a588c2130cd52c36175917929e12c2e39e917a8b8b181c6c6437b85d640642e28c77004200945098b0b0eee0dec9ba4b0b85b64d7429d4b098e461c746204b03993635bc38f86031b192b1e3bf8b6095370bac49d8aef158e16448a14a918e464822547c3312c8d29f61a8848a94d70e3c7da4a65813e028c3194a4399c217e46714a3991263da2512c3a71aa5272e1e182d0936f04148ea451180b214424bfc28f128125a69ce871f0e2a365a482c17903792206324816b04211b4632284370da121e61c38dcc90d759a4c3c83d48fcb19149b890328f870f9c3b7877708ae30c44c246f78fb6115c6f98dbd20591b760a488792de51b1e61396f317211af6439945906f2328a347c13f270517963ed83ff011e54bc68b87b513e517560e28c868ba710bc17586c68ba30cbc237886a8b8b406402e86848a5b08b407d45118bca1b2407382fc89c736440538c2882d305a461644c18e46306221dc0e52be110e62868152885b0ba4363442794da15b21fdc9491442286c1fd8603171d0fee4a48a211436180c61243f98d7a5cc2131c2630ef50fde536851084c7098c1f843e382c6574a1d3c0e52b950e8e34686dc873f02dc2ae836d0e1d0dee88381de86db1d143a180fa867f016c66d42f78f2e28e43e486d30466493a171c7d508b25b6a13cc71f0e3a3482079c0f3220109d617d81c284e314c431e97570c661dd43dd944e83b3476c662416f8e461c74675416d847e22020b4c7251ae1058e0b186090bfa2c220b1cb0b0c0230aa0adce1d17ce08fc6a4415797be2f342fb8bd681e71884aa240298b5e1cca00cc02905c60064014879701e60dfc2168a430f020fe453285d3273209e487b95af006e1a3c3e18cd305ed0066014879701e60dfc2168a430f0207640ad87e502d2055c00c8d2f04e2319c61f41578f0203cc014879706fe0764521815b0fca1dec0ab816d085a26dc2ea84a702c64e5c9eb8d590dea539c2874163987e03cc1bf80290f022c743e190f682b700a40ad816301e62c34575415b82c6562c0b1802902b61a3439e944f1841056e0ec80290f2e03cc1bf81630f02056c68490e90ef61a34575415b82c61e0401480f3148610b41bf81d902de056c6a2827118ce109c179958a83b303cc0ec827502c656bc0148c072b150c4e325928e81e700a407982e387f61bca079c02901e62c0c0b182e3087209e41fa8aeb1b0e517a171c1632b160fdc01440f380521e5c0b18b030f0203cc271837d052e0c4a079c2e302c603cc1b64313ad0e1a34ac542fb8fa61cf4bf3818322f60b94260427b84f6266a171c163073e1f4c189894885131e5c34681832792517a014c969005106e617584268053058c5758029074606e44e58275017e1a120dcc02906fe0e8c0dc89cb04ea2994342937503b202f465641b98f020e8c014842d1a4e0dfc89d92c703720b8c14482eb144a109a171ca4303b2444ca4f85cf14d50a263c0842d258e0dfc0b7833f05120bcc298842680530b8c1bd843b07461e04014910d280500a60b1958b06f610ec1d187811a4e00a417d83e3074d00a6325843b268a09d405f802912d90e9e07983a306f610ec3c08d2702c60bec1fc85d085c7058c1d1837b151e05b417185f10876444c54d8a7c87371e6483a437b96060e8c3c089cb0872349c07983a3202610e413a84e302c6) (q (ReplayFast.packedGroup 6 0x4b4b5889cf22c1112e09595fa8867084418c87110e1a1644b4843bb933207643ea836b074a0edc39197070f3a409c1dd43b7876e10461b5894d16ea2cf403992a71ff10ede5ba940d00e6198c3328941167a4a9c36887e4874b10dc9b04321a2122ec4b78428b8c322a32144d1e52962082a13ac36d1e89076600c81d884cf12bc35241d983b2054c22586e704ce1b8c56781c3074a09d4144828b064210bc17585bf016e2e3c7098265171a0e340dc83050d3237742e38af886430a2c14483a50896070c0ec826702a61b9c56786df188a1cf4bf290f5295e0bcc13f8321185e17e43008c27161e0e7e32388251aa90c861bb87892b0e21c443d9503076e11040be8b0b079242dc0478c348517112c0e181d904ce1b9c64b85bf0cb90a2622581c303b2099c37393db0e4a16fc5fe427585164e3c30b426784ce0a243c481d902a61b9c36f83a50896070c19097e51ada43d4169827504fe0e7c20890b3282e5b92208ccff0bfa342a1cfcd370bfa34fa190c6e30dce1e744ba8be91a2a0c8470981c5227a04fc0a483050a4d0c86145938f0d790a260ec86e70dbe112c0e193db1ada09d44c8426783b21b9c36f844b03860e945cd8c4f0f12325c62e8c55051243d4442827f0f49076638e83a50896070c133843303b23b0413280b70f121e7c48e915328b604fc3928b6b0d8d099e38e81d90f121e7c48e888304ce10cca2d8ec106ee112c19088b5073e2d5c2088d04873f34ec2e48d36864307643c4879f123a10cc760945b04ce112c1d281c3051618f4441826502920ddc3c4869b1222170c9b997572d9619a433381bf10ba0c845ab85fd19fd0c866028cdf1a5a46649ab885505a60e7c1904267886607643c4844b03861bec3cf87251d82247413388830f121c745a38ba92166110cc0787ed021a46e2219c1d90f12112c3cf8923074a070c21992550e3a1c945018c5d17ee0bac05b8b8f08c6323423a838d1719118e38e872517ee10bc50186430fa62c342318f9302a510ce22581d903860e9492a87890f3e2474441871d0513317462a84330baa48520ecd24d0512076205bc42f05d61a1405e80b7171e02745348a991872270c1b6852b0e1d0a262258725119e070c38e8bfd085e16fc66c9571123a454c465865f197228fc4c841d9a49a1c7422581c3074a266c66493a119462e940e2828908961e7c439891d123605248a9888311ba47b4b788b0903b2267a4cdc28b132333342fe8cc4919f1c745d248798d0a2c0c05e8a688c330bcc54c444b88960e0c36f83a50c3210d40a98cbd0faa4b9435e873d0d1a513c17b46bd8dc61b9c6e54619874a112c3ea85c50c2e1dfc3238a3d0c310bde39e868d05ed186636f83831ada311230bc6e7216d171665e81528897006438b844b0efe21e446783a4889721e44c8844b0b8a1c749e845c5ada21e242e29458889710d43ea899b0c2e1c74225878927a9112e21a87d50e3a1e7c35e891d089647bc8a9888323a209941b589e10c320c7a30bc71d0c2e1af44a7844a93371144586499193221c749d94991874a1c7465e8c6890f321e443a8725074a1c745fe88918f1233f243cca1b074a1c9465e8c0e90eb1c7432ec72517ed17164a78b008903228492d42db8a620b6c49d8775112110462e48cfe874b00642088723074a1b9c57144118e4603cc3ce83a507061b9c2088db302a629ec6c78641268e120417d827c8903095cbf24411874a1c8c3739287158e253c6c7860707550e9658c80f304ca3b041d2428986f24dea079c147051203cc6d085fd1b2903ce00c80f3028e0a243cc818b177a2f742408a3f133236546ce842f0f0e1724674879f038a104448e40f38512051c0798d2118e2070c6578d950bf236342e286df0f3a487c4cd91108b8b28fc3c487d30f3e516c48e813f110653349c1877513221c444cc8dad05a610bc859923c83830e2c43c4147803207040a38ac9051226641bd8b14828f0a2438f81470382062c58c8be50b8a1e1c3cf891d22a623749de8d11221204fc64d91db27060f4a30cc441253517161448dfa8383051c0e0865d15910706144871f028e34440c58289038228fc3cc86171bf612043cf8b451c1e24742e4841191ba1864327841083830a249de414780322efc07981c30e4e07042e28b4f05124bcc43a8c0b183a051c2fe8c9a983b32fc2fe8cca981732042fe8c8a828f343c0cc81471bd921d668385fd19f517160e080f3177e070c38f8b4f051219043ce899910ea2c6466a923f1bf618042e283ab0112487c4f98b451b3e3db489e487585124ec4605879f123a220c66a8b19247e2d5c35e41c185121c7c9de416d870a2c0a0a3c40f028e08fc1bb8789088605b4a0783b310ea0704b4a824f285a2082605c28917c92efe079828924612c4e3e98b128a2314441b24b139b7a1e641b687c7200a198c589428980320a224eec7990e7a277414b86f507450a26144871d0e462b8e61985fd1b310a265648ae3169e0a2438e8b190316185c3cf891d1236454c0b78b09961244225a7c37b13312c268e8813f0d3640a43f14ae380322c24564872305122d3c32ec38513321a1480c937526b252ac57180210456077cbe4935d0cba14dc6724b4f83161c745df8b191b1e33ac30b814922ad2c0e9ac91512955197e0a483990d4655b2240c77f0b9612045a744878dea) (ReplayFast.packedGroup 6 0x46c07280e129b2468c1e88af52406096c8798d610c5226ca580c02720352be68348f89124a069c932901a95e33a3c3db4abb8efa1f447fe493f841e0b4caa841d783ae24fa35ec43d064e0c7c05c86bc9547135472d89c69537170c31a959a951b28146a99388950b548464f4477843223ca187c5c7029249c20fbc30f03ee20ec41e9125113a11dc1cc424b820e092a1ddd0d3036e0c7686985030abe39740b084ca850f014433d93ff063a4bb42af85af050e60341dd4a7b8c565ce214dc589053504f63ba8777027926be4128c948e631e740c5818f080d13b604c92cc888f135c22382c305520ad46c19083212e5be485444479f1e1aa43588f8d05563e2212ec7310a4103c63a785a081d7115c3ed83e7147a48b4075844701e2006404f802f0142007c04e80a3159e1c4413e825d055613b4b5389ae81d70f9c00c8075014200b405180eb03225b0c38846598cb22fe251ec42b14611cde19e85830e6e3f3a2b4c11d0ad1288e0b583f09197288c94a4477861a11da32fc8cb22a6197a4b2c9651ac9288e2e78775208213242ea41579652055a50dc06d013615e48d849f9865a51aa4f0c18f03850f8e39283e293af095c00c827c8c3310bc3ea84510c322c324e7c3ff2735270e0b08b212651267e2d7936e9337214cb1d94b69323016c9ff867a89bb154486e84dc92ff039c072846a928f1aec9f448538ae2151488247a3807e4cf220dc41b2769155e40f88ad0bea15fca71948a898f010c03d9813020e41aa262c5570f6d067e7fb84c5033e06a47bc44c59fee3dc47b943a38e7a0e8a226cfb50a750fae226817114f236121ecc64710a501d61f387a300e90e268dd839880eb054c1f583bd02a6131c04383e70f325cf422b8075098a1ed499f8947071204ac1ec49478efe021c4eb828f10aa178a263c15307d60ef41f3879908ae279c435973d0f6a131403a8df321f20fac1d6894706e22ab4155822d04620d4c1ec8389267e131c2f395ad12fe062c81a90731f1a418c9888fec92ff43e44a448558ee221524bac71d19e5251e1f39014928300cc9df4911a11e15fc84a42d985b22bc2467c66b0f8d22d63be87d121951966614814917250e1e3bc8387071219642f1848d02e122360e28c8891031134889487b9be619ac4f347a5870e1e9242ec305196a11f242ac7750ef25a1a429c071150a13240b585e8904b327c3708c988b8b1e642e247ed8c6a19aa0dcc42f03711f0e1c2846126b11e96137927c8a13191c2848d8a8f475cf43d987db08ae37cc6de8fe90f8603ea22fc45f171103c622b8df31b7a2ab4078470f80be09f2368c0e90b6238d2363c38512fd1af617482f6886719041db442d8c92058421e95ab2d4a4d9c263877507e210cc21646998172220230bc03d2e9d171623094ee898b00cc1c3828f2d1d12366ad8aa288fb457c8a58304876f0fc46aa4365a3fa47d2190d15311060c820b1c163031e070c0ec83b706ca12321dbc15303b211f41db81628177192c05d84c488fb308c0b181d908fa12340b0904116422cba246c16308fa16bc511447d82c61f4c5dc436588fa01c421e80191f92430c1b28159150a2e34174896c88fb581c4fc444f84fa095c94143b789860c142058203147d058e00c81630dce0f240ec801902c6113c0a94163876e07640c78163087a4bbc0e1847d02a601c432584c322be0c1423a816b12da0ba41f8447d876e123223ac26f04ee22345c64463a3be436a0b1c163076f07641db846302c2581c5a1446388c61e24659446383b21e7c48e91530e3a4ecc81893d4876f076450d960702a509c6325843104e2560423a427183ae09c20c7c019031d0bde31f81d50f450b8e2d8915a831f07640c78463076d063e2e2818f02a611f40ec8383159e1b7cb838c2b0faa1e5c17182f721ea2bfc59282a1137917160ec847d0faa0e9223ec463250e063a231c5c508fa063c1c18acf03b2118c0a980bf2a52185c2619667218614bc58f4617817e54a432584372d65118e23e818f03b210dc32583830faa54c486297070dc61b9c56784630f921cf4bf98e1f0bee378223ec1d9031e0e0c32e81d9031e0e0c567970707fe11f2294c6670a511496295858b2f1d11f632584370faa55dc3db8489091e4314863834308b6118c23e869900660544292852b157511f63ea90c5224209d44a343bb8c2e02421b2c16b2c31063e0c7970703b1063e0ec83bb0c9610dc3ea818f22025094a98876d08fa0d9432ec64b284a10dc3ea953122021db423e90c5219a02fc861979d025a1a6432e848a8d3337aca2787c526e511f63ea84512c7256ec42987c886cb10dc32587d5017e430cbce812d06ca0e961b583a4831f063c0ec83bb0d32116c4a0856f06e211f422894dd0faa192c21b846d03ce1edc86295311e663b2c13a84bd05560b0c15b8f0b1df239247718099066601048c88e9b0d7a066403c821527523ac235ed2671c091a663ea81d9074a07641dd818f08a253743ea90c5187e118e228845b08c602d413a907e88c7192c21b84632941063e0ec818f07751976a9887cb0f9208b41a2840322c218ac2b4418f886e1f5424584890c9611b40f395db05820ffc15f87b72a623b647788e5700825e540c78ea68c332a6c9924365ad6605dc01183648c2f046c8ad45d5a95e1c34179803888eb14c4b254463af3a))) (q (ReplayFast.packedGroup 6 0x46b445d87ff0e0a424424b85492e2e1bf428f85f52096184c817841d03c91c16054909301fa039c383870528da41ec12b93550cb60bfc20e8b2f015d1c162a18551261e127484646b98152424c07e8ef90b3e61842a18549212e1ae484844dd8152424c2ba80fd04ba230c2a9859e84bb00f48e2931c81b301b405490930aea03f484c80d9210e04648348f8909ba424424b85490b3e4bfc46188c1161622ec12e44dda132036484381191f1241a403680a92126039438284dd1256230c8e292cf03322c0449244dd81b2421c834821b02323e2405490930aea03f4074872f09ba423458588c311d2167c32b85430c26402a585c0e5235a47148ca92cf205e0664580c1a716011c167c4803d20d202540549093019a1fc498e40d9812a01b4054909306621d4c59c906880cb0034847806d212a02a48498115210e41a403290910136036484c83310ea62ce206cd09102263e240549093212a1c1406c908c8e0b15d4021964481b3424424b906904360454843806d0152424c2ba80fd01b242146ba91ad0bd6136a06cc05d212241a408a908702263e24054909301b21c144e0c31913ad1c167c4987520f5036624b809b043601b405490930aea03f407480e501ce3be43f887f70ff622b41518b87108e232490684db2116169435385f506b21d2c81782490f821c140cc801c80cb41a410d8115210e01b405490930aea03f403287f10ff6471445688c91aea03642cf937d210a12442a1930f21310196834821b022a421c03680a9212615d407e8ef900ca167cc30937d0a86425c84c86b9210a35d44e091ad01b11ae698794d30d723ed24e0d0690226618c7c440d98152424c08a908726fa42642ba80fd0b3e150c4e090690436044c7c480e901ca3be426d89090bea1a9c81794d3210a45dc47586570c265a4429d877b006a1e640cb4065a0d2044c7c4806d0152424c2ba80fd117e0194585920103322494b4c904a80cb045484380e91df20cbc198832b21164264842870700ca14f43e08fb480cb044c7c480a9161e424a006c0a9212642542ba800d00ca424425180d91fbe044c08a8f89210e0cc41958b0921324214461930f238a2c3e2ae8b0e81b342540068065212202a4849857501b2200440391c511922c2484381191649036684a800d00ca424425180e101b23e2408c908720d20cc41959099210a4c3c3838543222e51b4a3c863d20f6406cbe1825724c50366032909101b202a4849857501fa2c7c3f887fb11ca23242cf854321b2184c32b4b2f83d6412a58fcb1f20d1019605490930aea26cc46188c1238a22ec3ff8065210e045408c8fdf164b41a47c48b1f807a4c72032c0a921260cbc195908b210a2c7c7ef8065211a436c5928f8880cb52dc94b86130c2a079c032904a964b03a424d84f909d52c7e0898f8920d263a49558199124a3e9480d4b0f856242324d9c0a9212603f42cf85490a8a3f7c8468115210e0cc44d9400d8152424c84a8575001a3f7c08981151f12421c587937d30c22c2484c909721220f34429908c961f3e2483480a9212603f40d68b0b80ce230c45f91c5019a000c03d4b098152424c9be98612132531484b400d801a41a24d9d86121320f3484b400d812a02a484990950aea039c4d988a1019a019c000800d1f1204648438b09212215244db852105fe0c2c18186fb20f64d548424b0980ce3e2404690f0936702a484980fd0fe222fc2cf85510a92423484890f109f23e2401e92fc899f01a4817425ba03608d659490908237127426740a9822e046c7ef8f8904b64b3c11a909920d202a410d8219161104763e2908a81531fdc42387f30ffe1fc4415825b02363e2483481171fbe047484380fd01ce02a480d81ef29064cd41218fa720f60bfc237908527c6095c8458409274a072482540a98fe61ffc3f888ad04b608d484c811b1f12045c7ef803d20d2047484380fd01ca2c2c4d9908f163e150c0a98b250a0242348529095165202a49248fa705fe2c3a594c1e703d6412c096949a964b1fcc3ff91c51f12019c28792f921a21c1c8428d751f4e24440f5862b20952c86a7f904a963f241ca3682ff06062c3e83d8f99210926ce11a90990236047425189b3023604749584b0b823604748488b0b211e4ac40a94b0b8fe222b411a909902363e2403381171fbe0254834811d210e15e4b8b8b870bd62c2684587c521292bd63389094936740dc167425b82363e240d69068846b0474843833102363e2403381171fbe00f404a906901fa4c743f88235212a160c10d88f2846b03f408e811b022e3f7c834825b211a3e2401e931d046a1fcc3ff90871366412c0f58fa701521c0484282ff2036017c4eb49b38fe61ffc3f8825b211a0474843833102363e2403381171fbe00f404a906901fa26cc5c388f32116085c817813315ea1534848862b2e1e07940f38fa7083a421257ac0ad01560c0c0f393eb210926ce07280e701c216042be908f21223ec431585ab074d08d63fc886d0fe61ffc8e2908706623e24033907b290651b4924830b203615340f381eb06ba42448258235025a400ca7f85832129096e08e90870662046c7c48067022e3f7c01e809520d203f477c9789211e160498e87f10fe61fe45c388f30ffe21b4845821b042a085c84a904b205e096c83d9249061651f212dc11b04b606f4b4c425b8266) (q (ReplayFast.packedGroup 6 0x45484380d9074e19b49be8249023a426206cc2471fbe41a40ef904b03d2406c02c8003025e001c846801d050206cc0548f89098e1fc445080d92126038430994b72122128c541938d2e15077e003908d015200741408f89098e1fc445080d90006424c072813903be53fc11b4247800e4234054801d05023e2426387f1114203648348003212603940f584dd2096424409c81df00ab184ca5b401d81b2001c834800301ca044c7ef801d03d607bc825901b02724c5c0ef8053271a05e200ec007211a02a484981131fbe154408c9087252e201c464917321321f14054909302263f7c003908d252e200c4238119210e0364001906910621ddc3b980fd01ca3be4845848500aa11bc0458bad04860074435902f02fe2e7a06cc007211a000c83488310152424c07e81e701b2046408990871fbe154494b8803100e211c464917321321f14845846f0cea091a06cc0d92096079c003908d000641a441880a9212603f47c48281098e010c96e87f10fee01e47ef882b108e045412290870cda11bc1d3908b0c26468c0e5811b825240ba06cc1e7000e4234001906910621ddc3b987790152424c07e80e71df203647c4828100ce131c96e91c51fbe04540d980b3016a421c9f28fb1210a42442b88d7481b3079c003908d000641a441887770ee602a484980fd01ca3be408c8113210e3f7c0248551252e046c4018805100e211c43688c922e642643e2908b08de0cbc123824306c206642cd801d099e464a02ad08720d2422c2428baa800f03647c481131fbe0464843800320d220c4054909301fa039433a805503ce07ac26e904b2122046ca1d8571136e102420f8001000e525c8424055890203647c481131fbe000c83488310152424c94888491192096402a849b093a423c848854923b909660549093090241a400188312522210c3ff867501b23e240898fdf0232421c07e92b3015609642a4849d212120c610c8217211618a68d1902e80ab044c7ef80030ee61de40708ef9008e011483d901b025e0152240d06900061ddc3b980e51df206640d1801d205d036683480a9212603a4072807700ce0a04240902f042e19d4314908f093613ac27b80130fe21fdc3fd884711924944418909109ba03647ef44dd83de1372418c0a9212603f404d8571136623ca314c5ef1115120603b8003026a61e40de800301ca04d40cb837d2346422c83480e100c229e424081e72baa12fc0a94481843202a4b3a90928503000c3bb877301ca3be40cc801d1249096600180e701c20bfc185830320f6421412c806314d20bd211bc613046d046e00187770ee61de40738ef905fe0c0c08d4237a96e424211ac1a3205d046e9f29084802747dc7c4400d803205e2001c831211a12047c482351fbe41a40d680a9212619d408a908700ce003407e80e501c23be408d908f0ae60a0484c83310ea64df40098f07117e40bc001803f00822e1c47994d9203641ec845821502560f448259203112e18a411b428189023e2483481ad23ee02a484982351fbe12047c49069035a19d408a9087001a03f43fb88470f8a0a04845411b906242342408f89046a3f7c83481ad0152424c33a8115210e0034074849b09d613dc84b875b31d21fe43fd886d119224a49be811a906312047c482351fbe41a40d680a9212619d408a9087001a06cc26387f70ff6211c464937d10a642648488b0901b6248408ec46f023908d611a90688beb15c4848425b8152154c849423589023e2401e800d0152424c33a931d035a1fcc3fb87fb0ffe211c4648faf2096096c84682350a8615242fa42358152424c07e80e528f202ac2cf901b0ae208d212dc4811f1200f498e87fb11921fcc3ff80a9212619d400680e50aa24a5c429947904b51376594901a89030034054909301fa03940898fdf20d219d4418908d0aa213740f381ef03d6406c8258b290d9642443098571090252da26ec1131fbe02a48498831211a154426e908f20d219d408c908701fa4a5c40388c90b4e45cc3ad9099212e13fc4a3483189ba423c382c4f902a513760898fdf012a41a408c9087001a02a484980fd0e0a423426e85430a92424424e979714f6184c82581eb042a20c484e81cb20360484094902f035e61e2418c57300da19d441a88311056232406f8841121e0d6412344dd8152424c2b9906902263f7c00680e523ba230c46091ad11761ffca3c901b09ba002426d85ef161740bc0d7802689bb044c7ef906928f2406c07e80e5015613740f38b0183d6184c474c6cb20951c1683481131fbe02a484980fd0aa201248ee88c3118246b445387ff2e361fac63f80ab205e175c80d81e729811ae682585f5af32424226ec0fd01ca51e4055915904b506ce8348115210e044c7c480a92126423c2b9806d01fa03a40738043264e01ec35387f10ff6471445088c903661d4c84c87c50e96422c37d8219311245148428707212106ce054909320d20454843857300da03f4ae385a5212219b41e3904b012e08545c381b30237422c078c7c52131036608a82ce80cb15dc078400d8152424c84a866f212a003484780651fbe41a404a806d0152424c2ba80fd0436036459c80cd236222fc12e859f1f12150c2a4855102324244846908700ae1d6c84b85050235036606c80a9212615d426e8f890232421c197832b2116421435c88c31182) (ReplayFast.packedGroup 6 0x184908437d8bda13ac2c99094846b02bcc0987fb1192214c11a41df82a6077c84983a7079242349c6837f211e142c1be83cb8bde0e740d7902e86ff02bc27f8f8930261fec464835710a64244bb190d90d76150c84c857722090df61e4908d074e077c84985d7015e0df484784ff1f120dfcc09437d879242340ef90930bae02bc896837d11650f261d381df2126175c05780010986177425f850509ee3e2484783811fbe1b2483493670cea0e745b24381815e4b3c3fb87fb108e23241c085eb212a41a433a8faf23ba412c2a48a7b21210e060578380874f0e9c0ef9137074e077c57283a702c2425c0ef9093015e000426185dd0bbe12fc9a084f91fbe3e2408292cf0ff623241e497633186424484c854900c90f267c480af007a2b3c6aa8ef91fa624e484a85750cde1d5478343a7a12e077c84980af23e20d5c5b98b7b0dce0f221cec5eb0bde42548d5902e87034b3c1bfc7f706fb235c30583578cea41a2140c28130062e0a140c6e3080108d6878909083bf077c2db8281211a0d5c848849503be175c0578001046a059c0b086c91fbe01242a684b5114622ac45687fb259e3e2427e910b211e4b24817423585020d5c848938d211a077c2eb80af046a47c41be837f1fbe15345a585fd16a50dfe05781df06ae4244140938d0bae08d41be80011df24a342f088550b7a57d42c392cb205d0df6ae18b6284bb13f47c44235a12200048f8823509f609748474235815e000484b90f50b7a08d42c48587212a0d862f5908e86af077c188c00105e90a060ef800105020bd62c285bc8503077c0008fcb211e175c848825d84ba42542c485bc84bb125c057873b20d108de5cb860c83bf000411b908f0b0e25e477c908d260a1dc43bc83112d063e243b887790eea077c834423780e2150c2eb80af20d20974846938d09261cec11b90950b5219ac1098233045a08c41ea904b205e04a42f78185104220a445288d90966058c306425f835e434a12ec4c302a5096e7d5904a84b33af49674237a526423c4b285ef0bd640bc84a82312c3508d65b48e0116dd077e2d486470a86175c77c8043263a1fcc45287eb096a423c24a84fb2bfa42449a5955d0e0e5f92057c0af20d106ce0ba8171026217820c9c33f059905de6e88972800722ac00140af815e08d2097c551116102be05781a9203502be0cc812b30f23be40cc81ad1f1200040298091003204acbb38171015e423c84a812f21a62a7484990970cfe19cc2f58193288a062c6fa412f825606640d68f8900a600640b897670c923e940c9966d0bc102be32484f90bc22154afa40a9803205d200ec5490b3d001e00c817680071fec86d400181c20394001877320d200047ef81131f1200740f380070332069c57c901b06fa01641f5400780023f7c0898f8900ce04548438007212a41a410d80a9212619cc0978575000603f40728135210a02bc17f91f70ba21fc43fb87fb2116211c464841b049224ac8258359240104d6033821b0aea35d48e291f6815f00047ef81131f12019c08a9087000e4254834821b0152424c339857500061ddc3b9877901fa039c77c825f05ea4f9420c904b2116025c237917e803b00047ef8115210e044c7c48007212a41a410d80a9212615d407e80af108a211c8e29177210a00748f9807b20f600ec4e0401d800600047ef81131f12045484380a92126001c84a857520d2086c057884722ee421412f801d026a03940738199034e2be480d838506fa016417a80b302e102be0008fdf003a04548438113000e4254834821b0152424c339800301fa03947c2824508de066484583cb15f10006003909520d202a484986730aea03f404a825b0b3e230445f88c50ffe211c0d98f8501560004023803d019a41ec7c482b5210e0d5c05741b38366406c834812f01ca079c0f588e8836702a48498007212a41a4339857501fa01140f78237211a06ccb1080aa836704bc054909301d2150c2a4900b212104be30981df0366412c0978fdf048f07ac834412f800e000c3bc8613036618c431e87b5297e18dc82581df03ce038483481e9203604bc02c97d52e160e741bf8a83070214e428841b383be079c0549093000e42542ba800301ca04e497881dd2116107c1c28227210a06cc7ef8113022a3e24843906922ee19cc23788471242066457c41b38006077c0f392f1211604e407281dd083e42140039095044e02a4849857501fa06cc843811920d23e24033825d311106ce00181df03ce04e407281dd083e421404c92f121160cd40039095044e02a484980fd048e3e248348673036611bc0f78249203606640298676848f02a48498007212a15d401e98c683bf41a40549093000e42542ba800301fa19cc10d81df2116468c81782470caa23bc42481a30489091e00385ed212908de2a89621252d077e00390950152424c0d98f8508de421c08c97111f1106ce0039095043602a484986730aea21044728656823b01b484740d99092091200ec0a92126001c84a90690ce6044c07e902f124a219442291c50025001e00180a9212603f48348831000e423400e8f890502131c02187f10fe61fdc41587ff108e077c82580d9252e01e41228fdf0cda04541d390870c2611bc0e5908b025218a206cc007211a02a400e82811f12131c3fd88c90fee211c00190691062424c07e82471fbe)))) (q (q (ReplayFast.packedGroup 6 0x7ac848415f82be17bc847804903ce007433680af03be150c0e341df803a01240f3866d015e077c0e3c0ab038e200a0efc17d095e079c05785510a9a424c848988521b23e240dd938d122e1c84a67415f803a1d0402481e7015e077c459880302be4a5c055908f2126150c2a6909121b2184c0f5904b043a0b720f5c58703ce00047d8909520d2465c12e85ba83bf079c00e866d015e071e423886520d1057e24980490cda02bcb8d84df09b65c5c84986a701b61604848909920d24acc17f911b210e0c0ca699084803b02bc77c81df07d600740e3908d03d6057c0f383110a8615647ef804907923e2428384fd000e425c847902f092617bc23380ab10021ff48d688230aae4eac7d590952132412c0fd87bb0989119e00e831103d615647ef83d5820241a21e4d2cf01fe4b62188c01d062207aa0afc1eb003a00040af85590d91057e1f581df02be3e2404780a88507023c1de415f838e42341f5801d050613ec8478fdf015e4b3c3f888ad214a42543f987ff00ee07ac2c281df00020f2483d85bd0a86241ca3682ff1a56421c533815f04620064aef81748793007405781eb0b0a077c000805f003205e42de803307910a0e7ef801d03d6161400082830066008471880190b7a02bc1e4c54323d6241a141c1df1c62096e00c8e2483d7071c84681df04b6001c7c4804305ea07ac7ef800103be096c0038f89038e423484884950fe21fdc4508847050608c4114909520d2412cb8886fd03ce150c36442838fe207ac7ef81df04b60e9c1419097159e000400e81df04b6001c0e383eb0a1e161c07d832903d63f7c9468f8900ce42448468ef903ce080c0fc90690f6e412c0839197042a4d2484a87bb21310e9e09580192e1507ae1419097159e077c12d8007038e0fac2878f89211a424424a801d015e4b6c96780ff0a9a1fc4483944111420bfc350907b00be275c834908503d60c0c063904b210e4264114834512250a0e0ef825b000e3e240e3908d2122125400e83eb015e13ec847857905063f7c967854d04b21fc42f588a1212a147c2c4823129390a0e84883eb003a13ec8478579038e423400081df04b6001c7c4804300ce026c04e828303ce07e4834904b020e4c748cb82150fe24254479858904620d5e19480fa850701640ef825b0256003212dd091038e423400e83eb205e096c27d8507211e3e242f780432e2e22dc3fd828284b742440e3908d212e096c02c805300be3f7c7c4907b0d4250fa12dd02f003a0fac12d85ef211e13f40ef81bb122a0ef212dd02f2122071c846801d07d602bc12d84fd211e5c5c45788b30ffe43ec7d5904b06ae079c0fc90691fbe0124080947686af02bc1f5801d09fa423cb8b88b321f63eac82581c7211a41a410b917d030a0eb400283570a86153498f8fde86af5c5c45988d7115e22940e3908d092a02bc90d84b70c260764365860f045a2bd212dd02f2122071c84681df015e3e24021825b05ea1fc440f8fab209606ec65642f59f120a0e057807e84b7071c8468043015e079c96d8fdf03f241a48258a152639071e00e83eb015e140c27a8f89211e071c81785ef0506424412c97171fbe22cc72e90fb03f2096a141cf89211e40bc2f783d50621071e00e8001038e155417a41c780020fac00e906909ea423c2818f89015e42440e3822906ae079c0fc82831fbe425496785890fe219ac4508613243a45621abd31b0b8a4ea20e3d09103be0fac00e850120d204ac27a908f0a063e2403080af2096071c72e81731fbe09640f585eb02ae42548988938838f00041f5801d0a02425c567906909ea423c84885031f12079c0e38283212a162411880fb127219ac233863f2cda18d2141c5eb07925c420e3c3eb003a077c28083bd0be65d4a00ed09306ae0fac288801c80ab22b440f84db002e061200ed09320d2043c0e3909500aa423403080af1f120a0c2858fdf074e4b3c25981bb0ff608c44648b29212215c400e450b821e02bc00086c909bb150c2ae90910ae24aa2141cf89212641a40e3909500aa42340f384b305063f7a259c10f015e00f496787f30fee1ffc42380ab27963ebc2a186b88507079c7c4909303f2412c10a9674838f424c0ef81c703ce0a0c81780071f1241a410d96748507071c0f39093015e08942f684b31f120a0c40f818520d2001439644b3838e079c8498055211a0fac05784f9211e12cc8344283815e0a0a267c4f7212d0a0e0858282838f0fac0ef81c7127a02a21d3c1df015e32b45978afc838f015484681df02560e9a02ad09303be02bc02a90950cde15d483481c7205e001c7c49813232e1fec0f388c9090244120e3c5750cde17b40e3810f015e23ac47788c51092167c267886480ab41a4257909307d6077c0578ef90cea13748178231000e3e2428585133026440c3f887f70c26228495c8847133647c402a90911512412c25197630c4e3ebc35f8fdf00b229e2003c12b00a606bc00344dd87d613747c48511811e077c8f883bc89bb05f48498675021e077c0578077302606ec3fb884710ca079c05444cf83ce120202ac593078e08b484880550cd5131e7c480af244512fe87e912c8967043c339855710822192240c0010a86154420fc6c91fbd1066351907a880319c49e9931c87d7077c4d243d5815e157c2aa8fdf04b242421e4d18d2e2d0e9e00c95d486ff) (q (ReplayFast.packedGroup 6 0x15e400080050d923f7c02a908d0a9a0124249801d0cda02bc2f792bb243622bc4598613114a43ec46b80a9096e3eac307904b03b204b4365818d03c5024600080050d923f7c26b801d0cda02bc094902f0bde0244488906902f65f8c825417ba29a3eba094c055211a001405794c11f124b3c3f888ad214a4254b8781de8123001402a908d003a19b405785ef257622cc87d88d71f56183c82580f3025a096a030c055211a001400e866d0ae6120408280130b3e3e244618007235a5c6c8174055800a007433680af00020244847806d00aa424c72e8fdf012a0184848857902523e2496780ff04b21fc43fb85eb0bde0e744239095205e1624118906912723ebc825809f02f603ec22e832908ee422a094c091211e0154849850304be046e81785ef12c9018600080552126046c7c4849d0aaa001472e8fdf0122423c03080af259e1fdc42388d70252175c2694129800a007433680af2f16182c81785eb0256071c84a411b8a063e8202ac091211e001405780010ae6046c10e88c3117e4714094909104ba3f7c9678f89000e40bc83485ef042e015212ec55d0d910876048908f023608742b98061003a19b412e8f890216510c2cf425d8122423c08d821d000a02a483491dd0a86023c266421d800a07ae00c92408253001400e866d015e46b48e2971707963e2496790690a163f7a08dc0050002046c01a849d00e242449a08fdf0a92091c0948f888237175c84781291f12042c08d810b0ae6007433681eb0b3e3f7c2a183808253175c84785730b32007433680af0796259430585050986234446a9097115a230cc30971709c2421c8488d830d82597493f409180c2000424d81291f1213e404881af205e0df44b2412982525e248494129843a3f7c01e80770252126c030801d0cda02bc96787fb1192091c2a185492122028c2c6889321b255ac12e8f07062242643a7909709ee4a2a188c599093619b400083cd212e6184843834501f618e49698b8d0599097600085750aee425484c86610e7e13ca123c0af259e1fec46487f7108e03fc002801d0cda167c2ba8571212a42440e3d4ff038e412a10ec005015e397484987051f12042c1b281ea8253126c0308005003a19b40578001006600b4090812b025a40bc825821d02523f7c3648e5d2126057c1be8185105223240f58f89012228d426841eb800a397484980010d920074336810b02b9057e05784f91f12042c26e4129825640bc096904b09360074336812909f213dc27a8f89212e424c123825c825304ac817812d20960874090801d0cda02bc1be8185104621140e3411b898e230a009c005003a19b40578481302647f48824005800a358c00e4005802642340028fdf20d207e48258215003a079c33680af02363e2402181072541046e0028fdf03f2412c101805903ce0074000811b0b0e13f404881af205e16ec094866d1df21564848867b212a18542f6857b11cd046e0028fdf03f2412c101801d0c8a3be4847811b0ab216bc848867b212a18cc2f589588237004c846849300da00147ef906903f2412c10a8097040601640f3801d015e000477c80c502be0c6c9f6867b20f6421484a804f04a2429439d88af0bae1f84003811a82bf19b40578ef9210e04341228845235a42940f54013800a3f7c83481f9209608540f3801d0002004c2af837f02be0c747c4415f8cda02bc0838245108a211c8e2815f23e641ea0afd2130abe3be4bfa83191322421c842891122ed004e0028fdf20d207e4825821503ce007433680af2126043c1228845238a004c849815f211e15cc834801d0cda02bc0f3810f0cfe0b7481781af2355057e0028fdf00b20004188815f1f110c460028fdf20d207e48258215003a19b405781e72126043c951415d8a8615742fa859e800b00740f3866d02ba42340028f8920d20c4484980ff015e4b3c25987f7212a211ca0543118622412c83480051f12007404f80ff03ce19b40578001259e1fcc3fb87ff108e0914b888219212a422c2c4847f0f1a42147d3908686ff13d49f34311a0d200147c4801d0cda02bc7d78845238a4b3a12ec21d007a03fc05783c9259e150c2a487f10ff6424441588c92f42184c805927f0ade42643a785a4800b41a40029093003a057484683d50002029432281e70cda02bc33f86870f5e0834116825d211e15cc58582dd842e21942f7805510810976030815f89f20dfc0b08090800b0574846850321a60584002837f211d00160ae908d04be40bc0f380af003a19b41ea850320d2219442187ff108a208c420821700d2434c0b080010e8202542f78185000a4acc05582ff0a86133424e90910b7615e407c858b11e60dcc84c8331210d05761ea84af003a191477c815f205e05740ef8f89000e06bc8d088550bc1077e825801d0cda02bc96787f7108e071e7d7906882bb057c81781e7003a3be40fd906902ba423c24981c70aa2424c0ef8f89232e07ae33d909483bf06bcb4c41c7809202bc1e488b11f12175c003415da0d2027c0af902f025601240f3801d0cda02bc0008ef9038e150c0558803108e091410d8219212a422c2c993a91f4a468c1e8845d02ba57f42539001157d071e834809f0092079c00e866d015e00040e380ab0ffa200c4508847048a036c10d8219212a422c2c98fb108fe203c84887d93179071e2a8854d2126) (ReplayFast.packedGroup 6 0x16ea0c9c5591d5e13ec27e8f890212064c8434055a122028c002901b1f1200fc03380af000206bc849866f0aea01ec78387f10fee1fec456881f1172235c46490bd0b3e40bc2a181e300aa4234852908f2ad6436411a97630df6184c28986a70d76077c84c80fb06525d620f1c8e5115a15d43379091015e16342c8908f213217ac3a793bb0d5e27ec307872f0f3e194c24c9201225101560d790930cde3e242ba80af000a406c01f807b0ff623242cf85432016184c9c184cb1f12424c002901b015e00fc03d87f1103e42f481781df0ff62324472866f0aea015484785eb0ca5015602a84ce83bf001480d822903bd06be7c480010b0a06bc2de8005203600fc05785430ab23f7c1e481ef20d106be0d785af02a506be336800520363e2401f80af00f61fc43fb88ad103e239446b90bd205e06bc84685d9214a184484790d909465e14309909703164ea40efd04b0393216483441af8cda3e2486886130c9e028c002901b007e02bc00082d71f42425c27a908f122217ac75c86552132089c8f1908a831b005c0c68f890a06054a0c6c0052036011405783c90e4e245a00bd093000a406c02280af002e06347c44017802e1c140d741c7893a521486c41afa126154c849908f020a001480d80450156201c464812fa3ba41a200bd093211a02bc002901b252e200440c81050bb24a1400b812e831b154c1e44187aa7660bc0f2417d800a4aac80d4131800a406c0f48125015e04c49428f8900ae42320bdc001167e1614002901b105e07240bd908714ce0d0c206417b800a406c0928215105e072c30980af021a091433685850ce219ac84a4173815e0d141a890870236422a02bc49d00ae140ca434131800a406c10a88612126041c380908d21a2184c42c4129842a001480d8125205e04a47c48107253a1c04417908d0396184c8684129800a06dc817901b024a02bc869908d250a205440f9427310a423a08dc10d246502a6002901b024a15fc05785eb11ce184c868908d00934294af79284801b003424d804909f202a2024c049001902a6903883309d5012624d804909d6164c33f4049a1263e240858005203600fc33680af000213dc03d90970fee1fec56788471192012402a856f0aee03ec85a909880ab2b3c00085a530c21d3c843823d21310126336867f003b001480d80af046208b48179069209607a44324013b02647f4429400d800a406c846909300020034817812320d219fc10b872b03de07a47ef904b045a4c84a48400d9ac619fc834908d000a406c2ec800d037a004c5da84ff15c9004e1188005203600040f781e91fbe412c02880c326425c3c2b2400d800a406c057969915f607a48254005800200740028055211a0124847800d205e04ac05490930902046ca608f89048e004c7ef85750ae2027402c95ad2e1642548488173094609cc49c411b8c825242054c049211e0154846801d1df202a409486410bc21dc43bc9683023504a6006902f00aa423400294c102373e2403090688153012484785870152046c02484eb211d046e024908f00aa001400e84a5272207aa054c7f3114a01248478055211a001400e800109fa16bc27d8f890d92425c3d480431fbe02a424884a309ce42442a68db3096d02a6024908f09f6425c56784fd001a40bc0958ef901521de43b98897059902a6024908f09fa3e240008005003a16bc3648fdf01fe13ec84b8acf00ce1fdc42391c50fe2161c006902f0cda02bc8348faf209654ec98d8f9f0652046c84a80a9054618b4848411ba7524abc3cd83da81530034817801d1f3e0ca409582292f92001498d953b0002012484784fb20d213f47c485af0d923f7c07f809500ce4254340862f04361ebc97c91b105e2160c21087bd21310036024908f00aa4234002801d0cda02bc000800d006a04b482580a91f12010c08d909305ea1fc43fb881f108e3eac1be85af0d9241a47d78fde823702a47c4800d0092423c02a908d1df2004c2bb9301213102a6006801d00aa04c49c880050152046c0478049211e007433f8593006a13aa08dc0490123423c27e8152801b05f4024908f00aa001400e8ef9001a412c0488f8900a600640b881790c8217843b887792d0619fc2c9808f101902468348055211a001400e866d015e000403b806103761fdc4238faf1fbe027402c95ad0d9205cc9fe8170801b003484a82250bda05f4024908f00aa4234002801d0cda02bc834867f02363e240dd804300c210043f887f7103e211c46b81871242182c1d6846d0bae070c048817303c6262402f80f2823713f44b2400d82fa0154002801d263252f49c880910376014c006409182ea05cc02f90f680c3010c98e404980aa001400e866d015e01242eb86410bc204c4030902f0bde5e2c46888ad103e155cb8b8fab212a2c848484061803a012432080550bc204c49c685d7211a124c002866d015e0004a9d906920961cec84a9879035e3e24021810700f61fcc3fb88a5108e1fac7d78543083d012600280611fbe01241d3902e80930124002801d0c86015484680af0bde25942d790930aca12fc825812d29fe19fa030c049003a018484985af0236012400e8055014a190c094856a809301548468005015e00043648fdf012242442a68049205e53047c492db259e09643f885eb114242548ac906904622c02024c0912122))) (q (ReplayFast.packedGroup 6 0x4a7c27682e1275a005410a814a805742540069091000a406c05780012126005c08786751fbe0274407909900563e2401f8013263a3c1c84687f10ff61d4c02e91c91192421c0ae80c527da0cfc17f908520f6094494f402b802e3f7c8498675021e42540069091000a406c015908f009242342a281af00a901268498001212a005c7ef809d101e426408786750056423c0069091092e012484b850502a501562a28c7e80931d3c9d591ad1186243a015c001013a203c84c8233001a42442c9802b01f628141948343210a421c9be8753118e24bc476908d0e6a126c27c92b68057003400090eb046628143ec4017800a406c0f78016801b00140988fdf00aa0144024800d211a157427c81c6801b00340f3804909461634015904b00b642541108005203604940988fdf015e01342ec9285102a207441588ab11b2072c309853b222e150c2ac90930cde12ec308816313ba5d8a006c04902623f7c02a805100b64254015904b000a406c0578001018615642ae90412126423433785d900ae18443ce800d0272055a02bc0052036049405788d322ea04e4942404982623f7c02a805100b64254002901b0002423c2f580490186150c2ac855d212642348968eb518fd012602d9095211e17ac4888055000a406c015904b024a04c47ef80af03ce0124846855d00ae424c337896511ce1414309909724fe360c36b867f1bdd015602d90950056412c0988fdf0a2a00047c480550336042484990870b0a15640c9833f211e04740f382ed015104762f58005203602bc72e80f3211a176411b90a480b7001480d802b209604940988fdf023a15642ae9093211a016c7c4810b0272205a02dc11d02623f7c2ae908d0ab2424c2a180052036016c8478c7f114e230c097405b823a04c47ef805b017e001480d855d211a176402690410a8600ac8258125015e04a483d817b250a2ed440e84ff1156425c35084ba82f7001409c901a825304740988fdf00b602fc002901b0056412c8a482bd025204e60f490688253421c0988fdf023a156484990970eb6016c05f80052036157484685d920822f2a02dc005203604c47ef811d0aba42342ec804d0ab2424c82085430056412c09280af0002016c06081e7250a207440d88ab0fee12ecc098f8902520af434e9096825300140988fdf023a1574820908d0002406c015904b024a150c2ac909300b603040f380af250a01342ec881d1156106425d405b800a406c2ec804d015e0094028805b1f1241ecc0987f3114a45d463f84bb29d2423c1348b07181a1bdc957411d800a406c2c7802b209604c47ef811d004a014429d8f890c26072208ec11d211a04c47ef80010186079c8348005203600ac8258125015e4a1440c82150e56424c0bd8231025104769e081311fbe001402e849d0ab6178c269402b82623f7c0518001030e424c01590950b1e18ac11680fb065204740f394ff03c2008401a8139018603047cd93590a860bfc40783432132421c2bb8bae823b061c84981311fbe00ac84a858f0c56403c846800520361764026811d205e41a433a9342823b00ac84a822d0c56163c0988fdf01460014000970f0266079408e930d2d161174b1a411d82623f7c01590952e1e41a40ff862b03ca04cc2c7900f211a08b400080a301f6061c8498051023a150c0e88f9b05e20a2c4078d3483a3001480d85d9009a124425184b5211e06be45388c323b904760988fdf00a200ac84a862b03ca04cc2c7822d01460004b62853f01a30db452f402b830e424c0988fdf0a2a001480d80af0cde066c0159069043603440878245108a2104424882311aa232485e902f045204cc0e8908d0aba24ac0d7858d023a078a0d7c0a3000203ec0d7853c83a3043c33780af0436091442488c9108a235440c884101461454002901b0002216c495800b001e078c1ab80cc805704c47ef8515030e424c0cd80510cde15d40518005203602bc00081e7263e150c2ae908d009a17640e8859f118646b441188a711aa429485e84b509761844847902f092207642c6931b005629e41ed41d1830e424c087906883373e240858054830f04c47ef8515000215640c390950336079c98f8f8900aa041c834419b833618b400081311fbe061c84a855903aa074498f8e5d20d23e248cb908c83ab066c3128005270600040988fdf030e42542ac85850a2a406c59f81d5263e030ca6b8e5d2afa3e2402a8021211a03cc08481dd0bb22f34843842f27864fea0eac19b000204c47ef8187212a15642c280a30a2a0754834821b01a214f40d78f89020e01520d7c6fb06520144b62803905fe0b941269337210a0b7cb28817281a319c4002901b015e124424e84a3211a423c2ec85eb01a1066e00081311fbe061c84a85590b0a001480d80af201e436429d908d211e12449db9068830f1564051862b045a29ec2248035004a1a4c8b080c506da4d6a098c00520360004052804520d204040f781af002e4254098904b0c5608b48688b3f211a17640c3902f033619b41e341878c565c3c0c381e508624ca46984131a0d206bc84a8005203607bc00b8125042a04a4118817b1032216c098908d1086434441689ec82f721140bd41af8a2a07ac002901b008a02bc0008101043607bc33892b5002e09142a18057108a42348d690a5211e13f40d741eb9f1203fc02a41af8b1a) (q (ReplayFast.packedGroup 6 0x167c46188a72e1100ae028908f003a005c7ef800b212619cc10d80052036000427c8f89008a057c0154051803a005c7ef800b212619cc087821b001a42440578001092e014484685eb13f622cc8d688471186030c9484051801a424424b800b003a424c339810f0af615142cf88c300b646b44fd402b83ce4d0200ec153001a424404d802b211a002c2bd821b003a01247c480052036176424a80af09fa1cec847401d80564234005864f001a4244002901b00020ca402a80511f12015c02d908f0b0e4a4c2788031094a03ec00e90e70de61764114904b0c6e18546ab8dc880b717ac005405789fa0d82028c0550652002c028805b06c2001480d80010b0e13ec84b90bd159e40bc02b80fa80b700ac03b805a80af003484882292e56077a02ac0cf00aa015c7c4405ba11a002c002901b015e06f433885d91676420459b4057800a406c015908d009a002c057807b0fee235c33893b880ab0034848802b211a12540058005203602bc4b284fd276e423a028d0fb0fee05f2015c051000a406c005821b005619c4022849f1f1101467ef802b0319011601f931d238e4942015c0052036079c0f78e5d1fbd002e0069091212a002c2bc8571211e424c0159715211900ae84a800d2122002c2b890930afa4264002901b00563e2401f931d0fee211c3f988a50fe2472406d856f0002176424a84b50a86153428c85171fbe216404e904b045a354c07d81cd210a05cc84381e7275a55f483d402ba12a0034848800b0af2423c2b890930afa4264002901b09fa4c2c84685d9003a08c49569293128e439401a90e7212e357c0c58196803b001480d85d9001a4244057902f036e048c87f805b1fbd002e02290990056422c10c9095001a424404d8005203600040058f89007e041c98e80c70fe61fdc19783350ffe211c8438d5300aa00741168fdf0cea412c18a909303d21c04909908c8017011484c802b211642540069091000a406c0008057001601441978335210e354c15a822d046241ec82581b7024a07a403482c321a6425c84686a1092a216c25c88ab103901a6002901b212a011484c80010056422c02b800b00a20cd46a9822d209607a40928231205e086405790930cea1cac16e908d0152423a005d095001a4244002901b00d2002c036902f211e031484980a9211a17642a28090818b01b4847800520365c5427e9293211a439c2ec8a5a80af42542cb8005203602bc77c810f020204348498fdf210e02740e682c30462425c15a81b707760a1c83d90ff211a4fec35083050bb22d62028d095008a42642cb802b2116086400690910136001480d80011016204447987ff10da210402a8fdf013a014402b81e703d2030482582ff045a03ec1a2919d210d015e10c800d2122026c40587ff11e6210402a8fdf2362229c057918102364a44336908721262d541618503212e015c84640558432001480d80af03de005c99a811b04860bfc843846d22350116015908b0432425400690910136001480d80af0e520cf402a908d018a3f7c022810103de005c0639715211e01b424b91af2692111c420811b210d031e03380c6818b00ac845833d04320034848809b000a406c0628f8900ce00fc08380c7a2ce4c72062c055211a00ac845833d212a000477c80a9211e01b406290930b12484c72e855f0a0610f433d85b8818b08640069091013602bc000810f0cea5ecc8c088c90187079c0ae9340815313e498540558056422c19e8219001a424404d8005203602bc25785d900923e2402a8069001601b4817908f00b63f7c04885430a8a4c7c84995d709fa296a048c00d21221254002901b009a02bc25a88a31152228440d851f029a184c0f381e92a76412a02dc54d208501560069091013600ac8458219067a01247c4800520361764257909500aa043c080810d21263f7c84382c3212e015c45188ad2ef6423c27e82b50ac241ec2f4935280af00348488495000a406c2ec804d097212d43508543067e41ea02ac00d2122026c10c833d00923e2424a80052036176402680af2362202c9a48819114e46d442084b50a8615347ef8051263e5b140f382ff02364a14843801527da4a7c842404980ce041c8b38060805742540069091000a406c00082330056162450290850092423402685d9092a01547c481bd00ce041c03087f10fe6471445088a5096a15347ef809d101e42642768927042a085c309904b205e0794099845d25ad0156002901b009242342ec9095001a4244057800100aa4264875880f1fbe027c2a69043024a412a02ac00520360124846804d212a08cc000802b0b122814842800d21220cdc02a878d013e0274825820712de3f7c496854d236501560069091210a1bfc8468001210e015428382bd20f64eb443188bd2452031a02ad087210a0cdc00690910dfe423484b875101225dec3549598809342541198001005616245029085001a42440248f892e2a423c24b8055212e2b3c407878d21321f648448d83210e4eac3a8959880ab140c11980010b12281484282bd058641ec84380f104a2003484880052036000437f91b70fea3f7a024c005203600fc84a802b263a01247ef81ef031901263f991750fe247248e28107000a406c01f8067046600042c48a05210a11040069091015e02749098e5d101e0a6c3c682ff03ce42643ec8329210e) (ReplayFast.packedGroup 6 0x51412d42b5a42a278a0a2c1452c6d0a6615a89d0828b1f5c2188145141e0a64166c721057b1c9456c4299812e026c4df89ad29ea221c470934d00e627220a2c431028a10c43228299059a0af451542cd812e026c4e289ad29ea0a1c443813f11c24e0c4e4923726c90af604b80992a5609a415ac72115b105160a2825b84b6268a0a2c2a3028a0a1c4d6872114810a8e49b872112d50a6604b8099137e28bca9582691525050e04b809526c607d40a180c6850f4ddca7a4273812e026c9a690af150d097ea1b825d95be1c7457b425b8e42280212cc24702a50946175925f127505ce2e785cb0b9a089c0b98038848f063c12381632471091e391825103b20914123843122da058c4f087251836364c21686011695094639181d913c20914123843122da058c39285fd04a1091e391824502c627840ec8725048e364c5388251983210b43048b48848f07644f08163048a1c9438e8c1f19d632c46d28a81085a26845a842458e46058c22f4243887a18fc35e902b05ed07c60f888db227d072e0e592588483056c3918bc11a4a08fc6d3423d911a315a11bd1e7064d08d65f6815c844f00dc34a82e90e1a209c388422584820fca110c7d506e2082210ece830f6d014e2f4805302f907be27d8dc283d701acbc641e58e3e1c8c66a41e3840e4ea40cf41df8b665b7a0eac16103a2542c33e8ac883a307442fc81d52a261c5c0eac1d10bf2318c6eb41d198c654920b0d1a5003207441c181d5027e05840a981e3192254942fe878703be21cc132837506f203cc9308e1900e24e3c1738c3683c71c5c38a8dfb0bfa40920efc5fd0f0e0e2492c41d583aa2dac6d141d58bfa2594182896883a30744a1c81d103aa1c5491041d583be07440ea867d156a1c643008d9483c32e043008dfa83a307440efc717239e1804a9141dd8f3210bcad984612b6255bc1168a250f91075e00c815c83ab2d345ae41d19bf218045bf41cba2124982087c1bd027e006400e81450396043c1fa41cb839607446f086e51bed074630081bc8397062c0b186e70dc62aaa0bfc17f0dce072c9ed417f83a22fec0bf8df683a31b8c3728bfb039705fc6f041c997d62f9a0e3c5272ff2377a087c089060a043c2938ddf02c61b946ea41bd85022e145be86e71ad506de8e8926083670cac12893ce835f074c5c78ffd0bb62a643de870c833700642034187830e2caa0c9c75f031b062c3cf41878e3a2cb20bec1b30bd102a61d080a882f700f41e4411b8432046a082c105279505ce21e869882e31a54363412781ee049a042c1170109057e31e852882bb015464f414d8456106a0a5c0591645051e00c8b8a82735b3421341378ede1efa098c437026d04be3ea89bc825340fc2b3412781f24de2092c1490b8e071491595393021048e02082f913f1047611f936a821f062c6ef41019636076455740f18a86051a06dcec1018d033e2c98df0818f049c58b40c5947a063a061c78f061d02be1d08e248153017c0b8409185e210fa034c7b70eda108202dcb1b23c1015e66e86e119ad01566418d1d19262a4402b805b25f6015202bcc9100ae024403880688123130c634405780ae32346348077996a0c12034c057191a01a463486470b5e0c145a0808f036501a65018c9303b2015c64686470d1a2f5487082991f261e6c1d1405b8fa6323402bc5fd1905015643a8c9280a31c74026c6db119a2c52022c64b087a02fc49f896c80571e1447b86b2803b3d0c4d7401782124eb4020920a802718fc0eb400d8c861914079400ba4ee436a002c0e7068a3bf2000d069015e0004005821b003a424c00b810f0ce63f7c009908d000a150c9a081e7048a211402b801d002e3f7c009908d000a150c02e802b2495001600e802b0016424c339864f000a19fc5304005801600748498673021e0034848857b0436026c002901b015e01148d8880b23021f9c41191b503ce07a48258057003a004c846909309360144817804d0e9a4262028c001003a005c7ef8013211a017406082ff013a04cca9d931b00722b2c204841d049a47648424045802642340158045205e014402b8a5721320cc402a908680af423c0069091092e46b400e909300b627ea028c01d002e3f7c009908d00ba027400590930ce6043c10d864f001a4244002901b015e000442288c3048a092487181e703d20d6406093692096421c18a831b026654ec51c94150c5d011600e80171fbe004c846805d0016424c339810f0436001480d80af00020114843805100aa426402688211046212c422824503ce0304a52914905fe421483d825124ad0136002901b0246004c846802b001602bc02640558652007400b8fdf0026423402e80011df20cf419b908b210a4fb418a856308f60dca028c0052036007400590930ce6043c00690910af6168c461882321790116002901b0246004c846802b001600748498673021e0034848857b0436026c0578a8f213201142d188c310460136a458a57211d0116002901b0246004c846800b003a424c339810f043602bc3ad8359212e09241e68845211e208ca4540138056007400b8fdf0016424c339800d212215ec10d8005203602bc24a854500263e2400c804d095e043c2cf88c3118a229c42384b5048a05240f392f718c900ae005801d212619cc087800d212215ec002901b0056423402684950a8a))))) (q (q (q (ReplayFast.packedGroup 6 0x32e12e87d1003203443be8021012e026c0a1864126da2af4327814d11c6186c4fb8a3701960a1a0a6c019028609743e8877d0c824db4068802104be025c04a883f111204540a694f5242a25dc4f181f3265a08e4063414d812e02544be80cb03e9050e04b809b028620ec41b9125225646f40a6934d0c3a1724543414d84ba00640688021131a27dc54594f5029228dc89c842f142e0fbc60941438032050c010825f012e02544c089e926c6291a0a1c0190042025c04a814d030e07cc0a1823912a1061e4c389310bf6262a0a6cdbb04b9032e09f80ca822b27a4a7a8a2681a3034408a825d003201cc3e889e524b210bcb7482a304d5034608a825d04be025c04a814d030e1f440688a27085e5ba45239363029247a2068c14d01a209743e88187022a1df404b809b26a208fc41d883d224a227489c96f308e604fc2209553270628bc9b686230c424112068c073030e053404b809505ae21dc41e936301a2605216bc07322725bcc3479814830f045412e877d00e61f440c39261143210bc16b936c830f09743e881150efa0b7431d936d146628243ca85ff030d0b7608a82dd145e17dc51942dd84ba1f443be842f26da18f416b813b827628420a6c11504ba00844be87d1085e5ba40a642d7ab66188cab7414d804201cc4c789870c0a24c4a1a825c822b008408a8073131e05344c385f713150536010811500320b5c4bb4115822a053400c807324b20b5e3478286829b045404b8095003201cc92c95613029045608a8097012a4d449a78837237a53d40a642a3803217dc4fa426b803227ba0a6c25d00321f444f189f50f2a17fc06341158042097c04b80951302006408a413b8e46287208ac9e929ea221c41e9363148e034634781f481971904b6f9081299a3974868868126323f0a010c25d04be0084065811523e21f440688ab104d62a2c302840512ad034606587d10032034409d91f1157609ac15187d105ae1814202814c85af286492c826b302a0b5c202895a85af025c04d934d2a6a585a151c9bf0e4e29ba0a6c93715761c9c4a54145a14641c4237909e827739dc06541158196034461f827101b303644dc871f13b10366390872714fd035e2ac938681ab1ac47e040cb81a21df40f380cb01ae034c04b809900321e443e8813b2bba05140a695531892541c2418115213641641518a6b20760b5cc3980d50a82415c30985cb0ce6195cc0a8a9f11de17ec06c42d7a136025c04c90cf126a415c8268673149a27341ad8ac4854711a408941158e0e12f2089c09301f60eb404b80992136413c089811507820efc7be414d828a04ecaee80d10f221df404b8099029a0a8c897905105c20b5c16e42e18132025c828909b0e0624d481d904d08de26c43908a5885bb006453580970132426c04982dd0cd2579405a903b01f60d14826846f14b20b7e38a8a5485bb580c1c790ee85af0fbc82742a3812e02640a280d10276053484d82a301aa415c3e2905d046657743c88019012619ac31f82d72e7602d407d8343209a1d4c4ec871b15d90b5e254877d012e02643bd82d70772413a16bc099012e41741c7880920921bc456697630d62414a151c13b01a205140a687c50132025c82e870d012e02643468acd2ec6414c35886a92092416c157904e829b57743e887910efa12f4383912f04665e4c313866a828b04ec3e8879101a21df40a284bd0e0e312489786b52f25051609d814d078e05120ffc71d13a1051604a80992aa6541c115846b07de3f8a09dc7d101a21df409d814503fe03443e88791012e026c04c9055097a0d24130809b012e026482a80d103fe447401981e70196003c3e29067208a41847cb89a7080a47320ffc0d102761f443c88019012e026c04c912f03fe415483284bd1a9a448c12b8935208e411482f846f136227a41348a5083ff034409d814d8fa21df40a2c1ff04021eda09dc7d10f221df404d809501323f947e184bd0276554c897900122464f6209dc095013602647f28fc305ae4e9a068c77d0136025404c80d1028a0a8c16e82df1fca3f0caa98c492a0e37ac0a68033027660cc17e42dfabba0b740a280d10efa0b7c84d8791116a554c0a6844c85bf0b7415181452a82312216ec2a3028a034404b809501320b7411682331f863eecaa0912e85bb051415180d12c0a1e443be8fc3276a40043bd866b012a026c04c8fe501f2165c2c98a291fe63fbc56693230d523f847f882af1fd50a8e55d814501a2026c04a809905463f947e1841d039e582a16bc3ef1fd50a8e0a280d12bba024c29f932505d6426c0e79198828b10f43be87d12861034621e877d0fa250c406887d1003202fc0a292fb05ae0a8c3918a728547025c04d82a326990b5e3918a6e85470a8c39189ea8547238c44494f50e4628b20a2c0d10fa2006404b809b14762acc4fe94f5110e4bec470934d152503460498145087a02e405980d1040702fc56440d1a6ea0bac1c6842508ca03420fdc01913d105163e88144833f1c8c38e8a7e828b080421e928880435b7400c82d7028a19143eb963705ba1a0401081fb045a080c0cf850724dd080e0998db0804319143eb86810862457416f82032d8a4e1c010819f046236c20cfc1b5033e0a8a16fcacd012e025404c8fbb1f8642fca698fb91f8e1ac43558fc109f63f1216ec6452ed10b5e3eb8967028b) (q (ReplayFast.packedGroup 6 0x7047d1818b1fce0aec7f1402b8196454c0078265073204fc1ca8763030e284c015406f8a561494385400f8196191c0fd818722a6003c264914f00de14c4015c8dd012e026c015406f8c8e454c264914f11ba025c04d8d8b00b2284c015c16d0e4a18744e4400f819601c40499153019600840cf8647030e220ca7a88dd107223d40fd86fb012e026c04a81450ec21d8c1bb802b05e60fc400783dd038212bc261818b053e01bc00883930d4a3f647db89d115661c1c20e87210c3e3f7439b8fd680df191c04981fb00560bcc1ee83f1012e026c099855d20120e4c823400f812607ec0cf802b05e600e41bb800f01a6025c04d813f02b204b4095839901821fa4ad280d5208a269c7bf905f034201ba06ac77f03f61c24b3587990381030604981fb05e600e409681550efe01a423680210f3a025c04a8fc31f7a1c1c384819b1f8e2f54b358acd078a5d8c06a8fb880570ddc3b0809302e2044c060909b025a00e401581c0822707ec04980970136026482a8711025a176a060c1fb012614ac0e0802b0072056409680c122ca10a407381128383074c010417186ee1d843238021012605c40e0855d07ba00ac0e9c1631439070604d809920fa0e4c80e4171812a02647ea8393002100ae010818b03f6024c01981c10d2a1a442ea827f159a1ca40154145830e032c0fd8093028a0fc40b8802102c60a620a2c0cb22a60e5c09f92948267024c0fd82f3007215740a2877f00d2008404d8417083a074c09992e5294a076c0c5823b0ede0f7c15790a1215611bc83c423b83f60ea43bd414580d2025c04d9061083a074ca52814483b701a423680210f3a024c0b1819b1326401c9a88ac0833f1de41ba8397027e444c2f88a68830f01a40658923113e454c0fd809305d6061c5c7887903f610bc972864700d20bac1328399072a04fc1ba937526b230e4220847106aa430c99290b90bce1574128418783f6454c0658021085e024c0c380132dd203cc132959f072a0dd49ba81db17661ee452f418780d200840658923113e454c0fd818704ca2c0c079877906ea1ddc1cb85d31821061e8a988dd072a1d8c0cf816d812e026c30e8ab28197220c0fd823b0196061c5378267145e0b6c0b68a9284cf53d4135416d830e08ec53780cb1246227c545826b11ba454c04b809b02da0994aa58394830f08ec0658923113e237441c81fb0042025c04d809501324d3414382a3030e2acc00c811502864d8c1758163131a062c05f89c71fce0b047f1418784ca061c00c8270830f07ec16d85311106454c47a802107220e540c381d702c61d84b33818b04cd0a8e04d809711ba4d34441883903f60254539801913d653d49b18a2d0026260a143c09b012e23749a6888303f6008414380f314e6004c51694f5003227aa143c09b012e23749a68273156605b400c811482db07ec01080690722050c0b6816284e7220c0fd80210136025429882db0032075c138818702c602fc26a818b1fe20b047f54271804227f40ffc71d00a9032e14c81ff05321c944dc80cb0136025c46e934d1392220c41c81fb012a53d49b189ad04e225c211dc72304761c9c4e8425f83f600840798ab30026097600c81d6847708ec00c89fc84772a4c04d809711ba4d34441883903f602541c893631566075c009899283ff1c944df41fb83f61c5c576871d03f7557c569414d8032278a068c0970136187450b406980420344034818f154a18042fe896102a6179456040698042062c03480d103aa2fc43cf8785159901a6068891d110601a40a64187910620e404b809529ea061a0eeca1d2b0a27f20ebd4fb13f9050e46e8883012e026c08a81d729ea050a0ebc8dd110628bca7a8114829b00843ce8ad9018a2904a7a81d682874d3451b4115812e026c0a14069923a220c0688021022a063c0a687150faa006421a809315a627f4a7a8a3b08a218641758b0d15de08040344187a6c625f20a6c021031e1c844e8414393de4d344fb411581a21c7448e8883003227f4a7a8a3d1475034652c8143029a247444180d114b2006408a87c305bd053601080d103161e7c3c38a4881a307ec52c80d102871c844d840d1872229440108a0d0f12070c52c809701360764373879f123a220c46e81150026292c30e85c91491032e00c89a280430b3401089d9059a07fc010c25d0042026c06880190fa2032c0a1814d131a263c4bb898b215e237c4719125111253d44be842f03ba4b944bd89832b0a1c64132837b132d053612e814301961f4400c80d104be05340c38ab114964d4441b91bd29ea28dc21792e514e61c7c55c418784be032c12e8097012a061c5268a490ca2172454a823b286a25120c3c0cb04ba025c04d8095030e2a7c2e4851b047250d44ad4187812e026c9a8823f106e20f4895889d2bd6186a0a6c097013602544fb89e924b227d411f85c90a35050e065801901a2008412f8097013602540a189f713d225dc92c826b0b8e08fc28d4143829a032c12e80d104be0a8c0a182730292061c1438a368547053406580d104be0a8c139ca8b302a291c13988db26a10a8e04b809526c6061c41d8a17224a5bca0c3c09701360254a99414d819609743e880d10efa008412f8097013626044c68987269a237c4719125107e2224a7a897d26da19340a1897b2b0a099405b89970e2a26720a1c7d103b9) (ReplayFast.packedGroup 6 0x1f944f880b5224d00c63ea8437006225342d589f10cc61f1411080fa81b341dc062c02d0f3a054c0ea80d9018a03ac87c83e707f6279c22b915f10f608c41a940c581b205dc48e80c5003203cc13280efa2a60384071cb1923a205ba070c0f304ca454c58c91d124b9036607189990faa054c06c83ff011e03848af8c7b0ee224e43e540e181c603840c78a2100a235ba071c7d5139e0362070c0d90bca054a06cc1530faa076c06c8967133103660c781db158e36aa062d57707fe0384062842b0faa266406c84ad25ca35f2070c7d50856114458681d480630d1453e402d81de0064016809f005e028400f942504fa03cc44d8c3e805b00b407780e30cce1e743ea801901c210d487c80312dd20402070c01901de00b409f879d01c201d49c1810081c3038c0ee8999030630fa016c0e30cce07ac0168113133200c61ff87d5086a2552016c0ef03d603cc071866700e60064017801f005a00c404e80a301c2254c13e81790b7a134c87c8ffb031e29da0f5c1eb013e028444d8ad483d7038c0ee811303aa060e1ff86670cd22ab429887d52736121422c87c504c1044e039801900ea076a077c1d50c7e10dc07186690cce044c07787d5284a54c41b68a970f9103be07180ef1331057e21b820909120b54556411381c61f5400c837104121f1431f843703ba01ccb82911f0ed21c2c38683c72826447443f961081df18fc21b86690cce01cc3ea81130a621edc3a287c501de03ec10480b50ad1038e0ee87d502be060c0fd80e501c6057c0c181eb03f626640728995086e0d9c0598237048507ee0f589950faa2a5c55487cd0ee232ac1b641eb8a6e2c7457f41838faa057c0ee81eb0f96116c07189990faa07740af81eb0f96116c07180f304ca01cc4f3818f0032060c3ce84352dd22c646c486030a46071c76041eb8faa279c0c7807303d610d40fd41eb82be1dc40f541fbadd22c520f2c1e5195d057e0ee8c3f15921f5431e910114ca1dac3b3815f0c621f2caa28a9706de4ebc551950883d74dcc4cc41dd9f2201cc2158a3103b7063c68741d78f1635fa0dbc1b724b1074e3cc84691f661f2a0e0cdbf20725eba0cfcdf70e3a37fa0c9c4310515037e10c832f0236211c06f418d90ea061e5fa872100a905de0c68177181227740ea417783aa06343c287870e3a27746ff41738f3a545c38e8be2801f003c0f54049801e0122066c00f019905c6007920482db003c3ee4159801e1e4a0aac00f27e5037e00780de829b003c8d8401b801e006a0a2c00f22d1050e00791908277003c8b541338e4a50fa08ac43d0c8a01cc9eb953102521da43e3870d0cc62a32089d35f2265035606a811301a63852089c3d302a623346f485fd1c19035606a8153022a1c74089412981ce03a453a4113919a044a08ac71d1c1217f46f341138e3e367206cd2e500a10356069871d1c21034eaff815281a30344183830b1e11034676f83031dc1032e3d587b3091649ca060d5fb02e9029e3ef83a1241d026e0de8177088a04a43708d6a81332c6c0c58100812f0d240508454812b56ec6bc842b2d3d024e2c4852c80d336ac6fe404580e63872015d7e51ad5008609f8044802731d45ce80a717f1003e010800f123a004c0c68785159a27740fd4013812601a40108013001e24743c4879f0dca2b34373802b03f616fc4e840938e4201a6010800f123a01a4566957115b101a601581fb0b7e0af44ec402b80562904010802b1412003c48e87890f3e1b9c51d402b801e247443e81fb004201a400987892dca1e7c13f86df0056006487a8a010dca2b32015c099004201a400980972a560994007891d0f121e7c36f87ef06aa21f4b72827f03f611b43ce90f516f20222009c1c10275003e00c80d503f602543e181fb0056099406a80950d0a036400780210f3a024c04d80f3002602e406882270f3e16fc044848d038d026e05b81fa812b220c0348097012a026c15a89e481370254015826501b20354441915303f6008404994f5145e282489c813f03ae058c0ec81732c6502560078883004206343c389f529ea28ca015c00f0042032c01581130276454c08980212b0a02540ec89fc812b035446e80c08057026c01080d302260254015816315250256069811322a600840ec81dc8057034c08981fb01aa0bac8a9806908da00843ce8095013202fc01589c303363f8a068c8dd00421d743c480d0822703543e181fa81a7003c01080cb8196220c8a98069012e034a04dc1130136025c46e934d0bae03548a981fb028604543e19585142d044e0898073001e454c010802b0197032c0c6411380e603548a981fb0f8600aa06cc0d90136025c46e934d01aa220c0fd802101e6097c39189eb14e653d40098a2c81b3175c06a81fb016e09cc0a140d58032003c01080d501b227644e886e70f3e1e1c4e240d98e4228041348ad881ab0b3400791530042268cac28395032626a2069c0d3242a53d40a640d393ca561450440cb9106454c04b80990ebe104c1ca89e48057008412c81dc801f0064015800f04b500ae015800f0196008400c8bc524b217f44fa40c183f6025c04d801313ea596c4fb402b8032220c12e800f03fe0082007c00f0722220c0eb800f110653d438e8a40801f003c0c380d8801f061c01083910196454c0fd80950132003c132958500561324261844f13ae))) (q (ReplayFast.packedGroup 6 0x1e7411a80f304ca07643ce80e91d820792028c0210062014406140eb83b24964c0a8ccb1c362f6c70b81490dca516a074c603038d0146010801900a203cc132817701de247202ac177123a454c0c691d116bd0146016802101c600c400c80e9302a4914028854302ee248c44f891d22a620e448d818b00aa37746ec8bcb19ea1e143449141047e474448f87e3065e467c2e181f3037e0714bab8dc681d305dc48e9153004200c43ce80190c0649640e5814902ad038e018817300624694243803101d5030e0ec8b1481230e2c9fa402180620084075404d8f3a5d940e386e507c900860e880310f3a00843e183fa804301340bb891d0032008404880e312ea454c38e80c318f1038e0bb891d22a6015467a80c39eea4422048c091184e1c946ec40918e3a35ea010c021006200643019258804301340bb891d1106454c0188019012209943018a2124c200840e5409182ee24748a98603036d013602680310c063622026c04d1b1e1c746c6404d8e461c7c6ec40318062300421e9411012201340ea4091801a00c4600843d2822054c0bc80910e8a13ba048c7d30c8a43243b487c726b6199408a408b82fe3a6a026c7c31b7a01cc0948b12806301340bb891d011600640188051031a4ef418b87250cbe309a026c08b03b20132045c99900631f4c039800d003200c40bb8dbd123a454c0ea87c3012203cc13280e31626030c3e5864f020247441cc80e9027e290c045967b15cd040646e879d02ba1c7c5ca8c5318da5b6463740c383aa00c400c8177123a1f0c04880e3018503a6079826522a6474459340e381e609948a9941901c64ef2061c09101e60994018801903aa05dc48e91531626030c2da80e9027e0e645e940e9806207540488b13018616d44a180e9172231aa061c1d500622c4c074809101e601cc06183192daa0b22061c1d500622c4c6de80c301d24664b5b40c381d21e748cc811f011a3f6a048c7d300620754321895d12be2c4a018c073003200b43ce87d302f20bec006809100621b7c56781c701122fa47a18607037a03542e381250dba246425783e1085e2c34572846507f900c60ec80190f3a030c0ae871f006231c2061c1d91d82099402680f28123076465b85f9197d0036006809100322c62048c00d02be1e4400c8bce806301440ae400d8202003401887d30f3204f2006c031001a17e404880c30e4a1302061c5f902d10246018800d0bf200b406181010fa61e643b382ff024e05bc0ec8bd1179232fc67d8149081d00c60a9812f02021e4406187d30ede1d9c00c83f50c86257469385af13e6277c5ec8031012104be080812f0f2200343cc85fb0bca3aea097c7912159030e3c8879902f21e5c6b5812f020201ccacd800d0f061d9c0988183031e349c9348149018649c4a0f40c399ae37f40618e10831f1e443cc81792b15060e0bc8019193904c63cc813102f300b40e1400d8f2200346ed818302f2378a0c1c7910f2e00346b5810100e637243cc8cbb1b8a006463e8ddb0d122ddc438958882f300643c8810100e60034acd878318fa1e6465d83771b92376c3cb8d6b0d12240c4428dc516ee21c43e98767024e33dc0b78bcd038a48549228963129e3aea0b7c64521910036006815f02021f4c3cc81d90c8a1d9c8648682801b057c3cc81010fa61d9c00c8cb718f205bc76082650d06003486480f282df1e5c3c881c682bf1e6408087d3027b058c601409186da03ec38682e5012104de00c8054824f1dbc3b9812682631e446db412f8d121a2c7164127a6b21f049ad41138e3a4ce2080c7912672040438e876482031e64075c2451629039675d8eab0bfe42b206cc2ef1a6903160ae8d1b237e2fba05cd4fd0e1e004204fd37f120900c607b8274805b03143ea802d0c9610dc3db80d9031e00c43bf8b14805b1f54062802d08b62ffc104402d813e00b461f40b5841a2adc108402d818a02e432587d5086e1edc3b3802d08a203940af402d818a02e432587d5086e1edc3b390c5013e00c406c802d1266040405a80eb044104063ea836d04ea233a05cc999013f031421b802d0faa006405c81d5013e5c1422c845102021d9c3b795310f82432c385941b0e662cfc2c28367006a02cc09889cf2a9d04060ea80c50faa19741d280d90faa03140ea97050062006405c809f08a2049c22c818f005a509409780fb22e209ec13293091a821e8448e915323a22c6205cc0b9018a1f541b5820881cb1f2c2cb87c8813f031401687d5013e082432e83670e8614d43e481370f9902e606287d5013e039405c81d501d243241b687670ed205e205cc0c5020202e405f809f01ca03a406c802d0faa0804102816f06da044c4e781952d8e04f40bccedb0f8d05be06282030201044e113816e8203031404f80e508a2116421b802d01d60404103811306d65f1c1938237230a017c0b7c5350071044e062809f01ca03a4016845101d6192432584590faa26ec1b5939b2a525f1c15c82bb230a10e41b690d90b26606a080c0c5005a114407580d903fa0dac32584370faa123c19389cf0572078c1d540eb886e2cc4bce409f886e027c04e941b0419039606284370faa0d9c54b848f0166047c15c91708063031420880c50c8a253421b87d50062039407b86652a622aa2018c999018a00b43ea803101d61f34331815e81d7253422c84510b56) (q (ReplayFast.packedGroup 6 0x1c4418c8e67007a1b342fd8ebb122e079c04f401f9e52018c0618f2b000a3c5408487b10f661eac3bf8781003e4b5424e8f2d0f465e1c10e88b72a9e1fec0cc98e8803f001478a81091e52155400f941d1e59030e3bf84f5242103060008f29000a0b3c2808152813b0cb4c41933081331d9c3d5834c8003026400287b10f661eac3be877f0f023c547248f350662010c00082cf1e6609543a8974f05fe53f4387821d0bb2071c6ec8de5154208440ec40019c9202641528001013a13ec0a9409d800a3c540848f3530963caa04cc005013a0b3c04c87670eda3c5472480011e560424021832d0926054c99886f50fe21fcc45690a51e621f141eb8f270182534c785927928f60ebc0908e9b0462065a060ce490086001478a81091e5a15e4a028171042617bca6c8e9a813b02642c587690f020a9412a834f013a53f418c80c30e2203043a540c3895e143c757409d869e09541528099000a02740618f991e2a39247998e671e160c0c195875714c5030e002876d0f661eac3bf82ff0646534c32d80210d4e1ce47998b3f01fa001478a8e491cce4ccc02187f30ff21ffc47f80ad0e3e1bb204ec09d053a030635380051e2a39247958f2d00863fd204ec4af0f6215ac3be82971e66399c796854d2221026600287b10f661eac3c08099059e1b3c12a809d1cce3c547248f332666437c3f987ff0bb2087438782ff06464caca698f2c813b09543c094fd022e027433c8769063209bc9e287111626433a04cc77d09f60f3a00fcf290abe399a005c04300823b9a002c1530f660014567800b003e0454503401f80160014050876901461c443d9876d2d46027400f802f0f0209f47858e671dc60c1c4ed871513a9002e00280a10ed2028c38887b30eda5a8c567809d0efa0a9c15f82c105663c1472b8f131ce63bc450382d9060e002c4e983ad13c1019658a8764800b001415b82ab0dea019404782c10ece1eac0dd93132a5e02641d68ecb00023924771810701d2010406e833306763c2c79a81cd29a61f147978f2d0b82151c8c140998ece1db41eb952e8117318475d4065800a1df416082c301c63aec077813c800b1df43bf878100ca001415f808b0182030c0ba80991cf206b471c40c380ca001415f808b01e238fc06196990231030e00282bf01e238fc032808b2f7e030c08cc1a31c7503c60328005011603c408c80c3034a3a4208cc7b10f6639e4105819d2d323a42078c065000a06b404540c38f621ecc3bf87812d32112a060c7b10f661eac3bf87811db2395c08f81a71d4e2bc4b4c80c081170afc159877d0f021ec43d987ab0efe3aec04580c31db2395c094810723ee19b43fd88c90232079c0ba80f101e62bc42d78aaf1ec21c742d34119825219b4020947115863a9c10a96991d7d022e3be8ebb031649cc1b584ac800b1df4032877f000a022c077810380423aea077ce491d961ec43d987ab0efe1e0407781a704520874060c12b0181022e79987690ece0aa4000808b1e561ab436c877d0efe2d6a045c7b10f561df43bf84fd274500163be80651e6600140af813d02320aa4000808b1ad604c4081408b80ca3ccc002815f03160654045415f80ca1df40de40058efa01947998767000a04f475d8383149e46642564005800a1da43b382a92c46624209ececb0f621ecc3d58e4901de069c013821c82631ab43558f2b0b2a3cd2081c10301f504a63be877f0779049e0f48ebe81ef1df4575406580ca03dc3b387ab024e04a489b81cd0f8d04a63b387ab09d2139485d41278b12374a032c77f004201943d5877d0217259c1fa410181c62522032c77f0042019203fc269303901960329199020101963b6806507da0e6a032c065011e06641aa87b10f661df43bf87810ed6042c15382b300fe1104119822b0c62049c010846501aa04a469c8cc7190a37146fa8d012a6e2f5c2388321113104a63bf80210f021df423284410f621d9c3d987ab0ca24964c0a8ccf24c232843c7812517be0c8443e85ed0769049e1198ed71caa3d947818eef23ee010412787f30ff2212c47f80e3024d01fe0cc877f00421d9c3b687b30f561f2c118969f045a04a403f8e411d263b0c90b8edc80ff01fc71d8e3d1eae390a03fc04100fe1fc48c381311d4e3a5419c824f29864bd4142812f1d421a9c35092811d3d04c6020807f0fe2461ca338ec51e0a3ab408391fb0d3e04be3be8d1308863522094ce4b1e7e3b3477d8ee523ee010412787f30ff2212c47f81278d3e09b439086ee8217023c6a58939019f1d9c3d587ca80cb049c1ff808f03321eccb9e80f706e20dac1b487670f5604a40678065039a100c3e340cf8ece033a032ce491e5e359c3fd88c90fe2042c07b8f331e56143409780332486065c2a18e9b00ca155c79a85971e6104be3c09745068104a607b84e90e8e5652093c3ff06e21ecc6a840ef81de3a6a08fc1a1057e395a002c7690ece03e40024115856e3cca081c7670f560d0c1a287c882031df44a440ef9c92068476540e9849e4b9c98140e38efe0082061cef105663cca028ce431c9e1ac472c404d82060c2c1ae4031aa261c7471085f71c0500860e88031004201443e18bba804300840718031003203ac016803100420764071930900a200640618523009a180cb948dd9178e31e448f8ec106b6099405b8c248187006401080e303b2) (ReplayFast.packedGroup 6 0x2a6c021cbb700ae1b740e44035802a018c061800105760a843be87670ed21b640718d6b0062162c3b687b30f561d2c07a83512b8200d402186ad1c9e3ce401c80c1037a3a240d280271d41010e00a800105421d9c15d876900c6030c36c877d006a038c6b580310eda1ecc3d5858b0e9657041a880f51c863bec01c80c1037a027c0d280271d2900e61ff83ed015d00d63d58001002a0a843b382bb0ed2018c06186d90efa038c6b580310b161d2c1a8876d0f6657041a580e7000a395c7918f3f1e26054c01a85bd0abe39cc1918303189500d60028f230212018c0618f55003e3d6c2bc806d0f661dfc3c085af2e96070476c81e7035a037a018ceff2e8500563bf802100f600041f683ff006a110400a813f0eda1ecc3be877f0062491465d8443019233da018c15300861b7c03d800107da0ffc01c80350882005409f8acf0eda1ecc3be803100be35ac05780c988464ea40da40578efa015a057c77d27161b840978cd680bf11043b487670daa1ec43b387b30f561d243e58211022e024c105403180be2b3c36f87b10ed21d9c3be877f0392607436a8c070e923e4c38b803080bf2b3c36f87b10ed21d9c3be877f0f02079c0a4981d150a209436a8c070e923e4c38a803080730a84000403580020a8400a807b00862b3c36f8153000200e402f80af21be0fb40648a0b006a6312064c5d91e6d02be00287b10ed21d9c3d986d507da4ea4b0480af1e2e3cdc7668eb3021207a438040afa7521ec43d5877d0efe08bc1a891e31f16045c7e8815680bf2b3c36f87b10ed21d9c3d987ab0efa1dfc7268e3f1c960f0411785d9038e1b549d483512c1238f47c581e902ad00e600a8ad700f500560008043002a01ec0a9803900be1b7c287877d05421e040cc80050efe282cbb1803523160bfc05781b12482079cb3391110192033c7238e431c7e3ea471d40cf800a033c74c8ec9242e3bda067c10931d21fdc423811b1d22520476240c99e6e152c79d40afaa1e08c4573405f819e00e6021801502a600e43e286df0ed2143cbb1870b070603da01cc01500f6000402183ed07fe1b7c0a980050f621da43b3876d0f561dfc3c0876b0a1e282c34085872ec600d48c58b6d318a06d492096671a6216f421d811712fe4c944ff401580f6066402186df02a6000400287b10ed21d9c3d5877d0efe032427382a10daa036c0d880151c8e3a647648ef7020e520478b87c50d02017c790401580f600040a980430192139c15080db03621da43b386df0daa1a9c0cc87b10f561df43bf80151c7638fc01c87c50d02395402fd33900ca19c42f686e71be900e671f8e431c7600143b3876d0f661eac3be877f07be392c24597d9075e435492285f91951005603d800102a6010c06484e70542036c0d8805f0ed21d9c36f86d50d4e066456787b10eda1ecc3be877f021263a43f887f70ff2461c423886d015e03a400a8257063200e41f68151025a03bc3e284230cb615ac1fa875703b24ef2077c7b10f561df43bf86810eae4ce200ac109000a1ecc1918ef51d2e3b1c08b8eb72902085c00a8f0d10be203c2f68f1081d30bfc19591a8815f04240d8805f03321df43bf8781128209f4057824d03ce3adc74a8ec510ca19b41fd40db8ed21d9c36f86d50d4e066400287811c723a047438e7d26660cb43f887f3230e1ffc8d382851cfe093406d80b91f323a2c099932a81b7001474082ff06320044483932b0a864c3c74540c98dbe03a2060c6df0efa03a4087409f9d121ab473e407b8086000404e807b013e38e40d48e3e813f1dfc3ef812b1c76068c71f407b813a00143bf81a5013e0a843ef80a702560bfc74c8e95065a01ea04fc09d035a06ac73c409d8efa1dfc3c08ebb0e6236aa03dc07b10d24714c749333034a3a7a03dc1090efa0d74236819b03163aec0d281ad1d21010e0a9800104ca00143d887b30f561df43bf8781018213ec5d08e571e46010c03d8af126621fc43f9881f0ffe02743ef812b025a3a9c75f81a52312036c75d409d87fe207c8c3809d000a3c8c0d88ea705423c1476c890b075a04240cc94811e7e085c19680670efe027c0c28fab02423afc05781f9274e079c7398fa71e25027e2f697631eca3d6c3e293491ecd02760028f2303623a9c1508f051db204240cc94811e7e0cb43b487670d4e1b541428015121a17b43e28f6480f7054c06084fb1cae001479181091742010c00082650f621da43b3877d0efe1e042ec81ab00f61fc43f9918722ea027c8c582a114163c1436a86a7065a469c04e82851e26093400a8f9929fa205c0a78e730ad63b04271409f8192054c06084fb1cae2e8402180051e4604240d5807b0fee235c3f988a50ffe17642c380010ed20bfc04f8a0b2ec612447ad84b52656150c7398117063216f4388866d03aa184204fc00509f62e842ec813f1cae3c8c08480430d4e139c0778817036a0014791809f2752049c76c40ef8f660014a148121171903260a980c109f6395c0d58ba10bb20322060c1530182143a074c7690ece579a060c2bb0001027e3bf83ad07d20f0c1e0809d248a3bec2378ec4803f1dfc24e855509a5000600080050f661e047248f2900c6030415282551e665d140618f2b003e1a9c35490df1e6a162c1a7974d0e96062c04f92eb29a60c8a04fc2ff1c92001478a81090ed21df43bf87811e5a)))) (q (q (ReplayFast.packedGroup 6 0xc2c32c8c47284639fa042c0050f660c9c3be877f0f023bac78e8e6f1d160c2c32c407b803600140f3807b1dd63c74737930323be492203dc7b10f661dfc24e940104210136000800f02a613d4008804f0f621ecc3bf804d1ca21274975855500f35004108807a809f1b7c3b48767069e1b4c027404d80f2003c0028e4702a613d40268acf0dbe1ec43d58085022e4a9490985bd01f6079c17f866d1c7e1a0425582331c95021603c924302a613d472780011c8200147238011001e1b7c3d9877d0efe0c9c71b830b00f6079c9248801235a5e1c353829d1a52593a03dce41000a391c71b830b0f660c9c3bf89bb0efa1e04aea80f30cb238e203cc15309ea393c24b8579009a000472080051c8e004400785430abe38dca3688010ffa46b445093ab2f0e148472c86a70df60d3c3a5406d9c821a847264061800a03447328e610602398a02fc34f0b16003c36f8001000a1da43b387b30f561df43bf874b05a21bec01087cb077e42c414e831f0e22008c62380d701a2399400f8e60809f0a34149809880730d3c00786df000200143b4876d0f661df43bf874b05a234a401090b11ad60c7c2108711188e00e486780d11cd1004600786df00020042007c00f0ed216140a9858b0e1616a4564400f8efa1dfc0278001001e054c02f85b500c208cc50287690e1a00143d997fa80c31d9c3d587c680bf1ec43e28abd00af1df43bf804f82260192026ce4f0ed21d9c3b6877d0ed616142c585890b5216b4728870b1caa2db40b085eb0a3900d672b8015855e3922007c00f0002054c00a86f51de100560a98035001e005437a8f54802b054c0268501002a3cfa026c00f006a2b740a94049800a4c747644035801e000401a87670f561aec3e44035800a395c7918ef11e7e0424020815300fa1fdc3fc884710da012409486b7006a3b62024cef100820014791810900fa1fdc42385af1de201040028f231e7e1ecc3d5848b00923b62007c7670f56003c3e5404388c651b200fce37002e398a00dc005021203fc7324011800a0b2a007c7690ece1eac00780a1014603b43888984801f00140078e5700023bc400f8f4b1db201843fc886d059600147918f3f08de0cbc3b687b329aa46740268f1305fe39cc1a390bf022e024c211400f8002007c005877d0df213ec00780110b5e006c084807d0fe21fcc3fb87f9238a22843ff884710da010c77298f51d85010e0848543000a1ecc3d5848b0b1251b4021832f006a3b4472f85591da6456450d86131621010e2a187670f563cdc79c8e690926156479d857922b2148430986fb231e261201ac1ad02121df43bf8781043211bc8ce9315049249140f3860302b609a462f401b8efa001437c85af0a8613ec000800b1c9a38fc7258e4f021a5f641978219006a01b42498e370ab239442bc8a1b0276229c39284b680230004005877d0df213ec0078005008600440278e4d1c7e392c7278e412fb201b42498e49055e390c127805710d2214400d94c328ce04841d68e3b03624b5a02bc32f233a013417f97c51c6d013e00287b30f56122c084807d0ff221b40278ee51d8611bc13c8928809f042403e87f1230e00143d987ab0916013c7668ecb055e3b140919467075a3a440d89272809f1df437c810900fa1fdc42387f1103e13ec3b681ad00923cdc79c84931e4e0abc77d812330960cb40b683ad1e82048493981b11d3a050c0c08fab0af23acc79d862b045a534c23c4049835a04243be877f043211bc98a8249248a079c33686030481010e00287b30f56122c005877f0092010c7268e3f0bb25f649224049800a1ecc3d5848b0efe3b9c7728ec30bb211bc92240438212012c00287b30f56122c0248ecf1da217bc2498ecb1d220abc11880431d890126084807d0ff221b43f987ff03561dfca41804f0bb20124922846f1e71013e79b8e6b262a46740f382ff29ad012602585ef02121dfc24985d9248a11bc74e8f2704620abc77d8043824605b41d68121032d00460058e7b1d0e3a247428e791c720cbc10c846f035a01248fc80790af20bfc18581e71d160214008400f800a1ecc3d5848b09f6000478c8f1b1c8e3b2478b8ee10926041c03082190fe222b48c38f15055e3bdc12794c328ce491c00783ad1d321364939804b03623a02005c00b1c9a013c72040358efe1df400287b3014a0c9c1fd401f8efa435c00f85010df1007e0008ef11e7e3d5400ace5700820014791832f0f621ecc3d5877f1db2086400a85791eb64bac24e85551ce6500410f8af0802b395c0028f23021205c2000c0050ed21d9c3be87810002005403180c3003e0aec15086d901c635ac01880352812113c38882ff05d60b940218f551eb6395c7918f0500da15e4084832d00ae3cfc76c821908de04ea02bc001002a0aec15087670ed2018c06186d901c61df46b580310f0200d4a04801f089e1c4417582e50086395c18c8e73007a3c140028f23065a04247aa8f5b0af21f147b28ed9043605c2021c3190b161df46b58063003e12bc3d887690ece1db43d5877f0f021dac00e90df00ae1f1455e8b6d2b36017c115843b03a6010a02fc77d011235ac03180c30f621ecc3bf8781140a29b405a8b3525aa49040f681c880af1df404487670f561f2c568805714da0fd202bc7ab0ece1f2c86f87810efa00746b587b10eda1dfc116843b03a6) (q (ReplayFast.packedGroup 6 0x1becba791c90ea6006c7b382931f5a5ec2012c77d01c6311a00dc0050ece1eac7918ef11e264eb402481b30df63d9c204834f1d46128200ac005002600440008f2501c63b8c0028f15002a00143ac8f14802b4c0c3fd88c900821df43c0815d1c5e09a4ba780dd0e461682009c0110012000400282a100263c5415082a51e66038c12a875b004a0bfc00a801b06323c9c733832f0c2d00963be8e2f0f621dfc3c0974529fa3ca42b684b080370b4c3c0877d003a099422084612532346a00ac2a1054a3ccc3ad877d01c635ac86f8781003a09943be8e2f0d121eccad88d1b23a221c40eb8e06802709540048098802300441508e488023002400a8e5701c61df40028e470002394c3ad8e2f15e61e0400e81110f660b44720806d2c7a09a4193831f25d642c47288fad078615c47258e3b065e088c0a24009801200d419280050002004400980090d4e1ecc7b0804d1ece1b3c7aa84391e660a8400d401180260024000802500221b0c3678f611ece01360248ef105423cca024c0410ea60cc4186974e8023001400080251e4a0a4400980090d4e1e041928f611eaa565421c85732e8a4cec778804126621fc43f988ad10965e1c7ad92eb00223c4c0c4801700731c5c1364025801200d200dc3271de24bac02093311eb648bc9064013801200141928f228013004c002800905423c52009c013000a002472380011e3e1a9c77098750ff20a5c47f80388027001400480010eaa3c7a008c70711e100263538001002200243a8875b1ec61b3c79780010dbe3d440a9850d000a3c943d982a1003e0104981933d0fe63d643ff8591093a4bac738832728da49242a181e71732004cadc400980221a9c000829700360cc401282a10072001479286a711f6240445687fb00fa4c0c004801f1de624243678ee8804b006c19886a70022000479780491e6a23ec48086cf115a1fec79598670012242200dc6a7002200043be8291052e1e040ae80051e4a1b7c00d801f004a0b4402488fd120221a43fd835f30ce436c17f803f01710126353877f00421bb2012c0051e4a1df401280398dda1ba43d5877f03b22f64122402591fa240443487fb06c663a423681990335007e77682a11e5d006e02093312e9e1fe41348ffe80230004729875b0015003e97597871ca1002e00087b10f561df43bf868726710006002877d0efe000400786df02a600440058e4700da0b2c00d83f91cb21d449de8e2e80370004002800f0dbe054c008850f0016391c03682cb0b0e2b3c3be877f01c638bc3a88e59069e017c3e28ad10072026a005c00f0dbe054c008850f0002002c002801f1dc23c6435080490ff223fc16882cb009a001477086a10b0e1ecc3be877f2ec613cc0328f1d004a16bc2da943f1cca006c936404d8dbe143c56787b10ed21eac3be877f0d4e0fe427382950dd601941fe83830b5e1a0438586612e71007e00786df000200141658153000200440058109001e01f43fc88ff0dbe143c56787690f561df43bf801f0d4e0fe402687511de63d3435086eb00ca0e0c2d7870d0e1643641a38894809b1a9c56787690efe1dac37686e9216e0a5414b838302c607641fe870b0d8a436200fc0010022002c007877d01c6007c3a883310e265d3a00fc00f01c61df436f81530022143c00080050efe007c02690b11a52305a026c77d1c5e00143b487b30efe1e0418f8c4d2c7a01847738ef3096219e42ac8710803f1d5c007401ba1be1df436f80052162062c694809d0bf637f2009c0f3013d00460a984f5000a0134009801f2486004402d81071d9100463d980010036003c36f815309ea4a940f381170efe007c4dd924300260134008804f159e042403d8041266201743fb884700fe02147a997111da102162c4809316c216f203fc1e7022e1dfc3c096b103323b4495e97111e720a6c7a9407b8212079c08b806709ea013c567877f0f023ba42bc805d007e39ecb5881991d8663a406f87f71dca211c14d97111ddd006e00f924300260134000800f02a613d4008804f0036016c03d8ee91cc200f402e407b803600143d983270efe26ec921804f0efa1e0402093310fe61ffc02e8e6d061649240f395d501e61964744405d8dbe00143be8ff50d9a1a9c86f829d0bf634a4140405b8002003c008804f0dbe001478d8ee100821b3499e85ef0d4e3a644e5829c803f004c0268001001e054c27a8011009e2b3c36f80050efa1dfc2a185af0b52157c1fb801b0426007c78d8ee100824cf499c86e100c9007e00d801f1dd239842bc803d02e21b34198832f0bd6010e7798ee50f8a3bba00fc04126621fc43f988a10ffe51b47368ff50af2125c35386a90a425bbc73a4013809a000400280130a8615542af8eeb1e3a010c7374013809a0004007815309ea00440278acf0dbe00143bf8013022e4a94975805d03ce3d3c7758f1d09a6010499884910fe21fdc456884727563d742c585bd01f619b410992511da5004e3bf89bb009a00040a984f5000a1ecc3be8781064e01ecaea80f3010a5dfc00f8ee11cca3a0434b801300fe196200fc6fb1986000407980050f660c9c0088153001e1b7c3b3877d0efe1e040508e6100b6007c694942321610286007800101e61df43bf87810d2e004c04f8e7b009606ac32c8a8502923b0c2fb835b0495027e37d86df0ece1df43bf8781002e) (ReplayFast.packedGroup 6 0x517c1698515216600246818b5f19f60bec857926080131cf44da88ca800f0eb400c81d9191e302c0e182fb030d0016261802900ee051a000c15300020024283800709fa5654002808f0efa1dfc60b8b5b00620ab479a8f150ea23cca004c00102a6023c00840078002002415c8007001e038c00480010efa002c75d81a9058a3b62007c007001e1b7c0a9800900021da43b3877d00261b64047810e80270ab4000400f800e054c071800109fa13e400980050efa1dfc2ec800f1bca3b843ad8eec802700143d5815301c600043be877f0f023c647a3875b05062f64542400f8efa1dfc2ec86a11bb5001e0048001058a1df4071800b1d761dfc00a80130036001c73d86a11bb617ec034400780021ec43d5877d0efe001c00786810779006e00087b10f661eac3bf8af1000e3b640d18ea6802b00043d887ab0efa1dfc86993a2802700043bf8e87000e3b3c0d18e9e8017002c0a9400f8012000400287670eda1f148eb80ca8013002402b400b811e0002004cf5f0002054c2838f330b5e162c0028f150efa1dfc6108757182d000600580130eb20024005801b00020054002800f1e4a06648fa87f910da004c780832d0e420d7200ac0050012005400d8001001e3c940cc91f50fe6212c3f8800b00ce004c00e80410e3a0d6c136824f0eb23c0200ec3591d863bb42378753019a010a00ac0150002002c00982bb0eae1d647b0401b8016000400780130efa1dfc00d87591daa069c045401b802a002c0028001001e3c9400980090efe1e0400d82bb003a3b547468f61278e04ac75281a1013900763d887b30f561dfc3c0875b0ea63b645788f051ece05d49e380a72c7e5acc095831901663a9c7899473034204d479f880f1ec9006e00a800b0002003c00980090eb200143d887b30efa1dfc3c08f011daa3a3477681750082048c0f383ad0336032c23682892f2a3a9200ac0010026002c3ac8f2e801f392471f801d0036005400780011ca6054c3d887ab0efa1dfc3c083ed07fe144c34391c30cea1bd4075401d802a00043d5877d0efe2f6499c401b802a1dfc3be8c16802f00846f24015802600043ac8e52801f00047298013001e1d6c00b8e56801f004c0078063002a38dc00d80091c860cb40008e5302221dfc1af886f11920074137801f0a8615244dd8ae91ca1007e3d98005002a000472980130222003c71b806300360024721832d06be219c3ff886f119200741919725015a45cc2b8910f1cb2394435394d2803b1df43c0877f2e96309c62685430c06169a00dc2ff0606275c7224015801e153c00a80011ca64bac7288571001e004c0048e43065a04443bf875b2e4a0d7c2a1886925aa46b424d8e4f0d5a5e1a00bc3b1001d0056975800f00c61e0417f844f0762000472980130efa395c3ad83831025003e000800f00231ec43d5877d0efe4e8a007c00902a6001416584f7001e01447218e4f0002394c2b982c70dea3904009832d02221ec43d9877f00224baca69849d1ed60c9c71b8e45008e005443388c1109a23e42cf854300f1005612791b5109600e4129401187da0004729857300260024721832d00d604447288497002a012c4fd8e39235a06c4008814c802b1ec43d5876b0bde17ac71d8e55275208c42cb86870fd9003e0a9800500120b2c27b8e4f1c86390412780131d6e213c42b8e37116e003a009c001000a3c7c7238f2500261fdc4238015002e006c0f38f15003a1dfc3be8102803b00140d88e9927023b2200dc0170002001478f8e4700123bdc79280150efe1e040ba801b027e001478f8f2500261fdc42387b10f561df478a83ff03623a6476486872902085c04092910cea11c4c0a92591132197c8a9815b2272148a00bc001000a3c7c72380091dee3c9400a801d006a3a0400f8017004900d60028e6500261fcc3ff91c50f621ecc3bf81e7041e245c96e817b020a0bfc78c85431e3a12749218cef25aa3c84068857502aa4e9478b401f8efe0084041401d800a3a043be877f0f02038c00e801e804b1df43c0877f003f2a1438e877d0efe60746ed401d81c600040028f1f0f562f6400e877d1d52001433a8ec8803b1df47178e1d0b3a36bc05f8948803700141f68f14802f17e4025401580261fcc3ff8005002a06ac7404015833200143bf87812a9e05d40f380151cca00f494b80ab1e32150ca00401583321dfc3c080052bf204ac0244013800a1dfc3c082b11e324c0c86d807d23ea3b84732803f03323a0478a80a72a9e05d405f9400802338ec10b8e3e8013002400080050efa1e040098f1f002a3d8400e80e3002e007c0088269060238bc787835b21620f9c6a44011800a00040088f250012004c00a8f61002e007c98187f910da0a8478f87b3004a0c7c8588fad1e7a467476a40178002004c7974015855e3cba009c01305fe1df40804013802a0abc00980050002004479280090f66005c23683e721620c7c0128f231de23c4c020832b18b249d44344017802a0abc0098005002200243be801721623eb41f683c30036038c0de804d0eb600d46a78ee508de3b0a026c00500933a640d08ec8806b1df43ad869f1c5d006e00280011e4a019c7918ef11e7e3a9c020832f044605647b394d31eb615c40b84017802a0abc00280090f66004c18f80251e463c4c19580111de201040008f250ece1eac98180170fe2))) (q (q (ReplayFast.packedGroup 6 0x5400180f304ee09bc00083b71a1d002e2178a3f0041000e0a980210006002c21e8a3e800700840018ac900020084005843d22da000c2168d0e8017002c010401183ca0006391871d0042004c01286410fa600440008022804b000400a8ceb04b2005400987c31591000609b8001002a0764079845302ed00060098015087a0004571402399d600560a980030041004e3928012801f003c010401380421c744cc80031829003e00d89988017000c4cc400983b200146534007800e002c0038019192a003c012800b000f0fd401187d3000e004c5824007804601cc06a87d317ce001c00a80091a25001e0118ae1000e2baa004c0091291008e3b2801b8006054a00ac019192a376c0068124801f2e0c5f3814100461904013800f1a26006c6a48239002a07dc6214015885e0052007c0d50c82050488481c52da621c443b8239237a20f46a4935703ea0c240078c42804f19b402240238cda01145c180d5004e344c4a4802307e9009e6ed8be714ba35240a987db021500963e98b05002614ca011c42f0039007e03980d4800300049eb401d8002349a00dc0010f4d0056000925280270004865401180024db2007c0012201000eaff80030022004c00880e50006004400780138026006a007c9490002191c26185e10b860c1409f81670022004c007938f01aa000c8808015003e00740128023194a1e3c6804025974e1e3c5eb4023838a008c6638ccf1952194411f81f080471e3c89e8d38803f035492c8b9d18be315c6288c85047a110c3288aa6803b00049c780d5001e004c008830502ce04fc32384c32d9a0e7c8808003002a00742f085c3003e329438b92711a321a24174802a803f4e3c06a800f002600441828167027e130c0018015003a191c2f085c306f20e5c38e88710fc61a6c9c580c4803b2f9c0ad8c952da6344a008c01d09864e443ba8010803b0c14323899f00b2004c00c847c8027233400e8013005e00dc2618647003e0ba423a896c803f252426195ab0006091c687401d800605e49c784c3002600dc189958a8027130c32396cd07b1003e00780130002130c32396cd1ffa179c88987750b9e0074c1780bf187e064c3de85d4803b10c4b0c40138c8e130c00796cd271e0f64000816b0986191cb668431006e004caac82f3035e0242009c431017e07e40488c3e801f000c009800f003700b400ac247000a3072009c0010986191c1828d270fa6102c217814a801f003c009800b80163aea009d38f0986191c18285e100e21de4009400fa71e191c261800f0bc21de475d8071060a004e1738948802319f4a048006801f00640cc885d15d600640cc938f0006130c323800f0bce1dc43bc871d012a066c11284152021003e0cc938f129202dc88c81b8801738742ff8dfc8007000c0ea8003001616bc44784c32b560042005c64709865b3400582e31626130c005944d2b56000ca2283e31a1d002e00584c30c8e0064008817c8017130c32385650a5e5b346c0800f0016021c5a0400f8ef229e402c949e8017000400c864709865b3437a8ae500ea1e6c14b8565314a002c3468d810ef65a1c2e7800f04c6021c05880bd1355003e054830480170004323801909865b3437a879b052e1594c52868d0a5e14ac00182e30016513405d8ce704c6099402a40038026130c00194450c8e5b341ec87a51291000ea2280190026191c26196cd0022000c18280151102178423e8053070e4d1c505800f00b20b0415781d30f5e291200ac9dd0025000e32384c30bd2000400c80130022220432384c32d9a01d4a2285d70a86178423e805310aa00ec02c8cb5052e089450581ef20da41bc7e68f8100061faa008c64709865b3404783ed060a347c0b28a350bc201c4008828f0f4a59b47ca95ad0a12360429591e3012e1c32009d44515d5003e2e585cd0032003c32384c300262f0c23e40138b96173400784c3062630fa008c4c3011a16c470586d0801f00043ba87710032130c323800f01620b8cbd1400f8eea191c261800f0032004423e8059027203e4149948f140a3d22008c775281201bc51180fb051e0bbc7a4948e801f009c0c885cf0bcd002e218838508ba1084b7d82f1039e03ea004c00116e1001600483ad03b2001491a4009875a07640028d33001217f469e4009875a00140ec8d330bf2491452981c30c022ccc003ca350d2a00cc01186430fa627cc0ef827506da036407d40058f120eb40ec8005000e00243cf891d004200640058c8102a60c140078601018d003e09f80210032454c9c7807122be1de40c682e7119a17f40e5400b800e001400488910041002601086a7075a076436f86e502a6130c6f0860100122e02003c021133203cc13283ad003200140ec80071d822c62003c6a7159e1b949ee8de104ee09bc2fe81e10866386a002c0070dbe0eb40e1800b159e517c87a83ad052209fc9c2802103b243c400292f321e2128c01080190f12003c6408ded06ee08fc30483b316ce110451a8d732e721f3a007c0210bfa003a002c4a300e6001486c400f8c022fcc6b98a3521b1002e1d681d900421b7c3ce8e2701122b6c261819f0c022df4004c08f273d001e1d681d903861e243cf891d1106001c760945b04ca03cc0048be116ae343405b8c3c80130eb40e18ec104ca03cca2d813f0f1207643cf891d11ba220c01097e51ef6) (ReplayFast.packedGroup 2 0x2522005c00124d1002600090ec800b000470340039c46000600780030032000400a8009000a05dc070891c800b000c0168015000a0042004c001000600b4002800b0012004a005cf87143d002600581d505d610bc0168003000a00043d695b10b7e2c3400493b119962e8c5fd84410239004e00581530042)) (q (ReplayFast.packedGroup 1 0x44003801900021c940068013002e003c00480030bee0012004c01d0fa6007c00581250011004e0ae80078e3a00060008006802300041fa400f8002) (ReplayFast.packedGroup 0 0x1a6000400d80108003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43197 : (runProg 6 (evenMask 217) (s43197,get4 s43197 0) p43197).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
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
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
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
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 54] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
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
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h46 h54 h64 h80 h84 h107 h108 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s43197 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3375,Z7056,(R u1 Z3 1)⟩,⟨Z687,(R Z4303 u120 120),Z687,Z687⟩,⟨(R u84 Z1438 84),(R Z5229 u114 114),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u44 Z2252 44),(R Z5809 u107 107),(R u44 Z2252 44),(R u44 Z2252 44)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3589,Z7520,(R (R Z166 u20 20) u36 36)⟩,⟨Z935,(R Z4544 u120 120),Z935,Z935⟩,⟨Z1643,(R (R Z5384 u107 107) u114 114),Z1643,Z1643⟩,⟨(R (R Z2503 u80 80) u108 108),Z6126,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩⟩,⟨⟨(R u7 Z336 7),Z3800,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1077,Z4747,Z1077,Z1077⟩,⟨Z1856,(R Z5557 u107 107),Z1856,Z1856⟩,⟨Z2738,Z6430,Z2738,Z2738⟩⟩,⟨⟨Z509,Z4071,Z509,Z509⟩,⟨(R u121 Z1270 121),(R (R Z4891 u114 114) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u7 Z1996 7),(R Z5700 u36 36),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6783 u28 28) u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3424,Z7147,(R u65 Z21 65)⟩,⟨(R u7 Z720 7),Z4350,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1495 u125 125),Z5266,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2323,(R Z5847 u120 120),Z2323,Z2323⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3620,Z7721,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z998 84),(R Z4596 u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u65 Z1695 65),Z5424,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2576,Z6206,Z2576,Z2576⟩⟩,⟨⟨Z387,Z3861,Z387,Z387⟩,⟨(R Z1125 u118 118),(R Z4807 u114 114),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1894,(R Z5602 u114 114),Z1894,Z1894⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6522,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨Z551,Z4116,Z551,Z551⟩,⟨Z1328,Z4956,Z1328,Z1328⟩,⟨(R Z2053 u36 36),(R Z5732 u114 114),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R Z3118 u108 108),Z6892,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3469,(R Z7299 u80 80),(R u1 Z38 1)⟩,⟨Z777,(R Z4411 u120 120),Z777,Z777⟩,⟨Z1553,(R (R Z5300 u114 114) u120 120),Z1553,Z1553⟩,⟨(R u126 Z2386 126),Z5974,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨Z294,Z3690,Z294,Z294⟩,⟨(R u84 Z1014 84),(R Z4651 u114 114),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1743,(R Z5476 u107 107),Z1743,Z1743⟩,⟨Z2648,Z6290,Z2648,Z2648⟩⟩,⟨⟨Z452,Z3994,Z452,Z452⟩,⟨(R u71 Z1161 71),(R Z4845 u36 36),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1923,Z5636,Z1923,Z1923⟩,⟨Z2864,Z6598,Z2864,Z2864⟩⟩,⟨⟨Z602,Z4216,Z602,Z602⟩,⟨Z1373,Z5010,Z1373,Z1373⟩,⟨(R Z2082 u120 120),(R Z5757 u107 107),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u127 Z3255 127),Z6925,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3524,(R Z7356 u28 28),(R u65 Z70 65)⟩,⟨(R u65 Z856 65),(R Z4485 u36 36),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u127 Z1592 127),(R Z5353 u36 36),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2431,Z6046,Z2431,Z2431⟩⟩,⟨⟨(R u71 Z318 71),Z3739,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1047,(R Z4688 u114 114),Z1047,Z1047⟩,⟨(R Z1790 u36 36),(R Z5522 u36 36),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2667,Z6358,Z2667,Z2667⟩⟩,⟨⟨Z479,(R Z4027 u114 114),Z479,Z479⟩,⟨Z1206,Z4866,Z1206,Z1206⟩,⟨Z1965,(R (R Z5672 u36 36) u107 107),Z1965,Z1965⟩,⟨(R u57 Z2946 57),Z6682,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z649,Z4254,Z649,Z649⟩,⟨Z1421,(R Z5042 u114 114),Z1421,Z1421⟩,⟨(R Z2183 u108 108),(R Z5783 u120 120),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3319,Z6965,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3382,Z7062,(R u1 Z7 1)⟩,⟨(R Z700 u80 80),Z4315,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1447,(R Z5244 u120 120),Z1447,Z1447⟩,⟨(R u44 Z2261 44),(R Z5817 u114 114),(R u44 Z2261 44),(R u44 Z2261 44)⟩⟩,⟨⟨(R u84 Z184 84),Z3596,Z7587,(R u84 Z184 84)⟩,⟨(R Z942 u20 20),(R Z4556 u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1655 u80 80),Z5395,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u57 Z2509 57),Z6142,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z340 7),Z3824,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u54 Z1086 54),(R Z4775 u107 107),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R Z1865 u108 108),Z5568,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2764,Z6450,Z2764,Z2764⟩⟩,⟨⟨Z519,Z4084,Z519,Z519⟩,⟨(R u121 Z1277 121),(R Z4898 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2012 71),Z5709,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3022 57),(R Z6808 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3430,(R Z7178 u28 28),(R u65 Z26 65)⟩,⟨(R u71 Z742 71),Z4372,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1499 u125 125),Z5275,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2334,(R Z5855 u114 114),Z2334,Z2334⟩⟩,⟨⟨Z268,Z3637,(R Z7768 u28 28),Z268⟩,⟨(R u84 Z1002 84),(R (R Z4610 u107 107) u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u65 Z1703 65),Z5441,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2619,(R Z6234 u80 80),Z2619,Z2619⟩⟩,⟨⟨(R u1 Z398 1),Z3875,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1129,(R Z4817 u107 107),Z1129,Z1129⟩,⟨Z1899,Z5610,Z1899,Z1899⟩,⟨Z2825,(R Z6538 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u44 Z559 44),Z4195,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1339,(R Z4976 u120 120),Z1339,Z1339⟩,⟨Z2057,(R Z5738 u114 114),Z2057,Z2057⟩,⟨(R Z3123 u108 108),Z6896,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3475,Z7320,(R u1 Z42 1)⟩,⟨Z783,(R Z4435 u107 107),Z783,Z783⟩,⟨(R Z1577 u63 63),(R Z5307 u120 120),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u126 Z2393 126),(R Z5990 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨Z298,Z3696,Z298,Z298⟩,⟨(R u84 Z1018 84),Z4668,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1756,(R Z5485 u120 120),Z1756,Z1756⟩,⟨Z2655,(R Z6306 u80 80),Z2655,Z2655⟩⟩,⟨⟨Z459,Z4006,Z459,Z459⟩,⟨(R u71 Z1169 71),(R Z4850 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1928,(R Z5641 u114 114),Z1928,Z1928⟩,⟨(R u127 Z2869 127),Z6618,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z620,Z4223,Z620,Z620⟩,⟨Z1378,Z5017,Z1378,Z1378⟩,⟨(R u57 Z2095 57),Z5766,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z6933 u80 80),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3547,(R (R Z7413 u28 28) u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨Z882,(R (R Z4502 u36 36) u120 120),Z882,Z882⟩,⟨(R u127 Z1598 127),(R (R Z5360 u36 36) u120 120),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u127 Z2443 127),Z6066,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u71 Z322 71),Z3753,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1056,Z4702,Z1056,Z1056⟩,⟨Z1797,(R Z5536 u114 114),Z1797,Z1797⟩,⟨(R (R Z2689 u20 20) u36 36),Z6374,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨Z483,(R Z4038 u120 120),Z483,Z483⟩,⟨(R u84 Z1213 84),(R Z4871 u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z1974 u118 118),(R (R (R Z5677 u36 36) u107 107) u120 120),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2951 121),Z6713,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z653,Z4263,Z653,Z653⟩,⟨Z1426,(R Z5048 u120 120),Z1426,Z1426⟩,⟨(R Z2188 u108 108),(R (R Z5793 u107 107) u120 120),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3328,Z6990,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3388,(R (R Z7072 u28 28) u80 80),(R u1 Z13 1)⟩,⟨(R Z704 u80 80),Z4327,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5252 u36 36) u114 114),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u44 (R Z2268 u36 36) 44),(R Z5826 u114 114),(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩⟩,⟨⟨Z189,Z3611,(R Z7591 u28 28),Z189⟩,⟨(R u84 Z947 84),(R Z4566 u114 114),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1659,(R Z5404 u114 114),Z1659,Z1659⟩,⟨(R u121 Z2548 121),(R Z6174 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z344 7),Z3835,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u54 Z1095 54),Z4782,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R Z1869 u108 108),(R (R Z5574 u114 114) u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6482,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R Z541 u107 107),(R Z4098 u114 114),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1288,(R Z4934 u120 120),Z1288,Z1288⟩,⟨(R u71 Z2019 71),Z5715,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6884,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3446,(R Z7249 u28 28),(R u65 Z30 65)⟩,⟨(R u71 Z749 71),(R Z4386 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 Z1536 126),(R Z5283 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2344 u125 125),(R Z5863 u120 120),(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨Z286,Z3645,Z286,Z286⟩,⟨(R u84 Z1006 84),Z4623,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1729,(R Z5461 u120 120),Z1729,Z1729⟩,⟨Z2632,(R Z6254 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u65 Z422 65),Z3975,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1139 7),(R Z4829 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1905,(R Z5618 u107 107),Z1905,Z1905⟩,⟨Z2838,(R Z6558 u28 28),Z2838,Z2838⟩⟩,⟨⟨Z575,Z4203,Z575,Z575⟩,⟨Z1359,(R Z4988 u120 120),Z1359,Z1359⟩,⟨Z2069,(R Z5744 u120 120),Z2069,Z2069⟩,⟨(R u126 Z3205 126),Z6901,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3501,Z7334,(R u65 Z62 65)⟩,⟨(R u1 Z817 1),(R Z4447 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u127 Z1583 127),Z5325,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2402,Z6006,Z2402,Z2402⟩⟩,⟨⟨(R u7 Z306 7),Z3725,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1022 84),(R Z4678 u114 114),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1762 u114 114),(R Z5494 u114 114),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2659,(R Z6322 u80 80),Z2659,Z2659⟩⟩,⟨⟨Z467,Z4011,Z467,Z467⟩,⟨(R u71 Z1175 71),(R Z4856 u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1937,(R (R Z5657 u36 36) u114 114),Z1937,Z1937⟩,⟨Z2885,Z6634,Z2885,Z2885⟩⟩,⟨⟨Z629,(R Z4231 u114 114),Z629,Z629⟩,⟨Z1386,(R (R Z5023 u107 107) u114 114),Z1386,Z1386⟩,⟨(R u121 Z2126 121),(R Z5771 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z6938 u80 80),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3563,(R (R Z7447 u28 28) u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z892 84),(R Z4520 u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5367 u114 114),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u44 Z2461 44),Z6082,(R u44 Z2461 44),(R u44 Z2461 44)⟩⟩,⟨⟨(R u71 Z327 71),Z3760,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1064,Z4716,Z1064,Z1064⟩,⟨(R Z1816 u107 107),Z5544,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2700,Z6394,Z2700,Z2700⟩⟩,⟨⟨Z487,Z4055,Z487,Z487⟩,⟨(R u84 Z1225 84),Z4878,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1981 7),(R (R Z5687 u36 36) u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2956 121),Z6731,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4276,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1430,Z5195,Z1430,Z1430⟩,⟨Z2200,(R Z5798 u107 107),Z2200,Z2200⟩,⟨Z3351,Z7025,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3415,(R Z7079 u80 80),(R u1 Z17 1)⟩,⟨(R u7 Z713 7),Z4343,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1484,(R Z5259 u107 107),Z1484,Z1484⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5839 u114 114),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3615,(R Z7596 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z958,Z4582,Z958,Z958⟩,⟨(R u1 Z1674 1),Z5410,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u54 Z2561 54),Z6190,(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨(R u71 Z366 71),Z3854,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1108,(R Z4796 u120 120),Z1108,Z1108⟩,⟨Z1874,Z5582,Z1874,Z1874⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6502,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z546,Z4108,Z546,Z546⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z4946 u114 114),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2030,(R (R Z5722 u107 107) u120 120),Z2030,Z2030⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6888,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3452,(R Z7294 u80 80),(R u65 Z34 65)⟩,⟨Z770,Z4396,Z770,Z770⟩,⟨(R u126 Z1544 126),(R Z5295 u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2377 126),Z5958,(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨Z290,Z3661,Z290,Z290⟩,⟨(R u84 Z1010 84),(R Z4639 u120 120),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1736 u36 36),(R Z5470 u120 120),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2644,Z6270,Z2644,Z2644⟩⟩,⟨⟨(R u65 Z430 65),Z3984,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1146 7),(R (R Z4840 u36 36) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1914,(R Z5623 u107 107),Z1914,Z1914⟩,⟨(R Z2850 u63 63),Z6574,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R Z596 u108 108),Z4211,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1368,(R (R Z4999 u36 36) u120 120),Z1368,Z1368⟩,⟨Z2078,(R Z5750 u120 120),Z2078,Z2078⟩,⟨(R u127 Z3242 127),Z6919,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3517,Z7340,(R u65 Z66 65)⟩,⟨(R u65 Z845 65),(R Z4459 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u127 Z1588 127),(R Z5343 u107 107),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2426 u63 63),Z6026,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u7 Z314 7),Z3732,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1032,(R (R Z4683 u114 114) u120 120),Z1032,Z1032⟩,⟨Z1782,(R Z5500 u120 120),Z1782,Z1782⟩,⟨Z2663,(R Z6342 u80 80),Z2663,Z2663⟩⟩,⟨⟨Z473,Z4020,Z473,Z473⟩,⟨Z1191,(R Z4862 u114 114),Z1191,Z1191⟩,⟨Z1954,(R Z5665 u36 36),Z1954,Z1954⟩,⟨(R u54 Z2894 54),Z6654,(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨Z641,(R Z4243 u120 120),Z641,Z641⟩,⟨Z1390,Z5031,Z1390,Z1390⟩,⟨(R u44 Z2151 44),(R (R Z5776 u114 114) u120 120),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u126 Z3303 126),Z6953,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3570,(R Z7477 u80 80),(R Z162 u20 20)⟩,⟨(R u84 Z904 84),Z4534,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1633,(R Z5376 u114 114),Z1633,Z1633⟩,⟨Z2482,(R Z6110 u80 80),Z2482,Z2482⟩⟩,⟨⟨(R u71 Z332 71),Z3789,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1073,(R Z4724 u120 120),Z1073,Z1073⟩,⟨Z1848,(R Z5552 u107 107),Z1848,Z1848⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z6410 u28 28),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨Z491,Z4060,Z491,Z491⟩,⟨(R u57 Z1242 57),(R Z4886 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1990 7),(R (R Z5694 u36 36) u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),(R Z6749 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z683,Z4284,Z683,Z683⟩,⟨(R u84 Z1434 84),Z5206,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u44 Z2245 44),(R (R Z5803 u107 107) u114 114),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3357,Z7039,Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3376,Z7057,(R u1 Z4 1)⟩,⟨Z695,(R Z4304 u120 120),Z695,Z695⟩,⟨Z1439,(R Z5232 u120 120),Z1439,Z1439⟩,⟨(R u44 Z2254 44),(R (R Z5811 u107 107) u120 120),(R u44 Z2254 44),(R u44 Z2254 44)⟩⟩,⟨⟨(R u84 Z181 84),Z3591,(R Z7529 u28 28),(R u84 Z181 84)⟩,⟨(R Z938 u20 20),Z4546,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1650,(R (R Z5387 u107 107) u120 120),Z1650,Z1650⟩,⟨(R Z2504 u80 80),(R Z6130 u28 28),(R Z2504 u80 80),(R Z2504 u80 80)⟩⟩,⟨⟨(R u7 Z337 7),Z3818,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1079,(R Z4748 u120 120),Z1079,Z1079⟩,⟨Z1857,(R Z5560 u114 114),Z1857,Z1857⟩,⟨Z2757,Z6438,Z2757,Z2757⟩⟩,⟨⟨Z514,Z4079,Z514,Z514⟩,⟨(R u121 Z1271 121),(R Z4892 u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u7 Z1997 7),(R (R Z5702 u36 36) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3018,(R Z6788 u80 80),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3425,Z7158,(R u65 Z22 65)⟩,⟨(R u7 Z722 7),(R Z4358 u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1496 u125 125),(R Z5268 u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2325,(R Z5850 u120 120),Z2325,Z2325⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3632,(R Z7735 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z999 84),(R (R Z4598 u107 107) u114 114),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u65 Z1698 65),(R Z5428 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u54 Z2579 54),Z6210,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u1 Z389 1),Z3864,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1126 u118 118),Z4809,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1895,(R Z5605 u120 120),Z1895,Z1895⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6526,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u44 Z553 44),Z4191,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1336,(R Z4960 u114 114),Z1336,Z1336⟩,⟨Z2054,Z5734,Z2054,Z2054⟩,⟨Z3119,Z6893,Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3470,(R Z7300 u80 80),(R u1 Z39 1)⟩,⟨Z779,(R Z4412 u120 120),Z779,Z779⟩,⟨Z1554,(R Z5301 u114 114),Z1554,Z1554⟩,⟨(R u126 Z2388 126),Z5978,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨Z295,Z3691,Z295,Z295⟩,⟨(R u84 Z1015 84),(R Z4662 u120 120),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1749,(R Z5477 u107 107),Z1749,Z1749⟩,⟨Z2649,(R Z6294 u80 80),Z2649,Z2649⟩⟩,⟨⟨Z453,Z3996,Z453,Z453⟩,⟨(R u71 Z1163 71),(R (R Z4846 u36 36) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1924,(R Z5638 u114 114),Z1924,Z1924⟩,⟨(R u127 Z2865 127),Z6602,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z605,(R Z4218 u107 107),Z605,Z605⟩,⟨Z1375,(R Z5012 u107 107),Z1375,Z1375⟩,⟨Z2083,(R (R Z5758 u107 107) u120 120),Z2083,Z2083⟩,⟨(R u127 Z3256 127),Z6926,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3525,(R Z7360 u28 28),(R u65 Z71 65)⟩,⟨Z859,(R Z4486 u36 36),Z859,Z859⟩,⟨(R u127 Z1594 127),(R (R Z5354 u36 36) u107 107),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u127 Z2435 127),Z6054,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u71 Z319 71),Z3741,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1049,(R Z4698 u120 120),Z1049,Z1049⟩,⟨Z1791,(R (R Z5523 u36 36) u107 107),Z1791,Z1791⟩,⟨Z2668,(R Z6362 u28 28),Z2668,Z2668⟩⟩,⟨⟨Z480,(R Z4028 u114 114),Z480,Z480⟩,⟨(R Z1207 u20 20),(R Z4868 u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z1968,(R (R Z5673 u36 36) u107 107),Z1968,Z1968⟩,⟨(R u57 Z2947 57),Z6686,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z650,Z4255,Z650,Z650⟩,⟨(R u84 Z1422 84),(R Z5043 u114 114),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2185 u108 108),Z5784,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3321,(R Z6972 u28 28),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3384,(R Z7068 u80 80),(R u1 Z9 1)⟩,⟨(R Z701 u80 80),Z4316,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1458,Z5245,Z1458,Z1458⟩,⟨(R u44 (R Z2264 u36 36) 44),Z5818,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩⟩,⟨⟨Z185,Z3606,(R Z7588 u28 28),Z185⟩,⟨Z943,Z4559,Z943,Z943⟩,⟨(R Z1656 u80 80),(R Z5397 u114 114),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u57 Z2518 57),Z6146,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z341 7),Z3825,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1088,Z4777,Z1088,Z1088⟩,⟨(R Z1866 u108 108),(R Z5569 u120 120),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6454 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z522,(R Z4087 u107 107),Z522,Z522⟩,⟨(R u121 Z1279 121),(R Z4901 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2013 71),Z5710,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3032 57),Z6818,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3441,Z7182,(R u65 Z27 65)⟩,⟨(R u71 Z745 71),(R Z4375 u36 36),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1530 126),(R Z5278 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2336,(R (R Z5857 u114 114) u120 120),Z2336,Z2336⟩⟩,⟨⟨Z269,Z3641,Z7785,Z269⟩,⟨(R u84 Z1003 84),(R (R Z4612 u107 107) u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u65 Z1704 65),(R (R Z5448 u36 36) u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2620,Z6238,Z2620,Z2620⟩⟩,⟨⟨(R u65 Z415 65),Z3881,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1132 7),(R Z4820 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1900,(R Z5611 u114 114),Z1900,Z1900⟩,⟨Z2826,(R Z6542 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u44 Z561 44),Z4196,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1340,(R Z4979 u36 36),Z1340,Z1340⟩,⟨Z2058,(R Z5739 u114 114),Z2058,Z2058⟩,⟨(R u126 Z3200 126),Z6898,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3489,(R Z7322 u28 28),(R u1 Z43 1)⟩,⟨Z784,Z4439,Z784,Z784⟩,⟨(R Z1578 u63 63),Z5308,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u126 Z2394 126),Z5994,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u7 Z302 7),Z3708,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z1019 84),(R Z4674 u114 114),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1759 u114 114),(R Z5488 u114 114),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2656,(R (R Z6310 u28 28) u80 80),Z2656,Z2656⟩⟩,⟨⟨Z461,Z4007,Z461,Z461⟩,⟨(R u71 Z1171 71),Z4852,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u54 Z1930 54),(R Z5644 u120 120),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R Z2874 u120 120),Z6622,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z621,Z4224,Z621,Z621⟩,⟨Z1379,(R Z5018 u120 120),Z1379,Z1379⟩,⟨(R u121 Z2115 121),(R Z5768 u114 114),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u127 (R Z3260 u125 125) 127),(R Z6934 u80 80),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3548,(R Z7418 u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z885 u20 20),(R (R Z4504 u36 36) u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1600,(R Z5361 u36 36),Z1600,Z1600⟩,⟨(R Z2449 u107 107),Z6070,(R Z2449 u107 107),(R Z2449 u107 107)⟩⟩,⟨⟨(R u71 Z324 71),Z3754,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1058,(R Z4710 u120 120),Z1058,Z1058⟩,⟨(R Z1813 u107 107),(R Z5539 u120 120),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2690 u20 20) u36 36),Z6378,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨Z484,(R Z4039 u120 120),Z484,Z484⟩,⟨(R u84 Z1219 84),(R Z4872 u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z1975 u118 118),(R (R Z5678 u36 36) u107 107),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2952 121),Z6717,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z654,Z4271,Z654,Z654⟩,⟨Z1427,Z5049,Z1427,Z1427⟩,⟨(R u44 Z2194 44),(R Z5794 u107 107),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3331,(R Z6995 u28 28),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3390,(R Z7073 u80 80),(R u1 Z14 1)⟩,⟨Z705,Z4330,Z705,Z705⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5253 u36 36),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2295,(R Z5829 u120 120),Z2295,Z2295⟩⟩,⟨⟨Z194,Z3612,(R Z7592 u28 28),Z194⟩,⟨(R u84 Z948 84),(R Z4567 u114 114),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u1 Z1663 1),(R (R Z5405 u114 114) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2550 121),Z6178,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z361 71),Z3837,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1103,Z4789,Z1103,Z1103⟩,⟨(R Z1870 u108 108),(R Z5575 u114 114),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2771 u125 125),Z6486,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z543 u107 107),(R Z4099 u114 114),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1296,Z4935,Z1296,Z1296⟩,⟨(R u71 Z2021 71),(R Z5718 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3046 121),Z6885,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3447,(R Z7250 u28 28),(R u65 Z31 65)⟩,⟨(R u71 Z751 71),(R Z4387 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 Z1539 126),(R Z5286 u114 114),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2345 u125 125),(R Z5866 u120 120),(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨Z287,Z3647,Z287,Z287⟩,⟨(R u84 Z1007 84),(R Z4627 u114 114),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1733 u36 36),(R Z5464 u107 107),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2635,Z6258,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z424 65),Z3976,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1141 7),(R Z4832 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1908,(R (R Z5619 u107 107) u114 114),Z1908,Z1908⟩,⟨(R Z2847 u63 63),(R Z6562 u28 28),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z580,(R Z4206 u36 36),Z580,Z580⟩,⟨(R Z1363 u28 28),Z4989,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2071,Z5745,Z2071,Z2071⟩,⟨(R u126 Z3206 126),(R Z6907 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3503,Z7336,(R u65 Z63 65)⟩,⟨(R u1 Z823 1),(R Z4448 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1584,Z5329,Z1584,Z1584⟩,⟨(R Z2422 u63 63),Z6010,(R Z2422 u63 63),(R Z2422 u63 63)⟩⟩,⟨⟨(R u7 Z308 7),Z3726,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1023,(R Z4679 u114 114),Z1023,Z1023⟩,⟨(R Z1763 u114 114),(R Z5495 u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2660,(R Z6326 u80 80),Z2660,Z2660⟩⟩,⟨⟨Z469,Z4012,Z469,Z469⟩,⟨Z1177,Z4857,Z1177,Z1177⟩,⟨(R u54 Z1940 54),(R (R Z5660 u36 36) u120 120),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z2888,Z6642,Z2888,Z2888⟩⟩,⟨⟨Z631,(R Z4232 u114 114),Z631,Z631⟩,⟨Z1387,(R Z5025 u107 107),Z1387,Z1387⟩,⟨(R u121 Z2128 121),Z5772,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z6939 u80 80),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3564,(R (R Z7451 u28 28) u80 80),(R u71 (R u65 Z126 65) 71)⟩,⟨Z895,Z4523,Z895,Z895⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5370 u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2463,Z6094,Z2463,Z2463⟩⟩,⟨⟨(R u71 Z329 71),Z3763,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1067,(R Z4721 u120 120),Z1067,Z1067⟩,⟨(R Z1817 u107 107),(R Z5545 u114 114),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u84 Z2701 84),Z6398,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z488,Z4056,Z488,Z488⟩,⟨(R Z1232 u120 120),(R Z4883 u114 114),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u7 Z1984 7),(R (R Z5690 u36 36) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2957 121),(R Z6733 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4278 u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u84 Z1431 84),Z5201,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2206,(R (R Z5799 u107 107) u120 120),Z2206,Z2206⟩,⟨Z3352,Z7026,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3417,(R Z7097 u28 28),(R u1 Z18 1)⟩,⟨(R u7 Z714 7),(R Z4346 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1485,Z5261,Z1485,Z1485⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5840 u114 114) u120 120),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3616,Z7641,(R u7 (R u1 Z207 1) 7)⟩,⟨Z961,Z4584,Z961,Z961⟩,⟨(R u65 Z1689 65),(R Z5412 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u54 Z2567 54),(R Z6194 u28 28),(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u71 Z367 71),Z3858,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1114,Z4797,Z1114,Z1114⟩,⟨Z1876,(R Z5584 u120 120),Z1876,Z1876⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6506,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z547,(R Z4110 u120 120),Z547,Z547⟩,⟨Z1317,(R Z4949 u120 120),Z1317,Z1317⟩,⟨Z2038,(R Z5723 u107 107),Z2038,Z2038⟩,⟨(R u121 Z3059 121),Z6889,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨Z35,Z3454,(R Z7295 u80 80),Z35⟩,⟨Z771,(R Z4399 u114 114),Z771,Z771⟩,⟨(R u126 Z1545 126),Z5296,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2380 126),Z5962,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨Z291,Z3663,Z291,Z291⟩,⟨(R u84 Z1011 84),(R Z4640 u120 120),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z1738 u36 36),Z5471,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2645,Z6274,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z431 65),Z3986,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1148 7),(R Z4842 u36 36),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1919,(R Z5629 u120 120),Z1919,Z1919⟩,⟨(R Z2851 u63 63),Z6578,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z4212,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1369,(R Z5000 u36 36),Z1369,Z1369⟩,⟨(R Z2079 u120 120),(R Z5754 u107 107),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u127 Z3245 127),Z6920,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3519,Z7341,(R u65 Z67 65)⟩,⟨(R u65 Z847 65),(R Z4473 u36 36),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u127 Z1589 127),Z5345,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2427 u63 63),Z6030,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u7 Z315 7),Z3733,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1038,(R (R Z4684 u114 114) u120 120),Z1038,Z1038⟩,⟨(R Z1787 u36 36),(R Z5503 u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2664,(R Z6346 u80 80),Z2664,Z2664⟩⟩,⟨⟨Z476,Z4023,Z476,Z476⟩,⟨Z1197,Z4863,Z1197,Z1197⟩,⟨Z1955,(R (R Z5666 u36 36) u114 114),Z1955,Z1955⟩,⟨Z2897,Z6666,Z2897,Z2897⟩⟩,⟨⟨Z644,(R Z4244 u120 120),Z644,Z644⟩,⟨Z1391,(R Z5036 u114 114),Z1391,Z1391⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5777 u114 114),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3306 126),Z6957,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3572,(R Z7491 u28 28),(R Z163 u36 36)⟩,⟨Z907,Z4540,Z907,Z907⟩,⟨Z1634,(R Z5379 u120 120),Z1634,Z1634⟩,⟨Z2488,Z6114,Z2488,Z2488⟩⟩,⟨⟨(R u71 Z333 71),Z3793,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1074,Z4741,Z1074,Z1074⟩,⟨Z1850,(R (R Z5553 u107 107) u114 114),Z1850,Z1850⟩,⟨Z2719,Z6414,Z2719,Z2719⟩⟩,⟨⟨Z492,Z4063,Z492,Z492⟩,⟨(R u57 Z1248 57),Z4887,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1992 7),(R (R (R Z5695 u36 36) u114 114) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6754 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z684,(R Z4290 u114 114),Z684,Z684⟩,⟨(R u84 Z1435 84),(R Z5216 u114 114),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u44 Z2246 44),(R (R (R Z5804 u107 107) u114 114) u120 120),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3359,(R Z7043 u28 28),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3378,(R Z7058 u28 28),(R u1 Z5 1)⟩,⟨Z696,Z4306,Z696,Z696⟩,⟨(R u84 Z1440 84),Z5233,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u44 Z2255 44),(R Z5812 u107 107),(R u44 Z2255 44),(R u44 Z2255 44)⟩⟩,⟨⟨Z182,Z3593,(R Z7568 u28 28),Z182⟩,⟨(R Z940 u20 20),(R Z4554 u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1653 u80 80),(R Z5388 u107 107),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2505 u80 80) u108 108),Z6134,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩⟩,⟨⟨(R u7 Z338 7),Z3821,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u54 Z1080 54),Z4749,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1860,(R Z5563 u120 120),Z1860,Z1860⟩,⟨Z2758,Z6442,Z2758,Z2758⟩⟩,⟨⟨Z515,Z4082,Z515,Z515⟩,⟨(R u121 Z1274 121),(R Z4895 u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2007 71),(R (R Z5705 u36 36) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3020 57),Z6794,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3427,Z7164,(R u65 Z23 65)⟩,⟨(R u7 Z723 7),Z4362,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1497 u125 125),(R Z5271 u114 114),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2330,(R Z5853 u114 114),Z2330,Z2330⟩⟩,⟨⟨Z247,Z3633,(R Z7739 u28 28),Z247⟩,⟨(R u84 Z1000 84),(R (R Z4599 u107 107) u114 114),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u65 Z1700 65),Z5429,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2584 u58 58),Z6214,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u1 Z392 1),Z3866,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1127 u118 118),Z4811,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1897,Z5606,Z1897,Z1897⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6530,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u44 Z555 44),Z4192,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1337,(R Z4963 u120 120),Z1337,Z1337⟩,⟨(R Z2055 u36 36),(R Z5735 u120 120),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R Z3120 u108 108),Z6894,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3471,(R Z7301 u80 80),(R u1 Z40 1)⟩,⟨Z780,Z4416,Z780,Z780⟩,⟨Z1556,(R Z5304 u120 120),Z1556,Z1556⟩,⟨(R u126 Z2390 126),Z5982,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨Z296,Z3692,Z296,Z296⟩,⟨(R u84 Z1016 84),(R Z4663 u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1751,(R (R Z5478 u107 107) u120 120),Z1751,Z1751⟩,⟨Z2651,(R Z6298 u80 80),Z2651,Z2651⟩⟩,⟨⟨Z456,Z3999,Z456,Z456⟩,⟨(R u71 Z1165 71),(R Z4847 u36 36),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1925,(R Z5639 u114 114),Z1925,Z1925⟩,⟨(R u127 Z2866 127),Z6606,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z609,(R Z4219 u107 107),Z609,Z609⟩,⟨Z1376,Z5014,Z1376,Z1376⟩,⟨(R u57 Z2086 57),(R Z5759 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u127 Z3257 127),Z6930,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z88,Z3545,Z7364,Z88⟩,⟨Z864,(R (R Z4490 u36 36) u114 114),Z864,Z864⟩,⟨(R u127 Z1595 127),(R Z5356 u36 36),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u127 Z2437 127),Z6058,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨(R u71 Z320 71),Z3750,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1053,(R Z4699 u120 120),Z1053,Z1053⟩,⟨Z1792,(R (R Z5526 u36 36) u114 114),Z1792,Z1792⟩,⟨Z2671,Z6366,Z2671,Z2671⟩⟩,⟨⟨Z481,Z4030,Z481,Z481⟩,⟨(R u84 Z1209 84),(R Z4869 u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z1971 u118 118),(R (R (R Z5674 u36 36) u107 107) u114 114),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6702,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z651,Z4259,Z651,Z651⟩,⟨Z1423,(R (R Z5044 u114 114) u120 120),Z1423,Z1423⟩,⟨(R Z2186 u108 108),(R Z5786 u120 120),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3322,Z6976,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3385,(R Z7069 u80 80),(R u1 Z11 1)⟩,⟨(R Z702 u80 80),Z4319,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1461,(R Z5248 u36 36),Z1461,Z1461⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z5820 u120 120),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩⟩,⟨⟨(R u84 Z186 84),Z3609,(R Z7589 u28 28),(R u84 Z186 84)⟩,⟨(R u84 Z944 84),Z4562,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1657 u80 80),(R Z5400 u120 120),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u121 Z2544 121),Z6150,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z342 7),Z3830,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u54 Z1089 54),(R Z4778 u114 114),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1867,(R Z5572 u114 114),Z1867,Z1867⟩,⟨(R (R Z2767 u118 118) u125 125),Z6458,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z525,Z4091,Z525,Z525⟩,⟨(R u121 Z1280 121),Z4921,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2016 71),(R Z5711 u114 114),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3033 57),(R Z6846 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3443,(R (R Z7192 u28 28) u80 80),(R u65 Z28 65)⟩,⟨(R u71 Z746 71),Z4379,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 Z1533 126),(R (R Z5279 u107 107) u114 114),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2339,(R Z5858 u114 114),Z2339,Z2339⟩⟩,⟨⟨Z270,Z3642,Z7809,Z270⟩,⟨(R u84 Z1004 84),(R Z4614 u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1706,(R (R Z5451 u36 36) u120 120),Z1706,Z1706⟩,⟨Z2623,Z6242,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z418 65),Z3898,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1135 7),(R Z4823 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1902,(R Z5614 u120 120),Z1902,Z1902⟩,⟨Z2828,(R Z6546 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u44 Z564 44),Z4199,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1341,(R Z4982 u107 107),Z1341,Z1341⟩,⟨Z2061,(R (R Z5740 u114 114) u120 120),Z2061,Z2061⟩,⟨(R u126 Z3202 126),Z6899,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3498,Z7332,(R u1 Z44 1)⟩,⟨Z811,Z4443,Z811,Z811⟩,⟨(R Z1579 u63 63),(R Z5310 u120 120),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2396,Z5998,Z2396,Z2396⟩⟩,⟨⟨(R u7 Z304 7),Z3713,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1020 84),(R Z4675 u114 114),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1760,(R Z5491 u120 120),Z1760,Z1760⟩,⟨Z2657,(R Z6314 u80 80),Z2657,Z2657⟩⟩,⟨⟨Z462,Z4008,Z462,Z462⟩,⟨(R u71 Z1172 71),(R Z4853 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1931,(R Z5647 u120 120),Z1931,Z1931⟩,⟨(R u54 Z2881 54),Z6626,(R u54 Z2881 54),(R u54 Z2881 54)⟩⟩,⟨⟨Z625,Z4227,Z625,Z625⟩,⟨Z1384,Z5019,Z1384,Z1384⟩,⟨(R u121 Z2117 121),Z5769,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R (R Z6936 u28 28) u80 80),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3550,(R (R Z7445 u28 28) u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z887 u20 20),(R Z4506 u36 36),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1606,(R Z5364 u107 107),Z1606,Z1606⟩,⟨Z2454,Z6074,Z2454,Z2454⟩⟩,⟨⟨(R u71 Z325 71),Z3756,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1060,(R Z4711 u120 120),Z1060,Z1060⟩,⟨Z1814,Z5540,Z1814,Z1814⟩,⟨(R (R Z2691 u20 20) u36 36),Z6382,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨Z485,Z4042,Z485,Z485⟩,⟨(R u84 Z1220 84),(R (R Z4873 u107 107) u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z1976 u118 118),(R (R Z5681 u36 36) u114 114),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2953 121),Z6719,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z657,Z4274,Z657,Z657⟩,⟨(R u84 Z1428 84),(R Z5051 u120 120),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u44 Z2196 44),(R (R Z5796 u107 107) u114 114),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3333,(R Z6999 u28 28),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3412,(R Z7075 u80 80),(R u1 Z15 1)⟩,⟨(R u7 Z707 7),(R Z4334 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1475,(R (R Z5255 u36 36) u120 120),Z1475,Z1475⟩,⟨Z2310,(R Z5835 u120 120),Z2310,Z2310⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3613,(R Z7594 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z950 84),Z4576,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u1 Z1666 1),(R Z5406 u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2551 121),Z6182,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z363 71),Z3839,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1105,(R Z4790 u107 107),Z1105,Z1105⟩,⟨Z1871,(R Z5578 u120 120),Z1871,Z1871⟩,⟨(R u62 (R u54 Z2774 54) 62),(R Z6494 u28 28),(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨(R Z544 u107 107),(R Z4100 u114 114),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z4941,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u71 Z2022 71),(R (R Z5719 u107 107) u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3048 121),(R Z6886 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3449,(R Z7255 u28 28),(R u65 Z32 65)⟩,⟨Z761,(R Z4388 u107 107),Z761,Z761⟩,⟨(R u126 Z1541 126),(R Z5292 u114 114),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2346 u125 125),(R Z5869 u120 120),(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨Z288,Z3649,Z288,Z288⟩,⟨(R u84 Z1008 84),(R Z4628 u114 114),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1734 u36 36),Z5466,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2642,Z6262,Z2642,Z2642⟩⟩,⟨⟨(R u65 Z427 65),Z3982,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1143 7),Z4836,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1909,(R Z5621 u107 107),Z1909,Z1909⟩,⟨Z2848,(R Z6566 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z4208 u36 36),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R Z1364 u28 28),(R Z4992 u36 36),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2074,(R Z5747 u120 120),Z2074,Z2074⟩,⟨(R u126 Z3209 126),(R Z6917 u80 80),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3505,Z7337,(R u65 Z64 65)⟩,⟨(R u65 Z840 65),Z4455,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1585,(R Z5337 u120 120),Z1585,Z1585⟩,⟨Z2423,Z6018,Z2423,Z2423⟩⟩,⟨⟨(R u7 Z309 7),Z3727,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1025,(R Z4680 u114 114),Z1025,Z1025⟩,⟨(R Z1764 u114 114),(R (R Z5496 u114 114) u120 120),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2661,(R Z6330 u80 80),Z2661,Z2661⟩⟩,⟨⟨Z470,(R Z4014 u107 107),Z470,Z470⟩,⟨Z1182,(R Z4859 u107 107),Z1182,Z1182⟩,⟨Z1951,(R (R Z5663 u36 36) u107 107),Z1951,Z1951⟩,⟨(R u54 Z2890 54),Z6646,(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨Z632,Z4240,Z632,Z632⟩,⟨Z1388,(R (R Z5026 u107 107) u120 120),Z1388,Z1388⟩,⟨(R Z2131 u107 107),(R Z5774 u114 114),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z6947,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3566,(R Z7463 u80 80),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z901 84),(R Z4530 u114 114),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5371,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u44 Z2472 44),Z6098,(R u44 Z2472 44),(R u44 Z2472 44)⟩⟩,⟨⟨(R u71 Z330 71),Z3776,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1070,(R Z4722 u120 120),Z1070,Z1070⟩,⟨Z1845,(R Z5548 u120 120),Z1845,Z1845⟩,⟨(R u84 Z2702 84),Z6402,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨Z489,Z4058,Z489,Z489⟩,⟨Z1235,Z4884,Z1235,Z1235⟩,⟨(R u7 Z1986 7),(R Z5691 u36 36),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2961 121),Z6734,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4279 u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1432,(R Z5202 u114 114),Z1432,Z1432⟩,⟨Z2207,(R Z5800 u107 107),Z2207,Z2207⟩,⟨Z3353,Z7037,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3420,Z7112,(R u65 Z19 65)⟩,⟨(R u7 Z716 7),(R Z4347 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1487,(R Z5262 u114 114),Z1487,Z1487⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5841 u114 114),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3618,(R Z7650 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z969,(R Z4594 u107 107),Z969,Z969⟩,⟨(R u65 Z1692 65),Z5413,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u54 Z2572 54),Z6198,(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u71 Z370 71),Z3859,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1116,Z4803,Z1116,Z1116⟩,⟨Z1879,(R (R Z5592 u36 36) u114 114),Z1879,Z1879⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6510,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨Z548,(R Z4111 u120 120),Z548,Z548⟩,⟨Z1322,Z4950,Z1322,Z1322⟩,⟨Z2044,(R Z5726 u114 114),Z2044,Z2044⟩,⟨Z3071,Z6890,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3456,(R Z7296 u80 80),(R u1 Z36 1)⟩,⟨Z773,(R Z4400 u114 114),Z773,Z773⟩,⟨(R u126 Z1546 126),(R Z5298 u114 114),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2382 126),Z5966,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨Z292,Z3670,Z292,Z292⟩,⟨(R u84 Z1012 84),Z4644,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1739,(R Z5474 u107 107),Z1739,Z1739⟩,⟨Z2646,Z6282,Z2646,Z2646⟩⟩,⟨⟨Z436,Z3988,Z436,Z436⟩,⟨(R u7 Z1149 7),(R (R Z4843 u36 36) u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1920,(R Z5632 u114 114),Z1920,Z1920⟩,⟨(R u127 Z2862 127),Z6582,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z4214,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1370,(R Z5006 u114 114),Z1370,Z1370⟩,⟨(R Z2080 u120 120),(R (R Z5755 u107 107) u114 114),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u127 Z3246 127),(R Z6922 u28 28),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3521,Z7342,(R u65 Z68 65)⟩,⟨(R u65 Z849 65),(R Z4474 u36 36),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1590,(R Z5349 u120 120),Z1590,Z1590⟩,⟨Z2429,Z6038,Z2429,Z2429⟩⟩,⟨⟨(R u7 Z316 7),Z3735,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1044,(R Z4686 u114 114),Z1044,Z1044⟩,⟨(R Z1788 u36 36),(R Z5506 u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2665,Z6350,Z2665,Z2665⟩⟩,⟨⟨Z477,Z4024,Z477,Z477⟩,⟨(R Z1203 u20 20),Z4864,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1957,(R (R Z5669 u36 36) u120 120),Z1957,Z1957⟩,⟨(R u57 Z2940 57),Z6670,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z646,Z4246,Z646,Z646⟩,⟨Z1392,Z5038,Z1392,Z1392⟩,⟨Z2171,(R Z5780 u120 120),Z2171,Z2171⟩,⟨Z3317,Z6958,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3574,Z7506,(R (R Z164 u20 20) u36 36)⟩,⟨(R Z915 u114 114),(R Z4542 u120 120),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1637,Z5380,Z1637,Z1637⟩,⟨(R Z2501 u108 108),Z6118,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨Z334,Z3795,Z334,Z334⟩,⟨Z1075,Z4744,Z1075,Z1075⟩,⟨Z1851,(R Z5555 u107 107),Z1851,Z1851⟩,⟨(R u54 Z2729 54),Z6418,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨Z493,Z4067,Z493,Z493⟩,⟨(R u121 Z1265 121),(R Z4889 u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1993 7),(R (R Z5696 u36 36) u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6767,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z685,(R Z4291 u114 114),Z685,Z685⟩,⟨Z1436,(R Z5219 u120 120),Z1436,Z1436⟩,⟨(R u44 Z2248 44),(R (R Z5805 u107 107) u114 114),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3372,Z7054,Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3380,Z7061,(R u1 Z6 1)⟩,⟨(R Z699 u80 80),Z4308,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1443,(R Z5241 u114 114),Z1443,Z1443⟩,⟨(R u44 Z2258 44),(R (R Z5814 u107 107) u120 120),(R u44 Z2258 44),(R u44 Z2258 44)⟩⟩,⟨⟨(R u84 Z183 84),Z3595,(R Z7578 u28 28),(R u84 Z183 84)⟩,⟨(R Z941 u20 20),(R Z4555 u107 107),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1654,(R Z5394 u120 120),Z1654,Z1654⟩,⟨(R (R Z2506 u80 80) u108 108),Z6138,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩⟩,⟨⟨(R u7 Z339 7),Z3823,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1082,Z4774,Z1082,Z1082⟩,⟨Z1863,(R Z5566 u114 114),Z1863,Z1863⟩,⟨Z2761,Z6446,Z2761,Z2761⟩⟩,⟨⟨Z518,Z4083,Z518,Z518⟩,⟨(R u121 Z1276 121),Z4896,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2010 71),(R Z5708 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3021 57),Z6795,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3428,Z7176,(R u65 Z25 65)⟩,⟨(R u7 Z725 7),Z4371,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1498 u125 125),(R Z5274 u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2332,(R (R Z5854 u114 114) u120 120),Z2332,Z2332⟩⟩,⟨⟨Z267,Z3635,(R Z7753 u28 28),Z267⟩,⟨(R u84 Z1001 84),(R Z4608 u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u65 Z1701 65),(R Z5437 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,Z6226,Z2613,Z2613⟩⟩,⟨⟨(R u1 Z396 1),Z3868,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1128 u118 118),Z4816,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1898,(R Z5608 u107 107),Z1898,Z1898⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z6534 u28 28),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z557,Z4194,Z557,Z557⟩,⟨Z1338,Z4964,Z1338,Z1338⟩,⟨(R Z2056 u36 36),Z5736,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R Z3121 u108 108),Z6895,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3472,Z7314,(R u1 Z41 1)⟩,⟨Z782,Z4431,Z782,Z782⟩,⟨Z1574,Z5305,Z1574,Z1574⟩,⟨(R u126 Z2391 126),Z5986,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z297,Z3694,Z297,Z297⟩,⟨(R u84 Z1017 84),Z4666,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1753,(R Z5479 u107 107),Z1753,Z1753⟩,⟨Z2652,(R Z6302 u80 80),Z2652,Z2652⟩⟩,⟨⟨Z457,(R Z4002 u36 36),Z457,Z457⟩,⟨(R u71 Z1167 71),Z4849,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u54 Z1927 54),(R (R Z5640 u114 114) u120 120),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u127 Z2868 127),Z6610,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z615,(R Z4220 u107 107),Z615,Z615⟩,⟨Z1377,(R Z5015 u114 114),Z1377,Z1377⟩,⟨(R u57 Z2089 57),(R Z5765 u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 (R Z3258 u125 125) 127),Z6931,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3546,Z7385,(R u7 (R u1 Z89 1) 7)⟩,⟨Z873,(R Z4494 u36 36),Z873,Z873⟩,⟨(R u127 Z1597 127),(R (R Z5357 u36 36) u114 114),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 Z2441 127),(R Z6062 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u71 Z321 71),Z3752,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1054,(R Z4700 u120 120),Z1054,Z1054⟩,⟨Z1794,(R (R Z5529 u36 36) u120 120),Z1794,Z1794⟩,⟨Z2677,Z6370,Z2677,Z2677⟩⟩,⟨⟨Z482,Z4036,Z482,Z482⟩,⟨Z1210,(R (R Z4870 u107 107) u114 114),Z1210,Z1210⟩,⟨(R Z1973 u118 118),(R (R Z5676 u36 36) u107 107),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2949 121),Z6710,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z652,Z4260,Z652,Z652⟩,⟨(R u84 Z1425 84),(R Z5045 u114 114),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2187,(R (R Z5790 u107 107) u114 114),Z2187,Z2187⟩,⟨Z3326,Z6980,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3386,(R Z7070 u80 80),(R u1 Z12 1)⟩,⟨Z703,Z4326,Z703,Z703⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5249 u36 36) u107 107),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u44 (R Z2267 u36 36) 44),(R (R Z5825 u114 114) u120 120),(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩⟩,⟨⟨(R u84 Z187 84),Z3610,(R Z7590 u28 28),(R u84 Z187 84)⟩,⟨(R u84 Z945 84),Z4564,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1658 u80 80),(R Z5403 u114 114),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u121 Z2547 121),Z6162,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z343 7),Z3833,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u54 Z1092 54),(R Z4781 u120 120),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R Z1868 u108 108),(R Z5573 u114 114),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6474,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z540,Z4095,Z540,Z540⟩,⟨Z1282,(R Z4931 u114 114),Z1282,Z1282⟩,⟨(R u71 Z2018 71),(R Z5714 u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3034 57),(R Z6847 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3445,(R Z7217 u28 28),(R u65 Z29 65)⟩,⟨(R u71 Z748 71),Z4383,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 Z1535 126),(R (R Z5282 u107 107) u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2342 u125 125),(R (R Z5860 u114 114) u120 120),(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨Z271,Z3644,Z271,Z271⟩,⟨(R u84 Z1005 84),(R Z4616 u107 107),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1712,(R Z5458 u114 114),Z1712,Z1712⟩,⟨Z2630,Z6250,Z2630,Z2630⟩⟩,⟨⟨(R u65 Z421 65),Z3974,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1137 7),Z4828,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1903,Z5615,Z1903,Z1903⟩,⟨Z2832,(R Z6550 u28 28),Z2832,Z2832⟩⟩,⟨⟨Z574,Z4200,Z574,Z574⟩,⟨Z1358,(R Z4985 u114 114),Z1358,Z1358⟩,⟨Z2067,(R Z5741 u114 114),Z2067,Z2067⟩,⟨(R u126 Z3203 126),Z6900,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3500,(R Z7333 u28 28),(R u1 Z45 1)⟩,⟨(R u1 Z814 1),(R Z4446 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1580,(R Z5324 u120 120),Z1580,Z1580⟩,⟨Z2401,Z6002,Z2401,Z2401⟩⟩,⟨⟨(R u7 Z305 7),Z3715,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1021 84),(R Z4676 u114 114),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1761 u114 114),Z5492,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2658,(R Z6318 u80 80),Z2658,Z2658⟩⟩,⟨⟨Z464,Z4010,Z464,Z464⟩,⟨(R u71 Z1174 71),Z4855,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u54 Z1936 54),(R Z5650 u120 120),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z2884,Z6630,Z2884,Z2884⟩⟩,⟨⟨Z628,Z4228,Z628,Z628⟩,⟨Z1385,(R Z5022 u107 107),Z1385,Z1385⟩,⟨(R u121 Z2119 121),Z5770,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z6937 u80 80),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3551,(R (R Z7446 u28 28) u80 80),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z891 84),Z4515,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1614,Z5365,Z1614,Z1614⟩,⟨(R u44 Z2459 44),Z6078,(R u44 Z2459 44),(R u44 Z2459 44)⟩⟩,⟨⟨(R u71 Z326 71),Z3757,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1062,(R Z4712 u120 120),Z1062,Z1062⟩,⟨(R Z1815 u107 107),(R Z5542 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z2692 u20 20) u36 36),Z6390,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨Z486,Z4044,Z486,Z486⟩,⟨Z1222,(R Z4874 u107 107),Z1222,Z1222⟩,⟨Z1977,(R (R Z5684 u36 36) u120 120),Z1977,Z1977⟩,⟨(R u121 Z2955 121),Z6720,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z663,Z4275,Z663,Z663⟩,⟨(R u84 Z1429 84),(R Z5054 u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u44 Z2198 44),(R Z5797 u107 107),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3341,Z7016,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3413,(R Z7077 u80 80),(R u1 Z16 1)⟩,⟨(R u7 Z710 7),Z4339,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1481,Z5258,Z1481,Z1481⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5838 u114 114),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3614,(R Z7595 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z952 84),(R Z4578 u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u1 Z1672 1),(R Z5409 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2556 u114 114),Z6186,(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨(R u71 Z364 71),Z3841,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1107,(R Z4793 u114 114),Z1107,Z1107⟩,⟨Z1873,(R Z5581 u120 120),Z1873,Z1873⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6498,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R Z545 u107 107),Z4107,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z4942,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u71 Z2023 71),(R Z5721 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6887,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3451,(R Z7293 u80 80),(R u65 Z33 65)⟩,⟨Z769,Z4391,Z769,Z769⟩,⟨(R u126 Z1542 126),Z5294,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2347 u125 125),Z5954,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨Z289,Z3651,Z289,Z289⟩,⟨(R u84 Z1009 84),Z4636,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1735 u36 36),(R Z5467 u114 114),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2643,Z6266,Z2643,Z2643⟩⟩,⟨⟨(R u65 Z428 65),Z3983,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1145 7),(R Z4839 u36 36),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1911,(R (R Z5622 u107 107) u120 120),Z1911,Z1911⟩,⟨(R Z2849 u63 63),Z6570,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z4210,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R Z1365 u28 28),(R (R Z4996 u36 36) u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2077 u120 120),Z5748,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z6918,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3506,Z7338,(R u65 Z65 65)⟩,⟨(R u65 Z843 65),(R Z4458 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u127 Z1586 127),Z5338,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2425 u63 63),Z6022,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R u7 Z310 7),Z3729,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1028,(R (R Z4682 u114 114) u120 120),Z1028,Z1028⟩,⟨Z1765,(R Z5497 u114 114),Z1765,Z1765⟩,⟨Z2662,(R Z6338 u80 80),Z2662,Z2662⟩⟩,⟨⟨Z472,Z4019,Z472,Z472⟩,⟨Z1184,Z4861,Z1184,Z1184⟩,⟨Z1952,(R Z5664 u36 36),Z1952,Z1952⟩,⟨(R u54 Z2891 54),Z6650,(R u54 Z2891 54),(R u54 Z2891 54)⟩⟩,⟨⟨Z635,(R Z4242 u120 120),Z635,Z635⟩,⟨Z1389,(R Z5027 u107 107),Z1389,Z1389⟩,⟨Z2136,(R Z5775 u114 114),Z2136,Z2136⟩,⟨(R u126 Z3302 126),Z6950,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨Z141,Z3569,(R Z7465 u80 80),Z141⟩,⟨(R u84 Z902 84),(R Z4532 u114 114),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5373 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6102,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z3784,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1072,(R Z4723 u120 120),Z1072,Z1072⟩,⟨Z1847,Z5549,Z1847,Z1847⟩,⟨(R u84 Z2712 84),Z6406,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨Z490,Z4059,Z490,Z490⟩,⟨(R u57 Z1239 57),Z4885,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1987 7),(R (R Z5693 u36 36) u114 114),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2962 121),(R Z6738 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4283,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1433,(R Z5205 u120 120),Z1433,Z1433⟩,⟨(R u44 Z2243 44),(R (R Z5802 u107 107) u114 114),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3355,(R Z7038 u80 80),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3422,Z7146,(R u65 Z20 65)⟩,⟨(R u7 Z719 7),(R Z4348 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1490,(R Z5265 u120 120),Z1490,Z1490⟩,⟨(R Z2321 u61 61),(R Z5844 u120 120),(R Z2321 u61 61),(R Z2321 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3619,(R Z7691 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z997 84),(R Z4595 u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u65 Z1694 65),(R Z5415 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u54 Z2573 54),Z6202,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R Z386 u80 80),Z3860,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1124 u118 118),(R Z4804 u107 107),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1893,(R (R Z5595 u36 36) u120 120),Z1893,Z1893⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6514,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨(R u44 Z550 44),Z4114,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1326,Z4953,Z1326,Z1326⟩,⟨(R Z2052 u36 36),(R Z5729 u120 120),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6891 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3458,(R (R Z7297 u28 28) u80 80),(R u1 Z37 1)⟩,⟨Z774,(R Z4410 u120 120),Z774,Z774⟩,⟨Z1547,(R Z5299 u114 114),Z1547,Z1547⟩,⟨(R u126 Z2384 126),(R Z5970 u80 80),(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨Z293,Z3689,Z293,Z293⟩,⟨(R u84 Z1013 84),(R Z4650 u114 114),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1740,(R (R Z5475 u107 107) u114 114),Z1740,Z1740⟩,⟨Z2647,Z6286,Z2647,Z2647⟩⟩,⟨⟨Z440,Z3990,Z440,Z440⟩,⟨(R u71 Z1158 71),(R Z4844 u36 36),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1921,(R Z5635 u120 120),Z1921,Z1921⟩,⟨Z2863,Z6594,Z2863,Z2863⟩⟩,⟨⟨Z599,Z4215,Z599,Z599⟩,⟨Z1372,(R Z5009 u120 120),Z1372,Z1372⟩,⟨(R Z2081 u120 120),(R Z5756 u107 107),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u127 Z3254 127),Z6924,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3522,Z7347,(R u65 Z69 65)⟩,⟨(R u65 Z854 65),(R (R Z4478 u36 36) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1591,Z5350,Z1591,Z1591⟩,⟨(R u127 Z2430 127),(R Z6042 u80 80),(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨(R u7 Z317 7),Z3737,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1046,(R Z4687 u114 114),Z1046,Z1046⟩,⟨(R Z1789 u36 36),(R Z5518 u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2666,Z6354,Z2666,Z2666⟩⟩,⟨⟨Z478,(R Z4026 u114 114),Z478,Z478⟩,⟨(R Z1205 u20 20),(R Z4865 u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1963,(R Z5670 u36 36),Z1963,Z1963⟩,⟨(R u57 Z2941 57),Z6678,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z647,Z4248,Z647,Z647⟩,⟨Z1393,Z5040,Z1393,Z1393⟩,⟨Z2180,Z5781,Z2180,Z2180⟩,⟨Z3318,(R Z6961 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3575,Z7510,(R (R Z165 u20 20) u36 36)⟩,⟨Z917,(R Z4543 u120 120),Z917,Z917⟩,⟨Z1641,(R Z5383 u107 107),Z1641,Z1641⟩,⟨(R (R Z2502 u80 80) u108 108),Z6122,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩⟩,⟨⟨(R u7 Z335 7),Z3799,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1076,(R Z4745 u114 114),Z1076,Z1076⟩,⟨Z1854,(R (R Z5556 u107 107) u120 120),Z1854,Z1854⟩,⟨Z2735,Z6422,Z2735,Z2735⟩⟩,⟨⟨Z503,Z4068,Z503,Z503⟩,⟨(R u121 Z1268 121),(R Z4890 u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1995 7),(R (R Z5699 u36 36) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6773,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z686,(R Z4302 u120 120),Z686,Z686⟩,⟨(R u84 Z1437 84),Z5220,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u44 Z2249 44),(R (R Z5808 u107 107) u120 120),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3373,Z7055,Z3373,Z3373⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43197 ok43197)
