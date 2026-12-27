import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s29722 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1144037459110920203) (lf 90117) (lf 90117)) (node (lf 15637881009) (lf 13691682868) (lf 15637881009) (lf 15637881009)) (node (lf 6376005711) (lf 1103469878763061256) (lf 6376005711) (lf 6376005711)) (node (lf 141304358887647) (lf 828743704692031500) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 385041) (lf 1144019866924613656) (lf 385041) (lf 385041)) (node (lf 99517816152213) (lf 9371909859828724056118) (lf 99517816152213) (lf 99517816152213)) (node (lf 1558297154224209946) (lf 1103512760522489876) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3440925) (lf 828753601639006240) (lf 3440925) (lf 3440925))) (node (node (lf 1261025489527668744) (lf 1026920781068025884) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 35738356211759) (lf 1035940077366984768) (lf 35738356211759) (lf 35738356211759)) (node (lf 1035953273856082082) (lf 1130494776941264932) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3391829)) (node (node (lf 10625756950164750401552) (lf 954863188104085558) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 15369543875) (lf 9371927890719907987540) (lf 15369543875) (lf 15369543875)) (node (lf 2023651) (lf 138001998348358) (lf 2023651) (lf 2023651)) (lf 1008892084880637963))) (node (node (node (lf 1597587) (lf 125354794778648) (lf 1597587) (lf 1597587)) (node (lf 11544125602) (lf 9371927873127721943092) (lf 11544125602) (lf 11544125602)) (node (lf 5704933443) (lf 1103492968507588616) (lf 5704933443) (lf 5704933443)) (node (lf 3187075) (lf 7010528436916257636364) (lf 3187075) (lf 3187075))) (node (node (lf 1204243) (lf 1144030862041055256) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 139650191573046) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101304989) (lf 1130507970141470742) (lf 15101304989) (lf 15101304989)) (node (lf 3244331) (lf 8781587015776552484896) (lf 3244331) (lf 3244331))) (node (node (lf 14698373275) (lf 7822284264148849655836) (lf 14698373275) (lf 14698373275)) (node (lf 17114325179) (lf 119859653066816) (lf 17114325179) (lf 17114325179)) (node (lf 9076870068535266394310) (lf 1103478676869480486) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3408225)) (node (node (lf 12013887651) (lf 981902378054402134) (lf 12013887651) (lf 12013887651)) (node (lf 12027664488512300269574) (lf 123159664394326) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8121147495) (lf 1103509464806129726) (lf 8121147495) (lf 8121147495)) (lf 954862082686615563))) (node (node (node (lf 11074117765) (lf 954862082686615576) (lf 11074117765) (lf 11074117765)) (node (lf 4228259887) (lf 9150422830154240180278) (lf 4228259887) (lf 4228259887)) (node (lf 1531270608053633044) (lf 1130496974353940492) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3260681) (lf 8560009907512451268628) (lf 3260681) (lf 3260681))) (node (node (lf 46731190542357) (lf 1144037459110920216) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711688377) (lf 7896161328929044070458) (lf 16711688377) (lf 16711688377)) (node (lf 123710025195735) (lf 1130496975293464602) (lf 123710025195735) (lf 123710025195735)) (node (lf 3359035) (lf 936849889374634032) (lf 3359035) (lf 3359035))) (node (node (lf 103914386186381) (lf 9371900838335818137628) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557105825) (lf 9372062987713613070400) (lf 106115557105825) (lf 106115557105825)) (node (lf 1908965) (lf 1130534359494672422) (lf 1908965) (lf 1908965)) (lf 3424633)) (node (node (lf 99517413499013) (lf 16644407416) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630345) (lf 1035953273251348570) (lf 1630345) (lf 1630345)) (node (lf 16577781975) (lf 1103496271471706186) (lf 16577781975) (lf 16577781975)) (lf 125356808290315))) (node (node (node (lf 106507) (lf 1144014369366392856) (lf 106507) (lf 106507)) (node (lf 3959857203) (lf 1035940076695896118) (lf 3959857203) (lf 3959857203)) (node (lf 9076798001593970114710) (lf 1130491477332590612) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162391) (lf 891813891356016662) (lf 3162391) (lf 3162391))) (node (node (lf 954862087519248516) (lf 6715425576528734748700) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9224227823600260169882) (lf 9371927876426256826426) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101321425) (lf 1103478676466827296) (lf 15101321425) (lf 15101321425)) (node (lf 3195205) (lf 999913478834339920) (lf 3195205) (lf 3195205))) (node (node (lf 1826977) (lf 1144039660147687452) (lf 1826977) (lf 1826977)) (node (lf 13356277955) (lf 1117015866581385312) (lf 13356277955) (lf 13356277955)) (node (lf 7449944113) (lf 1103489672657010736) (lf 7449944113) (lf 7449944113)) (lf 105557411430411)) (node (node (lf 11879637157) (lf 8043618184630142189620) (lf 11879637157) (lf 11879637157)) (node (lf 120410282221763) (lf 9372063005305799114848) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056381) (lf 828743704423596040) (lf 2056381) (lf 2056381)) (lf 139651667968011)))) (node (node (node (node (lf 286727) (lf 15435874315) (lf 286727) (lf 286727)) (node (lf 1044936280432230564) (lf 8043735278220454035508) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 7449731147) (lf 1103473177297993736) (lf 7449731147) (lf 7449731147)) (node (lf 9445881521099734106334) (lf 7674512144379207122956) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 647215) (lf 123158993305624) (lf 647215) (lf 647215)) (node (lf 9002857884217955877012) (lf 119858981978166) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610245066907) (lf 1103469879702585366) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211553) (lf 7674638256163890004000) (lf 3211553) (lf 3211553))) (node (node (lf 50031738724379) (lf 9371765730346996776988) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823216705591) (lf 8043735284817523802176) (lf 69823216705591) (lf 69823216705591)) (node (lf 9003056068993060733092) (lf 134702523777060) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3359063)) (node (node (lf 15100813469) (lf 1144014372453990454) (lf 15100813469) (lf 15100813469)) (node (lf 14295867589) (lf 1035953272848695380) (lf 14295867589) (lf 14295867589)) (node (lf 2056403) (lf 134705074077790) (lf 2056403) (lf 2056403)) (lf 98967589650443))) (node (node (node (lf 872488965) (lf 98967589650456) (lf 872488965) (lf 872488965)) (node (lf 97318390292645) (lf 15302295604) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916739) (lf 1130525561388253192) (lf 14295916739) (lf 14295916739)) (node (lf 3252619) (lf 855785093665898508) (lf 3252619) (lf 3252619))) (node (node (lf 10134659219) (lf 1035945568885194776) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 7896071256936496496698) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 1103492969447112726) (lf 1826911) (lf 1826911)) (node (lf 3244337) (lf 828755801064947750) (lf 3244337) (lf 3244337))) (node (node (lf 18143888236565) (lf 105563585773596) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356162593) (lf 8486511185782886891584) (lf 35738356162593) (lf 35738356162593)) (node (lf 9076870068535266164902) (lf 1130507971215212582) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3539297)) (node (node (lf 11611185315) (lf 1008926174841929818) (lf 11611185315) (lf 11611185315)) (node (lf 98531217821735768159698950) (lf 15302574166) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8523800663) (lf 1130525565414785092) (lf 8523800663) (lf 8523800663)) (lf 1144013269854748683))) (node (node (node (lf 13221798021) (lf 1035926877187244056) (lf 13221798021) (lf 13221798021)) (node (lf 7449468971) (lf 7896071254737473241142) (lf 7449468971) (lf 7449468971)) (node (lf 14295802005) (lf 1130507969470382092) (lf 14295802005) (lf 14295802005)) (node (lf 3195149) (lf 1044936278552674324) (lf 3195149) (lf 3195149))) (node (node (lf 83417800140907063963435012) (lf 139653278580760) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1414164371814629418) (lf 9150539925943575281722) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 17114603743) (lf 1130511268944838682) (lf 17114603743) (lf 17114603743)) (node (lf 3522875) (lf 936853188446388286) (lf 3522875) (lf 3522875))) (node (node (lf 121506840682637) (lf 9150548916650155622428) (lf 121506840682637) (lf 121506840682637)) (node (lf 7121298999747529801888) (lf 125358554316884) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7449927727) (lf 1130511270018580522) (lf 7449927727) (lf 7449927727)) (lf 3187075)) (node (node (lf 8412526040113556504708) (lf 7084369478396991160372) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1908933) (lf 126458467762266) (lf 1908933) (lf 1908933)) (node (lf 2039929) (lf 1130531063375659082) (lf 2039929) (lf 2039929)) (lf 1144016568389681163))) (node (node (node (lf 1155085) (lf 125356808290328) (lf 1155085) (lf 1155085)) (node (lf 12148170915) (lf 7896161326730020814902) (lf 12148170915) (lf 12148170915)) (node (lf 1843415) (lf 1130494775867523092) (lf 1843415) (lf 1843415)) (node (lf 3293463) (lf 1071957876451164182) (lf 3293463) (lf 3293463))) (node (node (lf 10256777027746147745798) (lf 8043591149838238384156) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12685107357) (lf 1035953271103864890) (lf 12685107357) (lf 12685107357)) (node (lf 17248821457) (lf 1103486373048336416) (lf 17248821457) (lf 17248821457)) (node (lf 3211591) (lf 1071978769453793374) (lf 3211591) (lf 3211591))) (node (node (lf 1564823) (lf 139648446742556) (lf 1564823) (lf 1564823)) (node (lf 13624729795) (lf 139653279219838) (lf 13624729795) (lf 13624729795)) (node (lf 663601) (lf 1130514568956166192) (lf 663601) (lf 663601)) (lf 119852807421963)) (node (node (lf 12416589991) (lf 9150422829054728552500) (lf 12416589991) (lf 12416589991)) (node (lf 14631395522) (lf 17047519358) (lf 14631395522) (lf 14631395522)) (node (lf 2007261) (lf 828750301493461000) (lf 2007261) (lf 2007261)) (lf 1117009263874179083)))) (node (node (node (node (lf 286739) (lf 810733698323546136) (lf 286739) (lf 286739)) (node (lf 1044936280432214152) (lf 116560312827956) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1712209) (lf 1130500272620437512) (lf 1712209) (lf 1712209)) (node (lf 17249067257) (lf 7453160222693544607756) (lf 17249067257) (lf 17249067257))) (node (node (lf 3288473613) (lf 136353133035544) (lf 3288473613) (lf 3288473613)) (node (lf 30239992635415) (lf 9150593966940080570422) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029609626) (lf 1103473178237517846) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162407) (lf 882806692772347936) (lf 3162407) (lf 3162407))) (node (node (lf 10404369013426366930954) (lf 7896044218846057807900) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 106115691405495) (lf 9150539929242110165056) (lf 106115691405495) (lf 106115691405495)) (node (lf 61029942616135) (lf 1130512369127571492) (lf 61029942616135) (lf 61029942616135)) (lf 3359067)) (node (node (lf 1335331) (lf 1116998272247857216) (lf 1335331) (lf 1335331)) (node (lf 15369543813) (lf 126458065109076) (lf 15369543813) (lf 15369543813)) (node (lf 1728691) (lf 134706147819630) (lf 1728691) (lf 1728691)) (lf 116559775957003))) (node (node (node (lf 1409392645) (lf 117659287601176) (lf 1409392645) (lf 1409392645)) (node (lf 97318390243469) (lf 7084387493895012302902) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134419) (lf 1130484879725854732) (lf 14430134419) (lf 14430134419)) (node (lf 3350935) (lf 7453376395475658784780) (lf 3350935) (lf 3350935))) (node (node (lf 10403111059) (lf 1008926169741606936) (lf 10403111059) (lf 10403111059)) (node (lf 9076653868811560468630) (lf 105565599039546) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701911) (lf 1130525562327777302) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391797) (lf 891813892429758502) (lf 3391797) (lf 3391797))) (node (node (lf 10477894764999764770828) (lf 125358017052700) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1441187619047604256) (lf 1035953271506518080) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 197920146923622) (lf 1130512369261789222) (lf 197920146923622) (lf 197920146923622)) (lf 3285391)) (node (node (lf 125905692565667) (lf 1117012565899018330) (lf 125905692565667) (lf 125905692565667)) (node (lf 126458200121538) (lf 9150621006130030886998) (lf 126458200121538) (lf 126458200121538)) (node (lf 7986667575) (lf 1130514570432561222) (lf 7986667575) (lf 7986667575)) (lf 981884780365135883))) (node (node (node (lf 581639) (lf 837769590141796376) (lf 581639) (lf 581639)) (node (lf 1450033) (lf 105565330604086) (lf 1450033) (lf 1450033)) (node (lf 12618104422856248672326) (lf 1103496267310956556) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3326221) (lf 7010483406417541988374) (lf 3326221) (lf 3326221))) (node (node (lf 99516339626117) (lf 17046683672) (lf 99516339626117) (lf 99516339626117)) (node (lf 103916399648923) (lf 117660227125306) (lf 103916399648923) (lf 103916399648923)) (node (lf 1144037465621479638) (lf 1130531060154433562) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3350935) (lf 936856486981271620) (lf 3350935) (lf 3350935))) (node (node (lf 8117288054694580748428) (lf 9371927859933582409756) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 9445602264933327044768) (lf 1144030867275890772) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1958118) (lf 1130525563669954602) (lf 1958118) (lf 1958118)) (lf 3383707)) (node (node (lf 10847144912192639614982) (lf 8264961099116549947444) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1712265) (lf 9372063002007264231514) (lf 1712265) (lf 1712265)) (node (lf 25233924200) (lf 1103512764549021776) (lf 25233924200) (lf 25233924200)) (lf 981890277923356683))) (node (node (node (lf 112710479093893) (lf 112163071459352) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282388627) (lf 116560447045686) (lf 12282388627) (lf 12282388627)) (node (lf 16711950549) (lf 1103486372243030036) (lf 16711950549) (lf 16711950549)) (node (lf 3522841) (lf 8781370839695903424538) (lf 3522841) (lf 3522841))) (node (node (lf 117659959222418) (lf 98966515908636) (lf 117659959222418) (lf 117659959222418)) (node (lf 12685058221) (lf 126456320278586) (lf 12685058221) (lf 12685058221)) (node (lf 9445746397716005126304) (lf 1130512368859136032) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3342663)) (node (node (lf 1318945) (lf 112162267037748) (lf 1318945) (lf 1318945)) (node (lf 15235375299) (lf 1144050658485190776) (lf 15235375299) (lf 15235375299)) (node (lf 679987) (lf 1130525564072607792) (lf 679987) (lf 679987)) (lf 810733698323546123)) (node (node (lf 15637880999) (lf 8043645206227906461748) (lf 15637880999) (lf 15637880999)) (node (lf 121509793849485) (lf 9372063008604333998182) (lf 121509793849485) (lf 121509793849485)) (node (lf 2089087) (lf 999900281473581064) (lf 2089087) (lf 2089087)) (lf 14362001419)))) (node (node (node (node (lf 1204357) (lf 954848888546885656) (lf 1204357) (lf 1204357)) (node (lf 1342104577880973322) (lf 9150548929844295155764) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 15034097868) (lf 1130507969201946632) (lf 15034097868) (lf 15034097868)) (node (lf 17249018049) (lf 8781343810401557757964) (lf 17249018049) (lf 17249018049))) (node (node (lf 5435957257) (lf 125358553333784) (lf 5435957257) (lf 5435957257)) (node (lf 11437512784544503578662) (lf 1117018064128245814) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832853197) (lf 1103478675795738646) (lf 14832853197) (lf 14832853197)) (node (lf 3309863) (lf 1071957877122252832) (lf 3309863) (lf 3309863))) (node (node (lf 102814874558611) (lf 102265050841116) (lf 102814874558611) (lf 102814874558611)) (node (lf 140200686117047) (lf 117660629778496) (lf 140200686117047) (lf 140200686117047)) (node (lf 61029808136231) (lf 1103509463061299236) (lf 61029808136231) (lf 61029808136231)) (lf 3277151)) (node (node (lf 11476967587) (lf 1671340) (lf 11476967587) (lf 11476967587)) (node (lf 125908377182341) (lf 119861129461846) (lf 125908377182341) (lf 125908377182341)) (node (lf 2007253) (lf 1130514569895690302) (lf 2007253) (lf 2007253)) (lf 136350985551883))) (node (node (node (lf 4630814725) (lf 1409048) (lf 4630814725) (lf 4630814725)) (node (lf 846771849111306380) (lf 8264979114614571089974) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1744981) (lf 1103469879031496716) (lf 1744981) (lf 1744981)) (node (lf 3383707) (lf 5903651739295679725588) (lf 3383707) (lf 3383707))) (node (node (lf 7748434236364146507923) (lf 1144034160575987736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184567) (lf 981896881435787322) (lf 136902151184567) (lf 136902151184567)) (node (lf 69825364418639) (lf 1103469879971020826) (lf 69825364418639) (lf 69825364418639)) (node (lf 3359031) (lf 1044936279760633894) (lf 3359031) (lf 3359031))) (node (node (lf 1279039888305586188) (lf 8265096193911231774748) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115691389089) (lf 126456722931776) (lf 106115691389089) (lf 106115691389089)) (node (lf 16712016103) (lf 1130525563401519142) (lf 16712016103) (lf 16712016103)) (lf 3506547)) (node (node (lf 15369347237) (lf 1867948) (lf 15369347237) (lf 15369347237)) (node (lf 1712327) (lf 1026943874973302874) (lf 1712327) (lf 1712327)) (node (lf 16712130743) (lf 1103509465343000646) (lf 16712130743) (lf 16712130743)) (lf 112162668757003))) (node (node (node (lf 1188959098322862084) (lf 963870381587218456) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12953460909) (lf 963882482657837110) (lf 12953460909) (lf 12953460909)) (node (lf 14967038151) (lf 1103464382010146836) (lf 14967038151) (lf 14967038151)) (node (lf 3260687) (lf 8781415873493153955862) (lf 3260687) (lf 3260687))) (node (node (lf 810733704834072708) (lf 963864888726962204) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9224227824150620029098) (lf 1026940574290886714) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 193520556818464) (lf 1103473178908606496) (lf 193520556818464) (lf 193520556818464)) (node (lf 3506497) (lf 999907981276201030) (lf 3506497) (lf 3506497))) (node (node (lf 8117414157133615890572) (lf 9371954881531346681884) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5033730115) (lf 1008926176989413466) (lf 5033730115) (lf 5033730115)) (node (lf 909417) (lf 134702523875376) (lf 909417) (lf 909417)) (lf 3539327)) (node (node (lf 15503515811) (lf 7084387492795500675124) (lf 15503515811) (lf 15503515811)) (node (lf 12175256455500754599946) (lf 1144039664711090272) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2056411) (lf 1130534363252768862) (lf 2056411) (lf 2056411)) (lf 1144019866924613643))) (node (node (node (lf 112160656171140) (lf 1008911876090232856) (lf 112160656171140) (lf 112160656171140)) (node (lf 1482805) (lf 1026938374999162934) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 1130517865612050452) (lf 1794139) (lf 1794139)) (node (lf 3277083) (lf 7674611231267590848538) (lf 3277083) (lf 3277083))) (node (node (lf 18143619751945) (lf 7084369465202851627036) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564735) (lf 9372062984415078187066) (lf 1564735) (lf 1564735)) (node (lf 15369789635) (lf 1130525562998865952) (lf 15369789635) (lf 15369789635)) (lf 3211601)) (node (node (lf 35736342700049) (lf 125356406571060) (lf 35736342700049) (lf 35736342700049)) (node (lf 178125514752004) (lf 9371909876321398472788) (lf 178125514752004) (lf 178125514752004)) (node (lf 2007267) (lf 1130534360165761072) (lf 2007267) (lf 2007267)) (lf 112160655245323)) (node (node (lf 15637815461) (lf 9371810779537410097204) (lf 15637815461) (lf 15637815461)) (node (lf 990904631520952460) (lf 1103463281693196296) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1720444884563640382) (lf 5903624713299868942348) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 14630469643))))) (node (node (node (node (node (lf 155653) (lf 1867787) (lf 155653) (lf 155653)) (node (lf 15637815433) (lf 1117004869854494772) (lf 15637815433) (lf 15637815433)) (node (lf 7449747535) (lf 1130491476527284232) (lf 7449747535) (lf 7449747535)) (node (lf 141304358887615) (lf 7010429357724455305228) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 647185) (lf 116561923440664) (lf 647185) (lf 647185)) (node (lf 101716973625493) (lf 8265123229802647207990) (lf 101716973625493) (lf 101716973625493)) (node (lf 1558295504352788506) (lf 1130534358286712852) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3490077) (lf 828755800662294560) (lf 3490077) (lf 3490077))) (node (node (lf 1269787) (lf 8486322014807327686684) (lf 1269787) (lf 1269787)) (node (lf 69823350956087) (lf 13691781184) (lf 69823350956087) (lf 69823350956087)) (node (lf 128108474425509) (lf 1130496975964553252) (lf 128108474425509) (lf 128108474425509)) (lf 3424597)) (node (node (lf 10625756967207516209168) (lf 981884785868357686) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 117111747289283) (lf 1026943874570649684) (lf 117111747289283) (lf 117111747289283)) (node (lf 2023635) (lf 138002266783818) (lf 2023635) (lf 2023635)) (lf 10469212171))) (node (node (node (lf 1597603) (lf 1035913683047514136) (lf 1597603) (lf 1597603)) (node (lf 12483657899) (lf 1026943872423166004) (lf 12483657899) (lf 12483657899)) (node (lf 6107619411) (lf 1130514566271811592) (lf 6107619411) (lf 6107619411)) (node (lf 3195139) (lf 7453250294686092181516) (lf 3195139) (lf 3195139))) (node (node (lf 1543675923) (lf 981902372551442456) (lf 1543675923) (lf 1543675923)) (node (lf 105015642841239) (lf 9372062982216054931510) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832804045) (lf 1103489670912180246) (lf 14832804045) (lf 14832804045)) (node (lf 3309867) (lf 8781695102167609573408) (lf 3309867) (lf 3309867))) (node (node (lf 120409073868947) (lf 7896071240443822080028) (lf 120409073868947) (lf 120409073868947)) (node (lf 17114325175) (lf 9150566950839874437184) (lf 17114325175) (lf 17114325175)) (node (lf 9076870068535266394278) (lf 1130500274633703462) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3440993)) (node (node (lf 15235113123) (lf 1008923975818674262) (lf 15235113123) (lf 15235113123)) (node (lf 12027736546106338197510) (lf 9150593984532266614870) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8121147479) (lf 1130531062570352702) (lf 8121147479) (lf 8121147479)) (lf 963869282075574283))) (node (node (node (lf 13221601413) (lf 981883680853491736) (lf 13221601413) (lf 13221601413)) (node (lf 7449485359) (lf 9371783759039157452854) (lf 7449485359) (lf 7449485359)) (node (lf 186922681532436) (lf 1103478675124649996) (lf 186922681532436) (lf 186922681532436)) (node (lf 3293449) (lf 828753600833699860) (lf 3293449) (lf 3293449))) (node (node (lf 29138736029701) (lf 126459138850840) (lf 29138736029701) (lf 29138736029701)) (node (lf 1116998273120780468) (lf 8043735281518988918842) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 140202833862875) (lf 1130500273828397082) (lf 140202833862875) (lf 140202833862875)) (node (lf 3391803) (lf 999900284157935664) (lf 3391803) (lf 3391803))) (node (node (lf 121506572230797) (lf 8043744272225569259548) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115288670369) (lf 963886882180743252) (lf 106115288670369) (lf 106115288670369)) (node (lf 2040041) (lf 1130500274902138922) (lf 2040041) (lf 2040041)) (lf 3449251)) (node (node (lf 125906229502117) (lf 17047060606) (lf 125906229502117) (lf 125906229502117)) (node (lf 15637995657) (lf 15302606938) (lf 15637995657) (lf 15637995657)) (node (lf 16577781943) (lf 1130517869235929162) (lf 16577781943) (lf 16577781943)) (lf 12482723847))) (node (node (node (lf 221195) (lf 864793387331960856) (lf 221195) (lf 221195)) (node (lf 3959873587) (lf 13691699254) (lf 3959873587) (lf 3959873587)) (node (lf 15101255893) (lf 1103472078591655956) (lf 15101255893) (lf 15101255893)) (node (lf 3211543) (lf 936849887629803542) (lf 3211543) (lf 3211543))) (node (node (lf 1237015) (lf 6862999529118679597084) (lf 1237015) (lf 1237015)) (node (lf 12953559227) (lf 123157785346106) (lf 12953559227) (lf 12953559227)) (node (lf 123710025113761) (lf 1130500274231050272) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227973) (lf 1044949475108126800) (lf 3227973) (lf 3227973))) (node (node (lf 1269911) (lf 126454307012636) (lf 1269911) (lf 1269911)) (node (lf 13624713411) (lf 126459139686502) (lf 13624713411) (lf 13624713411)) (node (lf 7449747505) (lf 1130511270421233712) (lf 7449747505) (lf 7449747505)) (lf 13690404875)) (node (node (lf 12416508069) (lf 8264979113515059462196) (lf 12416508069) (lf 12416508069)) (node (lf 119860459299010) (lf 15436906598) (lf 119860459299010) (lf 119860459299010)) (node (lf 2105589) (lf 828744803935240200) (lf 2105589) (lf 2105589)) (lf 963886874261880843)))) (node (node (node (node (lf 155659) (lf 16643981323) (lf 155659) (lf 155659)) (node (lf 1044931881714614408) (lf 8265096207105371308084) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 6375989319) (lf 1130494775062216712) (lf 6375989319) (lf 6375989319)) (node (lf 9445881521099734106302) (lf 8191020978444014092300) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 9961593105863934033926) (lf 15302492184) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 9002857885867424645268) (lf 9371927874227233570870) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610245001371) (lf 1130491477466808342) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244321) (lf 8560081971703559094304) (lf 3244321) (lf 3244321))) (node (node (lf 50031738707987) (lf 7084387479601361141788) (lf 50031738707987) (lf 50031738707987)) (node (lf 11732417495893935570990) (lf 8265096213702441074752) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 1099004218327990436) (lf 138001058660388) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3408215)) (node (node (lf 15101075617) (lf 981886984891613242) (lf 15101075617) (lf 15101075617)) (node (lf 15369609413) (lf 15302557780) (lf 15369609413) (lf 15369609413)) (node (lf 2056371) (lf 138003608961118) (lf 2056371) (lf 2056371)) (lf 100067101294603))) (node (node (node (lf 1409359877) (lf 100067101294616) (lf 1409359877) (lf 1409359877)) (node (lf 97318390292621) (lf 1117018063994028084) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916691) (lf 1103509461182251016) (lf 14295916691) (lf 14295916691)) (node (lf 3293443) (lf 936849886958714892) (lf 3293443) (lf 3293443))) (node (node (lf 10403094675) (lf 14362001432) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 8043645209526441345082) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690034775) (lf 1130514567211335702) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260721) (lf 828759099599880230) (lf 3260721) (lf 3260721))) (node (node (lf 18143888236557) (lf 9150449837458353291292) (lf 18143888236557) (lf 18143888236557)) (node (lf 1441187619047604256) (lf 123158187999296) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9076870067985174806694) (lf 1103489671985922086) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178857)) (node (node (lf 12148056227) (lf 125358956707930) (lf 12148056227) (lf 12148056227)) (node (lf 15503777987) (lf 1117018066275729494) (lf 15503777987) (lf 15503777987)) (node (lf 8523800631) (lf 1103509465208782916) (lf 8523800631) (lf 8523800631)) (lf 112162400288779))) (node (node (node (lf 73735) (lf 12080021528) (lf 73735) (lf 73735)) (node (lf 4228243495) (lf 8043645207327418089526) (lf 4228243495) (lf 4228243495)) (node (lf 9003002017000365523092) (lf 1130511268005314572) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244301) (lf 1071957876316946452) (lf 3244301) (lf 3244301))) (node (node (lf 99516339626131) (lf 15435874328) (lf 99516339626131) (lf 99516339626131)) (node (lf 1414164371814629402) (lf 9371900854828492554298) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 140202699612375) (lf 1130514567479771162) (lf 140202699612375) (lf 140202699612375)) (node (lf 3211583) (lf 999903583229689918) (lf 3211583) (lf 3211583))) (node (node (lf 103914386137229) (lf 8265123215508996046876) (lf 103914386137229) (lf 103914386137229)) (node (lf 9445602264933595545776) (lf 1035944476218802260) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8523735119) (lf 1130512369530224682) (lf 8523735119) (lf 8523735119)) (lf 3219847)) (node (node (lf 1368103) (lf 7822239241346715402292) (lf 1368103) (lf 1368103)) (node (lf 1613961) (lf 9371981937213971415130) (lf 1613961) (lf 1613961)) (node (lf 206716307161192) (lf 1130534361910591562) (lf 206716307161192) (lf 206716307161192)) (lf 954868679756480523))) (node (node (node (lf 9887580933094851559428) (lf 12482723864) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12148170899) (lf 8043735279319965663286) (lf 12148170899) (lf 12148170899)) (node (lf 16711950551) (lf 1103478675661520916) (lf 16711950551) (lf 16711950551)) (node (lf 3326231) (lf 8781505945485701529622) (lf 3326231) (lf 3326231))) (node (node (lf 10256777044238822162438) (lf 8264952078723155656732) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953559221) (lf 15302344762) (lf 12953559221) (lf 12953559221)) (node (lf 15101206689) (lf 1130507970812559392) (lf 15101206689) (lf 15101206689)) (node (lf 3227975) (lf 1071984267011932264) (lf 3227975) (lf 3227975))) (node (node (lf 1826967) (lf 9372062967922403770396) (lf 1826967) (lf 1826967)) (node (lf 14161600707) (lf 15436709990) (lf 14161600707) (lf 14161600707)) (node (lf 7047094321) (lf 1103496269726875696) (lf 7047094321) (lf 7047094321)) (lf 123151744958475)) (node (node (lf 11879637129) (lf 9371783757939645825076) (lf 11879637129) (lf 11879637129)) (node (lf 114912724082885) (lf 1144050660095803512) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007229) (lf 7010483398720960593928) (lf 2007229) (lf 2007229)) (lf 1144030862041055243)))) (node (node (node (node (lf 548883) (lf 819740897712504856) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 9150539922645040398388) (lf 1400875) (lf 1400875)) (node (lf 6510223439) (lf 134702523547656) (lf 6510223439) (lf 6510223439)) (node (lf 17249067233) (lf 6272586616372495335436) (lf 17249067233) (lf 17249067233))) (node (node (lf 5435957261) (lf 963886874261880856) (lf 5435957261) (lf 5435957261)) (node (lf 34638307581975) (lf 9371954895824997842998) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224362949183415074970) (lf 1130494776001740822) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211559) (lf 891813892027105312) (lf 3211559) (lf 3211559))) (node (node (lf 10404369013426299748362) (lf 8043618171436002656284) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 12953575611) (lf 9371900858127027437632) (lf 12953575611) (lf 12953575611)) (node (lf 61029942616103) (lf 1130514568150859812) (lf 61029942616103) (lf 61029942616103)) (lf 3391835)) (node (node (lf 2617548835) (lf 116561924161620) (lf 2617548835) (lf 2617548835)) (node (lf 125908377247941) (lf 139652204838996) (lf 125908377247941) (lf 125908377247941)) (node (lf 9224480056518695862450) (lf 138004682702958) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 117659287601163))) (node (node (node (lf 2483134469) (lf 119858310889496) (lf 2483134469) (lf 2483134469)) (node (lf 103915728511117) (lf 7822257256844736544822) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698569923) (lf 1103464381473275916) (lf 14698569923) (lf 14698569923)) (node (lf 3449251) (lf 8191264172823892541452) (lf 3449251) (lf 3449251))) (node (node (lf 12013723795) (lf 125358956036120) (lf 12013723795) (lf 12013723795)) (node (lf 106115288719541) (lf 9150449853951027707962) (lf 106115288719541) (lf 106115288719541)) (node (lf 52232909938767) (lf 1103509462121775126) (lf 52232909938767) (lf 52232909938767)) (node (lf 3424565) (lf 909828290939273254) (lf 3424565) (lf 3424565))) (node (node (lf 1279039888305635348) (lf 1117004868243882012) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 175926222913568) (lf 15302393920) (lf 175926222913568) (lf 175926222913568)) (node (lf 136904835916005) (lf 1130514568285077542) (lf 136904835916005) (lf 136904835916005)) (lf 3359091)) (node (node (lf 125906229436579) (lf 125359359361120) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027382981) (lf 9371981935014948159574) (lf 14027382981) (lf 14027382981)) (node (lf 17114800375) (lf 1103496271203270726) (lf 17114800375) (lf 17114800375)) (lf 1008906378532012043))) (node (node (node (lf 1122313) (lf 864791188308672536) (lf 1122313) (lf 1122313)) (node (lf 4362477615) (lf 9150449851752004452406) (lf 4362477615) (lf 4362477615)) (node (lf 12618104422856248672278) (lf 1130525561656688652) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3162383) (lf 8781370837496880168982) (lf 3162383) (lf 3162383))) (node (node (lf 117108525670533) (lf 810742501396086812) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015911276699) (lf 9150548933142830039098) (lf 105015911276699) (lf 105015911276699)) (node (lf 1843297) (lf 1130534358689366042) (lf 1843297) (lf 1843297)) (node (lf 3375425) (lf 999906881764573252) (lf 3375425) (lf 3375425))) (node (node (lf 8117414157133615939732) (lf 1026943870812553244) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9445602263833815416992) (lf 981902380201885782) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 2081007) (lf 1103509463463952426) (lf 2081007) (lf 2081007)) (lf 3408255)) (node (node (lf 10847144912193109417990) (lf 1026920782678638644) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1908873) (lf 1035953273654001760) (lf 1908873) (lf 1908873)) (node (lf 17249018089) (lf 1130534362313244752) (lf 17249018089) (lf 17249018089)) (lf 1008911876090232839))) (node (node (node (lf 112711552835717) (lf 954868679756480536) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550824099) (lf 9371900852629469298742) (lf 12550824099) (lf 12550824099)) (node (lf 2040021) (lf 1130507970007253012) (lf 2040021) (lf 2040021)) (node (lf 3162395) (lf 828753601236353050) (lf 3162395) (lf 3162395))) (node (node (lf 18143619768341) (lf 9150395794262824747036) (lf 18143619768341) (lf 18143619768341)) (node (lf 12685058205) (lf 9150620990736868098106) (lf 12685058205) (lf 12685058205)) (node (lf 1859683) (lf 1130514567882424352) (lf 1859683) (lf 1859683)) (lf 3162443)) (node (node (lf 35736342732825) (lf 954862088592457780) (lf 35736342732825) (lf 35736342732825)) (node (lf 8338874188302428700867) (lf 8043744303011894837332) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1666396739890462770) (lf 1103509463866605616) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 819740897712504843)) (node (node (lf 15637733513) (lf 8265006135112823734324) (lf 15637733513) (lf 15637733513)) (node (lf 114912724033677) (lf 139654620758136) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826975227967) (lf 1044936277747367944) (lf 69826975227967) (lf 69826975227967)) (lf 1117010363385823243)))) (node (node (node (node (lf 1335429) (lf 963856087935844376) (lf 1335429) (lf 1335429)) (node (lf 10994520702000933650442) (lf 9371909858729212428340) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1728595) (lf 1103489669972656136) (lf 1728595) (lf 1728595)) (node (lf 17248821441) (lf 828750301761896460) (lf 17248821441) (lf 17248821441))) (node (node (lf 3288604689) (lf 1035944469373550616) (lf 3288604689) (lf 3288604689)) (node (lf 11437512784544503578646) (lf 1144039661892517942) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832853149) (lf 1130500273559961622) (lf 14832853149) (lf 14832853149)) (node (lf 3326247) (lf 8560172043696106668064) (lf 3326247) (lf 3326247))) (node (node (lf 120407060603027) (lf 9150422815860589019164) (lf 120407060603027) (lf 120407060603027)) (node (lf 17114341567) (lf 9371909865326282195008) (lf 17114341567) (lf 17114341567)) (node (lf 131407277777095) (lf 1130531060825522212) (lf 131407277777095) (lf 131407277777095)) (lf 3318163)) (node (node (lf 12013838499) (lf 963886880033259604) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172895966150788) (lf 9150566962934502342742) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2007221) (lf 1103496270666399806) (lf 2007221) (lf 2007221)) (lf 139649520484363))) (node (node (node (lf 9463472261) (lf 819754091852234776) (lf 9463472261) (lf 9463472261)) (node (lf 846773498580074636) (lf 1026922981836144694) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 186922681647172) (lf 1130491476795719692) (lf 186922681647172) (lf 186922681647172)) (node (lf 3178761) (lf 828750302298767380) (lf 3178761) (lf 3178761))) (node (node (lf 1220629) (lf 125359358738456) (lf 1220629) (lf 1220629)) (node (lf 16711622839) (lf 1008918479200059450) (lf 16711622839) (lf 16711622839)) (node (lf 12913153249393756520526) (lf 1130491477735243802) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3408183) (lf 1071957877524906022) (lf 3408183) (lf 3408183))) (node (node (lf 88521223397525) (lf 1026937273742688284) (lf 88521223397525) (lf 88521223397525)) (node (lf 141300197744825) (lf 9150620994035402981440) (lf 141300197744825) (lf 141300197744825)) (node (lf 16712016103) (lf 1103509463195516966) (lf 16712016103) (lf 16712016103)) (lf 3252619)) (node (node (lf 12148056197) (lf 136354744074360) (lf 12148056197) (lf 12148056197)) (node (lf 15638077639) (lf 123159932829786) (lf 15638077639) (lf 15638077639)) (node (lf 17114783975) (lf 1130531063107223622) (lf 17114783975) (lf 17114783975)) (lf 954865381221548043))) (node (node (node (lf 1188963496369373188) (lf 1008906378532012056) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12886352044) (lf 981896881167351862) (lf 12886352044) (lf 12886352044)) (node (lf 14967038103) (lf 1130485979774369812) (lf 14967038103) (lf 14967038103)) (node (lf 3293455) (lf 8781442895090918227990) (lf 3293455) (lf 3293455))) (node (node (lf 954848892909928580) (lf 981879287236476956) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227824150620029082) (lf 8486484160886587736122) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1585320401457250336) (lf 1130494776672829472) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3522881) (lf 1044943977549987910) (lf 3522881) (lf 3522881))) (node (node (lf 1319067) (lf 1035953269090598940) (lf 1319067) (lf 1319067)) (node (lf 5033746499) (lf 14631403610) (lf 5033746499) (lf 5033746499)) (node (lf 909393) (lf 138001058758704) (lf 909393) (lf 909393)) (lf 85763786211339)) (node (node (lf 15503646887) (lf 918836590645035060) (lf 15503646887) (lf 15503646887)) (node (lf 1486230763019452426) (lf 126458870415456) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 2056379) (lf 1103512766159634536) (lf 2056379) (lf 2056379)) (lf 116561923440651))) (node (node (node (lf 112161729912964) (lf 125357210992664) (lf 112161729912964) (lf 112161729912964)) (node (lf 169328347856932) (lf 8486466144289054965814) (lf 169328347856932) (lf 169328347856932)) (node (lf 52232909840411) (lf 1130525562193559572) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293467) (lf 8191120065332397817882) (lf 3293467) (lf 3293467))) (node (node (lf 1261025489527685140) (lf 7822239228152575868956) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 35738356244535) (lf 954875284074168384) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789603) (lf 1103509462792863776) (lf 15369789603) (lf 15369789603)) (lf 3244369)) (node (node (lf 53328528744465) (lf 12081004596) (lf 53328528744465) (lf 53328528744465)) (node (lf 178126521409540) (lf 1026940576035717204) (lf 178126521409540) (lf 178126521409540)) (node (lf 2007251) (lf 138001461477438) (lf 2007251) (lf 2007251)) (lf 954848888546885643)) (node (node (lf 12416491657) (lf 963882482523619380) (lf 12416491657) (lf 12416491657)) (node (lf 990906280989720716) (lf 1103464381204840456) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1720444884563509310) (lf 6051198665889813790732) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 1144034160575987723))))) (node (node (node (node (node (lf 286725) (lf 136354743648267) (lf 286725) (lf 286725)) (node (lf 15637880969) (lf 1144026467618766900) (lf 15637880969) (lf 15637880969)) (node (lf 5302214727) (lf 1103472077786349576) (lf 5302214727) (lf 5302214727)) (node (lf 141304358756543) (lf 7231790286609372577804) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 647179) (lf 117661435084824) (lf 647179) (lf 647179)) (node (lf 9002857885867424759972) (lf 1026940574022451254) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12765570287405265141786) (lf 1103466581167652886) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3522845) (lf 8781415878990712094752) (lf 3522845) (lf 3522845))) (node (node (lf 32437539397651) (lf 100066027552796) (lf 32437539397651) (lf 32437539397651)) (node (lf 69823350956079) (lf 1117004870659801152) (lf 69823350956079) (lf 69823350956079)) (node (lf 1099005867797004484) (lf 1103478676735262756) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3490133)) (node (node (lf 10625756967207516176400) (lf 125356540788790) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 125907840311491) (lf 123159530176596) (lf 125907840311491) (lf 125907840311491)) (node (lf 2023603) (lf 134704134553680) (lf 2023603) (lf 2023603)) (lf 1116978477548142603))) (node (node (node (lf 106663500726404) (lf 10469212184) (lf 106663500726404) (lf 106663500726404)) (node (lf 102266125508770) (lf 9371954894725486215220) (lf 102266125508770) (lf 102266125508770)) (node (lf 14430150867) (lf 1103496267042521096) (lf 14430150867) (lf 14430150867)) (node (lf 3219847) (lf 8191120057635816423436) (lf 3219847) (lf 3219847))) (node (node (lf 1812111379) (lf 1008923970718318616) (lf 1812111379) (lf 1812111379)) (node (lf 105015642742935) (lf 918839889582620730) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832803997) (lf 1130511268676403222) (lf 14832803997) (lf 14832803997)) (node (lf 3178801) (lf 828753601907441700) (lf 3178801) (lf 3178801))) (node (node (lf 981886983818403986) (lf 8265006121918684200988) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1144019871287689398) (lf 9371927879724791709760) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 8781695141208057757862) (lf 134702523793446) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3490145)) (node (node (lf 8338730055520019054755) (lf 125358688272470) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736550504384708614) (lf 9371954913417183887446) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8121147447) (lf 1130534361105285182) (lf 8121147447) (lf 8121147447)) (lf 981883680853491723))) (node (node (node (lf 11074183301) (lf 1008905279020367896) (lf 11074183301) (lf 11074183301)) (node (lf 3154468903) (lf 918839889314185270) (lf 3154468903) (lf 3154468903)) (node (lf 14295916693) (lf 1130500272888872972) (lf 14295916693) (lf 14295916693)) (node (lf 3326217) (lf 855785094202769428) (lf 3326217) (lf 3326217))) (node (node (lf 46732801155093) (lf 1867800) (lf 46732801155093) (lf 46732801155093)) (node (lf 1531963) (lf 1026937275755954234) (lf 1531963) (lf 1531963)) (node (lf 15101321435) (lf 138001058578458) (lf 15101321435) (lf 15101321435)) (node (lf 3440955) (lf 1044936280431722544) (lf 3440955) (lf 3440955))) (node (node (lf 88521223348365) (lf 1026938373254332444) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197695665) (lf 981901280690258004) (lf 141300197695665) (lf 141300197695665)) (node (lf 1957999) (lf 138001058709546) (lf 1957999) (lf 1957999)) (lf 3506553)) (node (node (lf 125905692565637) (lf 1144050656337707128) (lf 125905692565637) (lf 125905692565637)) (node (lf 1712325) (lf 1117018066544164954) (lf 1712325) (lf 1712325)) (node (lf 16577650871) (lf 1130525565817438282) (lf 16577650871) (lf 16577650871)) (lf 12482723851))) (node (node (node (lf 352267) (lf 954865381221548056) (lf 352267) (lf 352267)) (node (lf 12282405043) (lf 1117004869988712502) (lf 12282405043) (lf 12282405043)) (node (lf 1761493) (lf 1130493676355878932) (lf 1761493) (lf 1761493)) (node (lf 3227927) (lf 999900282413105174) (lf 3227927) (lf 3227927))) (node (node (lf 47832447000599) (lf 7084360458003596869660) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685107381) (lf 9150593969139103825978) (lf 12685107381) (lf 12685107381)) (node (lf 15101305041) (lf 134702523744288) (lf 15101305041) (lf 15101305041)) (node (lf 3342661) (lf 1071971072872398928) (lf 3342661) (lf 3342661))) (node (node (lf 1564827) (lf 9371981903129110954012) (lf 1564827) (lf 1564827)) (node (lf 14161584323) (lf 1867980) (lf 14161584323) (lf 14161584323)) (node (lf 860241) (lf 1103490772168654896) (lf 860241) (lf 860241)) (lf 116553869885451)) (node (node (lf 11208532105) (lf 1026922981701926964) (lf 11208532105) (lf 11208532105)) (node (lf 13691871426) (lf 1144040764491153510) (lf 13691871426) (lf 13691871426)) (node (lf 2105565) (lf 7305586267904576503816) (lf 2105565) (lf 2105565)) (lf 981901273039798283)))) (node (node (node (node (lf 286731) (lf 17046683659) (lf 286731) (lf 286731)) (node (lf 1044936279761125512) (lf 1026937275353301044) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 7449731143) (lf 1130496974085505032) (lf 7449731143) (lf 7449731143)) (node (lf 9445881521099733975230) (lf 8559955859918876213260) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1140957193) (lf 126457528238104) (lf 1140957193) (lf 1140957193)) (node (lf 1499191) (lf 1026943872557383734) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 1103472078725873686) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3277089) (lf 8781442900588476366880) (lf 3277089) (lf 3277089))) (node (node (lf 10404224881745549475850) (lf 918836589034422300) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 11732696719620923899950) (lf 1026937276158607424) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 1099005867796758692) (lf 1130507971080994852) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3424599)) (node (node (lf 123708011454621) (lf 12483657786) (lf 123708011454621) (lf 123708011454621)) (node (lf 15369674949) (lf 1117018066141511764) (lf 15369674949) (lf 15369674949)) (node (lf 1859795) (lf 134705745166440) (lf 1859795) (lf 1859795)) (lf 102266124582923))) (node (node (node (lf 2483101701) (lf 13691617304) (lf 2483101701) (lf 2483101701)) (node (lf 95119232770189) (lf 1144039661758300212) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698602707) (lf 1130531058946473992) (lf 14698602707) (lf 14698602707)) (node (lf 3318163) (lf 1044936278015803404) (lf 3318163) (lf 3318163))) (node (node (lf 12013707411) (lf 1117010363385823256) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 1026926280639512634) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701915) (lf 1103496267982045206) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309873) (lf 855785095410728998) (lf 3309873) (lf 3309873))) (node (node (lf 15944730714125) (lf 9371810766343270563868) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926223028272) (lf 9150593972437638709312) (lf 175926223028272) (lf 175926223028272)) (node (lf 1908841) (lf 1130511269750145062) (lf 1908841) (lf 1908841)) (lf 3211625)) (node (node (lf 15369281699) (lf 1035947772606201946) (lf 15369281699) (lf 15369281699)) (node (lf 15503909063) (lf 1144039664040001622) (lf 15503909063) (lf 15503909063)) (node (lf 7986798679) (lf 1130531062973005892) (lf 7986798679) (lf 7986798679)) (lf 954863182198259723))) (node (node (node (lf 188423) (lf 1116991671687872536) (lf 188423) (lf 188423)) (node (lf 7449468967) (lf 8265006136212335362102) (lf 7449468967) (lf 7449468967)) (node (lf 1761367) (lf 1130512367516958732) (lf 1761367) (lf 1761367)) (node (lf 3260685) (lf 8781343815899115896854) (lf 3260685) (lf 3260685))) (node (node (lf 117108525670547) (lf 1144040757645852696) (lf 117108525670547) (lf 117108525670547)) (node (lf 1414164371814563866) (lf 8043744288718243676218) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 17114587355) (lf 1130525562596212762) (lf 17114587355) (lf 17114587355)) (node (lf 3244351) (lf 1044939579503476798) (lf 3244351) (lf 3244351))) (node (node (lf 121506572181645) (lf 1026940572277620764) (lf 121506572181645) (lf 121506572181645)) (node (lf 9445602264933595545760) (lf 14228750420) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 17047609574) (lf 1130514568553513002) (lf 17047609574) (lf 17047609574)) (lf 3416479)) (node (node (lf 10846928735012479320070) (lf 7896026217641687826484) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15637979273) (lf 136354072559706) (lf 15637979273) (lf 15637979273)) (node (lf 206716307161192) (lf 1130525566220091472) (lf 206716307161192) (lf 206716307161192)) (lf 963875879145439243))) (node (node (node (lf 9887580933094851559428) (lf 1116994970222805016) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12550856883) (lf 8265096208204882935862) (lf 12550856883) (lf 12550856883)) (node (lf 2040023) (lf 134702523645972) (lf 2040023) (lf 2040023)) (node (lf 3408153) (lf 6272613645666841002010) (lf 3408153) (lf 3408153))) (node (node (lf 12282159251) (lf 1026919681556381724) (lf 12282159251) (lf 12282159251)) (node (lf 12953559213) (lf 1117018064396681274) (lf 12953559213) (lf 12953559213)) (node (lf 17248821409) (lf 1130511269347491872) (lf 17248821409) (lf 17248821409)) (lf 3260743)) (node (node (lf 1827007) (lf 819754099771097140) (lf 1827007) (lf 1827007)) (node (lf 15235342531) (lf 1144040762880540774) (lf 15235342531) (lf 15235342531)) (node (lf 974931) (lf 1130517867491098672) (lf 974931) (lf 974931)) (lf 139646432641035)) (node (node (lf 15637815463) (lf 918839889179967540) (lf 15637815463) (lf 15637815463)) (node (lf 114912724082829) (lf 136354877866086) (lf 114912724082829) (lf 114912724082829)) (node (lf 1810621) (lf 828753600028393480) (lf 1810621) (lf 1810621)) (lf 981902372551442443)))) (node (node (node (node (lf 548899) (lf 837755296490422296) (lf 548899) (lf 548899)) (node (lf 10994520702000933650442) (lf 9371900851529957670964) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1513262256791076880) (lf 138001058430984) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 17249067201) (lf 7010456379322219577356) (lf 17249067201) (lf 17249067201))) (node (node (lf 2214731785) (lf 981901273039798296) (lf 2214731785) (lf 2214731785)) (node (lf 65425170161687) (lf 1035953270835429430) (lf 65425170161687) (lf 65425170161687)) (node (lf 15101305051) (lf 1103475377260806166) (lf 15101305051) (lf 15101305051)) (node (lf 3227943) (lf 936849888300892192) (lf 3227943) (lf 3227943))) (node (node (lf 12550643867) (lf 8264979100320919928860) (lf 12550643867) (lf 12550643867)) (node (lf 140200686117051) (lf 8043744292016778559552) (lf 140200686117051) (lf 140200686117051)) (node (lf 57731273252903) (lf 1103496268921569316) (lf 57731273252903) (lf 57731273252903)) (lf 3440987)) (node (node (lf 2885984291) (lf 117661435789398) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289221) (lf 8265123247394833252438) (lf 117111747289221) (lf 117111747289221)) (node (lf 2040053) (lf 1130511271360757822) (lf 2040053) (lf 2040053)) (lf 123156845821963))) (node (node (node (lf 4630618117) (lf 123156845821976) (lf 4630618117) (lf 4630618117)) (node (lf 846773498580123812) (lf 7896044233139708969014) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14698569875) (lf 1130485979237498892) (lf 14698569875) (lf 14698569875)) (node (lf 3514795) (lf 8781559983183671934988) (lf 3514795) (lf 3514795))) (node (node (lf 14161207443) (lf 1035947767908483096) (lf 14161207443) (lf 14161207443)) (node (lf 12416639157) (lf 9371810782835944980538) (lf 12416639157) (lf 12416639157)) (node (lf 69825364451415) (lf 1130531059885998102) (lf 69825364451415) (lf 69825364451415)) (node (lf 3506485) (lf 936849888703545382) (lf 3506485) (lf 3506485))) (node (node (lf 1279039888305635340) (lf 1144026466008154140) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691421873) (lf 1117018064799334464) (lf 106115691421873) (lf 106115691421873)) (node (lf 15638257893) (lf 1103496269055787046) (lf 15638257893) (lf 15638257893)) (lf 3391859)) (node (node (lf 12148121765) (lf 15033794656) (lf 12148121765) (lf 12148121765)) (node (lf 1630405) (lf 139652339056726) (lf 1630405) (lf 1630405)) (node (lf 16712130791) (lf 1130517868967493702) (lf 16712130791) (lf 16712130791)) (lf 12214255627))) (node (node (node (lf 9739988966106397196292) (lf 112162400288792) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4362477585) (lf 9371810780636921724982) (lf 4362477585) (lf 4362477585)) (node (lf 12618104419007622332438) (lf 1103509461450686476) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3211535) (lf 8781388851895389683734) (lf 3211535) (lf 3211535))) (node (node (lf 117110136348821) (lf 112161730035740) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015911211163) (lf 9371909862027747311674) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332689952801) (lf 1103472079396962336) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408193) (lf 1044942878038360132) (lf 3408193) (lf 3408193))) (node (node (lf 8117414157133615939724) (lf 123155772080156) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1597507) (lf 125358688534614) (lf 1597507) (lf 1597507)) (node (lf 17047609574) (lf 1130531061228175402) (lf 17047609574) (lf 17047609574)) (lf 3441023)) (node (node (lf 88859811120685952352403462) (lf 8486322028001467220020) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1044949476048404616) (lf 15302656096) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 9445854497302812360888) (lf 1103509466953613406) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 1008911876090232843))) (node (node (node (lf 112711552966797) (lf 963875879145439256) (lf 112711552966797) (lf 112711552966797)) (node (lf 12550824083) (lf 8043744286519220420662) (lf 12550824083) (lf 12550824083)) (node (lf 2040033) (lf 1103490770289606676) (lf 2040033) (lf 2040033)) (node (lf 3195163) (lf 828755800259641370) (lf 3195163) (lf 3195163))) (node (node (lf 13745439023113) (lf 9371756723147742019612) (lf 13745439023113) (lf 13745439023113)) (node (lf 12684992669) (lf 9371981919621785370682) (lf 12684992669) (lf 12684992669)) (node (lf 6913024035) (lf 1103496268653133856) (lf 6913024035) (lf 6913024035)) (lf 3195211)) (node (node (lf 53328528777241) (lf 963869287847215156) (lf 53328528777241) (lf 53328528777241)) (node (lf 1613893) (lf 1026938377012428884) (lf 1613893) (lf 1613893)) (node (lf 2023669) (lf 1130531061630828592) (lf 2023669) (lf 2023669)) (lf 837755296490422283)) (node (node (lf 12416589989) (lf 1026926280236859444) (lf 12416589989) (lf 12416589989)) (node (lf 990906280989769924) (lf 1103458883646619656) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 69826438225983) (lf 5534689831825006821388) (lf 69826438225983) (lf 69826438225983)) (lf 1144031961552699403)))) (node (node (node (node (lf 1597573) (lf 981870486713761816) (lf 1597573) (lf 1597573)) (node (lf 102815948431523) (lf 1026940573888233524) (lf 102815948431523) (lf 102815948431523)) (node (lf 5839167571) (lf 1103490769484300296) (lf 5839167571) (lf 5839167571)) (node (lf 1157564758855778496) (lf 8560009903114404757516) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 5436088337) (lf 14227767320) (lf 5436088337) (lf 5436088337)) (node (lf 11437512780695877238806) (lf 126456051843126) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101305045) (lf 134702523662358) (lf 15101305045) (lf 15101305045)) (node (lf 3162411) (lf 8560181050895361425440) (lf 3162411) (lf 3162411))) (node (node (lf 120409073885339) (lf 9371783744745506291740) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325111) (lf 8265123235300205346880) (lf 12819325111) (lf 12819325111)) (node (lf 128108608413863) (lf 1130534359360454692) (lf 128108608413863) (lf 128108608413863)) (lf 3342687)) (node (node (lf 15235063971) (lf 981901278542774356) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 9371927891819419615318) (lf 1630279) (lf 1630279)) (node (lf 2023543) (lf 1130517868430622782) (lf 2023543) (lf 2023543)) (lf 864790088797028363))) (node (node (node (lf 10000343173) (lf 837768490630152216) (lf 10000343173) (lf 10000343173)) (node (lf 3288719403) (lf 8486340043499488362550) (lf 3288719403) (lf 3288719403)) (node (lf 186922681647124) (lf 1130493675819008012) (lf 186922681647124) (lf 186922681647124)) (node (lf 3211529) (lf 7010483405318030360596) (lf 3211529) (lf 3211529))) (node (node (lf 29138736029715) (lf 15033171992) (lf 29138736029715) (lf 29138736029715)) (node (lf 12953526453) (lf 13691732026) (lf 12953526453) (lf 12953526453)) (node (lf 12913288357932669026382) (lf 1130493676758532122) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3424567) (lf 999900283755282474) (lf 3424567) (lf 3424567))) (node (node (lf 88521223397517) (lf 8486457122796149047324) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691323553) (lf 136352327729216) (lf 106115691323553) (lf 106115691323553)) (node (lf 1908967) (lf 1130531060959739942) (lf 1908967) (lf 1908967)) (lf 3375481)) (node (node (lf 15369412773) (lf 139653278957694) (lf 15369412773) (lf 15369412773)) (node (lf 14027382921) (lf 9150593986731289870426) (lf 14027382921) (lf 14027382921)) (node (lf 17114783959) (lf 1103512763877933126) (lf 17114783959) (lf 17114783959)) (lf 963872580610506763))) (node (node (node (lf 1188963496839159814) (lf 125356539822104) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1466419) (lf 1008918478931623990) (lf 1466419) (lf 1466419)) (node (lf 14430036119) (lf 1130488178797658132) (lf 14430036119) (lf 14430036119)) (node (lf 3326223) (lf 855785094336987158) (lf 3326223) (lf 3326223))) (node (node (lf 954862087519248530) (lf 125355869569052) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9224227824150619963546) (lf 119859250413626) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1585320401457250336) (lf 1103475377931894816) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3547567) (lf 1071965575314260038) (lf 3547567) (lf 3547567))) (node (node (lf 1319063) (lf 15302098972) (lf 1319063) (lf 1319063)) (node (lf 5570650179) (lf 1117012568046501978) (lf 5570650179) (lf 5570650179)) (node (lf 909361) (lf 1103486374122078256) (lf 909361) (lf 909361)) (lf 11542921227)) (node (node (lf 127005875298467) (lf 7822257255745224917044) (lf 127005875298467) (lf 127005875298467)) (node (lf 1486237360290619402) (lf 136354475212896) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 2105595) (lf 1130534363923857512) (lf 2105595) (lf 2105595)) (lf 119860458373131))) (node (node (node (lf 139275) (lf 12885426200) (lf 139275) (lf 139275)) (node (lf 169328347856916) (lf 117659958689846) (lf 169328347856916) (lf 169328347856916)) (node (lf 1558297154224275530) (lf 1103509461987557396) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3375389) (lf 936849887898239002) (lf 3375389) (lf 3375389))) (node (node (lf 1261021641035644936) (lf 7896026204447548293148) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 35738356244527) (lf 1008918479602712640) (lf 35738356244527) (lf 35738356244527)) (node (lf 15504007363) (lf 1130531060557086752) (lf 15504007363) (lf 15504007363)) (lf 3342673)) (node (node (lf 53330676293657) (lf 1116991675178090548) (lf 53330676293657) (lf 53330676293657)) (node (lf 13758931139) (lf 119860995244116) (lf 13758931139) (lf 13758931139)) (node (lf 2007219) (lf 134703329247300) (lf 2007219) (lf 2007219)) (lf 963856087935844363)) (node (node (lf 15637880997) (lf 981896881033134132) (lf 15637880997) (lf 15637880997)) (node (lf 5436465227) (lf 1130485978969063432) (lf 5436465227) (lf 5436465227)) (node (lf 1720444884026638398) (lf 6124985642184786214924) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 15033171979))))) (node (node (node (node (node (lf 548869) (lf 139653278580747) (lf 548869) (lf 548869)) (node (lf 828759099600830600) (lf 7896161325630509187124) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6375989323) (lf 1130493675550572552) (lf 6375989323) (lf 6375989323)) (node (lf 140203773386943) (lf 7305577262904345001996) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 647175) (lf 119860458373144) (lf 647175) (lf 647175)) (node (lf 9002857885867424759956) (lf 8486484158687564480566) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610379350171) (lf 1130488178931875862) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178785) (lf 7010555469509138186272) (lf 3178785) (lf 3178785))) (node (node (lf 50029725442067) (lf 9150404801462079504412) (lf 50029725442067) (lf 50029725442067)) (node (lf 34638576148527) (lf 7896161332227578953792) (lf 34638576148527) (lf 34638576148527)) (node (lf 1099005867797004452) (lf 1130500274499485732) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3539285)) (node (node (lf 12953329821) (lf 12215222326) (lf 12953329821) (lf 12953329821)) (node (lf 125908377182403) (lf 9371954912317672259668) (lf 125908377182403) (lf 125908377182403)) (node (lf 2056419) (lf 138002669437008) (lf 2056419) (lf 2056419)) (lf 1144000075715018763))) (node (node (node (lf 1089541) (lf 1144000075715018776) (lf 1089541) (lf 1089541)) (node (lf 12483649698) (lf 1035953270701211700) (lf 12483649698) (lf 12483649698)) (node (lf 14698586323) (lf 1130517864806744072) (lf 14698586323) (lf 14698586323)) (node (lf 3227907) (lf 8781415867995595816972) (lf 3227907) (lf 3227907))) (node (node (lf 1812127763) (lf 125358687567896) (lf 1812127763) (lf 1812127763)) (node (lf 7010591510958326464662) (lf 7822284280641524072506) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832738461) (lf 1130512368188047382) (lf 14832738461) (lf 14832738461)) (node (lf 3211569) (lf 999900283352629284) (lf 3211569) (lf 3211569))) (node (node (lf 1286173) (lf 1026926278626246684) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 1026943873228472384) (lf 1581121) (lf 1581121)) (node (lf 9076843046387410583718) (lf 138001058676774) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3514795)) (node (node (lf 1351717) (lf 1144031964640034902) (lf 1351717) (lf 1351717)) (node (lf 12027736550504854511622) (lf 1035953272982913110) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 8523800679) (lf 1103490773510832196) (lf 8523800679) (lf 8523800679)) (lf 1116991671687872523))) (node (node (node (lf 13221666949) (lf 125356405587992) (lf 13221666949) (lf 13221666949)) (node (lf 4228243499) (lf 7822284278442500816950) (lf 4228243499) (lf 4228243499)) (node (lf 14832803989) (lf 138001058463756) (lf 14832803989) (lf 14832803989)) (node (lf 3178765) (lf 936849887495585812) (lf 3178765) (lf 3178765))) (node (node (lf 46732801187861) (lf 136354743648280) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638576050203) (lf 116560715481146) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202833862871) (lf 1130507970409906202) (lf 140202833862871) (lf 140202833862871)) (node (lf 3506491) (lf 1071957878195994672) (lf 3506491) (lf 3506491))) (node (node (lf 103914654638221) (lf 117658213859356) (lf 103914654638221) (lf 103914654638221)) (node (lf 141300197630113) (lf 1008922878454530132) (lf 141300197630113) (lf 141300197630113)) (node (lf 8523735143) (lf 1130507971483648042) (lf 8523735143) (lf 8523735143)) (lf 3539321)) (node (node (lf 125906229436549) (lf 6863008549512073887796) (lf 125906229436549) (lf 125906229436549)) (node (lf 15638077637) (lf 1144039664308437082) (lf 15638077637) (lf 15638077637)) (node (lf 9372063017957162926262) (lf 1103509465611436106) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 1116994970222805003))) (node (node (node (lf 614411) (lf 1008908577555300376) (lf 614411) (lf 614411)) (node (lf 12550840499) (lf 1144026467752984630) (lf 12550840499) (lf 12550840499)) (node (lf 16711868629) (lf 1103473178103300116) (lf 16711868629) (lf 16711868629)) (node (lf 3277079) (lf 1044936278686892054) (lf 3277079) (lf 3277079))) (node (node (lf 10256632912558071889926) (lf 918833290499489820) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12685107373) (lf 9371954898024021098554) (lf 12685107373) (lf 12685107373)) (node (lf 123709890896033) (lf 138001058627616) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162439) (lf 1044957171689521246) (lf 3162439) (lf 3162439))) (node (node (lf 1826971) (lf 136349911810076) (lf 1826971) (lf 1826971)) (node (lf 15235326147) (lf 136354744336504) (lf 15235326147) (lf 15235326147)) (node (lf 860209) (lf 1130512369932877872) (lf 860209) (lf 860209)) (lf 117653515730955)) (node (node (lf 15637733541) (lf 102266661453876) (lf 15637733541) (lf 15637733541)) (node (lf 14631403723) (lf 16644866168) (lf 14631403723) (lf 14631403723)) (node (lf 2105533) (lf 7674521149379438624776) (lf 2105533) (lf 2105533)) (lf 14227767307)))) (node (node (node (node (lf 548875) (lf 94568469200920) (lf 548875) (lf 548875)) (node (lf 1044936280432230536) (lf 8486457135990288580660) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 7449862223) (lf 1103478674856214536) (lf 7449862223) (lf 7449862223)) (node (lf 9445881521099197104318) (lf 8781316788803793485836) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 2214731789) (lf 1671192) (lf 2214731789) (lf 2214731789)) (node (lf 34638307680279) (lf 123157516910646) (lf 34638307680279) (lf 34638307680279)) (node (lf 9224371956933029675162) (lf 1130493676490096662) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326241) (lf 855785095008075808) (lf 3326241) (lf 3326241))) (node (node (lf 10404368996933625331722) (lf 7822257242551085383708) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 11732696719070832541742) (lf 116561118134336) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 1892455) (lf 1103489671851704356) (lf 1892455) (lf 1892455)) (lf 3490135)) (node (node (lf 123158188531868) (lf 12886310976) (lf 123158188531868) (lf 123158188531868)) (node (lf 14295801989) (lf 1144039663905783892) (lf 14295801989) (lf 14295801989)) (node (lf 1859763) (lf 138004280049768) (lf 1859763) (lf 1859763)) (lf 105564659515403))) (node (node (node (lf 4630585349) (lf 116559775957016) (lf 4630585349) (lf 4630585349)) (node (lf 103915460059277) (lf 9372062981116543303732) (lf 103915460059277) (lf 103915460059277)) (node (lf 14430134467) (lf 1130534357481406472) (lf 14430134467) (lf 14430134467)) (node (lf 3326211) (lf 7453340366678639755276) (lf 3326211) (lf 3326211))) (node (node (lf 14161191059) (lf 1144031961552699416) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 8486367067296275890234) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690001999) (lf 1130517865746268182) (lf 53332690001999) (lf 53332690001999)) (node (lf 3375413) (lf 882806693175001126) (lf 3375413) (lf 3375413))) (node (node (lf 18143888187405) (lf 954875281658249244) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926223028256) (lf 9371954901322555981888) (lf 175926223028256) (lf 175926223028256)) (node (lf 8121032807) (lf 1103490771497566246) (lf 8121032807) (lf 8121032807)) (lf 3309929)) (node (node (lf 99517413499043) (lf 14631141466) (lf 99517413499043) (lf 99517413499043)) (node (lf 127008023044291) (lf 126458199326806) (lf 127008023044291) (lf 127008023044291)) (node (lf 7986798647) (lf 1130534361507938372) (lf 7986798647) (lf 7986798647)) (lf 963870381587218443))) (node (node (node (lf 319495) (lf 1144013269854748696) (lf 319495) (lf 319495)) (node (lf 7449600047) (lf 1026926280371077174) (lf 7449600047) (lf 7449600047)) (node (lf 52232641372183) (lf 1130514566540247052) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293453) (lf 828750302432985110) (lf 3293453) (lf 3293453))) (node (node (lf 117110136283283) (lf 16643981336) (lf 117110136283283) (lf 117110136283283)) (node (lf 1414162721943142426) (lf 1026938375267598394) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 17114587351) (lf 1103509462390210586) (lf 17114587351) (lf 17114587351)) (node (lf 3277119) (lf 1071961177267748926) (lf 3277119) (lf 3277119))) (node (node (lf 6936696433977169445004) (lf 119857237147676) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9445602264933595480224) (lf 1117009269511618644) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 17047609574) (lf 1130517867088445482) (lf 17047609574) (lf 17047609574)) (lf 3359103)) (node (node (lf 10847144907794593103878) (lf 8043600170231632674868) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1908945) (lf 139652607492186) (lf 1908945) (lf 1908945)) (node (lf 25233924214) (lf 1103509466014089296) (lf 25233924214) (lf 25233924214)) (lf 981890277923356679))) (node (node (node (lf 1206973497100812292) (lf 1144016568389681176) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12282388643) (lf 1026937275487518774) (lf 12282388643) (lf 12282388643)) (node (lf 1843413) (lf 138001058529300) (lf 1843413) (lf 1843413)) (node (lf 3490073) (lf 828750302701420570) (lf 3490073) (lf 3490073))) (node (node (lf 14429905047) (lf 8486313007608072929308) (lf 14429905047) (lf 14429905047)) (node (lf 12953559197) (lf 1144039662160953402) (lf 12953559197) (lf 12953559197)) (node (lf 141302345375905) (lf 1103490771094913056) (lf 141302345375905) (lf 141302345375905)) (lf 3293511)) (node (node (lf 999903581619568790) (lf 864790096044884020) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 14161633475) (lf 16644669560) (lf 14161633475) (lf 14161633475)) (node (lf 974899) (lf 1103503966308384816) (lf 974899) (lf 974899)) (lf 94568469200907)) (node (node (lf 12416508041) (lf 7822284277342989189172) (lf 12416508041) (lf 12416508041)) (node (lf 112713566560397) (lf 139653412798566) (lf 112713566560397) (lf 112713566560397)) (node (lf 1153058959936684220) (lf 936849886690279432) (lf 1153058959936684220) (lf 1153058959936684220)) (lf 1008923970718318603)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864776894657298456) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1342097980609806346) (lf 1026938374864945204) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 15101206733) (lf 1103486371437723656) (lf 15101206733) (lf 15101206733)) (node (lf 17249018081) (lf 7453178237092054122508) (lf 17249018081) (lf 17249018081))) (node (node (lf 3288473609) (lf 1008922871206674456) (lf 3288473609) (lf 3288473609)) (node (lf 65424633159703) (lf 15302311990) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832853205) (lf 1130496975025029142) (lf 14832853205) (lf 14832853205)) (node (lf 3260711) (lf 1044936279357980704) (lf 3260711) (lf 3260711))) (node (node (lf 14698127515) (lf 1026922980091314204) (lf 14698127515) (lf 14698127515)) (node (lf 12953575607) (lf 1026938375670251584) (lf 12953575607) (lf 12953575607)) (node (lf 56631493189671) (lf 1130525563267301412) (lf 56631493189671) (lf 56631493189671)) (lf 3539291)) (node (node (lf 2886000675) (lf 123158993928288) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311429) (lf 1026940576169934934) (lf 125907840311429) (lf 125907840311429)) (node (lf 2007269) (lf 1130512370872401982) (lf 2007269) (lf 2007269)) (lf 1409035))) (node (node (node (lf 4630683653) (lf 15302230040) (lf 4630683653) (lf 4630683653)) (node (lf 846773498580123788) (lf 8043618185729653817398) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 8043744303020015894674) (lf 1130488178260787212) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3547567) (lf 828744804740546580) (lf 3547567) (lf 3547567))) (node (node (lf 12013756563) (lf 14630469656) (lf 12013756563) (lf 12013756563)) (node (lf 12953526455) (lf 954875283671515194) (lf 12953526455) (lf 12953526455)) (node (lf 69825364451407) (lf 1130534358420930582) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522869) (lf 999900283486847014) (lf 3522869) (lf 3522869))) (node (node (lf 1279038238836817932) (lf 8043735265026314502172) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691389105) (lf 1144039662563606592) (lf 106115691389105) (lf 106115691389105)) (node (lf 15638257893) (lf 1130517866820010022) (lf 15638257893) (lf 15638257893)) (lf 3424627)) (node (node (lf 11611185285) (lf 126459139424358) (lf 11611185285) (lf 11611185285)) (node (lf 13356277897) (lf 9372062999808240975958) (lf 13356277897) (lf 13356277897)) (node (lf 16712130775) (lf 1130525565549002822) (lf 16712130775) (lf 16712130775)) (lf 864793387331960843))) (node (node (node (lf 9739988966106397196292) (lf 954863182198259736) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1369129474381430800) (lf 954875283403079734) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14430134423) (lf 1130534357749841932) (lf 14430134423) (lf 14430134423)) (node (lf 3244303) (lf 828753600967917590) (lf 3244303) (lf 3244303))) (node (node (lf 117110136283269) (lf 954857689472204828) (lf 117110136283269) (lf 117110136283269)) (node (lf 102816351084699) (lf 8265123232001670463546) (lf 102816351084699) (lf 102816351084699)) (node (lf 193520556818512) (lf 1130493677161185312) (lf 193520556818512) (lf 193520556818512)) (node (lf 3440961) (lf 936857586492899398) (lf 3440961) (lf 3440961))) (node (node (lf 8117414155484147122316) (lf 9150593952646429409308) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4765294659) (lf 14362968150) (lf 4765294659) (lf 4765294659)) (node (lf 17047609574) (lf 1130534359763107882) (lf 17047609574) (lf 17047609574)) (lf 3506559)) (node (node (lf 12282290339) (lf 9371765743541136310324) (lf 12282290339) (lf 12282290339)) (node (lf 1663051) (lf 1117018066946818144) (lf 1663051) (lf 1663051)) (node (lf 2089211) (lf 1130531064717836382) (lf 2089211) (lf 2089211)) (lf 12885426187))) (node (node (node (lf 94568470126724) (lf 981890277923356696) (lf 94568470126724) (lf 94568470126724)) (node (lf 6863008549520194945170) (lf 8265105215404137693238) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 136354475983060) (lf 1103496267847827476) (lf 136354475983060) (lf 136354475983060)) (node (lf 3244315) (lf 7453250302382673575962) (lf 3244315) (lf 3244315))) (node (node (lf 18143619768329) (lf 6863008536317934354460) (lf 18143619768329) (lf 18143619768329)) (node (lf 7084401006900703232156) (lf 139650460008506) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15504023779) (lf 1130517866417356832) (lf 15504023779) (lf 15504023779)) (lf 3178833)) (node (node (lf 53330676293661) (lf 981883686356729908) (lf 53330676293661) (lf 53330676293661)) (node (lf 1459212463387459588) (lf 117661971955796) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 2056437) (lf 1103512762401538096) (lf 2056437) (lf 2056437)) (lf 864776894657298443)) (node (node (lf 11879620745) (lf 9150449850652492824628) (lf 11879620745) (lf 11879620745)) (node (lf 990906280989769868) (lf 1130480481410842632) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1720444884563640414) (lf 5682263784414951669772) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 1008926169741606923)))) (node (node (node (node (lf 1335443) (lf 1008892084880637976) (lf 1335443) (lf 1335443)) (node (lf 102266125508770) (lf 8486484157588052852788) (lf 102266125508770) (lf 102266125508770)) (node (lf 6107603027) (lf 1130512367248523272) (lf 6107603027) (lf 6107603027)) (node (lf 3162371) (lf 828753600296828940) (lf 3162371) (lf 3162371))) (node (node (lf 5436219409) (lf 1117009263874179096) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091751) (lf 9150620988537844842550) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305037) (lf 138001058545686) (lf 15101305037) (lf 15101305037)) (node (lf 3195179) (lf 8560226086891635212320) (lf 3195179) (lf 3195179))) (node (node (lf 12550627475) (lf 918839887569354780) (lf 12550627475) (lf 12550627475)) (node (lf 140200551866551) (lf 1026940574693539904) (lf 140200551866551) (lf 140200551866551)) (node (lf 131407143297191) (lf 1130496976098770982) (lf 131407143297191) (lf 131407143297191)) (lf 3375457)) (node (node (lf 11476983971) (lf 14228488276) (lf 11476983971) (lf 11476983971)) (node (lf 56630687883331) (lf 1026943874704867414) (lf 56630687883331) (lf 56630687883331)) (node (lf 8523817079) (lf 1130525565012131902) (lf 8523817079) (lf 8523817079)) (lf 112162266054667))) (node (node (node (lf 10000375941) (lf 864790088797028376) (lf 10000375941) (lf 10000375941)) (node (lf 3288719399) (lf 102266795671606) (lf 3288719399) (lf 3288719399)) (node (lf 1531270608053633044) (lf 1130494775330652172) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227913) (lf 7453205263087864905748) (lf 3227913) (lf 3227913))) (node (node (lf 29139004497941) (lf 1117015860944044056) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622837) (lf 1117004870257147962) (lf 16711622837) (lf 16711622837)) (node (lf 12913288357382577635406) (lf 1130494776270176282) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3522871) (lf 1044936280029069354) (lf 3522871) (lf 3522871))) (node (node (lf 86322065875085) (lf 116558702215196) (lf 86322065875085) (lf 86322065875085)) (node (lf 141300197744817) (lf 139650862661696) (lf 141300197744817) (lf 141300197744817)) (node (lf 16712016101) (lf 1103512761730449446) (lf 16712016101) (lf 16712016101)) (lf 3408249)) (node (node (lf 15369281669) (lf 15436447846) (lf 15369281669) (lf 15369281669)) (node (lf 1908935) (lf 9371954915616207143002) (lf 1908935) (lf 1908935)) (node (lf 17114783927) (lf 1130534361642156102) (lf 17114783927) (lf 17114783927)) (lf 981886979388424203))) (node (node (node (lf 1122437) (lf 12214255640) (lf 1122437) (lf 1122437)) (node (lf 3691421747) (lf 125358017265718) (lf 3691421747) (lf 3691421747)) (node (lf 16577650839) (lf 1103469879568367636) (lf 16577650839) (lf 16577650839)) (node (lf 3195157) (lf 882806692101259286) (lf 3195157) (lf 3195157))) (node (node (lf 954862087049461892) (lf 11544002588) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9224218816401005428890) (lf 9150566947541339553850) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 193520556703776) (lf 1130496975696117792) (lf 193520556703776) (lf 193520556703776)) (node (lf 3178821) (lf 936859785516154954) (lf 3178821) (lf 3178821))) (node (node (lf 1564833) (lf 1117018062383415324) (lf 1564833) (lf 1564833)) (node (lf 6644392003) (lf 1144034165810774106) (lf 6644392003) (lf 6644392003)) (node (lf 7449944145) (lf 1130507971886301232) (lf 7449944145) (lf 7449944145)) (lf 102258473893899)) (node (node (lf 126456052375714) (lf 7896044232040197341236) (lf 126456052375714) (lf 126456052375714)) (node (lf 12175256455500754599946) (lf 139653010145376) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2056413) (lf 5460866824533992112136) (lf 2056413) (lf 2056413)) (lf 1671179))) (node (node (node (lf 139271) (lf 1116998268757737496) (lf 139271) (lf 139271)) (node (lf 169328347742228) (lf 9150548930943806783542) (lf 169328347742228) (lf 169328347742228)) (node (lf 1558297154224275482) (lf 1130531059751780372) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3391773) (lf 1044936278955327514) (lf 3391773) (lf 3391773))) (node (node (lf 1261025489527685128) (lf 8264961085922410414108) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 69823350956091) (lf 125358017347648) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504007331) (lf 1130534359092019232) (lf 15504007331) (lf 15504007331)) (lf 3375445)) (node (node (lf 10625612834976674545680) (lf 112162401255478) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 14295802051) (lf 9150566961834990714964) (lf 14295802051) (lf 14295802051)) (node (lf 2056439) (lf 134703463465030) (lf 2056439) (lf 2056439)) (lf 981870486713761803)) (node (node (lf 12416589961) (lf 125358017249332) (lf 12416589961) (lf 12416589961)) (node (lf 5436465223) (lf 1130488177992351752) (lf 5436465223) (lf 5436465223)) (node (lf 141304358953151) (lf 6493920523659648335884) (lf 141304358953151) (lf 141304358953151)) (lf 1117015860944044043))))))
set_option maxRecDepth 524288 in
private def p29722 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36da7f2c07f1f8e3eb47f288d89fff103c0b08d509ffb015400180e69ff701ac12b86490d4f1d2c353407f80fe078c03f89a111b217842ee85db0bae05b40b4816502be0d4c192828d03ca327c6ad8ff31fd13f867f0808a9ff31cec3324ff78cca3fd639d86569fd330540268243012e339c6628fe901ee029c7f0c6591e32039a356c62d0d59002612182571f461a94004804d0c423f8464b4ff380c601946604ff1828a3e6a632c7490cc101fe2f089a1046a23640b6816902ca057c7f28065049201fc6838c8f197a335c68b809b081e31947dc80f71a1607bc6034c65824e04a403b803f18c901fe46c89a11fca0924032815f02d205b403f8ce3193635c42078fef1fe230427dcc04d1f713fc60f78d5a9fdf013401680951fdb03dc7f3c0551f43022c7d0863a80ff23644d08fe5032a0924032815f02ca05a40b685e1046a176c2eb807f1fce0a7c19283271fd7095c35286211fc31a7410b407f8bb201fc04d809f1fc233dc7d58cf29fd3327c6c5804d081e022a7f3c5d90ac6327c6c3804d1fc23eac6c14fe59a8635140f88fe38ac2355233cc7310cf13f8612480650bb210244d782170d3e189432a808b013632ec23d8cf89fbf09240328d6919e6371404d8fd9881e3e8a4d0c5db1fb523662f085db11b226847d78fd91fbb08d47edc19f044d3f667d78fd31b253f5e0ca806507e60fb46d78dcb00720d6400b4fd58a1e0ea27e9c5db0bae0cdc7e4c29f06493ebe6a08fd31af23f5446c8fc90456355c1228065009e176c2eb816d1bb23e6404586570c521a547d2828d1f5d3f567e98d7902be33fc2ed85d7012a30bc0b48fd51f5f3ebc1924fd58b1615fc0ff82ac9fa7268468e8d410326059466980631fa63f4404d815f19fd3f4e7cc816d1bb13f4611f804f0bb6175c0458fa30cae0c9c31483250d2a0a340e649a19f9223642ed85d7045a08c46ab8d7900ca08f40b6816902be376465b8cff1f32013404d808b0cae18a434a89a11a823e8c7e7cfa51f2b0c9c146832493433f2446c822d1aae01941188d79047a05b46ec8f9902d232dc026815f19fe026c04586530c421a9412b85db0bae0c9c7ca83248d2326843484fa79f463e647d34fcd8e921a427e4cc5711b23f1c0af8cff011e01842f08fc91aae08e40b6816902ca376465b8cd302563f3c07b8fcc9f9f01347cc8fb7011609140f08d409f9b07dc6174fcb8e9619d27e4cc5711b23f1c0af8cff011e01842ed85d90452089c68e802300660594669812b00d6191c310867302da05a41f48dd9196e372c053847b021d3f1e2f085db1f8b08dc11d8fc38332089a7e0c7490dcd3efe33a8fbd8e9619527ddc68703013ede053804d1f6d3ee6053808b1f6f194c32a86570c42189431486870cea19940c0810f095603a27dac6290c7e01727d9c6671f631cc434b4f9f81ce01544d3c66113431d2431d48d991b217642c4857f02da05a40b28dd9196e3e7c6e58f291b7e118422789a091b323642ec85d70b1215fc0b6816902ca376465b8cd308f6372c79489a71b7d3ebe19b8d92934f118422789a69f5b176c1114fab87da0f9a4d1c62d0d3123662f085df0bba17642c4857f02da05a40b2815f1bb2334c67f84b5095a11ec7ce8dcb1e520f9c23088d9134605541f684f09f531a64045862d0cb53e9e0b08dd89f4b065c0e64fa384ae022c3528fa18e92194a7cfccd30bb211ec4d74f9d824e04a40958c8318ae3e6e01f80769f33176420584071f2f36fc7948dca9dfb3bf42e54f95853e364a35fc5d70aad18de31b86be9f2709f47adcf5b0d813e4621e8f8f8e0a173c31ac6350e893e3631c8f629f17167c7c086398c721d3a7c4c17509b13e1e165857108fd3e1608481329f071c1413086350d6a09f27c0c59f0bf53dfe13e8f7d8e7e1ac63a686b09ef3166c7bc46398c721cf42e74f7b883a10f27bcc265050d3dde2b8827c9eeb167c2e74f73833a00927b8c17709b13dbe0be84d89edb18e43694f6b89b210743918f698e0610f27b3c7250c6a1b641974f65883e11fa7b1c5ab0bf53d860be832e8d731d4435c4f5f8e021d3439046b382ee0cba319c6b3065e18cc36b4f5d8e9e3d6e3a886ae9eb3097c13e4f5781ca0a6a7aac6810e071d0c38147118e221d4433e466f8c6a19ba7a9c7510e213d4631986bd05351cde2b987150e861cda7a7c6ff0e131d443844f4d8d023d2e3a186b29e93007c01085009e8f068c1104f458b623d0e07284529e83161c2bc8f0684ab09540bc83329e7f128c1c983f49e7b172c79dc4d71e731d043a187228a0b165c2824f378c22175279ac41d08753cce0cc82209e5f0c5416d449d8bca17b424e8f2e9e6317942f6849f1e5f063c0af834a9e5b0a0405680d89e570da41f14f2986d20fa2793c0a901b13c965b3852f16c53c8e3a486a485bf176c17382de9e43176c16f4f1f8bae185478ec2ed0bdd3c6e3768f198e62199a78bc2e504ce0a120cec19b033a164a78ac28301b13c4e25684da9e2302a406d4f0f893e0fea4c8c99105ce2aca786c5d70bb62bda277c7490ded139e27784e70bdd3c2e611847b18513c2625382f50bdd3c1e1778f05894e17ba781c19f043d3c0624f85ee9dff17e477ec73d1df71d443a74ef98b46173a77bc5a50b9d3bd6214842b00493bce13182fb05913bc60cf81de9ddf12ac776c42308f9) (q (ReplayFast.packedGroup 6 0x416c82e825920bf270c1848986a0bb175c82e82fb06122cfa82ec5d715420bfc528505b8b0e15dc82981f50402141c0b1858b0afe07a41588f6d152e414412882630d820b2a7b6c5870aee07d4100850720b22cca360c32d1eda1b0282cc2591371414e0b190510b1615fc2eb82ab20a609644e19059130d414e2c5857f055641442eb905314a22cfc82cc3091af5414e2c5857f055641442eb8d7b05fe0bec55050518b1615fc2ed8f0d131a0964558905120b6058c82c82ab20a541662ed85770b0e416282dc5770b0e176c662905983ea08042838aeaa0a30594662815f1976176c0ff816920a221aa82bc303147d41567be827aa0a728fc1818d7aa0a3321c07b8bfea09f16a425885faa09b098413d504b9b3210246d2504983320892823c02f00b141160ad834ea0871adc36e87470b9d41060b182aaa07f098c18482ca8e9f1d443a78f808cbf197c3a5863c9e173c2c5ff503d82d20ab280fc23d047e347a630c50f0a9d1afe2eb85db064a076c35f4c378816101c80f4c3198c240f46188129186d40f6097812b18b931866308cbb025a30ea81cd0392077175c2a9503984a20ce267ec26119f940de10b808b1f7a1a7a81ac5d91a9a3ca46a550338d3a40be014806ca05b1cec34a50298d16409e39d863e9f9f018c7e750258bb21024206901f9a663ca46985003809a022c7fb80ea9b6b029c7e74cfd84f63d6c165462d8ea21b02314c5130a3236ea310c5db0bb23f4219cc62902d2236431682430012176467e8339192632ac7948ca70a3235d219cc0090c5a05a4314833919fa15fc2c585db0bae0c9415688d91b6a18848124fcf82ca32fa6dac00911b218b431485db0bae0ce4192828d02d233f40268065048636d2310c15f0c4136d60cb8fce99fb23642ed8cfd0bb6176480143398c5205a42ed85d9067236d4801ccab1fa2325a6dac3390c5205a4316800911b2176c67ec5d90b0e15fc67e8f290a5636d468f8fd1844e008c1f44db58bb23ca42ed85890afe05b41f484610046089c6a58d510a32113c5d74cfd8bb63534699822702be064467981650136332c031816d1fa2103c6e24339801205a480180650c5218b400488d90bb20ce431090250ac233f46e4809b205e3ca42068dba8d3b176479483e7189a0fb46da462180ca18a40b488d90c5a090c00485d90c4234cc6498cdb1e5240a42068d308c4318b4102869d00ca236412186208d3b026c04b8c028c5318b446c902d0d3a026c04b8629067240ca314d0270c52065c46c804f00ce18b412185db0bae0c941468fcfa03e3e9234ec8d90c52409c2048067205e18b2312c5d71672151c59f4621832e013c2ed85d7042e1a7434f86210c4a1a943498fcf04ad40be0cb8fd09fc73df42e64629a05e40b4813804f11b21024033862d04863f8c7d6903502be337c04586570c521a5481b8c0d040a07ec6aa8d030a26064c0e75037809e022c32b86290d2a194c310863b1fde03dc681805503fa00146aa8513039d40d67d6809b02be337a7f1d02d11b218b42f09035046a07f47f15035a05a409c46c840900ce18b42ed822702be06447e8809b012e40ce6019031840a33f62b08cfca05f40b481388d90812019c0b4862d0bb640bc64b822702be0644645809b1fa140be12185e10bae084c81781fd046a35d42a389c2a05f158465a502d801205a4801c15f200540ae2eb8aa10a8e2a72813c0091a4e2364004862d02d2409c64985e10bb6175c8158cdb06720c9415d82b5204a14b410281fd181608d44e189c1131a20e44bd859f01ea09847bfcf7f0b9940ae46c80090c5a05a4649840900ce090c8129029840a07f46058fef1a01409e649840900ce090c2ed8223044e06a4680815f2006336c7f78c0b040a40962b08d3ca04734cc28c8db08c931d2c3245021808201da6bac065009e065c6ba901f842e1a4c80ec74b0d3d3fd67fa8694a03706341a950198256022c03690178ca61d243235015807601da809c5db15e140462f085df007600f40ab500f881210346d846318de2022c318865ca01b195c045500b81160e8c32b90098e761baa803c6990e361bba802c04f00a234c27efc1cf1f8f06441134d75832e073a316c1690c590f0e28985191aea0f0c6b34fab86b60e8a6adc5d91f5518b664d8d5b00fa3f1c46c8fe50012348c126816d02ca057c6b88cc319c6029c04e80951ada30448018fdf03f635d4289862ca00717842ee85db0bae162c2bf82ad06a60c92316c03b009e17842ed8d070326073c34986990c4a18b431186ef2006008c1aa8227002e08d401c807b07e6358a801c5d907d20ef46b48d6706b6113c1d44d5b91b23f940048d23049a013c2ed816902ca057c66180630116195c31486951ab63f7c6ba8513039e06440cb82271a853fa628c83a29fbf07f41028fde9f8f23647f280091a4609340278fc7188a3eb46a18fe9032e018412686550c4a1a7c10b4fe980c2057c045808f19c53f962ec8409081a35a47948d66810f0d6c03fc47b07bd002646c8fe500fe057c2f085dd0bb6175c0048353064a0a34152816d02ca356c0328c9f0ac23fa40f98d8e801309240328fc71f5a176c2eb81e3053e07bc192832702da05a40438fdf001230ec61a8c3d1fde2fda7efcce31a0e30447f78c9a801301940488008810f17640438409081e10347ef90019e52) (ReplayFast.packedGroup 6 0x3652668c5db0322065c6684c73825204ac6398c49007e431e1f98078a18b03dc04a8127218a0604861c68b0e7618fc86150c582e2425c2ed85d7051a0c941498cc7014e038c0b780f70096176426984d1089a03a433087490c76430e07b90c1812a42f6025805ca17717642eb86770cea1cec3a586650d1203a4843c181089a134c2684ffd864e176c2eb8d2d051a0c9407b8d2905f60c0c4374d2d81ee025484b804b1a5a1a5c65f806320ee198433387490e6218ec32c908701163ff4680901f805a01527fec095009601540138029187e284403b8d23045a407a630c02921851a5e07b8095212e42fc34b8cc318c232f411290bd1981318607b8095212e012c2eb81931f3e3ff4126871b19a61a646304697a17e42ec07b8095009641dc33087490c761a5c622802900a942fe07b8095047e3e7a34bc04b01ee41dc33387310d2e19843a4863b012a175c85f8f9f00aa0934002802d2182318663081d0a18704ac03550c19aae089468e50bf81ee025485ec2451f3d34b669685e10bbe05c484b81552177012c07b90bb20ee19843a4863b0cce1cc434b80f7012a012c2eb8f9f00aa08fc122824d000a00b468381d12112143c2ab8d56a17703dc04a90971f3e08fc1228cc321123302696c5e10bbe05c484b8155024e03dc04a80e30096176465f8063014e41dc33086650e921cec31d8677021e42ec69983e707de42b469650bb8b1615fc23d8d3902da0ac48288d28a173177c2ec857f0bba1624032806100ce337c6208d4d206a3ca46ad844f08c213c46a784d50fdd42de0258fe6a16b091c11e8d5ea167175c20284091b6e3764858c51f0aad42be02590ad805e015a61bc5d9186d42ae1278d56a153429c1f44fd58bb2366479483e91b2e008c1aa844f1faa077a853c355089e0e82852c44f15a9428e7f78d029f8f176c7d281cd1f8e337a7cfc04b1ffa1c6c34c81cd002200147cf4ffd8096190c3348ffca143103c7cc4ff59fea074a84fc55319fd42762ec85d70bb62a2c17f8a36a13733cc7948cf0a133022c18686cf8cb21cc43675097820612da84ac553196d424e8448c34a1231764203840b19563ca4653508f9abe0a4c64d508d9ff219da7e1d05115613ef600b808b1f7a188a683c5db1a0e3f0c6a1508ba116334a112c1990449422e1638d568dc71cec37146f18da21bc2844c5db0456088a843c5d7204a42162a98d40a02f405c0454fbf8caa022a32fc2c701163efc08644ef811610542778652819300ac02580950252015c32f80c89f93175c2ed8fc8a10723c41995081824e04ac5088c46844b176c1148224a0ff40a40bf507d858e043283dc04b011a01ac02b9079a04e192a83bc0a701cd41d61638214a0e7108c255847ea0e3019410a506f85fe0cb2836c7530d871d34361506b809602540bf80e71ff21a2a834c6fd0da21942351c6a320431c6c3274a1184624082478c7410dad212e833884b142203044785067a0ce02fc062893ea0cf22740638824a0cb1a8c00b871b0c55418e65885f5196d41863988658a0bf107c7c846358c6a1c1282bc5d70bb60cdc1924f6d8b3e1732550c7530e271d3438947418e861d02387c70f0e4e1d5a380c74d0e011afe130827c896f17642eb85db0d7e3db425b81631542357c650804d02b633ac0b38d9f20ae351c11389a10046066469483e91a1a08fc6cc8067080e3fbc6bd8c190aa608146d2905d8ac2368a82bc5d720ae416e2a98da4a0af103c11e80650136022c32a8d7b0ac21d2c6d1869f03e2414e10b81971a5141166bd856103e2368a668c2271a8d2a860b185e10bba3344550904520712a862f0858b0afe0ac415589a103c60adc11a8aa099a317842c5857f064e2a8482882b1055626846685051864e176c82e90571e193c8e7918256a073176c8284aa18bae176c4c689c305fe263a25bcf6d198e1afc2f085dd207232fc25b834b069e0adc5505039998e17842eb85dd0bb6268481c9053131a270c17f898f056e0d2a829c5e120a540e666385e12072414e11a81e31989414682e8ab0a073175c2ed905f13192a862ec85d702ba05840c58c87199a0a4c5508a89095a2a3a7d7c04f0bb63e940e68fc7198112de7b68faf096e057465d4faf997e331c2c5857f0bb6321c158829320ba28fa25bccbf009e1afc6618f6d198e09042ec858b0afe175c2ed832901362ac43eb8b21167e41747d182b1096e05ac6664f6d8d7e059481c8cc29aeb40ec19c4cd183c608d235fcf6d02ca3db42eb85db0d7e0c9419b8cc48d7f41447b685770afe177435f8259066e3eb46608d7503da076c2ea8cd1137e14bc4e04d758bae32fc1228d750a1e151c2a78fae8d7f3db40af8cbb0aee162c2c3857f02d2321c35f82ad03ea07fc1008bff0a0e03dc46246bf82da33340b48c8702be32ec0f081eb0d7e268465e8bff11b233047f9840f04923fba828cf6d0aee162c2c3857f0bae176c4e18259064a05a4831906105593db682885770b16161c2bf85d720a6331c82d825920ba3db417f9063055241860f081ed20c1418e2bb85870bae07d410090618a0e2fa27b6d05120a6331c82d825920ba162c2bf906103b63db415450618bae153c3128cd2a0b7414c66390510aee162c2c3857f0bae270c17f8309131e261c15b82a903c207b428389b8a0a741442c5857f0bae058c82981e90562))) (q (q (ReplayFast.packedGroup 6 0x17740b0834f14a11b3e031824b0bb61b3c6a88735858e28fa367c5d90bb6089c01183e91f4610246e246978096092c1498097207619840318c451f4e17d420790988cf71b3c04546618496425c2eb86971f5e1a5439d86cd061a17d42a98cd28c57175c1dd82c71a0e18ac1a1828f14aa042425688f903122932315cd45044a342a1ddc5d90bb6198451b435fa12e0eec663805d19d60614071858b0afe0ac41ae8c37065631cc6bd862b06be40ec6d2435f9af6425c663806319a2038c02585d9049a103c312908f0cf6073c34c871b0dde0d7c6cc847b164119ee28982011b451896126804b012e022c32b873b0d2a073c28786248c57425c663806300960d0c8478097047e40ec7ec8da4877701741ae8c37212e057c65d8c5d0bae339c19b909f0a8a0ce2195c05d212e2aac1ae832b198e057c65d435d82c205b4675432b81c601745558c37064e06142c5857f0bae31741588c6919a2018c02585d90bae0cac6ce80990802022c32986550cae1d243a5873b0c761bd434a81cf0a1e155c6d285191b2e3ca46cc847b07b2001c02c432b99d631cc14b829119a2029c025835d039e1a6438d86ef06be3664203847b06550d7e2ec8f2907d2365c1aa844f08160ea21aec5d70a1e155c6d285130a32368c1dd8d968657018c025865b0c5619ec045810f012e049c864832b002e1b541ae835f0e9a1cd42b94c7399a2029c031804b0bb2175c63981cd0d321c6c32d866901d6113c6cb8f291b32101c23d808b151602642588d9d09d62a0a639c5d718d3093482d4c5d830a01742eb85db02be0c941468c45049a427a622c04b014e3114679840700c63f1c34c871b0cb619a404580eb0132113c67b83b919e131162ec85db1e520fa46788023089e089c0758cdf0cce09147d88fa4986f367c0af8cf89557038c2c5857f05f20ac482846a580c6092c02585db058e04246a882272112064462981cd011a00a403590210d311a5e6668161197519862eb85db148612b425a8a3908d228d20c2c05d01c6425c2ec858b0afe175c2ed8589197e336c0af8161056234a469c81850c9a11ec6998f2907d234c42308023089e089c68f82c7146a0c0c56a464d8bb2175c2ed909d05f60c0c57041858bae0614842428f8bb2175c2ed8a4b164a0c24555418580ba336c0b08d3901c6057c694858b0afe0ac484b8cbf0bb2175c2ed85890bea061468f82c714862b8423d886f1a660394794846115a9061602e8cdb02c234e40af8d290bea093c61b9097197e018c02585d90bae176c113802307d234cc23d8b251a4e0d0c69180971f45017602e828f030a1934330828d20ae349a330c64d00ba0a3c0c2816d1a7230dc6da8fcf212e32fc07b80950096175c83b906b0cce04ac3988c3f0cb242240458d1f04924212326cd75051d0616861864d02da03dc04a804b030a05fc09386970cc21d2431d86a500aa009c014802f18e635c426a8c451ac6431c6b64697812a03dc0bf8127030a3edc2ee85db0bae1a5c14683250bc205c4326835302da425c0258c5d1f423ed43544c5d997a333463480e90142028c62e80451e293ede32680f7012a425c02586ab0c7618fc3a4873b0cc21a2c35481851f4231cc6614fa182da029c0748c691ae231ce11f825698d317642eb84ab096222e2326c697051a05b407b8095212e012c82b8cc51b16029c3268d0b0d5618ec31f87490e76198434580e9030a113c26a8d810772361a326d097198a018c07b8095009608948408d4502fe3edc122868d01161cc42008407081619348198d828d57012c80f428f80ba03dc04a909700960a3c35590bf18d2331c6af80a720ee41ac330812702561d24624863b00ae28440168d0c98d30a3c35580f7012a092c7cf46ab851e425c02e80f7012a012c65f8d29014e41dc7df906b0cca30fc09381290e7631a43668f9b205e347c123830b858e0c2a147c17101c6425c0b784a900ba03dc04a804b18e632fc6948295051e3efc61f86ab024e04a46348f9b205e3e8484b8cbf1a52347c163824718d2349c031804b0bc217742ed8d23069e08d414189d904fa1adc36e87590bb6175c55a8fa3204a17da817c04b211208b46918d01048200b412b80551ffb409c35446ab9f7e30fc84b8cbf00ba03dc04a804b02fe34b43468307058e1cc468f86ab2112095c6914fbfa12e32fc031805d01ee0254095817f0d1a1cc4326902e9f43018c2eb90891422347c6808247058e065410a85530d3e35043a590251f7d34b6053806321760432639c17101ee025402585e10bba0a4c6bd8c73024e43140bf834f0d161cec31f8057005a07d46864c73a12e0a4c663806319a20254071804b18e636748658027005200b40178c491a1a365403c8a1107de423c6cc823f07fa3e8a02ec0f7012a038c84b804b0bae176c1938d2d051a0c947fe8293198e018c8628cd118e636748658027005200b40178c491a1a365403c8a1107de423c6cc823f07fa3e8402e50cba12e331c053806301ee025402585d900ae18ec3a4861f002e0d541f48d9906b20d6c6ca83b51b2d31ce84b8cc7014e018c0b880e302de03dc04a804b0bb2175c86480570c761d2430f8661002e03a41aa844d07d213446cc84d318e543260138029005e31248638d9498e7425c6638063012a012c02b863b0c7e1d2439d861f0d16005c0c0835918e6) (ReplayFast.packedGroup 6 0x58465b8dd9014e3e6404586550cae1d2c39d86750dd6044c23d8dcb1e520fa48538dbe8d9f012c84b805d0a9600244d081991556061232dc5d90d9e103c32d4aab9fe617642eb84b720a20a345558cdf1ffe05740b08c971aa2029c80185f5089e2f3c23d9034955717641638f0d0bea2aac10c869f0e96195404586cf0cb710340b0865a987b3ca46e24aab88121b9e04586550e961a7c10c418593423fcc1ae8ceb198e351c6cf815d030a328404580a70caa1d2c34f86f50dce11ec1ef8015042d1b9e0c2808b0cae1cec37585d91b323f54794828d1b2e113c80146cd80ba26846a390971fe6065410b454b80ba175c2a980090a960ca48228da48a9701742eb8553001217742f08171069e26840cc90970bb61b342a5908b1561152e84b805d13423fcc025854a8d9b425c02e89a11fe6012c6d2854b9f46175c2a58b3e8d4b403c6df84051b951a666cf816b194118ae329808a86bf356c6cc432b800a01620ccd0b50482351a02ec5d70aa601720c2c5d9080e102c6cc8f291b2d017602e8169030a062e0c5824d049e34a20c5cd41049636920c2c32b00ba05a40c290970096176c1af8d4119a636946ec8f9900c6022c32987490c76062c6ab822703323474312c02d00b1062e84b8cd300c6012c7cc808b0caa1d2c34f818a86bf0cac02e8169030a425c2ec835f1a72367c66686251aa20b1c3158409081a196e8008dc48c5718946a88197212e3334031804b011619543a5869f0435189684b8ccd00c6012c2ec85db044e008c0cc83e91a2e371401684090cc10d7e195805d02ba05a402585e10bb2175c2ee840f0cb60d3c1af869900c6022c32b873b0dd618ac3128cdb1a5234cc69185f50d49189631285dd0bc205a40ae834f0bb2175c2ed8191032633441138d070bea337c6a686a5865211ec5924625881e012c031808b0cb21cc438c86570e761a542ee85e102d205741a7830d039a146414686cd0bea1a943128cf308f61932366c50f081e176c6cc8d971a8e11ec1138023076211342a384be8d4b17d431283290d4a1932312c063081e17642eb8b250c4a1a9623d8d688d3317742f0805d02d205741a7840f212e175c2ed8cbf198e32ec6618cc10bea0ca411387d9032218921afc5dd0bc201740b4815d0cb60d3c207909700ca0d7c65f8cc71976330c0cb83290c49196e32d84b68cc3022c32987490c76016232dc40f065601740ae81690096176c031808b0cae196439d87310dd61a5438c835f0c56196c66d8ceb19e6337c2fa847b044e12fc00f8fc7089a0a34078465b881e0cac02580630116195c39d86eb06be18ac32c87310e32194c3a4863b0c8e01740b4865b0d3217d4330847b1a9a42246308c4e8d33018c6a3908918c23122330c32b00ba057425e84d50cc21a5e6a586698772353a330d0970bc2177c2ec85d7211208940aa895102ea04ac3558c3c8cb7103c195804b00c6022c32b873b0dd60d7c31586550e961bd402e81690b0e15fc1ce852b0cb6021c699465b881e012c031808b0cae1cec34a85db0a323f7c327c5d90bae351c6a685f508f62f2a315c04b0bb2176c1eb83e900460d541138d1f1fd240d21afc40f0656012c031808b0caa1d2c34f805d02d20d7a1ddc4d508290d7e03190530bae176c2fa82c715ed0c2e2ec85db061633aa195c05d02ba05a40c290970bb2176c04a8097011a026465d8ceb19f2338c61d8cf72112356c66f830b99e60b1c23d8adc80bb061402e90970096321c6498cb100c60cac848830b192e40ec65b824d06be0c3404b808d2126326a1afc5190a26329c1df8cb4861b3ea40e7430b80ba175c84a805d192609140c28cb121220cac84b8c8700c6012c2ec85d7061632ac23d8bcf0bea32840af8c8b012a40da185c32b212e321c031804b0bb23ca41f48ca7004200741aa83630a32329401783a30dce1ba437587490e961cec36f86230cae0ddc00b808b0872029404a808d18b6322c61a814501b5061602e816b02da32842c5857f0562414402e816b19260cac84b8c8700c605b4650824b02c2322c04a858b0afe0ac402585d90bae0c2c0e7850f061a155c64d8cb70a32329c7948cab0812022c32986550e921d2c323869f030a41d464b430d994217842ee825106190cae2ed8191032e089c64b430b80ba05ac0b68ca102c2162c2bf82b10bc21774185830d869e40e2185c16b00ba425c6438063192605b4650824b0d321c6c34a873b0d42193c0c28c970317065c83a4185a12e05ac643806302c2322c04a908918c230d202ec04b0b1615fc071805d030a0cac1af82f904960a4c15886610d2e18ac046818b02c22aac7e38c3b0d2a422439d8cdf0d9a0c2a0c5c29305f2038c84b816f0d4a029c149824b0096175c2ed83bb058e062c0e981cd0a1e06440c98557044e341c6818d57188217d4508818714a9062e2ec86990d2a1c6c39d86690d9a03ac18684b1096a0a3c0c58a828c570a4c33080a700c6092c17c80e3212e012c622816f0d4a18ac0c981cd0d321a5438d873b0cb619a4366808b01d612e41864c458526092c33080630096175c0b08fc70d321c6c32d808b213e1b3e2ec8409081a426a352c2f9212e176c0b78d8b1ae20d0c14786a514611a5e02e818506560d7c14980e30b1615fc17c82b10cc2012c128809720761a5c55586cf1bb12aae14982f90bc2)) (q (ReplayFast.packedGroup 6 0x12c0858c870116199c652c16d191f351c1248da48ccf01744d09097009617640b788d90492337c64b8d51089e11ec6258d4d0cce0fa439883550dda0e82643c07f0bb2175c32986570e921cec343866518c212a40b6835d0d331a6407b90871895318632b873b0cca194c3a48687010e061402e90970096175c2ed816f1fa6339c6308c7981ee05fc7ca907698c3021c2ec8cb108f632ac1f48c6106c63292043c07f18ba40ec84b805d13423fcc02580e302d21a646a38da50492022c32a874b0dea311c0438d98988f425c02e89a11fe63174025807f207636946a38249011617641f48c6106c63652082c07f073a17642bf858902120414623817102ba057c0b08c37194211843664c47865605b481d832b11b205a41ce805d134217642bf858908c212fc375c249192e3544366c44f173112fe1958169030a01747e98c5d212e26847f9804b0116195c39d866519ce327c625844f1b150cae093807f18ba40ec0c2909700ba26847f9804b1a8e369467582490256022c624865514221d2c686869f0d9901fe62e903b212e01744d08ff3009631cc04586550cae19643a5873b0e6219d434f86eb0e3212dc03f815d02c212fc63c8c87021a311c1954c8782c2057402e89a1212e012c2ec908b058e321c64b8d512152353225fcff30bb2175c2ed84bf15c2044c0539062897f422c1638c971aa217d422784be98f3425c02e89a11fe63174025903b18e6022c25b807f02c2057432a874b0d3e042463c832a99070fa41fa4c7b8caa1d2c34f8c79a12e01744d08ff304310cae2c4857f073a11842eb85db1aae325c0cc8d5080ff01fc195909700ba26847f98c5d009640ec639808b0caa1d2c34f8675058e1896623810c80ff0cac03f909700ba26847f98c5d009640ec639808b0cae1cec33286530e921bdc3438d4f19be326c1dd8d5086570cac84b805d13423fcc62e804b207631cc04586550e961a7c33a8625058e044c623c01104291896093807f212e01744d08ff318ba012c81d8c730116194c3a486f70c7606146a78cdf025631045088d03005a10540ba80568657425c02e89a11fe63174025903b18e6022c32a874b0d3e0614084832b0c4a001401682151a05189603f85dd0bbe1894278816b09a601744d090971fe640ec6398c5d0096022c32a874b0d3e04240c2832b0ca61d2437b8c69188e105467b4c47a12e01744d08ff318ba012c81d8c731fd9189602e89a1212e3fcc81d8c7318ba012c04586550e961a7c08481850cae1cec19581070cca17642eb862502d61344226909700ba26847f98c691896311a634cc9715ce323a625c04b01ee03a2623ccdf19ae2b9e0ca82148c4b061481d909700fe0424195812705f205bc31281290256311c2eb85db18f2320c63d84d50bea2b9a623c18500ba17842bb858b0152311c06c81e90509311e02e89a1207631cc62e90971fe6011c01f8c691895189602e89a1207631cc17c8c5d212e3fcc2ec8cdf19f231a41858ced06c60fa2195c1e100b901fe84b805d13423fcc62e804b207631cc04586590e621c6432b873b0cca19543a586f50ca61d243438c47096e0cac6ab8d4d06b6321c66f8cb50c4a326c03f8d508c4b194c3a4863b030a01744d0804b024e28443128d02865740ec25b909700ba26847f98c5d009631cc04586550e961a7c16382152076425c02e89a11fe631740258c730116194c3a4863b065531a60258c6899771624254857f073a11842ec85d70bb62b8456a847b089e32aa64dd09700ba2684660804b193532d602e89a119be425c660804b0bc2177c6208155025625446a88c9b82d6325c07b90771a5a0bec0bf49518bb2175c2fa847b12a1321e0ae8161192e354422785f508f612fa639c2472155311e62e903b212e01744d08ff3009617641f383e907d6356c6238d571a92093c634cc610115311e1aa801d0042317481d909700ba26847f9804b048e022c6238c611b5e332462585f5058e00a4634901902ba33b2634c4a9073a15fc2eb85db0b1211848528ca498c3194c3a4863b0096411a623d09700ba26847f98c5d0096091c04586530e9218ec6238161208e36a2623d09700ba26847f98c5d0096091c04586530e921b7c32385e10bbe05546238ced187600bc1bb806d0872036c6184c47848e317484b805d13423fcc0258c4702d633346d48c6118a5311e12382f918ba425c02e89a11fe6012c0b78c47194a30d46438c61805e4062623d09700ba26847f98c5d0096091c04586530e9218ec0c280f7188e42b46644c47858e34b409581e9188d317681d839d00ba268484b804b081a102c1ff86a519a6355c46c8dd91ba6356c6d2816102d6315c1638cff196e04ac62dc0f71a5930de1ae8c36988b3f4c64f4aaba04e1bea0c2c05d212e012c2eb818519862aac6af815f02d205b40048ce3193635c42ab86cf01ee029c2878d670816113c0748f1b074d2aae0c285d715563f942a98d78955701744d081851a86091c84b8cc3058e1b9e7f9804b0dcd1b3e2eb90b08a97091c16380150435066622785f515a906162eb8553030a01744d080090332152c55586cf0cb7102432d46cfa12e01744d08ff300120664025808b030a1b3a555d09700ba26847f9804b1f4e33fa367cf230ca5061602e89a1001206642a590971fe6012c2ec81850d9e334c67f908b02ba) (ReplayFast.packedGroup 6 0x1744d085d90bb640ec0448199097e085210dcdd9089e32da10ac5890afe0e7423085d91b3e1b3465041998b1215fc1ce84610bb2175c6a38c971aa2355c22785f51739022681d8589030a05842bf815d073a11840af807f0132023404b805d1342085410d830b058e0664195847b011235c20ccc35d0332314c6ad8dcc8333175c2ed819886bb315c6ad8dd28657372c6e285f51975022602e89a100fe023404c818502c208540af830b058e057410d80a70102425c7f9835b08f602240f08d168617367c6ce8c4908f60d7a10dc10b186a356c65742159aa231046a7847b1ab635320c2c07f012e025402e8ce3030a3f4c673418580fe02540468c3b013233dc6ad8cf300ba268466f85db19d60614163835919da0fcc55e418580fe02540468c3b013233dc6ad805d1342337c04b8ce30102425c7f98ceb06160b1c67c816b1916029c04481e119ad0226025802d032a419410d407f896e01fc84b805d13423fcc0258089030a05740af81610c4a199c04586550e9619d434f86f5042a1b3c2ec82151e520cac2a580a702260b1c1ee432b8bb2175c6a38d511aae09262fa8bce842b329c6a58d97014e0b1c0894185811201fc84b805d13423fcc02585d90bb609240b6816b0c4a40ec0c282151e520cac1ae86750e96195431f808a86bb043c08880a7058e3282195c05d00fe05b4312909713423fcc02583db06ba022a0c2d03b049205b4044807f0bb2176c093832b030a0f7c794863f897e412a1efcdbf19e21a94201812b0d390616093832b00ba01fc124816d0c4a05ac0448185212e26847f9804b0bb2022c32986550e921d2c31d86750d3e1bd431f8f290a96029c08982c719d6366407b865b07bd152e6508cab0a960f7a31fcd97058e2b9a195d03b00ba01fc124816d0c4a05ac4d083db0dd5092602e89a1065640ec03f862511b209240c28fd31a890cae81d805d030a01fc3338089212e26847f9804b01160cac7e981690c7e339c2ec8f29212e01744d08ff30096022c32a874b0dea194c3a4863b0112327c07b865d07be360a32ec04b0cb7001c02b463f80fe3602195c6590e621c6432a874b0dea19d47f985d90656044408780130c7e0b1c6cb8f2907be366231fc6590e621c646a38d4b19be35446ab85f5097a1354334432b8bb20cac31f8d971e520f761ee8d988c7f17642ed84bf858e2b72195c5d90bae351c66f8d511aae17d425e81751171041632e808a811301fc84b805d13423fcc025808902be05840828625010e199c04586550e961a7c1638218821732c423d8caa820f376423d832a811301fc02e85d9097e05b40b580890c4a042c31f82151e521b3c82582c70cca196c0834665996e1024655465b8096316a10ac16b02da01fc84b805d13423fcc0258cf1194e085405380f7217518fe4d08d4b0d9e0f6a312c625048e09246cb86cf1b4918964d08d471a961b3c639410b811212fc84b805d13423fcc025808b0caa1d2c33a869f06ba189425f808906ba195c39d86650ca61d24343816d095217642eb810b058e1a64675435d8cae1cec33286530e921a1c0b6805d1342351c64d8cde842b329c6a58d97014e41f2044c4bf02d60d7481d8089020f196c67f408980ba268403f83db011204240938185212e3fcc025812b020e100c204869d1956313c07b8a111a2600b40ca82150d421cec31f8056820f04ac04481070212176c1958f9d18ae0ff41188dd3157a086468e8fd70d42189e39d862687b740d42048d5686bb12fc0b5816d00ba2684373835d18e6323a1aec4bf02da05ac3738109024e01fc0c2909700ba26847f9804b0bb2022c32986550e921d2c31d869f0dea1bac5738f29186e0d74679854b07b530de084812702d6061484b805d13423fcc0958c3701ee425c02e89a11fe6012c10d800500ad30de61a8a1118d12b9e0938cf1025631345088ae71a211bae84b805d13423fcc025808b0cae1cec33286530e921a1c03f81851a8e40d466f8c971aae32d450890a28dcf049c03f8185212e01744d08ff30d9e33c46538d4b1b2e04ac1238c4d14223fbc68844bf80fe425c02e89a11fe6012c2eb85db010e199c25f816f0dce2364124808b0ca6195c3a4873b0d0e19943758c37196231e467c4c378dd601744d0807f010e425c25f816f0dce236412486671fe6176423d8c3d1e5233cc61b8caa987b01fc84b805d13423fcc6788ca7186f03dc7dc46eb8212425c02e89a11fe601fc333804b010e12fc0b786e711b2092463d808a8dcf061402e909702de3f4c03f86cf1b0112fe02e807f097e199e2ec903b214236dc8598c3c897f01744d0807f010e05a40828247058e425c373432b8bb23e5a082c5d91b2e367c794847b1b31021e81a847b1aa101fe25b85d90bb61bac0828add0dd60414043807f00960cac25f816d06ba316c65044bf8dd6021c62e903b212e01744d08ff3009605bc46c84bf0116092433380a7192d12fe19586eb18c10cae375808718ba40ec083832b02da199c25f46eb810e01fc1ce85d90afe16240b8815f02c230dc6238ca108c2113c6cc847b17310416082808700fe317481d909700ba26847f9804b190e31140458ca5073a17642bf858908c205bc37588d8988b021c03f8185212e01744d08ff30caa1d2c33a810f014e31146504c87820a021c03f8c5d2076425c02e89a11fe6)))) (q (q (q (ReplayFast.packedGroup 6 0x162c2bf822502d60ac48289038844b17742f0806b069e40ec1ae8d2319c61bd46bc8d71009e0892045c05d184633cc6e580630bb2175c2ed90a10bea022c5928ab50ca604243a48687030613541e88dc286bb17742f0806b069e40ec2ec835d073a0ca41af8d41204a34e423d87cf04490e7667f8cf908f640c4083435f8bba17841a7835f009e10242ee85e1069e0894194839d077a158c6e6439d8b0e15fc2958db70a322ce21afc09b009e0f740318dd9214211ec045810711b2195c146873b0d2a07ec0e681931a390d7602e85d90bae30bc6018f0b18520ca42fa8b24839f013c0e7422587ba018c2ec85d708f617d459288b902fa05e425e808b20c21c6210cc05d0bb6303460182c70a95062e1028d828217196404541078bc2162c2bf85dd05520d2c14740878bbe2b9c03d406b896e042c035805d184607fc6c1406b80d617842ef858b0afe021c158810702c2062c844815504320ef402e8c0b17fa300c5fb82930256241210cc18b2112089481d806b00c60f0455c41999e4a37720c5c1070b1615fc04382b12076062c0358625077a18942c3857f0406148c10c82c70c7e350465b82930331086e1db83f48433355c68f821b0a263552083c58b0afe021c158903b00d60e740b78219044a422408383bd065701742ec85d718162ff46178f0b18520a4c5454107873a018c2c3857f1572080c29181068433086416384bf033108666ab8d1f192e0a4c5ce4087a07601ac0ae816b010e0ef402e85e10bbe30bc7858c2918061b34606908902aa1a5c5fb408782d6057481d818b00d60e742f085df0bba0d741af8087211205540ff834d15620caa043c0630bb6021c16386271bb233e46e68409043202743a586550f86022a313c47b0d9a2b6a1afc58b0afe2b821aec5dd0bbe13c402e85d90bae30bc7858c29184e300c2fa84d5177d0cae147819902122d7a10dc16100c6353c66f8d1f192e0ff404e804f05261a72043c5dd0bbe13c42ec85d70bb6353c66f80871aa213545418bbf06122b5a0ccc5db147d01ae035810b80ba1b9a035c57f2076161c295858b00d634cc6e590230e6a40ec6e590230afe161c29585e10bbe17642eb815d02d637142fa819917960b1c0848d4d12ca42240aa406ba076062c2bf85870a561a9480280630bc2177c2c585db12a20ac4085816104360cac10982252112089c0aa819106ba0d7c6988c9319b61994680835b014e04ac019808f002e189c035435f8526329c6458c350a32023c186435d80ba0d7c1ae8d31181614441018d3c86bb0d7c1ae82030c510d7e2ec85db147a2a1c084890286bb017460f8bf7180614640958902865715fc2c3852b0bb618943278203065634c468f8d3d058e0d7a10dc57f0b0e14ac02e85e10bbe17642ed8c2f1a8232dc6df82030526377428a8a3d150e422c084908902aa240a085c58b0afe2544158903b0bb60d74367810b0406086c11149518afe40ec2f0858b0bba05740b586cf03fe0aa41a68a37051d1cd61588cab05262a72195c29306560b1c64b464f8bb61cd44a8462580ba303416386248217193c6a841078bbe0fdc085810720560a4c69b855f1a79041e6a082930bb2041c52d4ab980ba30bc2048c0b009e301a10dc21b15ea2ae210dc57f0b0e14ac2ec821b1a8234c469c8d3d08f61444543421b8b1215fc23085d918762a1c53a8629043636fa61dc47b1bb218a454e4b5f8bae176c48488f705fe23e2367c57f0b0e14ac02e85d90bae302c6178c1f1e161b3c6144ab984b20a3a313c6270c95042e2ef83f70bb2175c2ed810b15722d7c1848a5a980f01746058c27180e2fdc1258033012630de80b806e897f2bd425f828f0d9a0d0c6c94af588f6042c1498d388dcf2bd460c432b8bb60a4c653832b196d189602e85db181618945fe435d86ba1b9a5cec5d90bae35440438a8b8bea2a2a4a8c5870afe352c295895115392bd60ff8d7a95cf0f2c1fa46e78b1615fc158805d0bb2176c6058bfd18323c2c3734adb9bb2177c2ee8ae686bb0b1c2eb85db15b62bdc2fa835c95b715fc2c3852b1b7e376423d820315b52b9e2788dd30bb2176c16386cd15ae135467f4adb8bb2176c16386cd15b6350428a8ddc95c307fc154464f9aae161c2bf8d4b0a5625443274ab1851a01741478f0b03fe360c51bc47b1b1525466ab85191a3d19367e0863a851f193414748d986520a3a37acfe51af11bae2918bca8dcf0b1c1498a368d9f17d428c8bca8d9b17642eb85db058e17d457046a1811619a432a44bf8bb2176c25f8d508d3b3fd40454699848a3e9234bc12b12a119d637486698e961bd2333c04b0116194c3a4863b00b2001418646659a3e422461f465b81163fdc074463f8bae176c57b8547202518961498a3e84331a7c10c454b86522ac21edc06307b50866163824700c608621efc2931f3d0f76120824b1a450f6e053829320050d7e2888af086bb34e46ec85870afe176c6db852b06571464578430b91b2369210ac02900dd06666e585870afe175c2ed852b20462bd20c2d0270d4102261fe804b1f5501fe2ec83e880bb12dc0cc85d90bb62b740c2815f00fe0264044805d058e36741dc8d9680bb017403f80990112268434b4199811201fc04680990d3a06646e183b91b610666044818502c211ec6db807f013205841dc8dcc811306140b0815f02ba) (ReplayFast.packedGroup 6 0x112a60cc18d0699305617c82da9823126c6054c0d8e42135a605c11d0895301e27d8024980712b42404bff80c6019c51e841f17fb3da438a4bf78e421c8c3808741087a15b42e74bcb82fa137a5afcb5f04f92efe069835e973b13ec27c802496bf15bc2e74b258aca137a57ac5970bdd2b9e17385ee95c323c41974adb81aa0a2256bc0c7026d2ae6316867c859f09841674ab184b20d2a545c06300c205dc09a4a87a0e61c5451fc7410b9d28f620f8482946f013c37790091346403400681ce93cf17b41fa49a189320f724c5c04300f10c3e163830e92cb0d6c1d1864d00b125466328646920700bc46cc09700b11a0e01a8682917300bc1d187cf8c9a015a3e1c03b00f11d4614980e689cf10b424a84c1078508ce1a08ff1028a00fc1198231031e1c742cc84e6868f00b402c434186820d0c7f88145007e08c403c871d094616641a3474d894a17ba1b6c3b107a90dae1b6836b0b25197e03282470cbd1d2e17982848e931a440e74347868e0d042f7474388ba03c239dc58106b91c3638681d08e73099414244c78b7a184c263848c8e6b00a402b8733a0f201b2398c25920291cbe046802900ad1c9e25185ee8e4b08c412d471d81b6038405682848e370d5c1d04719830201b432486888e1b401c1d34705a052060237ec6070aa90b2613082c88deb09ec35886d506591bce22780ea8dd7007c0e446e7819606ac01246e581d2423408746e186c20ec20cec19d03911b7602c86910a151b6e81380588da3166c2ca82c28d9f1bc41d146cd8a2a1b261ab83a28d7b16f424746b7803e02cc14381c88d4f409c85e468d80ca06543464185830a0162352c63f065d0d9e1b383650b251a7e02b89a70a111a7630985bd098e123a34cc62309ad1a1604880330d090abe07b8508854f0a9c2c282ae8d2f074c34ad00707451a3611e8fea8d0b01847fd468380c230da186c04f061919fe03290748cf7026420a4673895242e21edc24b07b5032605280c88ce3018483d4665894e3cc224ec4a50939085603082148cb3176c79740598096016202dc04b00b5015e0258056821b018c08641cd809e0732037c06100dd085e0328216821f018c087411380c6044a1d2c05107490e8e02883a2874301441d043a980a20ea21d3c051074d0446031811083a3013c0e841d5809e07520e9c04f03a503ae02680ea81d3013407443d980ce0f62036c06100d9195e3a1870c8cab1d0c35e46538e9a19fa315c7490c5514363a4850c8c9f1d24379463f8dba1b6a317c6dd0d9118a636e86b68c4f1b7434246258dba19c2311c7270e49187e39387048c1f1c9c341454b8ea2152a306c6d10e39182e36886fc8c131b4437245df8e361cba2eac7310d1914ae3a5852a8aef1d2c37045738e7215ca2a5c7330ae5005e31780168a57188c00b450d8c3e005a02ac09500960152285c04f0d31142605380e7809a039a283c5951e6d12fe0228f2c896f165c28342898b360a22249c5d70c1d12462eb860a85b7176c16d448f8bae1822246c5d70c19112e2ec848e8813176424843dd8bb2124a1e1c5d909190ef62cb850c876f165c284439d8b2e142a1afc59908950a1e2cd82868517166c14542858b360a121aec5950ba90b862ed82e085bb176c16e42d98bb60b621a8c59b1e2d0d2602e8c28865701746164055a0fe0152185c063014a04a4086428f8c3a17ba0a8d06713cd053e0a885ed029d09261788234844b090404d832904ad086e353869e843312d4259867b061d06662f285ed0695062e1a885e70691041e3a486728117028c07980e6810f017460a406ba12e0174035808717fe07bc662408780d60174045808700d626842f08107031606640f781e5046a360c0b082c70bb2176c6c5847b13150666043806b134240ec02e8c2f02c208920c5c06b1342017460681ef1a89041e03581eb00ba07a460a4087810e01ac02e808b983207bc6bd408780d6022c2ee85e1069e041c1e8903b00d6022c2ee85e1069e041c4d08249058e08640f981ef03ca08d4043818b0bbe086c03d418b8bc201ac4d0808b0bba0d3c08381e50aee07bc2bf81f30baa40ec12482c70332076c0c540878bc215dc11a85dd0afe175410c85870a42021c0ccc5870aee141c2ef83f70c7e0662124cd431aae158c6a742198bb600f401d901118622462083c9a100ba0864608408b80d60174045903b00d607ac02e8c2f00ba268460682c70bc2177431f81e903b60d340c5408b83d63062035c4b7011601ac81d81071af601741028c18820f0c2c82e8d5e8117022c0b081068317176c1638fc2820f40ec035805d020e308c0c58dcb065635a2083c249011640ec035805d06ba041c1478c2906be08146c5428f8b1615fc147422580ba303478586cd1851041e6b8847b044a041a1aec58b0afe3764147c47b051e05741584249a07601ac02e85e10bba0d2c1248c231ad2372c102832b8ac23722124c5dd00d617841a5808b20760d74112832b040a09241afc5611bad0cae15b815d065509262ec85d708f609221aec05d0aee17642c38c2f1a8237640fd847b040a0adc2838a850526057465b42259af235c423d85f500ba30446bc8d230bb2161c2bf85d7040a0f0c375408ba07601ac1ee85e10b1615fc2ee834f044a34cc6b48cf3009e0ca404d808b1b8a05ac1589038844b17742f0806b069e)) (q (ReplayFast.packedGroup 6 0x3f4e7e98926a08f05dc412504589622e5a5dfc173205d0e562518395177d40e62cf8a3ea06f0adc153503585da3122819c0ab01b140c617d8cb09f7f18447df502f860632c2814c4a3071240a2815c22d0456081a814c0d906bd3c7678e8332a04b1c4c60642cf82060b3a811c021003a037a810c38b199532962ca8ca4a03f420c2e75019818a417a80bc5ab060617e2809c0bb0206055a808c11502a93d6e7ad82c89efb1afc7be8f6ca01f0e2c68050078b9e3dde39f86b10e023dda802ccd1087940063198f588cd714cc3354fd584b23f527ffc5a70a8e17da7fdc20f0452083259cc54716713fde2a38b909cd303947344ff5818e031441345298a521cfa7f9c4310b253fbe06380c5102d3fb663c83329fd7030482f4f91883a3e42624c59518913ce679c85d098af12c417f817718ad3fa612c823a9fcb14dc25b4f918b463e426dfcdbf1ded32de2a38cb69fbf3d2c7ac481f818a031c40f4cfd85fe33f27ecc1b907793f5e0dc84b69fab06e411d4fd382ea21ea7e7c53d0a493f1e0be88109f8715041de4fbf8b6612327bbcf77087931ce2d58c728dcf06ec37346b781521ada38cc08f0e31197604c865c861f091c1874fbd806601ba295c04f0a553d46049806c99bf107466f44858846121239ac0930e6919fe123867e8ce7038c33940c981f203226d8c3fd1ea1332e2538db099830c0c7b14c0b8936302a045c04d0115085604682148cb30b8c32c462180c6019c66580650c4233027dcc5d90bb6049401083e902ca01aa7d2c2671f493ede08e844b0b223c827dac06300ca0b3a7d9cf4d04f93ec62c282d89f5f09641a74f8f8b463e3c6af4fab817609fa7d4c5431a2d3e9e13682a89f4b0b9416c4fa18b1e149a1efc0f707bd3e7e4d380569f3b099c17282da874b0d5c1d24f9985f605dc71e4f97899603827cac61309192ba62978ae89f1b14bc5f14bf18b5a168c2d48bf09ed3109c2254f5789fe009277ec59f1dfa17da7a8c35907b13d3e01c83789e6f018c0538fbc9a9714646a54f31894e0562797c4a306bd3cb62bd857508c110ee20f843a8c7318e42fb471980621c6268fc5971a3d3c8e19984df1e3b188c36c4f0d889e03a23a7c2ff0e9d13962728f0c8a5701940cb852a8e3304bc38c4f178a0a3c562c6835e9e1b13a42f74f0b852642fa335c4f70a0912ee25d860d0cd5378e0c981cc9bb3151c1818cb69baf1c1c314827e9ba716442c284609b9b0254014869e8e9f1d3c7b64dcb8b4a3f8c7ac4dc9823a09b416d4dc5a0861afa6e1c7050d5536fe39f86b11eb136de27b84b687bf092c1ef45298d6209fa292c5290b021492618c425094630c26dac59f0bed36c603a83fa9b5f0d6c1ec4da981e613626d2c6330d7d141e2d985069b4700bc02b8d9f86f215dc31e4d9d8c763f041d04d0b8b720ae468546f584be1bd245cc3571171366617c82b09b2f15dc1bb4d9581e6378a62ecc5d01ee03e471b4c5d9c7603d472740eb83aa3ecc075471f98ba1c7a34cc6990ead364e1818f631b070cb46c0c63f0eb131a617a8c689af71ac413e4d79862a0b8c1a74d71893617ba6b6c5b30a86141a6b4c4f70a4d359e384871e9ac710746af8f4f1e89357e0628f7a8cbb1904376865d0741355e2c6859103493556113822104da353e17382da9a9709340e74d4987de0d8c1f14d4785d23c126a2c0a701d50dc61b885929a87122c795419f833e0882372c0a7025203cc3724d4182fa34e657085d0898f0c8c2634d37803a0f92699c37107c934c6264848c9a5b34b46988821018a24ea698c0bf018e2262696c84711da03045064d2988fe1c4638881349a47176c17185ee9a3f186c78e4cd78ada15bc66b4d1d894213c2666c5bf0632333268bc2c11a15340627b8d009a2709ac067828887230bd403a823687030e041c880249a230c0c1974d0d8b6a342e30c835c9a0f06d414547498e920162681c0c11ef5340629a850499ff0bac1424cf99df617e22b9c5730c3e10ea67bc0c519e7410c13e4cf184be02fc13e4ced8e7e1ac48264ceb883e10f2673c5b11ead338e35a861f1ef5337e2d880e50182114c7a7843c99b7107c0628cd7887a334e13e8cd18c521c1a666c6150919259620289648537169414d46379ea21d5214dc29b0b9e18dc3a34cc9895a11fa31ac6350879313e1768c4e998f17b41a94cc58c620e82661d0af134e039a65fc04300f5068e0d081a30b2532f6389872109b1196e053865a99770f941f4849901c132de2d385f8996b08a4824474f8e9e1cf2605c42d181532c65708ef68f9f1f3c1d04aa1954211fa657c47b07b132ae02280de994f147c0ef4ca58c2e17ba650c0a70219327e23682c29937028c0538df68cb7013432d4c938c26123a647c5c30b25086e11e8257043641c2645c23d032a085a643c40d0a220e8a63dc26505e60a1a63ccf4b0dad31ce1848f8c98d3129c03a815898c31bfc62ecefb0bed314e20e8c5298b712c462bd04f09b2188c3ab4c53a09e10f43818754989f09641a94c4d836a0a12624c6190bdd0386216844a81bb038400c80dc988f0e2c2824c45883a04dc7aa843c987f01d411d4c3d895a1362242c4b5090930ee20e8701087530de213835e986b0bfc1664c3187260d7a617c5c508c130b62e282aa9853097c181829a984f0e4c1ce4c238d8a3d2c35f4c1f8952) (ReplayFast.packedGroup 6 0x46ce2a88492a36314148598380a35f031c35f51ad85e217ba8d5cfcb194146a62b38332a34f3e148d2cf4d0d7d2b8657085cca347184c2eb85eea34309848cfc0bf19e5467620f80c1087a3d547c24c7998f245ea8cdc227047146662568f62a32f0aac0f182b09fe72cec7f9438789f20e1c2825195854e078425b91938b1e160415551919f9618f2428c2ff10a1463e2e185269dff0e6477f518d82be05940aa518b89f606c425b5189815e055a8bec15902aa02ac65550bb808e037a5cdd0bb17362ef27c0d17d16813786012811921d92fc62e28f8097672fc45d9433191e20cc26cac4c101c1317662e8de91b2a37828c3c38708520d7a8c2c16d05b5460e17f82ca9f630bec4eb411b82363ec27a8c0351ea1460605180e880ff008c0b2807f00d545fe1568169055118ce319827a985316ac614465b889e196a8becaf905f62a8a8bdc2ff065d45e61f083f4a2c7045c2254ab3a2c62aca8bbc02b00ad45d615680b50b253fce2e28ff2a2e712dc2c784f909f60a248b8c0cb004945be134826b00493bfe179838722dd2cee137827100492bce2cf8efe8bfb17dc2fe85a715e60bfc59d46398b3e18e28b7c0d522d92ace559830914a52e6e2588b9aa0db0bfc2fd906d059945b6689828904d200928b5c3810863171421882710b2545a62c882a8a2cf0bfc1818a3490df0bec4375165895622ba553caa70612291a8b1c30305fe29028b0c16d22bf05ac153515d81de30ba8adc6550ea945662dc9152a2af12846525155815a02bc2c950cb8206432a7b5c0c51ed5454e13882a8a2a305840a9514f894e0fe28a6cced1ed9452e7ae85f6a2930bfc65b4fb1886a112a5d9c5a117650b4e08182d3090212a47d8514788660f926ccc5a91b313d0e25a8f42a28b44dc142514386060cb28a0c41f083a2c527a1c4231e85302e2608c0a8df316a438785f68bf336042fc46698cd21be2864c42321912a862d484b508462a842fb50cf85d20c84867513f85d212842ed8ca4a27b17042c98f5789fa3d5a881c4ff220536663848efb084612d422985fb01c6366260ac4b5182944ee1c1835ea27316a40728cc10e1f1c3c2294c158e7e1cf43898efb182a11fa81cd04f20721d5289bc1ab0376009289ac5c303b613f41d58526a0d341a420a46478c9e191a864c5b101ca4322899c4232193432423f51318b52108c25a8aa10bf544be12f80c504f944b608181528dd701143754d0d85823432895ccbd1ddd438687089b88e3f1c7c26c512999823d7484551279ec231e663c827ca24b1ac43364d6d857e35b2864d0c908a5448e1b883e8a24312ac26c50cb884612ac865907299a70314669511f82a6055488ec03f01bd10de011843699b7097c66d4eff9dfe173a543c5a3150d446e05a80f0885f10bc8315119a1923bba88bc1bd076d3e062178592999312b42cf8a3f0e2a1d546648f8102060be47ce511581a2071c1445113879608327ffc4b11ffd4446254910f85f23efa886c04302ad3d1621184ab1e89442e1c08504a213078c29351078a7e345a848c0c52121434e08190d2a20b031467550fb8b8243ea881c1d90a4d440623f90ff8952123287ec5c321f70eb429350f982fa0cca87bc5bd21d13cee79d85ce991f165c27b8c8ea1c343844cc4cc9883e332287ac1bf07794386174811521c243ce2a08c46a1c3163c27d8f209e6302ec0b88f30886f007c21b90e085b309cc16c50f18962358a877c2e905b6057c0a950ed85b609ce1398275004941e683c90e8a1d70fa41fc50e98c2a0c5424650e78a821412872c36307c9438e2cf8cf2a1c3165c2ed827309f6164a2b6c56d0905409625590251ddd437e25886991b6943762e181db09ee14dc2914d839b0617e286dc5971a8d436680b83031b053bf62588efca1af0e3468050d58206120a686c53b1a19434e0b88152a1a309b418f82daa19f045416d50cd89623e22865c7150cae3d12864c6570e29123e308848ea18f14b428250c5930e33c441c50c382ea04ca822c4ad2089400605f8173200142ee25a84ad17453c861108f209f571ac47d550b9a02a0fea85ac4b5173d3ece12f80bf1f6604da859c4fb035a12da5b6c59f0b422db2858c5c303b60ac2856c1771a2142ae24b8427009242a6022835e982b3e040818c14a14f3cec7b650a584da0b8237ac3030de9423e128908ea0bb41742e550a3818a10f26a3c5db1a8d42160ed9084a1430314803509f8182213a84ec5750af2148284dc44f1c1542666698442a12f12c42fb4c078b720ae4154454b84be16bc2a54397877a12dc1cb8c06a12b170c1565005a00a3d6283fc5c320fd415682a8ef6a12701a409c509199a6357a847c1710665423615d835c891f16cc247508b84be09ea7dbc49b05d23eda1b8c36f06e142261718c48a10f0b8c136831105b542162e18fa6a107031c803508184a208d283fc1db0a4d401e66b9006a0030c0c800507d8b02141283dcbf709bd41e62c28658a0ef0c7c2df848c9ed712c47b550758b821482352c6a50eb141c60dc82349f633ec4246505584be4152835cad715732ae47da5065818e2ffa622c0c718892b9e2ed8ae6a0c7175c2de8592a0c31ac482d505d8e7e1c4c777505b8d7e09f412f8a3aa0af05dc0b988ba9fd30bb47f445298a52173a829c0cd004941463298138a09717dc824c55b09ad))) (q (q (ReplayFast.packedGroup 6 0x1aac5888df6855f057c0b481651bf20abc6fa52498132426e2008660a00705b40b086ab1bf11bce1dc8e068cb71bcc0af8df90cb603dc7f3c1d51bbd1bce0ea8ddf0de6018c6fb815b1bf203dc35546f39bbe380c12786f301ee38046fc81e903c605846ff8dfb1c16025c016840f0cc11bce6ef8e03049e1aac6fc815b02c237dc705840f1fce00b46fd81e10de6025c6ff4fe782c2382c207824f009a3f9c04b86efa00637fa32dc1d502da382c20781651bee018c6ef80950cb6090c84d86ee8d57400c35542af855e37da355cdff1bbe380c1948241012a25cc3558dfaa00707a470046f380c61bcc85b465b8cb6400c703509b9bbe020412782431c0637fc0af816902ca05b46fc8df51936382c07b81e11bf600b402b863b18ca3c3470383b90abe3822801c063216e00bc1da8e049347400c28f89a2a007113401183b11347426c70346f3805a4922377ce0d03da37fa102c01103ab07bc7004011802207461e08e06802300440ae8df4802337f41028e0d0a2a0f2c702835702c2382c20583a30dde268c3768f1900220a4c0af8e028023074400886f281d70d647a7400d809a0a4c006900d200640b400881d4801b002c00680eaa497143c1d352499c02078c6fd5247848218aa348c065048e40320e9c69103a549161028e0ca13705b484d524380220732920c09900b13e060ff8e00839f14540e74b1182b637e2245c48b1e511d26289909f000200343a4497383c63802102c2051c01220654d8b3705f62bba437c86f149e0c24556486f86060bfc51d486190a221bc440485190a22182495cab31f01234e77b8a9a91432c4449580c713ed20a67fa88a0901f203c41488d7018a234a414c0bf018225ca407c82f101e031c41451638936458a91fc4a707e948a61ab8c868087010c2cb859906c648a284fc24d0ccd34be69785130a2a36f2697cd3f0a2234ba090c1211f3924f600983a09047208c49e80c511dd214642888529feb3fd484f88f497fb107c5fe847c94730bfc1818a38963729cc56582fb16252b5656a8a8105f62c6a8a5d14b04fd3c760be8f1d09b1373607b8dcca47b05dc7c2523b83b6083a91cc1bd1fc948de1c483f8a46b00a4326920c8a4316142c7852098f3098463c517983de149a7d0c5851f413c562e18f1495630bb45584f1583b6149c2c782a89343150c84644e98046008413b43c389460e4c78a8c2685b310cc4d081670785048e1738123043a0b621c1c38309d245e2091c025024643b2919c4fb0362309a35ec4cb0d7917e617f85f922f5470e17f91c322f548c6115901490af20ec42b80c7102548be2978a26a45b026404b8d6a9fc716947f1908aa457193402d522987de0e6a1f9c3f31315489e0ef8206a44b02648574ae18b4a2b82911c5970b2a16645c65221846a26e290fc5970b3248762978b88a437170c158507982c2056c83c508185f63bcc196821321011d362cc82f50e99486630a82ed06322ac28dbc5e7091941d61d6853d20e90b7e10e82de9fe73fcc012508d8b7242328c2c5bd099e12327fec16723091a1619482410d091aae7fe86aa9e7b16642ec91b68e1f168c2558f3c8bf716a438785faa42f10742d4904f09621c3a01dc03b00f512fe02284bf01b2048c16d5215815602bc2255213894a0d7a39cc2b50e7148462f585e902a50dce1f08372a2d3160c8b4520f847e145400746978a2a092c34b4d9f805e0d646cf920d811a0162360cef305f61b02905c2b703b60822904c615240f0c6c2465205803e0362901c0a701d148068aa80d8a3ff029c08751fd85de05528fdc1a3043d47e607b80549ffb3ff412b51f786b610141d151f584c60b2a8f9c06500c6384a10dc195043519463048650a3e313dc29984b69e4f05740a94b2f807a3c9a51bc03d01bd0c361b483b0801f28dc1d1800f002a0c3243ac4b1103721d40be8177103521d643a81751245209e4138b2f110205d44964827904e25640b988c0904f05f40bb88269a6734cc1ee90e5076d3f9627b8fe4a3df1254261844aa3db02a407851eb818a35ea8f4c04903911cee15f81bd23d20a142f3873b096d47a62c784b6a3cf0b9414443af89fa0ebc29351e581aa31ea8f1c16308c134ce2c68d3307b9478625183fa821712e408551df862e062a8eec2eb23b93de668682c10a7e342c778820885670acc7bc51dd85661ce27d1c09f08023e8a8edc3ed0831443e254910f065d476623d8e72a3af14642898eda8c6f16ac31b8f628cc3012c3305191805602940948095021e464402b51d5880a0d6c1d051c3a3861b527b4c4971ed143fe87f84d8a3a70bbc2cc874c997f0e2465f4ce399c61afa8e8c2f921fd473e2d18dc4a39b16a431b904e9b0336048bd51cb889a11da8e4c2fb0d9d471e08e91c585d20b6a34ac40d03261a528e1c6c30d9d47062e48476a0e7042483946cf84c20b2a00bc6cf002d46fe081903ea37b126c62451bb8b1e160415651b987920d7a8dbc4970bdd18d631a85caa29f01e411d51358b32164c22282889fab0bb47ea465d87fe197288ac0f323013f8603a914e9f7b14f489a4dc385e64452048c0911f79365624a8d948237126c08d4c4b809a3f823e7c0951b851a5628c86951a95000e07b865d1e32312c00980030f9d3fb67f686be99a7357c1308cd2a33b05cc8ce51b5817e1afa626c2f11899) (ReplayFast.packedGroup 6 0x36d42fe4de185d237827a1c27122e93cde0268f369b6316a47a146b780321ada5d9c59f176512ee25d9180808b01147b94669880e13546d886690cf50cfe7fc902d24861d4219ac335067e17ba8f3c38b07e937ae07a8e8f03fe37aa823d04702ea05f44945047a08e21f279ccf391f1146c68bd88f11ee946b626b847d08220f5c91f512d82ee3c8a257c4af0cc1414e17d912c872b0e4c1c385050b1a13ec909839520a5429e2ad90a68cb30be467344898b22160c87484890cb1464615b8e028e1b03943864e038c2a380a8aec0e522b9460e2b18332a2bb0c2413191cc83bb07740d2512d84c6339a603c541180d44ae24f91a2a24b16fc868826d063e410287ac0bb2259280687a8a00a21715047ec50f5945225ec84fc1b921371504702503783b640da31ac0c10c6941c61ba8d009e03165c7805003893e2b9a7f3c2ed04b241c27e7c0c702652c4e2a38bec925b2c4c063892c9f3f16fc19182a8816702cc13b4f87856a03727c0c5d91ae1072e0e5825104113d760ba80e519793c3e29f8d0a9d9b3a0472b80f71bd9174e2e985ee9c07380c2464651806a0ddc328806c9c1f18dc3a987590d621b0c31f86bf22f61b948c14ced99da3dd2318c0510c6138361ed85229c170bfc827400387fe000a303c6070aa5382607c91909c0f163c138826f2215248605f80c51241140636d85011e92006c06c4e0587160ef2701c61502c20d32700c7530d861c4c7c34dff8036007c06d4dfd81a2032c7ab4dfb850632aa411c8231bf6030406388489bf7226c05f8a0e8753102c22783a8865316ec246421b81360ca4163821a995f101c6574d9da4820ffc6ce4df982aa00fc0a94df78a0a13e48754df585e2070c8b64ddf807e01e265ec0bf01f644947ac4a49a2ce2922551cab315451c7e256871e994f12b465e847e99372e6c5f04c4b898a458a318d229081a18c260ccb9d076d1bce06886f2982b03441024ae185f605cc5704c07a36242cc5ce838121e92c468458f5d202d2b6e2f283fa934705cc05f8fec92e705cc69c486185ea054a428c3ad03b63f3a386c5d101f619bc3a244c7898e1c323a4cecd1d7e0b1c73f470d8b3e2f3a37bc2f1036a1ce2263c4c717751bce0e08204898f168c2d28b99098e2a22377c4cf22b91b6e010801d01b11b3606080c511d51b263648937017e2822364c0c1018a23a2355c4ab22551aa620b8f0e8d3f398c72380f51bdd1a6e2c1859105551a5e0f6818a8d0b186c1778c18869718646858c0703da0d2a333c59b2359196e2118c148a370bcc56d44b385d23ff460843df8382035c14443db8b1e160415443bb83723f921d3c4010c550c06428886106060c2443142e1825e1a12159c2ef069d0a961f68d3700f5093617582b2840b099c8f341d5805e49020e8c3ff0d91073632090bc81d30a4c0e640b1822611e41f4408387d20f9424c844a8023089c6a78220801b09c405882a50017353c0cf82e0800f1a6c7e686f10c760e8c003805a8003020c70481d500021004705800b040a377a000c0011bbe002e00681d0800300446fc80831c1207540748dfd049a018c000800b1bee058c0b28df51c0603dc7cf8750849b020c704824d0aca3832126c00d1c0e0934707851b0aa109360418e0903aa0934074909f1bf900460418e0903aa09340748dfd0022056c0af8ddf1bee380c031824b0ccd075604c809d03a909360068e07049a0f046ef424d8a1e003470380e91bfa0efc706824d0aa2383a006c0831c1200346fa815d1bf202741ff81631bee018c0748dfd009e05a4701824b0c561bdc0b583bb1c1500360418e0907fe03a46fe804f07b637e404e800d089e382c0b681671c0637dc64d824b0526018c8068c4b201203dc6ef83d3079638343668e04801b020c70483db1bf202741ff80e91bfa013c0068e0302ca37dc03183df0602403480483a6860303a46fe823f1bfe020c70483db1bf20ffc04e800306010f7e0418e0907b637e41ff809d0006377c07483df1bf900360418e0907b637e41ff809d0006377c0748dfd049600341efc51524890f6e0418e0907fe03a46fe801102b605840af8ddf1bee382c7018099089e0f6a180cf811bbd020e04183d11bbd020e04183cf1c19020e0748dfd01060c0404a8df902ba37d40b08e0b02be380c37982930a2a113c34b80150e190c0604180e91bfa0ee47038515001e092c70183011622269c85e430182be05a46fc80f71be909361268748855f068c1134083810608141808e0a840b03a46fe816b02da05846fa8e0307be37e2074c0e91bf208140ad816102be377c6fb8e0b1c06018c70081e903c637fc6fd8097048200b484d82ae8603102c37940e981d23f9a157ce090772381c205866081d303a407b8df51c02078c6fd802d03d237fc0b48e03012a089436d86a881d31bbc074809b012e07566fc82051bbd03a670081ef01d2380c1208ddf0d3e190c35690031c16409c0258973020e31943558df9055e095a074c97318ca07540b48165162237d464d8e070cb603a470789a3194d0abe0ae815b02be0abc6fa8df71936380c18082fb01d2018c08984b320192c460b4816502da37d464d8f0d1c1525ce31d8fe70d3f1bbc04b90bc83ab25cc6fd81d50ddd0abe0ae815b1bea14246fb41d583aa377c016828d012e015c31d8c65055e38041508df50d3e)) (q (ReplayFast.packedGroup 6 0x91617682e705e20bd40cb8217051a11a42f380bf10ce05dc65882f9230a0c0210bc90b13b202fc431419785da0bd40cb82630b4a0bc443e8a01233e24a20cbc2630b4a113417d8ef719620a6c39f873d222a1b0c35c86631de60a6480e8245032e085a432c32f11e23db2414cff51052250405f8a14909f069c6db484d8212031c4714843835206dc01246c98d9222540638842907b2134432883c909b02fc06089dc90770cbc36a86d70d621d045af474f9442467442747199f0633aa372cfb113d519564a8806e89cf0bec8fa44c182ee45ea25dc4bb1d12158475044bb8ad6157c746429582e631e2092c46d09ce130425482e705ea0a5423282f105da21fc092874f0a5a195438c84bb15f62adc49781770dc91c6657e883b157512ee296865521062132092c87f09ce130425482e705ea049414a8465085a0bc417684bb2316239c426871916da173c39f87450d62188c4508aa510e246d44f648e78bc2340464782710701228641d8f71157520ee41d924f0d8912ee43f846505ea0bc425d487f85ea1194178909f24852136486891f11ce24d449982610b3e493c6798ab7018e243241dc9db249e28123a7c9330e332d3c50180c716091b968d886c5926a420c5a8465593da276c502874f1405139e273842d0bda04940708163185e0efc21685ed01c2058c61783b51fb1139e21685ed024a0bd40708163185e119417884e702b60f0406e8c5d1189139e09282f508ca0bc415d9242897734b45b38b49200e27fa14ac5ed0bce3e5a092c5ed0bce3e5c23282f505e20b9c1768125052a1b9425d82fb05fe242458d80c7200e11b455144bb85da0b9c17882f508ca04943728295064a17b492285e7107605c425d84d31b2a139c260846b09e2040c16180dd0d9e2dc472286c510521c643a08e291eea19541f68a64897720ec17682f5104e20ec372829505da0b9c17882f508ca04942168479089a17b425d817702fa21343678103089612a46608812909b0bd414a88130cab1b0c36a862f0eb2405c2ae832c8977098423c844d109a330425480e102064724362862f1e9619543ac827d1852405c079840f0975213647f817310b520ee17682e705e20bd423281250dca098414a842d08f211342f6832f0daa1b6435886c30c4609f436781031b2a112c25484d91076031c4ac8cc111fd20ee5c38cc114d91b9614a82ed05ce0bc417a8465024a0c9442689d711c20bfc37289d102ee23844e580dd1076063c4f446e591c2272c23580dd05861b9441d484d852a0bb417382f105ea119409282fb109a32c445088f502e6213a426c29505da0b9c17882f508ca0494192884d142a23d4517846b01ba3fd40c78f991449213614a82ed05ce0bc417a8465024a0bec19280dd11d611ac42688f310fe284a475c2f105ea119406e829505da0b9c09282fb064a063c4968845141623ac0b986cd1c7924b617882f508ca037414a82ed05ce049419285ed248a24b44c889c708da21324e3c0c108da284a4c8c92d0b560bec408817d22f617e47288deb0db23a1c311856309bd24b617d8e3d1f323f1a14ac2ed05ce0bc417a8465024a0c9414a89f9139223944f78309125a27dc23580dd107e063c4f980c102ea38f2496c2f105da0a544e489f905ce0bd42328125114316ac18485ed1f16173c254873f01c21b0c8df487f85861b960608e44852b0bb417382f105ea1194092842d0bda0a5417686e508da294a372c2ed05ce0bc417a8465024a1b9443f846b16822acc450487f8bda0bc417a846501ba0bb41739245031e11b443f48e3a34a3f3a372c2f105ea119417682e7024a11e426086e4902f031c40b46e58952113417a82ed0dca2cfa43cc53f1fad1b9613083091ec61d4c361903f1ec61d5c31187530d6218dc13e89210dca136443c487f864a0b0c43f8b4115662dc2450c2ed08ca0bd417888a114a609842f680e102063e4c8fa4295852a23e48418a46852b16942e78dc50e7e1cf449686c31df60c2481f8c1f1ec504962f69245024a2ad451885ab13b2242c12f8863233e11b44c84125864a049414a89eb11c6278c4ee89c7060605dc06e818f107a27a60608e3c852b03744328c9f0529243e0be817312290a560c783251c763914413830102fa28e2092c32508d60b0c09289c7146629044329006824b04944f588e313d22efc41e412581ba097c4328e371c8a0a54181812515f12196432890f018a2052432c0c7017e2192660c2fb04c6383c6604fdf9fbe1a02926caeb166641bc5f44e5d83de0ac25b8ce451d1e03cc72e4b618b3e467a582ca0312662afc5828b61249a2dc2123c24b048e3aa25eed04717b922f68238b2b12aa05cc45e4cfd834e33f2928c12922f5493e17f8f8a9f2f132c7cb85bd02ca1232926c17718f1491622d888182c60382437c86f1101490e4ae8a0117ce420c5c54c1f8206307a920c2ff0d9d0abe2c2857d055d48fe2c282af8b161644157412599e627aa05bc0b7024948a621184b508a1488e184904ea43f0c247b151f38b4a167c5404bd197362f4284bc17d236103a612580e887c316a484b42d987c20b626d7c4051b5d45d61ff871a87bf0bc41ef513b894644ea8b9c2b7243140b690f92229ee700a490643af8b820eba5d9c5c91765377e0a28dde8e7701848f942d38a7e1cea168c2d105a536d617991728bfb) (ReplayFast.packedGroup 6 0x5cc65e47118e22120a4e7c17d206112462a88490938f109489e49918b4610ae2b3901e83830bc41af88e7085610a40e081af0049139e23d84e6867b185419e862482b305640ab496785de24524accc69211e227a4a8c1d91aad244e17a89129297058c79349399bfe0a2249acdd71abd24ce0398238925f448439185a3147d24b626191ef228e1022492c173017e3692490c2ef0bae46f248ac5bf1229247e2dd9208923b0bd403a8fe102ae0f5c86a491b84b2227a48ac3192321244e03a82388de702ec10246a385d235c233fc4c319250656379819486cb3d9c26f42d5843a129c03a82d506ca0dbc1fc42d585d2378401282d5231106567db8c11043a10d20acc15b02b100ce019819500da1a8c33f490f81a245c21bbc35706ed1a561ab86948387070c11d490d8c360bbc80d4909818a3712473c8e70511146e06a851b0b22484a32ecf190cb923fe07b80f317f123de24b8c3691eb0ba46e448f19f9a18ec46c48ef87fe0e82473c59106bd238e1c49212917f05f426e48a184be424244fc2f5187d218e023910c909b05ac0b48fbe90930e4c2518f16908b01840338e16907f042489846638cc6205e2bb8378902b168c8f947d39dea0d7a3a7cbf11fe51b2e028840d20150c3e18782c70d963f2c088472788462c2211bcfdb046d10d621a843300491c6629f908c8dcb05d448d46c585e2341a359c0630c55073e0c981ce8d4b0f4c7244683a16a2f6233ac5990e4d195677591d71d7118960b0848c8b8b0c9476440b7816e126416c916e8ae73c6c901456f8056025407c80568a47019411e900c89e72c4c5f944e79b5e19d48ea44c7856a31ea220c591085210ac89b851a842f1a9465b41978b0a163c291413380ea43aa092c4f30ae5023e047846d05ea259c234808f024a11b4099874f05ce065c5728217017e22fa10bcbbd0d7e1ad43078f8502e622fa0cbc197011e11b40928bcc832f065c084846d011e0b9c55f846d011e0b9c84f8aec832f1d3c0cb80c7026605dc047812508da0b9c7e786811e961c0c67591af15bd065e099808f024a11b43a782e708ca2dfc5648197011e11b444f4197817e065a099c08f08d20bb4099846d165904ce09282ed011e04cc2368b2282670bb40478b3d02660bb42338b0e82670bb417382f105ea1d3c0998fef0e3104ce226821719d61c1c38086250e42218c66d84410e0e189c3148fef0d7e09fc099890a8883441440b8cea859733446754197a34a48f2047c4650e9e065c2b782cb0d7e1ad4307808f024a0bd4263923d0881131e0cb874f05ea401c49f44418bce401c35f86b10daa1ad4311893702ee1acc2608fed05f22e042de848d095215a426d42cb85da1d3c0cb8465200e2c3a047c74f0ade09840cb8469024a0bd41768655098e2c7449287d308ca0424585841f09ce293435f884d0d5e1ad47a9862d0c1e187c51e847f059604dc2208407060e023c34144e785da11a42b7874f032e239c59485a104c214bc7bf44c78e9e15bc1308197024a139c2e28109098d17163a781970ade1afc35a861f0caa11a409282f51296119449c841f088215b61ba910a89cf1d3c0cb856f0d7e1abc3168f5304c211a417a85e70596139c92082f90d8a15b447f895908ca1714246893909523d92362c74f032e15bc1308125098f131c679456d8e9e065c2b786bf0d6a183c32a813700d21d3c0cb856f0d7e1abc316826105960be49208f5308d2049417a85e708ca15b45a386c5083e16f4880456d8bda0e2c6fb83f90a5a0f5c2b68f7e8cab1d3c2b78261032e11a409282f505da179c59389531772042435f86af1ea618b416584e724820be45468bd90b8a1234254847f083e11945c1456f85ce11a457182e70e9e065c176856f0caa36fc518465585ce0bd40cb874f05da15bc485844d051a1b9455785a10a52173c39f87450ca619bc311813390c605d408080fb026604e426f8099005a19546a246e585da0b9c2b783bb155915be09282e705ea11a43a781970bce20fc489856f121e20522b7c83b05f215bc679827d0b3a167c35a86e5123915be2b7825f0b9e23dc3a285c50c46136461e84a9091a247241fc74f032e05dc41f88418666407c36a856f1af520fe2b381770ba21d14311856909bd20462548f708e9f0bc450046cd86ae36720cbc46511e2049417a82f1032e1d3c122c6c911d1065e17882f508d223c423286cd032e171412282ed13de21040be9097142a22842978a0f077628323a7c2f105ea11a447884650d9a065c2e28125048a0bb4477883f1022238c0bb874f11420bd4178852f108a2122477c8f105e20bd423484650d9a065c2e2824505da0304472817d11c623d445089090a5e23ba484c2f505e221161dd8d2c8d9b282c3668844832f0bc4478819713a623c40cb82f105ea238423289cb024a273c1768469139227440bb82450212107c65389d70b7a22841dd852f13a923ce490887291e3119417a906691cf14d447348eb92763814497487f8e421b540be887f1ec1239e2f585e12316340427b916a91c712b492748a18ba21d1431185e71a7221fe8e884d88dcb188c87f424588ca0bc417382f502a1065e17682e705e20bd40cb821708d2179c1228915102a05f4658902f05f2461448e424585da0b9c17882f5032e085c14684690bce09144f18177196240bc17c91850dc9))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f0437b8353144d0956297824d04aa256c07f852f174e230c7ba873f0e02340c182425d82e610aa126cba9049a03fc12a81db065a257412e8a2904ca0ad47cf425d8b460972196c613099241da12ec8c523422baa126c5c301fe0cb412e8bad03b60adc4f68fbd0b3e2b3c12688a7142e24242378b7484bb0cb412a80ff13da0adc0ed85c30a5a3ef41268331098a151412e8a1d13ca0424294425d93da097417c85fb09722b622fdc5a304c2467c41f88b284bb27b415b81db0b46170c81b82a901c609748cf88b310d212d408491328a8b168c51688c923422bba262c5c312c2253425a84c70c7215140cb4331856e170c0ed8fbd049a27b42d1846f1a5a0cc42fd84c505f21adc4238a0d1a061bfc2ac8cf88d6f27b480391cf1589131624a82b703b640dc8b48163098a112a2fdc93b11da20844848916866328b45c788c912122bba196c32d01fe0954198846f142e10fc5ba45298ab22a82263c4b508460aa415682f901c617ea21fc43904f234b4803432d83b6170c12a80ff066210fc2378a0d161a2264696893b171e05cc77c90e3065a1d1412e82f90cde0ac407180fa887f10e46968f908663076c2e18265056a0ab40b4874084ab0cc42978ba70b4603fc12a82e51782230c1a98a27098e0ad48f280bb20be2e221a9c52f174e168c80c830588de2e22172c5bf0a51095619880ff176614bc5d38be504aa0bbc30d818d056e0d4c12c89b684ab14bc4048b3105ca2f0425a88c31df21ce47c586390e7e1cf43a38ae905f20c1438987090c7e09b48e292290206121412a835b0d950b962978b310e720cb41728ae88663170c07f81db066210fc29486b70dae11bc5c546d7918a1b5c2d190a1142d1b5e514890920322b62294c4c306463e5221fc0ff0dce10fa25cc4b51f1510fe07f843f097211bc58644b981fe10fc0ed85c30a5212e42378739158914a607f843f171e2da41c48417199626f221fc0ff0dae1b9c198843f13ea3e3c58b443f8662076c2e186ef087e12e625c82f9065912e613684af238910fe39c8f750e8e18fc3a2866f0e7a1c2439f87010b3e1f044f28acf018a47ac20e832d04aa14a421f825d05f20c1401c82b101c6114c07e84b90cc11ce617f832c8ddf428451646d781fe1b5c373c2b70d0b0c5c34246d790f6076c2e188c9114e167c2e7832d0e7a0be417f886904da23d46cc88b28d6f09b417490d1063e12be0b182b081ff03fc5ea436b863e23d2198c5c304ca0ad40ed917e85cb0be447a40ff85ca03fc179852f098e1bdc39c86e71f7a26da07fc2e501fe0bbc1b5852f122a0cc45748a2717ca230c2cf8909171211944f78ba6866303fc17282ef122a0cc42a98850866303fc1b582e503b60bbc48a82b70a5a0cc44538bad142e2b3c2cf8dc519da1adc48480bb034e2e5c5ba820d084e0f2c909433185de245419889ef14590cc60ed85c305de245415b852d06622bbc25886391f16151417c8e0c8663168c7de81db0b860bbc48a82b70a5a173c39f86b1209a069c905820d04b2017c59d82a905f240e44de419d8b321764855819c81ff0dac29780ff15d2289c59888c302fa26445d383310d7e03144d1433182fa1ac436a91a881ff0cc4599832306d603fc514427b819a1f4a07fc52d01fe27cc1d6858d0ddd03fe13d8ba9118a3be43a2866f0b463ef40ed852d02fa407c128820b00a6017c07f8b3b01c6486a13dc1db034e2ea42d18ef90a521cfc39e87450e8e1ac4384866f0c7e09ec826857104ba1f04434921b02fa095406180e3203e114c07f8253095d0cc61b582e517d2167c35b8331155a27d443d8b1f1212371458680bb084e484c1c48afe8663167c19882ff0dae21a23a0c1db0b860aa48a9852d1f7a2cec02f923b041a210c12d436b85ca0dac18888f505d214bc48a89ed17ca2f0435bc59f095a18e42af8f3a86d70b94174852f06d6289c59888c310822f9418f90d111ea040c5e08a872142268c5d3436b85ca09b486782e50d6e0daa36bc17d08551ade0ed82e504da1adc51688c913fe05f441d832f018a1b5c5c787411df211945d646b783b60b9413689ff06630cc40be86b686d709b486781db04da0dac4ffc2f9238a058c90d49a388ca2e22420c17d0a5e167c7ba832d203e1d1417c856b0c4623d47898bc0865b3dd43a3863f15e61584196433195e63dd42b083308d6f232481c8af3114e1514428436b966e1adc59b9039162d0b964d1836b0a5e2f4c4f682e5108127b618882b7210921065118b2712a622ec05f81730ace2102172c2b505c90dae4d1836b0a5e256c4f682b7124e20840be89f78aca159c79149eda10a0be418f89612072251435bc8510a8a2bca1b5c9a306d60c4415b90851f190dae2b28567225a2cca172c35103761bdc172859b04da176c29685c303b60ab435b91451eae0dac8c749a392ba3e344d186f71371268e4f68aeb0ace28a446289a3166527b615b81db0b863ef44fb824d15d628a4462826116c22fa2126c265049a27b405482ac93ef0c64666816b206d27ce0ed90fc93df15942ac90de93db44dc8ee49eb8156036a4f4c267057a31324f1c5670ab243624eec309233212b40848e0093b70bd431bc075094e0552131c0e504c60c2431b8ce68d7703948e646378d7618dc36184a923ea040c7b449d7825240fa4eac49f0ccd2476253891c93a3) (ReplayFast.packedGroup 6 0x166c2e480b70bb6099c4f482050f82035c60a89131a8e01d40658dfd05aa087401285930b7618741be86a881af254417881b501ae1f0405b82050176099c1dd859b04ba095421780e1051201cc02390eb0bca246a144c0db01560c847ce40e18932038212ac1bb04aa174212ec951036a035c3e080b713d21bdc1dd85c904ba0a2424f849917aa2e2c5f48cc917850a262ed866708d2187212ec205017606ec40a85cd04ab1cfc38088c5122a10fc5c540d792a21f040da80b7040a099c2ed82f10776166c68980d70a8a14a47ab8593088216742dd80cf03760bc42ed86750b9a128c4f482670b9218741c18be91752196c5e1424982e6344205bc53d016d08e61138912816f254447a80b712a206d417883bb03761f0428d832b04aa0ebc12e85c1075a0a248818527121e163411382490472094403985d101b61d1c054863f249a133c230451b836a0bc42cd852084ab25443e080b705e2166c2e48255225611da12ac9510dee20540da82f10f820cac12e8289016e0eec0dd85c908ee172c20b87470c7e09541248251249909561138dff19960ed412a425d84ba146a1cdc047073514863628c4d247e146c489801d0e39146e178859b247e24cc8b7432b836a3f6c0f48248816f254447a89510dee06ec2e480b7064a1f04237861d05e206d468983890946239c06b8f570cce3cf42bf858b00d60cac6268f2907a2238a05bc95105e206d468986f70bae119407887c10946199c1c488e70c26146c06b818f12b645bc05b83ab0a421804301816e92b70bc40da8d130bae128c1c488e701ae3d5c2dd91348f831f044a8d239137110be27e842e927306ec18188df12e620e248ec495093e2d6a070c5bb075a10b4070491b86423ff419447278e4e2c1a471c53d22f20f52420c1b904b208422fdc315092111060ec884085e70dd448e425d87563e820ddc52d0a5e17ec0dd80ff152d06ee4a8825d0376246c2d285cf0e8a15945b289b914522f5431184df05ea01d47988dbe84bb097417980d512a211044718b64923711bc179c2f312a210ce4628a2908622e2a1b9c4fd07560df4219837285e70bcc4a88b8b12a224e45ea88c51dee1d142b2891b0c46137c0be8b32927325445ea895d118a03040ba8bf716490bce2cd895104ba1284179891b23462ccc4f18be884bb25442d2895d118a097449c8b3292a314bc29685fb8bf6403c6db81b9133117ee2fd8b6a927706d44dc43b78bce08d20e3cdbf20aa02ec0d392130b1a0eda0d9c0d50a36484c0e381b292372d944dc81b5123509ae2c7826904d60e0488b4231846201ea49cc9b911eb0af4175859b036a09644f48c4d247e08d2476c67516c921462e7901f0e7e09443299093047506ee0dd8a0087f714bc4ad41bb87f611bc0dd4841843a0692294c8411de90fee476852f0a5223d41fd885116d523d61fd90d711d90fee476859916ca11942518bd5137215942ac8ba921be2fa478f88f4824712641fd8073024523b60dd8a0082470c4c09148698c2a0c5419441bb8a5e23b4434900f037521a6297886916d523b65c8908312c521a65b283bb133121461c6852d08ca128c8078f3f07f60c341ea909f2029038626591e301c120fe80789b88a532144434900f107e14a2434c83f133121464dc883f907e23b4428483f907e21a248ac93b1ef62512434c85110d223b688583f31fa921a6434846516ca2144434859909463c7c208855917aa2fa486f8ba890d3104448a8a23141a23b46968869108d245e0ba84de922b03fc48a8d2d1b7d21a60ba907a90a321442378869213e104447ac56717aa2ccc896895c90d321a4428c8f510a11a762a8869c922b29bc4e99083120124262d185a514f123d684f883a90d32d941c6910a90a32d941e2910a908308744a8483f882e2d9241dc5c924851f061dd8b648383129406a81c1071e0dfc0da916c8e970364012837f0fa51d0600d81a9229d047e17380210032047c87646e7876a118221fcd03175106ee21f8b8a8357168437340d181a206ec0d5874081a30bcc3a5828b01a245ba3a0c2f3121e45bc143473984d224e2377cdb5096e163c6e146e78b46169453d424d8726093236bc0c7213106ce0d98ef48d9725645b245458b32271a280cbc709562eb2218c5a504be33da07fc545064603fc2a28501037e16fc218858f173a03b48cb443181fe10c41c690c68a0303fc218838d0a0110c62a284310973184c25c46b785ea2bd2341c5bf0c2a0c6424844318862470214fd15501b502d605a82aa8417084414f820a849b12942968849077a033412646399c0a26622a2c5450a5e2dac29780ff0bf7427c4df454581fe154c86e452584b22432218c0ff0a4a06e407f84310a5314bc4df452581fe10c42968e050a5e2daa218c5970a5a13dc0ed90dd075e40ec2188524835b06fc0d680248a4b14b47f290b3037e0092280c52d077913ee27c84fb019d13260678df4849b14b41c385970a0a16342c3858104990e161c28504872f0ef41c28396898b3d248aa44b98b7e0c8c698442b8d062ee21a9c15d054d0d3628092008663061c1a6432d878a0d7a182cc3b0ea50b961ba8f34819f035c06742b59cc603dc6f7400b84da3e9c820800a849b01141af419d884e067207fc24d08d203fa067c0cf004909562a98524849b14bc12688c301fe09545f282e5136e)) (q (ReplayFast.packedGroup 6 0x14f42a2428f840e11cc14781b50adb023c4e0428f8b360a142c5828b088e11cc2378207051d152e49584f31d9d09a6626826704d206d48cd454584b6489a29bc4f31dd114862978be48a030d4c0c5442b8a86342a1a8c3cb0792083a175c8cd1152314c44d42bd86263e72135c42b208a1402103c207041306f449d42078a420af4175835104d6081c7ee82088a532e6c64d8bd109562eda103c3d3040d09ae15e8cff04d626e2103c2bd19fe477413582eb0a420844103853d1de24882290c2bd19fe09ac82c4461877e118228dc9a72301144e18d91b289f7421c1888163054d033e8b780ce89f313e428985151db913e675885111d75132616989b8803b008400e80da850f1c74145422984523cca000c02b00520002067c0cf050d128624a892c88832f840ba896a8877340c7af90cc886722b45d18175129110c66b38f44884b19d44cc43998bb2126c57a438787860e4c251918721d601043e9923300ed0b6616c8b3a870b0e2447b4383a482494435f437da02e15748a142f387860e4c91981c50fa50a26675843b01760bca12ac4230a9509268a08726840b0e4c47b41c7895646b20e1cd2d1c7507067f788f28197034c0668b9c816f021c1e98d8e811f06ec2e480cb016e294442f85d10e8e18fc0e1890502e60ccc4c38251011e07040e382c314a205cc4c383bb153a16840dc808f040a0df453841c7877606e411a8ef10a8208220e1c0b7038e02dc0e18986840b06d41c341c7838e2a5a0e1c5c9058610bc0e0c0b7152d06ce1208fa2816f032c0dd85a50b961cfc35882890366070412a8a01016e081434e8249037616944cf81c3083620e431a88de8493109423181c2840b24e44e141c38b3606ec2d285cb0e8e18fc45e9031205e0cbc17c898d1386099c7d28f4720c507060d98289037616942e587470c7e1cf477d873f0d86032c04783850b3602dc0da81c103864204102891908822b1c4358feb123a468a102c1bb0b4a172c39e8efb011e1d1c31f820501761a741248dd912d20e0c46841c38b4a22f4818843103862464563837d10d5070e0dd85a50b961d1c31f820506660cbc12882f90732070a218d03115d606ec2d285cb0e8e18fc1028333065e094417c823b07333e7401f89ea8493258c465824917dd0e1e2a08386870b032c0d981bb0b4a172c39f86b114023d64232906683670a240dd85a50b961cf477d873f0e02032c1c28399016e06cc4dc81bd08661a7421884a1131a0bec4df8cb7138512861028c0b017633ac5e784439bb22f22219c1bb21c2263417d88391a8226d21ccc385037616942e5873f0d62032c500846508650e161c281c7073111065788dd915ed0e661c280b701960a240dd85a50b961cf477d83990d3a2f8c6ec8be8886313245c84399836a023c0dd85a50b961d1c31f873f0d8617245b2889f210209441cc886b21f22b8a1ccc59b04ce351c867861c870b1724161842f037616942e5873f0d620a2450087470c7e0e12144c98f10fa06ec2d285cb0e7e1ac4144892919e228043808b3307322c3c060856d08850e660da839916050a2614481c716650a26065887d037616942e5873f0d6228045998f5908622c0c05d8c31161d06ce0dd81b308c643844628bd505122baa219c839225e267a1bec0c110a1070623280cb8382032c53e8ef90e7e1c041be898705ca29c21beca970197032c2198441032b10fc4cc40cb886611040de81bb016e06ac2e587470c7e1cf435c8efb0e7e1c0436181c105e2032c2508baf11562c648408ad1040a02ec6758b991bb22ed427c82670b3606548e3860506f913e61c189468943070421980b7037606ac2e5873d1df61ae422081bd01961cfc38082e585ca442a065c2f10b3606ec44e8b0f16ee2e448298ac7040a02ec065870d02e624fc25091a3099337645c9444193722ea446281c1086602dc0da81bb0356172c5998b8b0e7a1ae439f90530e023dec05d820515d510ce0e08a010882280426481bb0b4a172c39f86b12116069c21985410c71132621985c9058610ba219c1c108662a5a220ca712142217a21fc541037a3812217c541077606e4885918b0853077c88943af910a229c84f8830870705cc42841c7837a150437741c18382071c1c6910b130d071e54b81c1870607042a0838d0366442c0e3897a83832ccc0e089b885130bec6a041c187060a240d581bb0b961d1c31f873f0d6207045008385a1163d640d380bb0d95070617a81c0870706ec1c185410b9211bc0c7838d221622f474b83af05850e0e4dc8383051206ac0dd85cb0e7e1ac41c24383836a0e0a0d9c1bd03650ebe0de89990733309c27d83c2870f0e1c8c583bd073213221c2c95d118a33c45004383837625744628b3317522b840b98aeb0de61c32135c54104d50df62ed86a28007025400141b39dfe06ca16cc49905b10d2e27c83848657018c4224321885244ea16bc2b906950b4616b82d08137026c92342d5a3da252a144c28921ae2a5a144c0b7140206ec2e887470c7e0a2416a8dbf20aa2d944dc80bb034e256459942d58a6e213c82a4289816e0a242e482c301ba06ec29e884b1c910a2605b85c9058606ec29e846f031e22f474b425d84ba415c7e98b2a84bb249c410817d12a5095686288de81c3217405f890081af02fc46240cb83762e14538889d02fa1c3205bc951036a) (ReplayFast.packedGroup 6 0x8dc3a780ff00820cb40fb890d01ba203c352432da136152a020c2b71d72165c146820f041a37cc65a8ebf0a163f3431d8f731c5a28447838040846f0adc292909f0b8107961968541056e079427d828d08720e3486b910b0a9a088c19a80ff06623ae476a8eeb1d7e142c3498577046e07dc762856307a23b8a11bcdf3005e0dea0f2c31922be33320dfc1c9056e075c0ed81bf03d607cc0f2805f2136152c11b832d121a17043a74237a136152c78782b708de0e3477a82370fa6306425b8211015634ca0dfc1c91e1e0adc0df835301ba1a1423b4353856e15044208439071a0cd407f83311be63b540f0802f1d8a025c02c833d8c7a15dc1bd43359e1e2702198c54b07260ef20dfc1c91e1e0adc2a08841037e1d3c07f8e4908ee186c198880e865b3c3c23b41bf83920adc2a0884103ae0e341968317037e1f4c2f285ed08490cb61c6846f11ee076c78782b7096e084218bc3c30a9507260c583170c360adc55889b8831710ac23b81c900be0adc0c585bf07be0c6434b86ef0bda1d2c196827101520aaa0c5c1c900be0adc0c58fbd03b62cec427418b8b32072421582b7067a0cb40c5825903d60d4c19a82a686a707dc0b1815d165e16740b591fd007615541c483c104d63adc7538ee91db21a54769418b83160adc18b85008317072418b82b70316017c0eb8ef503e610ac19e816102b6112c2aa835301fe0f447758ec50ac63b8a19ec2b7094608dc0fb889a865b017c0f681d7065a1f0211bc49d046d07b61e587d2839310ac0e48477056e16fc18c8ccd22be0f7c2f686ef0d2e45cc215828d06fe0cf40f6816702d61a6c15582710e960e3c1af8f9b099203fc7338e971be639fc6e68e2c899345cc4dd437f856e0c6466681610315072615b81c90b86076c29e917f032f154c0cb41c9a0b207221a9c2b704210cb62c1872683930c5c0e442378bca331a108c54d09a214a429b41c9856e062c1a9842b08ee0adc455869b0332062c2158327039213240ad81610c721554843832d0db60ec41bf8211046e08b434680ff04d614da346cedb1dce399c3a4844f15a108de15b818b02b6421c176823686ff0adc0c5815b05da075c0f38d5504690cb6196835f23720dfc1c488a883930adc455869b03ae06640c5842b064e072410891b91fe213240ad81610c721b6c8438f0301061a3429492370d3922ae15b815d031522a6268898b07c6155419588a901fe2d9a454cec51be63b8c7738eeb0486012c7d1489b8d3a2d9a440ceb108163ada346cdf11d86025c7618ebd0d1a3a9a25dc4bb1d3e3a8c2b18e8a83bb08740ee4397a31600940e2839690fb429c77e48758bb2126481a47418b2a21d22e0c61b05da09647f38ab10e82170205ac0b50b2521d62eb86111e11211e30b87188e9f10ac4e0469785de0f7a25bcccd06321a5c0b0816b232a477a1b0c9f502fa211a0d6c5b90a660d743358db70bba13dc2ca81db1ad23d0c1b081ac8093141425b80490e9d217e1368851a0820b6a0e4c1c923d242a2427c5c322fd212e17390d0908b3d3409c470d8712332c7f084110e1920f66b384529043137c26b8875104d1c760ed80d10e3a32ac51b820c85af09b418882e305ad1a5e666831902c21a5a40ac6db06411f061e5835e8c73058431c473984b226ea34bc69722c10cc6177831706611c9e2c8917e8b3b058c2ce471d84e202a43794305860a0f82386c3d720491bde18e811e8de7076c84a46ef84de075c8bf46c9955642f213dc6b10d861b220dbc61d1e1106a60d481b704f6210a365c0a9223d1b2635f90f50d9d09d68e28275223d0bc646f82f1133d048618981208d8b1cfc3a386b10d8618fc1c146bd88f23caa351c6a314450d9607f83648d4722ec4a98cf115191a762a58b6489ff031449a42098936082219fc293067d08c6138823083bb13fc0ee40098bae176c19281db0aaa00240f58fc9010d199e093883c8cb7049c364433f84960cfa31cc15b1ed118d646290a1171518164458931219a2d52301c4e906e118061778f808a97152c30044af84da12bc16d460181a21802065c58d0196484a300cb4d1402428444743cd873a0f3425b41dd84de07722e0c311044d16862658ccc8b3b05ac7b444c9830e477a1efc3190b7e380a1c3c25906710bc60638cd71eee172a169c4cb21ed0a164408460846316fc19180ed056101060208230835f154435e40cf87be0bc414281af019d08161028a7f0b5a2a7a102c5af0b622ec20cac205070d04ce253813281a3065406886f7099103460ca8d6d01a10656169819517cd10fe7aa8d0287f30dc41fc4077803601da169c43f05a515b60f282a68a970e347e142d396ca06541698b6e840f05ac2464195840e065437b808e8a8b13348b14195832a26e2290cf9b21d50d962978a94857f0e248f041bd82fa0d92068c207011e034415f8521037a15047028b6e8a43081c06882bf086b023c5f340d181a20b4c21a40d1840e0344178856c886b034417889b8841310d422541b5864a152a068c0d104ce082462690e081a3082406885210412008c0da843f137108e67fb8b92836b06d411c45218a42081c0478b6e8a430b4c5b2428f95aa2924184916715510a2e58d8aa705fe0c0c519428783be0832134c52117d50826104828f05161ce4143803f04d2017c2a2805f0422081c12d4545840e))) (q (q (ReplayFast.packedGroup 6 0x3aac1f6809704823acc1ac84070d4232ba019c033003b0044740801d027a051c0a48ded0f86405424f866504b2063a0a4c147027a00740088e811a4e057c0ae81491cae063c07a81990682390a0a3c147029304f400e81490f864054237909f01a234b406e8e4282930044740815d1cae04f400e8d271bda03d42768e431bbe3fc44ea846f01b9051e09e82671d62014400e80111d02063c0ad816102be0c9c7398eb71d5a018c0a3873103663aaa0a3c2671d620044740813d02ba395c0b08eb7089e056c739806302be3ab40c783ff00a200746928d271bda026407a8e431fe20d0478f8eab0ac6090475d900d0aaa4024925413d803a004474081451c8601bc1338eb1003a004474081451c860abc72b83cb1d5e0d5c09e8037028e05248a88eb7089e45d440b86e884cf0f0400e80111d02099c7218ff11bda0ed4757802f02c20efc75b8eb902b6057c7398ead00c604ac11582472491099e0088e8100df37b407a81a2803b01bc75783b500de3abc1e48e1f00223a040ad8e7302c23adc7588355055e395c22784e71d6601bc7578ded01ea390c2248047014e057c756826f04ce0134049801d024e061c32f825b1ff63aa200ec0db003a02bc041435580de0d461e58eae855f00440ae8e8085530344151c0a9002909be03783511d5d01be70f806f1bda075431e86490429068630481a08347057472b406f87a6068c70f81f71d4a01bc3718f4f06ae19ea037c0350126192c0374267880209960b08eb6802300446f6820987a23ad41e985651d71068e75c812b8ad63aaa022c0ab01b2037c093813f0872068a019c3d11d690066019801907823ac402883d11d6a0ffc04e83d31d72008400f83cb1d5e39cc72180a502523adc26a86891c3e01140b48eac808b0be42b5865f1d563aa411592311bc2087a019c3cb1d5e39cc72180a50252349c0b58eb707a20f4c1e08eb51d723ac4440809d09aa01443448e1f01a200cc078804102d23ab42b5865f1d563aa4115825a8067135404e844d22ea402437d8414802305c402980f91d9a390c05485e11d6e00cc008845d0e86058c4278e730dc20c347578eb3077211ec3348eb4802300cc02981710bc203e47218ecd0152025475880451ce60044088843908923abc1ab80d101b200fc70f812b0ca1044606880dc802303440b481271ce63adc0548095002a3abc017801101e245a415491630b720444811911d08ee387c35480b907c63aca0d1c6511c3d044621c8eb1005e0254085863d00b1042e2bb837680233ab4739888100963494693844d08ae117c10481a300210116029817102c63b32019c05302e2178475b80f91c863b3405480950b2216140888e1f00520abc14682a304da09bc1328ead002a3abc0198eb111020114081c1631ce5011604a812b02063ab475b804b04ce089c7548247021500ce0548d251a4e058c739812b01723acc1b480451d4a089c0198ea8855f044470f805302e2178407c8e431d9a02a404a816902c647b43a18e73089a3ac4440812b04cd0a0606880de84cf39cc756829f1d5e011c22480df0502099c7528033055e3aa214fc357246a0e820d0c6451ee504462c7858500a605c42f080f91c863b34054809500963494693803f02d2058c739811123da1d0c0d08465053d06864408eb1089a018c756803f024e08240d0802506aa0e84804900d04823aac10cc22b044108267588ea90cbe1a440099009074104460b18e7300c605a4756803f1d6e02a4146826d04de099459d80ef01b20d5409382090d263aa412382c702162b3423d8eb306d23ac44408cc482170b1c0318219058e018c088830f0cf2042a349d02b043d148e02584010a461a3681390c08d1341a47a846858d1e060233dc3c11d61198e1e58dec88b73824739445988b2116c758464787fa3aca22dc44d08b6000c72b46378e0a1cba2f0c16b1d9916be44b81771031162e63f8c7d0bdd161e2ca86111a8d0e1e2d783030a8e360a19cc54d1dd50b3e0ab8213059d09ee0dc854a810f1d4c0b8827a80d7218c1ce40098bae161c2ec85e1077606e47eb854d073a00240358d490476080c10080868013162c2bf85d70bb60e1c19c83250012080481e45eda04217b41f5910a8bdb0e2c7f0425185fe01d412886d50d621b0c35f90130d9d09468bd906f02e2094431b889f020633f22e0c0bf19e205d442245ab896227bc43e453789621a641f0451981a2280205cc359195e191c036401b8b1a163c05c4015889242ea003c01b240900162068519000e352c00a800524560e8a294c6891f961a2c7fc80a72406043c226852588f21342285c0d31de9140617785970bae185478241cb834e072a27dcf5b0d7d0a662d5829922b63d8a264c25f0606449a25bc17d1ed51276062887f07bf1ac438083de88a336047054425817e05d48d343df84fa15c485143838c7e18a43178382838b07140d88024873f028c07340018002015a0cdc5930167066c059438f80a2019c202900c86ff08fc6f1437ba1c2088a1b8c41d0b4e12c41f083050df21d4c3aa87570e02195c3118f7b08a2136401b808b073e198a1a9c4b1083a0f8437c87530eae1c043118da91ef50cd61fe867a866331947e0844f081624f4786423782be05847df41e5903622920e4c61713a906fe1b883e280830adc0e481bf09f615040f2861b08de) (ReplayFast.packedGroup 6 0x3ab436f865f0a1a3aa40c88218803b00047598011076a3abc1ac83b91d6a02741e08da31bd9000601d8e1f01623a040018e43025e00c4000801c807700ec1f68eb501623a0403c8eb709aa100403b8eb1013a10541e080471bd901e603b8eb101623a040018e4309160f047398ded1c1211e4794407781623a0401d83ed1d6a000c72180011d5e03247398063020604b403c816d1d5a091c1208eab045601dc110412d8006390c0588e81019239cc031807900760fb475a83f100023abc665815305d2040c0b68ead0446091a081c3ff06ae014404e80370c560742064c16700f300ec1f68eb500023abc1ff80b11d0202740018e4300223adc08184d50302105409486fb1ce640240a69174807704b40588e810006390c01d8eb11e56350c23c83c11ce638246f6403b80f237b401d87c3025a02c4001816710c2126c1f3407980f23ad41ff80011d5e0d5c028812d095202c4740809d0006390c01b83d70022489445c863b1f82041c8ba85ad02ce39cc03180a502520324087830b0a1a3bb4211826109ea1cda096c0b11d0201e475a809d00223adc20084d50206060409387c31bda011c20a410380023abc008868b204e48946f6867b0d0e00440008eaf0d16409c9128ded20123adc0588e81000645d40a683310033006472b4079816201e474040b1825a387c05883ed02fd02c60008eaf00223ad40818ded00960264912863b020e07dc0d18eb106d2057472b816102b6057c75b8e7319863ab420086b3060e02c20d1c1a303ee00440008eaf020637b4912863b18ca3c3413241f78006390c05181a28207000475783c11d62040c0fb8c65002205740b08e571e1a3ada0fbc3570006390c01b81d18dbe0de2096c0030002390c0ad8e73025a00c400ec3d11bda3abc01b81d08003000c721801103ee387c1da8eb1078a3ad40188093025e3a041e58ded000218ec0ae801d1cad07de1f790e4839b000c721815d02c6116c7404031839a37b40018e43006207460088670839b0f2c75a8eaf00221cd46f680031c8600c433d8f510c961b8c1ab83788207000c72180a3014a040c72b417f89d6106203cc13d0006390c04a817f0c8217540e68127025e387c69b8078839b106400884d3030105fe001856f1c85053622781631cad036e9128aab0669015603383fd09dd000e001846f0222000c2698011024e015470f81451d02036c757817f1d6a02740c0868b204e48946f683c11d620ffc0a6417f80aa387c0a5817e81b7015470f814b0006036c33180551c3e0514740800309a600440938eb5013a0604346868a815b0fbc323841480ab000c09384d300aa37b40568e81011a004431b417f8006036e6928d2709c902b60c4800280ab0d4402a8093011a04f475a4055824e000c269805507a20f0475a8eb107fe1a2202ac12709a600446f687351d6a13ac31b8e808007004400180551d5e02b406d812702fe0fb470f80350ce204f20d9c08d0e6505fe20c8002815b000c1e780ad1d65051e0b08e80815f00bc0268011012a47e4857863b020e18ac0b68ead05fa059c6508e72815b000c1dc8eb100aa3abc1e88ded005e3ae4056863b1f8247dc287855109f102b66f6801100b501561e28002808f027400886c8808b02a401e8280806737b400886a680073ad40198011008e3a0404e80031d5e01546f683c1007a0f4c75880d106ae037451b8045024e02b405780a91ce6395c0a38eb7036605fc19381cd089a11dc28384d102da12cc7569159060107362b9917483671a2c29490090a0e472c8ba414d813a00440c0868f0c1610520a3c09d09aa0cc47dd405581b600440018eaf244a19042ea80531d02027401981270e6a387c0a5813f029a39cc031818109aa3adc22c805508ed000e74080db00060aa472b4003876a3ac41e58ded0792027401980110006113422784771d6e141c0e684d108f2049c33c91ff0217059c73940db80660442023ceb5006600440a38eaf008e0f2c1da8ded1d62042c0b080db1e223adc0508e57089e1974786410b9d6a042c6f641478066051c6f683c11d6203441ab80dd024e051470f80351ea2192c0ccc6e306f1051e019801100960264912863b18ca041c085816101ba063c75b815d02b6057c2008e571ce60af47569203014e1424359830710ce12ac089410b8022049c0a287351c3d015604e80111a4a349c6f6804b005e489402a863b0c820c9c2ea8181082618ac1298eab0e4a174c106406f871e47dc2a485511d7500ce0198eb50872004422484471d5e11cc037810b1bda0f041e98eb11d72051c0cc814903a106661ab86e90aee3d3c752812b83ee04aa0a4c52f118d051e126910b2171042e008810a80df112475780331d6a10e400881471d620d5c0a48ded005e01bc9124149802211cc44883d303763ae20a3c4491d5e10e400883c11bda042e017833d244901be6cb863c806710640198e8108720f442248ded1d5e025401780110772015c758810b0c7900ce21c801107123abc0ae8e5707a20ee46f68eb1005e0ddc36f801d86620992008c06f1c3e00cc6f6801d1d6a0044740816102ba3adc72b83b9078a3ac44408eaf089e0a7a09ec3d11bd901be0088e81027a0514721803300dd04f60198ded0096007475a83f31d5e00447408d2702b605840af815d1ce63adc7568e5700c603d472182331bbe)) (q (ReplayFast.packedGroup 6 0xace2ec82b30fcd04263d487a30c0204243b842b388ce01020bfc06300c20344159817f0f4e0af43e38fb50d8e183c161878515ae1fa42cc84971e3e1e62161c80505de18541cc42bd8c2a0344171848905a61fcc15e85450f090af63d3806300c23cf462287e882ff03440bf878910ea1e7a0bfc5950c2a18040bf82b98ede21d43bc417f8bb2018c0bf8497206a081c3ae878d157207da0bfc06300c20ae409b817f0d010ae6063879110ea1f6a0bfc7031e963d6413e8571087a1eb40bf87908567034403180610ffe280449087810f2a05fc3d98fb30ed50abe3e887d902061f52154c0d113b10a7e63b8c6b0ac6320214dca010d7e21aa05ec0bd140109fe39f86b104fd000e192800285132f544628f3912b909fe13f8a008503009413982de84f707ec2b6426f856e30b2133c99f214220e2132cbe716de17b44e04253830e0aca126c89f1371091e69681ab98da31bc2f7419186260b6a0c5cf5d11422e1203cc85700f223ec06288e0829f151c1b840c382be189205ec6bf15c5014640a8520801f06ec05d814901a200c405f895f04a602ec0a480d10062031412380bf0376257c232800f017a2eac0728a9900a22cd412684651756052406183851e49030e5eb8bc50956159c78e4051856e014205ec247017a09345eb40bd97da257c2528465175616b405e835f11ee106c5e284ab107a448205ec38916cd01460688967031a062c2ec8210802f14bc1b280e5174d003e0a480d10062031412380c3017a02fc05d80f301f211bc13283fb02e203fc0a7846503560344018800f0a5e23dc07f814f094a11940a4880904ce317472f805f07820f440f68e611cc60644028835707fe005a133c0ff02920864177836517a62e9c5e090cb02a5003e1da83c5079637946f383ff013a0d942e7825f0e7a0a6c35c829d0a2a092c007414f894a11940a7426584ca257a0a7c1632236053c4308cbf242509960b88253937631a45b3424d88de091e90e8b8c8293052446142338b5e21ca10ed04d15c50426119821d09622f0c084907315421c4c2ad8c0c8467087412385ab17ce315c599887513710876123823308e6093412985471ffe1d4c3ab86c30e02188c866821d1139094e807825307c21d5c31190cd1195094e8078c57167221d44df424d8466091c807824d179204244ee913115420bfc59c8f0f1539093611984730a8e3ffc3a987570d861c04389862320e608745be4233848e403c2d5823317d9091e123824d024e12c4226823304a6099490f87570c461812132cb6314be14e4685425384a6382c57f42538eb218fc2608afe848f09342588233048e094c62b8b0084a711cc5a58f0f111a337c5304247849a091c2398253209e1d5c31190cd1105094e239830905fe295c7878afa849b16ac5b74247896216a412387210ea6412a123c70120e23cd2119cfff0eae188c86680c8843b12c420e8371087a275c26c421981a20b0a104c2cb1eb1081e2ed9088840b06ac10241f7817e430a0e8c6bb0ae244e20e6c02d11e20dfa0d6c0ff0ba1068e0dc909f0a95061615b8ab0830316cc7d4417f857248620a6c2591fce06e47bc403b8e021c4c01d41478a0e0ce209ec2bb035904be1a583968257128c1794103820604ac25c808e825704ac23a812f201e2f9a097c12b0986184c1948165094104b624a8ca4825715442618613092619fc2c1816523dd024e0498688825303fc018812917da03140a4412981fe2e32085cad310da039452041038986184c48f851281d710c489040dba2323d12064c8c5111e427c41c40b18c2a35e2057c427089623dc8559032815b13e432a40a5863a4292039c2e704760edc039821d0049026e0b48206810347b488d8f2e80f3030405f89ca80ef17b413d406f8b4606ec387905d08220f5c79f40578726032c8734047807e02ac09f80d88077107c14440378c6a1462019c4a705ea01d41678912806348bc515401d812e322c016818480330c7c257401182c605ac88d844a800724ac7474001841237b400180011d6600441dc83b51d6a3abc04c83591b45000e00c8e8102ba395c75880011d66000c7218011006200748ea40319cae3ac42278eb70032051a00ec6ed1e32460200cc01d006e3ad426a80011d66004400c8eb100623abc06d83c11bd9006600c80311d5d00660008eb306b6007401b8eb509aa0274203801101b610546f686fb003240244774031806e00c470f801d1d6a135404e8011079600cc34586fb0076060201bc0011d66000c7218011078a3abc01b804707a20ee46f68eb1012a015c813838e808f011c09e4019803a12a4001814d089e0062023c0810006390c1e28eaf006e007400880570c760ee475883311cae0004759816323b2073201dc127015a262a00ec01d1d6d00c60018e43025e00c200ec03b00023acc00e8eb1080a014403380031c8600441e283cb1d6a37b404e802b00ae00cc31d867718ca05b4756809b0d22059c0b58e731cae0294094830b23f21b04073403b80023acc00e8eb1080a019c0018e431d5e00ec1e88ded02ce05ac7398e57025202ba01dceaf00023acc00e8eb1080a004475a809d00760f4c6f69225117218ec813850f1f8201ba01dceaf1d623ae41ea810b00023acc75a809d0006390c01b835b080a014403380a5025200c470f856b02563aac752816d01d6) (ReplayFast.packedGroup 6 0x1daa032c07f00ca018c03387f9147a12143f384630fe1019640187170c5e202c30b807d040e030403180650fae30d43e282e71e021f7a0a0c07d0f0504b603e8783018201fc405806300ce018409687fb0fb205dc388841f08461fac23387f4825b034403f806300ce04b4545867d1ea6300c3fc412d80fe030403180670f3a1f4460187170c4e050203fc5190286202c060806300c205940df807f0c2204b43db82e71e7a1f2c56b80c71fbd04b60b2812d101601fc54581770c4e183c39486d9065e0be40ab412d80fe06fc0b2806300c204b435a860f039204da096c1c91eb101fe0df816500fe07dc096880083ef01842e0876c837f01fc0df880c825b050c03f87c905ce202c03e8207025906fe0a1880b0b2a040c30881f715c61ecc17381bf15cd07de40586110b6605940a18595018207dc24b8ae70f6e2a2c329887f10d507de40586110b66050c06081f70f6e1eec24e875e83ef202c308859505ce2b9c24c81bf0f5505960a1807f101601f43c387750c220b9c79e8164837f4344243907682cb030403e877700fe1e1c0818781101618442d9877b093a1d6a0a1c07d00fe050c0b2878701a21dc47da86c302061e0440586110b6621fc3ad416580fe202c0b281bf03ee11c440041f781a2280415981c98206034450080bf0ed506fe0b2806300c206fc0688103140241ac5c241bf80fe018c03087eb03921b1c3078ad7037d072603f8fb5037d059603f81431016018c0328a8b0cfa18b47da82cd05f205940dfc0d10f51059654586270e52055e4088fbe828711e403e80c100c60abc3bb80d10f3a3ed4363860f028307dc3b0407f80fe01f40a0878300c601940a18a8b0cfa18b461a87c4828703043eb4141818201fc405807d040e018c03080650f061f143eb87fd186a1b1c30787df0392280456b84710fcd01fe3ef80c10fae202c24c807d040e0b9c652807f02821e0c3fe8177151619f4313860f1df61ca436c85f72306136a0a0c5a71012403c401407f8932202c03e820705ce32943fe84b108da1fc203ec80b018201fc03e4115893a1da2042c0c50991020e0628b8480fb01f408a90e080fb01f408a806301a202143c687890106470a042c1150f1d020e3ca878f02fa1d7203ec07d022a1e6a03ec1150b2a049c03e808500c601942f885d701a216cc0a0814302ae3efc111873b1cf60c8c301815f1cda020c1528cbb07d239e423c842709aa12f45c28a010f661fbc30688a10d09055e0a18141022a16cc2ca806300ca088c0ab85d701a2133489184e907d1055e15d8e748287059c1674141822a018c03380650282088c73b4141822a055c30885d70b2a05040a185ee82af019c03080650446388a08ac2b902ae06fc19582cf057206fc195806100ce04540b28e2e822b019c0df80610572045471a82d702ae38cc2fa87e0822b11b415c806100ce06fc08a832b02ca38bc16581631c22055c71982c3089e38c41da85570cd609aa16bc1bf0572129c1fb83c51fc106fe0ab82b905ae1cec0df8553059f05947df41bf85721cec0b28061057201947138157091e389439d8c41022a0b2c71082db059e06fc2f6880685af04541658fd0859f17d4161880109561fea0abc11505960ae4031806100ca059c1958fd11c25045616582b905ae0bd416784a7022a276c0ab815f07d23e74239902285af0b2c1f382d685b701840328e271c4a17d471042d785720b3e08a832a85970ae4165849b05ea04740aa816109360bd408e8155089616440af8d4e85970bd43ef8741057217b408b849b00c601842a9918d1c32385440385f50be6018c03287c520da1f5a161c7cd0fea0bfc3de42bd893605540b08f68837f058c79585950b6e374c0df42b980ea1f7a03fc2b905ea455c310807f0bb6056c113862102c6019464b867302ce354215cc61700ce018403282b90c423eb46208d4d02b6356c0b38d1c85730344238915705d21e443c4875d018a0acc3c640c1818211d4405413180c601843b7875d02621e4a103cfb90c4104c621f8ad68213018c0308ad71401030608480c11016034410382b9026211cc3b2413185720af4161847308da04c2161c7170c5e3ed4033847308da1eec3f182d701b61eb215ec4730f410ae6500806700c628f438b862f0e2a1c0c5ff86190b2a44140638fb50ebe1d6c6a38762840f081c23687ec8567308c7da42078ed21e9410384730fc9081e6af8cd30e0e1efc31482d7225e1ec2098c06300ce28f477787e2821303043ff87f708da1fbc211806300ce03442418a010e2e18bc7da8ae305ae04c43d985b321d212a4084413190020b5c06887b3140204c43f78467170a1dac0bfc0c517fd04c603184b5021343243b540c182fe202c060810901a218642ca81310c021d6a098c2e30c32081c79e849914021f6c0318061018e2b5c34087031ef611b43b340c18212034416b86190b2a0acc30082b908da03043c387710efa43c43b940c180c601840ba80c102621a043818f7b0f4617043d742b980c6018450087b31f661e02159c10905c618641598f3d17090ace08480d105ae0b8c30c85951e7a01843d087ad0b8218043bd410981a204243c688750f71042630c859502121804500806300c23ed4363860f15ae0ae2084c2b30ffa04243f38fb50c5e1d64233880d0f6a488c3f841098c3216543d084670211)))) (q (q (q (ReplayFast.packedGroup 6 0x41d20fcc5970b32166c6968c5881df03bc101820103f211346848c13005a0f3c1e483bf1afe36143668d7c81df165c2ca82510e72094412980ef0b2a153412a40ef84a6094407786d10b2a15542798d9081df1654128857d119e09a40778267193a30b40f5815f04f3304c07b8ce484d307a4133c59504a2165c467825304d240b42cd803117da15d42be80ef05620be409a8753196d09562798dda84a711a42ca859904a2165c2ba85e30b362e2c5158bd7166a127446742518b3201da124cd1903ea363210ec21d02650916588855d0de9019e2a385a700cd08a68a483830eb1019e17f80672291088e17a825080ef01dc068883b0446068c4cf422381a201dc1118a0121422092111c0d10167420c500407781a202cc03b8036835f03444bb419b8e121ae412f825501ca0a7428b84548137023c028c09b03460142059c2671401014604d89990a0202cc1118051034e06ba028c0d100a2066a111c09b037e1a0a0cdc1bb01a2066a028c4a3062e0e4c0284151921205442e7409b8c2a026c18d905904a5054639f906112f1026e04d868304460c6404dc09b01a206ec30a85d713720bb44768a29152e16946e585cb0e7e1ac40a8895d235e2e2a111c9b90c2a0ca40b082ed1f5d02c629e90fa8137185417183150bae026c43480b102ce0b7411482230d39026e171809b0c2a17ea111c675006d08761b383f884272424500904320b502ce2668213043a02cc5b2421d8c2a126478f8575240d084e05989b8835f0344081419b85e22802081ca0120aa261a059c21d0426040c2e484770b420b4c265842d0166185427b81ae8167066c2de859701a2175c282859301661b9a0cdc5bd0b2e03442eb85030336118210ec54b0716152c24c82130b920ef41ce858d0b02040c23b84cb0509084e068838d065a06ec47b81a70ba202ec13f4207843a28020eec5b101ca1ae43848ce72222114a0d8c1b103b9002624f80091a3d0186030863083ef01841d341ed80c242da0e4c0610cc104160308104837f14d427b907f076a34020bfc5f1003505960b2817502e62c720b2c87702ee22c2058d0790161055e0ab8244803726bc00d81a3178505064a7908316f904de0dd85cd0e7e1ac48268adc813716142dd83150c2a15447fe849280372f3c00d8bcc80fb260c46d85a504be467c064401b88e618442d980d11f5211b44d0801b049227c458a8b09149621dc851825f1ac61bfc25486b90cb23efa00dc01b116611d400d807d0c222684236809b170a2e5408cc8a11505026e2d9801b00fa184424e8b7a80fb034450e401b81a228042d984750c222684236809b1f52034400d811900fa04dc4518ce302ae20cc3a0888e826f18442d9849d19a62e5208ccae310d61274561401b88ea26842368437026e02ec0ab90db02820e0408c801b10f220cc0628b4482af196c03c81431286228440e4137826e050c0ab8375221626ba0abd09904be2a220a1c89514d624dc0c58b72826f436c09b4141a216438209bcb5314b6221c4508b44826b03141ef41318bc617ac1a786d0825b447c06e41159bf60a0c375410983762f9a060c05f03d9021e0438ec70ad63b92043c55f0ac23b0203fc07f0c32057c558407f8c32313a03ecb090a8601fc15d807d08ea11b42838b8516e611445c0407f961211d453582fb01a228241308b8500fe18cc19781a70daa1ac4361827d0592084c4ce865b126e244c5a2407f82fa225203ec475112a05f45c24067810e17e2032c2e31e41018e1c983bd072a0d2c057852080c3018403285d103760192030c8030f2e146439f865300c60184033878315ae04dc05d87e702561f7a033c5ed0fbd0196060806700ca1e3a033c06500ce03443c4406782820194405807d0182018413c80670f2a05dc3ae818f017e17043c582bb00c6018470d8e6f008e38ea033c065101601f4238846b02621e42032c80b00fa081c033807f00ca03443088109022a119c096877f0f021dc43be8eef0e2e18bc7da877505ce19d43bc412d80ca202c08a81090c22034403f807d040e0304500812d0fee1f44545867d0c5a3ed43df82e70cea1f72096c0c10212202c08a846700c6018409687d50f9a12ac2118d2902ea1d82096c0650212202c08a846700c6019c030812d0fde108c0ab412d80c6019c54581770cfa183c7a986d9221e120208ac0d11402042440580650c2216cc068807f0b2a01f410380c100c6019c096818f01ba04543f28b850f961d945458177017e109433e8e391c7e1eec7a982d12245045683287f7022a1f42096c07f00fa04b43bf4109901611c4405806300ce0424340867d1e963d4c3168135147a120c211846b0fc504d6405806501a201fc03e877f0f4a1f947da80c70f7e3d6417387b105764492084c0d100fe01f40318061026a04243bf87a515ae1f9209ac07d0182018c03087770f3a2b5c3e5410981a201f40318061028604d408481730ec9050e0688771025b1dec0bf875a80cb01fc03e80c100c6019c03080650ff61e1c3ec81430fd6107c09641439016019403e878701821f6403f87fb00c6019c03084670fea108c096c71102e61db2032c12d00fe202c0318067028201943fb8165170a050c33e8f53090a119c3f74143825a01940a080c10faa018c0308143026905963fb80c10faa018c0338061083e055e388814382e6) (ReplayFast.packedGroup 6 0x373c2b18ddb0a3e36e41ea8d8d03c6010a00ec0a10122001400e851d0a3e373c2b18dda803b001404481d9014202442cb859b0a7a0f548f48d19033e00746a9408981220262021c23b1a32010c01688d91b8e193404440a18122013c29e8d728123013c04880050aca35aa048c50f000a01542b0856b1ba2147c002852d1b660f54027922d00f600b41a389650c7a370432480430122314203dcd1503c6361202ac0050ad63092002c0050b2a165c0844005800a013c03d83b9078a0f3c02a8dab185635cc6dc88d90c763f04050844d074a1c6c287840b081a375437e8dda81430f3c6158005078a01540278d7311b218ec7e0807b0b2a166405084e108ed02861dc83cf1b720f146d583571baa102c1d0844f02d232ca03dc07b079e30aa04ccc2b012f07c4609407b80f6143c02780a107720f141e78db91b5635cc1ab8097068e18ec3218fc10d5a0e8c2058dd502c2026467d40a1800a0f3c68c407b8bc615d403d848d0a9a00141e7804f185635cc68c8da11baa376c04b802d0482103c0e4409d809e35846b28d050d2a348203dc005009e01ec02a83cf185635cc68c8da1012e090404e84e300b218f48138649012231548ed8dc707720e3c6dc409d809e0f3c6b98c2b000a025c03d805519f6016432186ad0133013c6b982251b41015602a8c1b0072301203dc3b3078e001468c8da11b720584615802d009e35cc12085e90b2e17ac2f1859919f601ec2028dc700860d8c1f58c5507360b842c5407b9856013c6b9809704d207b2002c3c5000a14b403d85790aea0ee4884807b000a0ee406185950b32078c04e80ff17da03a46fd80a90131027603d8595000a165c0f1859b006202741dc80c3009e15f42f585990da209441938bed01d237ec05480ab17f6326465181910141027603d8005077214b42bc85750b2a027460e81e30a4e028c60440c38a5a165c2ca80c3001d027604e8da70a5a15e42ba859503c6149c69580a384a214545f6409d8a5a165c2ca85990b36027436880c303c6003c018825117da03a46fd80ab014503a663a851518cd028e193804f0afa17ac2ca8bed032202846b285151a4102862cb8595012e240c32186ad04ae090411e84fb15d90276071809981fe14b42bc85750afa16540f1852705622fb469783230aa900161dc807b0bd217ac2f18099013a36ac6dc802f06ae02842c58005196616542cc815d00ee33ec07c88ce8143013c6b980970b2e16642cd81e3022a037469d8dfb024e2364050863d0a5619246a9806d045a3152002cdb9018600140f18d3a800b03d40278d73012e45dc31d83311baa319405180050ea2376c37e8da0818715e42ba9108813b07f403d409980f607f46154093847e074c46c407b809e01ec1e7820e80f7079c0278d590ace363202ac02f005a343a027c0c3009d00de01b88ce809f013c2ca82010406094412a88ce809f03bc2f485970bc616542cc859b018606240f481f503fe091c096804f01ba34b46318c6718be2fe4016809501ee01640fc863b02d211dc7e68c710496073c0b58c75077213c2027c0c3031207fc123812d03d203bc2f485e30b2a16642cd812701323004027816317f623fc055813f08ee00545fa86a909a6027460d83d5184a13c40498d4307fa3082027c18903fe07a404c8c09009e030c6008247025a03bc2f485970aea15f42f585e30b2a16642bd921102aa37e405d824917f611dc269807b013a309427884a902da0ac460b8c4b0526092c5378a8500aa2ff204ecc090b2e15e42ba85950772043460e407b9812165c2bc857502f2027461283b9082e01ec60e852704b214545984099824e030c0c481ff048e04b40fa81e901de17a42cb85790aea17ac2ca85990b36060c66a8cd902a6092464481b31972447c0aa801f01d2026467a83b919de04362938515002e2fb2074c0a7005a064c2ca83470c76041c7e6810d01d20b14674833704320a3436e821f19b906ce0168127027e30e40d98f7282a717a42f58c5f02a603d40b18c888307030c0c482470bd217ac07b80f90306054c0b18c588307030c0c4824701ee02540fa81e901de16542cc859b204609246468477005a0d1c269863b0c82041c2ea8183015604fc00a8c330d52328c6cf83e51951060e6488095024e17a42f585950b32166c88f8155190a007c050810d03060b141938219051a1b7464a821f8456087a124c5e90bd616642cd81630d9504b62f485eb0bc616642cd8cfb1856094c07c8cb30b16058c096424783fe166c07785e90b2e17ac2f18599048e092467d8c2b04f2049c06e8d2d0b1509e613c84d30f9d091e2ca88cf0b2e03fc3688259106d062606185950b3206241238255982633942f485eb0bc616642cd825501f2058c0d5812d815204b2133c5950b32091e03b88ce8313363407785970af215d40f58001078235fc28a8527118617a42cb85eb0b2a2fb45d780ff048e0b5464e80e51529030e13e80ef0bd215d42f1857b02c2056c0618d890896091c0c4826684fb07a42ca8343043215d42be815d02be0ac213cc5950b3211da134c5e90bd6178c2cd8c2b19f603e407b858b054632ca133c59704d50416378810484ab09e464e425381ee07fc61542478bd2165c2f585e30b32166c06e824681df03bc129816902da0eb4796425381de178c12984cf0651094e07785790aa6)) (q (ReplayFast.packedGroup 6 0x47c445a4045977226a484f8b588073005c068894f008a00e40248b1d14022ee402685b30c2205944588cf10d621b544d4832f07760be4248404d809200e40688a01129e005c58e8bcf200222c2024c0d11402006c01c894f008a005c0248b2104be05dc18190ad0c661b4c0d38efb23e2110a024c039129e005c58f9001116500e601c8a88808b005c01c808f179900e64a7801716422eec01c817f179e2f0c022804905f22f341368d4f02c616e40264049800a05dc13685db065e085c3698efb179a2f2482781b10a6613dc0248b98808b05dc4d8804505f2085c09e89ac808b16e413680450576179c428404d85760aaa022c719135500e60bf8bbb01a228045e785ab173211940a04017802e26ba016c0052005005e00b8039005a186c1888184807300b40688045001227f401c8bcd005a002434e81a700a22f3c2cf8136808b005c01c8bcd00a22f3c07f80d1143a2b644a680d71ef900b65dd8017005a09b4188908702c609bc01c8bcd00a22f3c2d58b98805b00e45e68519002e03fc0288bcf009e45340d3869d1efa02ec0268045078600b2027c04d00722f340288bcf0b562b32026c51908ca011601c8141179900e62158016806f04d43904031817e031449b401d8176031c0958b7e802f005c5e6801d01a200c447480b3141100c60a0801d806200740dd8037025602ec28c8dcb151100de34e81a701a227f47f18a5a806301f40d7401d803a2a12016c5ab172d00760dd80d1143a25346e580bf1165005e068847308ea11b400d81570a32050c00e8017083a10f438087210dfe3bec258904907c10076239847508da14640a180d102ae29d45ca89431146097c2e08175026a33c436b866d0d6a00d4080861f042a10f432584210331005e4aa88b108760462007c28d011d001601b8017000a003c0fd802c801f007400283c1213a17a42cb85eb0bc616542cc8d8d001e01140d5402d800a0f041e5801d006200b46ed4031803a00141e0909d07a2013c2cb85950b32003c022829e805b00146dc8dab1a3207bc34a8d3a802f007400285970b2a00b401b909d07a200c42348039029201342b0804f0b2e165464c8d65002e14445f64039803a013c6ed8d730ac6373a018c037005a00141e883cb0b2a166423b844d006200e4026c01d000a013c6bb8dd11b2236f404f83ff03de483c69f4039800a013c2b08d5903de07ec04e4031803a013c6ed8cb31ae6373c6dc8dab0486100c026809f020a45d2016c3c100090076002802d03f600141e9804f07a200c42cb8595005a15e41e585750782238c007801d1ae500c601b802d00f6166c0028599146e02ac02281ef009e0f441e083cb006236ac6b98d191b9e34ec6598ccf1b7200e404f823f03260d5c1ff8f36806315e4128802d0aea00141e883cb0782238c01b807b0b3616640228595119e165c8168031011211dc796805900a902262bc8251005a15d400283d107960f04471803700f6166c2cb8595006240b42cc804501ba233c044805980b204d433640898bc6015468e407b800a00b40f782510bd215e42ba85eb0bc616542c583d107820f2c47180e917d9016600283cb000a05c402985970af215d42ca83d10782238c0078101029101560168005009e15d42be86071cba04c2021cb85103e280201bc3d3000900b6002802d07a63632016c04f1ab200b42b58d84805b0f44002401d8ad2373a002c00500aa010c2cb85950b32016400e856919ea03e401b401d80b201ec027800500aa48b4021801d0b2a16642cd802d03fa022469a8cf518ee32ac0548cad217e0a4414b80f7119e33cc50040898bd2165c2f585e30b32166c2b58cfb0b1634ec06e8cab022a45f4054822d1966354c78580f70a4636840b68dd4805b016403d800500aa010c00e8569009e16542cc859b1a6a33d463b8d1501ba00b40e68127051a0864098832702d247e4656405980aa00140448059012631da02cc0910086001400e80891a6a08fc03d804f00aa48b42cb85950056003c02c8dcf0c8607f43568d15039a0a3410c832704ad0246002801d011234d403d8055008615e42ca85990a1e02c40498c77012211da049c04f245a16642cd80dd024e05140368c508123165c2ca85990b3600ac049828d0432063469640898ad2010a03dc005008615a46c2406d80521ccc7b94055808600142b48c248087013c0028d6b181e0074690922d0085012e03a89ba8087099c021863d0c9218ec025804f00aa31ac07a8c9902d2357412581f702d635ba02ac04f0b32166c06e812700aa310c014806c80ab16642cd80dd009e44740a280a919c203dc64c4043809e165c2cc859b03aa35841a38f7300b23414621802b18d6356408a902301ba01d41cd401d809e0014021922d003a165c2ca80550112373c048807b068e190c35681e31ad617ac2cc859b012e08ec11a8ef1041604a46cd8c77044a03740a28cf48123001402a8d84811307c46c24055811207c402a804f008600742cb85eb0b2a16642cd80991de20a8404880970252052411d856b009e16646358c991f0e051407b8ce0813302240f8804f003a17ac02a82350122025e2cb8595037626ea048c04f1ae6158c2a88dda8113013c2b48d5880ab013c0f18d5903c6079c2b58d8c8087025c615804f00aa303a00ec091013214f40278005003a0284048850f0bd6) (ReplayFast.packedGroup 6 0x119400c8027000e004446740278006119401384d101a200fc1c4910a807f128c2a080631091001e00284a30032001c691808e800f119401380030c3a001c13581bb0511001e00180d1032a128c1c48007102a43ac01f804704e6442c03240418d463cec20883f507ae11f47768571142e25148cf88a6804f0064237809b004d00e62ff8592804f034400c838908ca233c008910b1381000e00c8027201e0154001401194562a645eb8bab1eba257a001c0410072009c1b9846f071223dc00c84a300060bb400881210246013418984bf1fd1004600c8027201e0e24232801111ee02ec06882128023119423780390c72032400c80110866110402c804504c62a4202cc6e515c501160ba915d120d00462ec84a3003211bc01c800305da19d400883451f8a1764251801908de00e400182ed0cea00441a28027009a14f42a984ba80230e2447b8039004e0dcc00c84a308ca0044727810b011200fc022916f019d011600380471ed239bc0b68e8f044e0b1c7414003800a023c10c861d17ba063c57380028073001423785d90072010641f8026807b06ec2e8873f0d62416c5004027800a0e2447b80bb0192006425184650022109c2ec80d100b2171c0138057007a011c03a814502963da4870819d095205b42a791fb1f020814022806909e601045d58a99068a39a2034c5cf0e7e1ac482d8aeb145a31cc4e9404189e62eac54c80e51ca639ac72c8e4d1caa086c72d403d804e006402c804121c20114177803c808b1534047821903690106002802700b211bc2ec8039808206da013c00508ca006402c85c701a20e2447b85d9102a001c03480272216131415f804510860f3c7f48219050d009e4dc805908ca0e2400c80d111ee081405d84a30a82426c03181a7095200e40134069800a034447b85d9007e0d348858f9a80b30e2402c910b11ee150406884a3099a018a02cc01900ab026c5f3404d884e0e2447b84a307da0f74068804680930e241e783bc808301d4176803d822e0af2019ca1912921094569402789e625f48a589c4803311bc002803d017600cc23284a3009203fc02081ad0e7e1ac4329847301a2009c00c8069008e013400b805515ce212c30e4055817a280445e86bf125e04e4488404d800a03440198389094600f400c80c9008e009c885804908ca03fc020818f017606b43a3863f0e8a188c39e8efb0e7e1ac4239828d08f201547b4861d09523cf45738553045e02f403d8f890b86013402c817d1a720ccc2b18e711d0a17f418740599246242c8e788e4809b411c26e4019800a009c01e80bb01a200cc40a846509460e2402480ff008206b43a286230e7e1ac423982bf21d61044026884300e216fc191805915ce01cc00582e703d20062038c00501a2187457388210179013615f83890946032420880d1006620548758027009200f405d846501fe01040d687450c461cfc35886f7242a02f42548917117e24a2013c04d007a00cc7cd84650712012407f80410066063c01e80bb035a1d1433780d108720afc06483b900e2301c06c825d004e040474d8e1d00fa3a72038c38901a200cc40a84a321d600f40038465009203fc020847301564854266861d1e7a0bdc11080a4809b00cc01e83cf1f360afa01ec0d100662054251838911ee00f41e78c82807b0e2401988f7002e119402480ff008211bc0ca81ad0e8a188c01e841101262f5201ec4a307120d7c2c188f707ea3ca41ea803d0dde0302019c05708de11941c4804901fe01040d6873f0d861ac4239804d094603445008097013202f41038ae30176069c47b835f064200cc2c6859121d601c43e981d706f6069204cc00504da438457380750c3a16fc1b5821c812f16242ed8f2f017602f2020c0d1056e02dc020404d88de11cc04b80170bb2013430e874d1371025e0248465035a1d1431183891372332c386841101922f2c58b40938e1e206c26f40918a7a41fa044c3891d2210e415f8e1b07a20ee401a8de91d2601f60d0837680f7001406885d90b3a011c01f8f6905b20d340b690b080b303441c488f7000e16fc2518055099a02bc8cd8323236d01561c488f701a2011c2668f68809f1d3403a804506910136213854480930e24024910b08e62f9a024c473138100f615d81fb21360e242518be7009200f447b832107a2320a01ec0d103de07fc01e804d008a052c222823120510136002803d0176034484d85bf0bae014c0d687450cde1cfc3588019053603f4071804d049a0d32026cfbd16760c8c90d40498aa601242e482b701fe0f041e9846f0c3a07bc33a8dbb1b5a346c69e86951bb9012615b8053035a1d14337846f008a0f4406489e7009223dc19083e8809302ec0a588bd020101161e882be8073069c0dc810280633dd4469401d8b720d7200bcbc3135e005c2f68b5a80370ba40c39010802f22dc00e846f008a146400b90a11689005e4a785190062005c00e8045003605cc8508039200229ac1c581ad0d521cfc0349050808b007423a8bcc802f005c5904039a1422dea00ec0171642006c00e80d111d200e44f08045143a05dc17f8217143e0eec4bb401d807201144a7801b02ee012400e8adf210616ac56184651599007617f86c518f201340278865136200745ae404f83762f32026c017178a06b4047404982ee2b7413082ff0452249431981a71166))) (q (q (ReplayFast.packedGroup 6 0x48341d880270c7616d476f810706ba043c56d86bc80a7009406880451bde3a5407c82b500a6391c0b18473134202a406e85e50bce447a030c0451bde023404a8e2b1d2a05740a2869e80af009423a847300ae002406880451bde063c06e8e9501f2391a02bc025008a150c1ea80d11bde015c73182a31c8e03e40ae8e9480af049c0228def01c603dc34f8e95028a38ac046806c808b0094068805700c2398c0228e47009a0f2c23983c102223b4451b8ed70156009473e8357024e150c771850708ea01a428785110aaa3b92034c0030e5a1cac7e58fc123fe0ea40234061804a11b4012800901a201a472380e300ae3a54028854308ea0f2c1e085071dc6018c7688ed702fa05ec5878b19018a27e490b8537049e0182034c025015211cc51b4057804a015c11b815d02be0a9c0ed81f303d615540438ee280af009423a8025001208dc0c7815d024e056c0b0815f1cc639f47708ec908da0f2c1e08ed11dae0d5c227840b07420a3c37482c52355014e012805301f20ad4723846d23d9003602b8a7101a22804032800d03162272032c4750049015e012847500122c3c5c2817700ae002401282bb01a203740c78e3b105218444d04057801200945878b8502ee0aec068800d08a2015c00480dd031e199c71d4057804a00245c28b0f02ee0aec068805701ba063c4078e3a80af00245878b8502ee003401282e7057616e4034885e801b00240128b0f00ae01345ba8a690a7e03442dc8847057604f42838a07170a2ebc5bc8177042e08a417c8ac104da3e9c4cd8b43055600340974057913a00240128b0f009a0344503900119e22de435885b300ad0166235802480af184423a887f1709015615d802480130094160802501a20164004807708da3ea42c0806b00ca015c879805480cb01ac0048065106901ae03f802480cb00942368065114e0094236814d1061019603288d1004a3ea42c0846d00de019402c80d100a21864035882305d6223417c90f3156220da035c02500d63ea42c0805100b203442a38fff060a1d4c1ba870121ce34b47bd406b80a201ec441806b113101ee012805100b201fc46b802500a2034402c854300ca03740378519017e39242aa85591c9501de2158024807f151c01f40758b4e16a45d740738a86009202cc0250a860162038c53f00490166012805905de01fc62484a7133101ae1c5806a80df3434012406b804a441c29f907c80d30be462d406583020092031c08314010166012857f1a2d015e4d98979130a23747ae89a480ab25fc4b88997132a3d7446a405188e60092027c04b22ca2302025c4b5009501362368024809712b445240498a760092023c5251dc100fe2d48c611ef500c601a803905d200c400d80170b1a0dbc14081c500d500c601c8035007d002623a803108ea0022022ce6301e63a52020c4b10606074200bc44b002d00fe2048016807b045c00b4039823a005a01ac49b002d00ce2538222804f00d405c400584e20012001c0030a610026001802700122f9a018c0031381009600180251382427c5b7402780062dba012c00317cd006e08d80168007006c03b80030346266200dc01b00ed008e7b480168037000c5b240198bda2d32002c005016900460028f08801f00146a34007800a2b9a001c473003211940018017000e006c237801101a2003c80781bb040a172c39f86b1032a02ec05e806f140236fc6e28a34801f034400c80110036001c232802500a2008c00780e113a5009600c846508de0044484801b0006034400b8389094609ac2e7873f0d621c4c020401181a200448078bed08ca00641028003002e006c23788cf140200944ab8a91174633c4211819b0d5d009600884650006005c003801b119e280400c84a3006612ac01283d723ce10441e7804909ae21240d38fab0e41009606d86ab02ea241a008c465003211bc467801b0021008e0078909147637144e9401b88de015c251838900360d7c20d80c9000e000c00b801908ca008c01280511212173c39f873d0e8a1c4c35c8623004e071c58b8acf139e29e2013cae3164e2e7c8298a8c804b128c00d802505ea26ea012c04b02b1008e251838900360d7c20d80c9003211940038003002e1344135802705de056403a89bb00621cfc39e87450e261c243118023173e2a346d88bd8804711fc86984d88037001c001801908ca0094268805704d6009c00d80d501760e24003801908ca008c0a88389003626ec011c023094601d40d48fe8804f0c9401c402580ae006404d80030712006c01181331375006e1c480030032128c00d82bf079e37dc02a83890006006c25182bf079e37dc23289b904d6000c23284d1000e013c30e8259044e0e4200dc00701a6033401280d50a16006413b80bb0712000c2328045004e006c19280cb09fa3d0419d803d0421009e002800308ca01d40a58045028a04fc00c83890102009c2ee803f0b26032c4dc40458032026c132403f81aa01d405d801908ca001c2e3900f007a403c4dd4039843221bc76540278cea175c268816e8037035400380cd00ea142c0a5801904ee000c251846500361344192802723a600e402b826a80730d246c581ff1ae9009e002801908ca17742c9883f0b8d006e00285d7007217ba003c007004e001c25183890006006415f83cf1bee006c21a402780ea4382003c46f01a2) (ReplayFast.packedGroup 6 0x3b1a001c58d0012022415683db098e058c0014001878a0002005c01f17422ed40288075175e01ec004808901a201c400e85e50bce008450085470016025c033886b10be0be46c185670155002e2a380090112085c2fc82f9001621aa010c00900ea2ebc03d808902fa00a40108547042e17e417c800b158100a603a8baf00f603442a3871f0bf2277c2a68e9900be058401890e0804301ec0be800900e2031409a866d0daa03ec1978b5701c60be48c98c46803f2ea40108051003e034425481610aaa00fc4648bd900522e2c01b8a2c807f002414680d1007e3ffc2a387531d321c040528025029e2262012cd5f004900860108be909622f5201fcb851176018c01f402180e6007c0108ed91dce14442a68ee880430efc1dc8ee700031594000401f81a22ebc5138bd300a62f9446184b700a22e2200dc09f0385002600f801b001201340ae91ed004231a45b24021801201340b480f10036047c04e805100ca007c068806a803f10bc00dc07313722664004804d01e2008400f808f201e077c1d88555013500260048085037220e40048051003602140dc80d1034e280427f899e813702b44df408580123f9403890b308520ef200dc0bd010a002400d8fe5034e03448078a01048a298a042c01b001201c404783bb1385006e00d804d175d006e0048071011e0194068801b009a286c5d28051115e2de4034c1350daa012e3908039a1f215a45e5401b809a0194028851900362e144528a77026a1d4c6ec401b80a2006c449803914d1006e28c800900ca29f403883030136021410b84a90096025c00d8c0680730e1c181856903790026026806500a203042f880d10186031c05c807b00ee0394034915d21e212c421d92170012399403682f90a4a00e205cc0c701a2019402880b914022e144508b9e81730304063805100822dd402080b8818f0144060806501a229bc0228a8d14f212dc4e940c380ca030442e807301a228044538057117612c404d40c181a22804039808f119201cc047804d175a01cc0478a9b00a222845c540bd809a01ea05dc073011d02e60688085142d026e12f83032252364c0e5829880d7037402f806b013634b404f8e3c806f00dc7b740b7950229a44e68859010e023424e40b5905201e418180a1140102ce2a38bda804b05f403b401d803a0092058c1dd004902be89f80248013002415440ab828e0092054c5870049029e3a08024814b00241b040a38012263a050c0090381027e004825c813b2134012409b801221ba04cc0090515025e004881a812b455c012409380122ce2047c5070049023630880248117185c01240898b720092043c5b30049020e00488f881030024599407f8012294203ec009148901ee0048b1880ef0024587406f80122bf2036c00911c901ae004832480d3002459340618012096a02fc009031d016e004887080af002443d405380122cc2027c00910a5011e00489c8808b0024527403d801225ba017c009149900ae0048a548053002459b402780122cfa011c0091461006684f888e802f00645c540138026003600688fa802b29bc009ca570bda2602002c00d1031000e0b680168003009400480d108da150c23a85070052000c02f800102ba063c0ad816102be006c01a802301be005c2c8869b21de004a000c025000611d423685430a0e00a401380011dc2001423983c1005e3b5c00d8c07114e058c2278e628027009400485430a0e009c18085c4800b00940008ee108ea11b42a1850700520344011802f003600d488f80170bce160c1ae4001804a0024001847508da150c2838029004e3b8c0b68ec902ce05ac73e8e63014e001418082c5022619dc19f800103d6159c7604005804a002423a8e9502d6059c0b680031b0e03442dc8473134209ec8c985e50bce0f34002911f04b9000e012847508da150c283802901a211cc00189a10bca179c0098ee1005e006c00a803d223d0056012801308ea11b42a18507005211cc770802f0036000c1468def004e057473180151c8e00ac1cf89a700b5005601284730a8611b4068871d204600541b640138026058474a4013804a01142a1850708da000c14684731bde3b8c01380d1012a42f431d8fc118ca011c38e902302d615541d88e631dca3b5c0738013190d011e01289a10bce17941468e471296022c7314045804a002423a846d0a86141c23980d1004e2804771818f01ba3a5472381e50466209c40f85590a6d000e012800908ea11b42a18507005211cc06880271402000c0b68ec9060200e40c780dd1d2a391c41380790606070201cc03505d200e40b08274800700942a1800307aa3b5c23a846d0a0e00a42398def004e0344770802f003600540788e471cc600ac227851b00b500be012800901a2009c50085430a0e11d4236818f01ba3a5472381e50466209c258881e8007009400480271bde11d423685430a0e00a41da8ed1005e016c31d8107000605ac0b68e631d920c040b382c51cfa029c0894003804a11b42a180271bde0ed4768802f00b6190c2ef8ee3008a0c342878002808b009477080271bde11d423685430a0e00a41da8ed1005e016c31d864f1dbe0d6420383d88053009c0278046804f002401280d1008a37bc236854308ea015c029818f02c2049c0308ee102ba398c34f813b028a39f47158473076a029c01490231da2)) (q (ReplayFast.packedGroup 5 0x1b5431186af1df6357c026800300ca00e41be8ba480070144043808d00ca013400180050a3200240058f590d6a1ac430f887f170a357c5d0400b80a2097c03d80771abe10740054009800201fc0328001151e0144000808d010e127453840058a32014400180d100020314002801500f100160288003018a01dc03280d100c60234043887f0d62422c0d380bf11d601440d38b8b002e426c4c940038006001402680d114020004004805120cd00261d7841d200a2154415909f10b9000e00680030bae023401a882d0d6e222a001c05101a2002450080030002004403b804f001a0284104401180a203440048a01000601940008011170a216c1048043014e20d2008c05101a20024001800100ca004400680dd00be204c03c817713ee3902008c05100220014053882e800b0144002401180a203445008209001a004484f8d2c80230144407400d814e20e2004c00300020234026806501a2021c004801b02fa00340758011093a007484f8a16803b03444ba401180a22dda006c05102fa000406885f1016e448439087010022003405389808023000406885d7011a021c24e8d0312da0044470401b80a22e14500806304122a3a004c05100ca0004068807b00ee108c0048a01005e428c12f800b81621bfa004c051084601dc00080d10956002402390a319a61c04011872101523e24041400980a212ac03b8f451ac6337c385806d007600f2001c04d0006016c03d80d114020144211807721461bfc384800100ca01f47a2806e80070144032800101a2000c5c28a010012018c1048a5c80130194444400380060134004888500a203440268001000600245008423110621542d8825f105a442c7eb837502490026028800101a205f400491210e421c8c38086571e8a002c4b682e51395002e028800102fa448439186571e8a0234043849d0025002602880d1011a021c4fd849d1685000e026806517aa01445c580d1011a021c00184ab00f6229c24e8a1680070344500805117160004001807b00ae358c022400380a22e2c0468087093a222a000c05501760194000800903b6012400181970de5000e004800103b60124001820d24760124004816901da018478a83ab1085000e00080030012014402483c1003a17942f3871d03b602444a591ba8007000400481bf00a2034406e805f0035000602680510002002c0688003003e280401084b1096e08e478e85690a6d008603b809306a5007e0048051113a0a340a788ca80072344000800b01a228040288b93004e357c38087210e0e18fc01c400197be002c00f800900e200742f2854d016602ac7038001077a141400181e10ace) (ReplayFast.packedGroup 4 0x3980011072000c000801880072314000c0d1000201440028a01018a000c5c980510012280400280c500ee01940318f6102fa1b4c10b8efb209e01340038baf0776266a004c051140200140628077000602d404c8303015e014406280770016018a003c05100ee29bc0208b74800b03445008007000a000403f4007800a00340038001151d001e00380050002261a003c08b0012001c008800f006617b45754011800e00440098cd3015e2af2009c04d16ad001e045804d001200140038013005a000452c4013800228d414a88fc800f004400280010116334c531849f213e001c51d4011800a00040288a70801b0014005c0510002002c36a813514e1002e02880010016004c537400b826a012a004c051000a000c00580590012000453980691525002e02880050006002c0008a72801700240018005001600340008a670116334c4c4802d14850036002800300022a02005c1350e421b5401c8bde80130014001800100550016028800500ee097c84c83750146442c04040059eb21ac436a86af1df60df40288003000a00247ac86b10daa1ad43118b7900b200e45c2400980a23d6435a861f0cde1abc35c80e520a630a44e880fb01fa2b2c4a0802500ba0ba404a8b84800b3d6435a861f0d62))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29722 : (runProg 6 (evenMask 217) (s29722,get4 s29722 0) p29722).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h76 h79 h84 h100 h108 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s29722 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4671,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1014 84),(R (R (R Z5369 u38 38) u53 53) u117 117),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u7 Z1986 7),Z5970,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3245,(R Z6891 u28 28),Z3245,Z3245⟩⟩,⟨⟨(R u7 Z305 7),(R Z4837 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1322,Z5480,Z1322,Z1322⟩,⟨(R (R Z2319 u46 46) u61 61),Z6166,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3454,(R Z7413 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4960 u50 50),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1558,(R Z5603 u38 38),Z1558,Z1558⟩,⟨(R Z2556 u117 117),Z6352,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3708⟩,⟨⟨(R Z780 u15 15),(R Z5212 u22 22),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u100 Z1741 100),Z5767,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 Z2955 121),(R Z6544 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4095⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4745 u50 50) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5396,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u57 Z2091 57),Z6006,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3318,Z6973,Z3318,Z3318⟩⟩,⟨⟨Z387,(R Z4867 u76 76),Z387,Z387⟩,⟨Z1375,(R (R Z5505 u53 53) u117 117),Z1375,Z1375⟩,⟨(R u126 Z2390 126),Z6200,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3521,Z7482,Z3521,Z3521⟩⟩,⟨⟨(R u79 Z641 79),Z4981,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u79 Z1595 79),(R (R Z5628 u53 53) u117 117),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2660,Z6406,Z2660,Z2660⟩,Z3759⟩,⟨⟨(R u65 Z854 65),(R Z5277 u22 22),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1787 u36 36),(R (R Z5798 u53 53) u117 117),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u57 Z3020 57),Z6594,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4275⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4789 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1137 7),Z5429,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6056,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3355,Z7080,Z3355,Z3355⟩⟩,⟨⟨Z453,(R Z4888 u76 76),Z453,Z453⟩,⟨(R u84 Z1438 84),Z5542,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2428,Z6248,Z2428,Z2428⟩,⟨Z3589,(R Z7692 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z686,Z5020,Z686,Z686⟩,⟨Z1646,Z5652,Z1646,Z1646⟩,⟨(R u100 (R u84 Z2708 84) 100),Z6448,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩,Z3860⟩,⟨⟨Z907,(R (R (R Z5308 u22 22) u53 53) u117 117),Z907,Z907⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5823 u50 50),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u121 Z3058 121),Z6654,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4399 u50 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4812 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1242 57),(R Z5459 u38 38),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2241,Z6112,Z2241,Z2241⟩,⟨Z3422,(R Z7250 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R Z492 u76 76),Z4937,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1499,Z5565,Z1499,Z1499⟩,⟨(R u108 Z2485 108),Z6306,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3633,(R Z7760 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z5046 u50 50),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u65 Z1689 65),(R Z5736 u38 38),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u56 Z2885 56),Z6502,(R u56 Z2885 56),(R u56 Z2885 56)⟩,(R Z3999 u76 76)⟩,⟨⟨(R u84 Z997 84),Z5332,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1902,Z5852,Z1902,Z1902⟩,⟨(R u126 Z3199 126),(R Z6738 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4551 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4695 u53 53) u117 117),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z1018 84),Z5374,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u7 Z1993 7),Z5978,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3258,Z6896,Z3258,Z3258⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4852 u38 38) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1339,(R (R Z5484 u53 53) u117 117),Z1339,Z1339⟩,⟨Z2334,Z6174,Z2334,Z2334⟩,⟨Z3470,Z7439,Z3470,Z3470⟩⟩,⟨⟨Z609,Z4965,Z609,Z609⟩,⟨Z1566,Z5609,Z1566,Z1566⟩,⟨Z2610,(R Z6362 u28 28),Z2610,Z2610⟩,Z3716⟩,⟨⟨(R u79 Z788 79),(R Z5221 u22 22),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u100 Z1749 100),(R Z5774 u50 50),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u121 Z2959 121),(R Z6558 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4191 u22 22)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4768 u22 22) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1103,(R (R (R Z5404 u50 50) u53 53) u117 117),Z1103,Z1103⟩,⟨(R u121 Z2117 121),Z6020,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3322,(R Z6992 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z415 65),(R Z4871 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1389,Z5512,Z1389,Z1389⟩,⟨Z2401,Z6210,Z2401,Z2401⟩,⟨Z3547,(R Z7568 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z653,(R (R Z4987 u53 53) u117 117),Z653,Z653⟩,⟨Z1614,Z5633,Z1614,Z1614⟩,⟨Z2664,Z6416,Z2664,Z2664⟩,Z3764⟩,⟨⟨(R u84 Z891 84),(R Z5285 u22 22),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1791,(R (R (R Z5803 u50 50) u53 53) u117 117),Z1791,Z1791⟩,⟨(R u57 Z3030 57),Z6620,(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4311⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4794 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1145 7),Z5434,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z2177 108),Z6068,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3373,(R Z7135 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z461,(R (R Z4893 u50 50) u76 76),Z461,Z461⟩,⟨(R (R Z1469 u30 30) u61 61),Z5549,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u79 Z2437 79),Z6264,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3596,(R Z7736 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z693,Z5027,Z693,Z693⟩,⟨Z1653,(R (R Z5711 u38 38) u50 50),Z1653,Z1653⟩,⟨(R u56 Z2832 56),Z6464,(R u56 Z2832 56),(R u56 Z2832 56)⟩,Z3866⟩,⟨⟨Z915,Z5314,Z915,Z915⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z5828 u53 53) u117 117),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z3071,Z6668,Z3071,Z3071⟩,Z4419⟩⟩,⟨⟨⟨Z247,(R (R Z4820 u50 50) u76 76),Z247,Z247⟩,⟨(R u121 Z1270 121),Z5464,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6120,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3428,(R Z7256 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R Z515 u15 15),Z4944,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u126 Z1536 126),(R Z5572 u50 50),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u108 Z2497 108),Z6314,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3644,(R Z7767 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R (R Z5053 u53 53) u117 117),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u65 Z1698 65),(R (R Z5742 u38 38) u50 50),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 (R u54 Z2894 54) 56),Z6512,(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩,(R Z4019 u76 76)⟩,⟨⟨(R u84 Z1001 84),Z5338,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z5859 u50 50) u53 53) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u126 Z3205 126),(R Z6783 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4583⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4735 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1022 84),(R (R Z5378 u53 53) u117 117),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z2030,Z5988,Z2030,Z2030⟩,⟨(R u126 Z3291 126),Z6911,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4857 u38 38) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1355,Z5492,Z1355,Z1355⟩,⟨Z2345,Z6182,Z2345,Z2345⟩,⟨Z3498,(R Z7445 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R Z623 u15 15),Z4970,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1580,Z5615,Z1580,Z1580⟩,⟨Z2619,Z6376,Z2619,Z2619⟩,Z3733⟩,⟨⟨Z811,(R Z5245 u22 22),Z811,Z811⟩,⟨(R u100 Z1754 100),(R (R Z5779 u53 53) u117 117),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2963 121),(R Z6566 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4215 u22 22)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4775 u22 22) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1114,Z5418,Z1114,Z1114⟩,⟨(R u121 Z2125 121),Z6032,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3328,Z7016,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z424 65),(R Z4876 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1393,(R (R Z5517 u53 53) u117 117),Z1393,Z1393⟩,⟨Z2407,Z6224,Z2407,Z2407⟩,⟨Z3564,(R Z7590 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R Z674 u46 46),(R (R Z5006 u38 38) u50 50),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5638 u50 50),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R (R Z2690 u20 20) u36 36) u50 50),Z6424,(R (R (R Z2690 u20 20) u36 36) u50 50),(R (R (R Z2690 u20 20) u36 36) u50 50)⟩,Z3823⟩,⟨⟨Z897,(R Z5290 u22 22),Z897,Z897⟩,⟨(R (R Z1817 u67 67) u103 103),Z5809,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u57 Z3034 57),Z6632,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4339⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4799 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1182,(R (R Z5439 u53 53) u117 117),Z1182,Z1182⟩,⟨(R Z2210 u44 44),Z6082,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3380,Z7193,Z3380,Z3380⟩⟩,⟨⟨Z483,(R (R (R Z4900 u53 53) u76 76) u117 117),Z483,Z483⟩,⟨Z1479,(R (R Z5555 u53 53) u117 117),Z1479,Z1479⟩,⟨(R Z2448 u103 103),Z6288,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3613,(R Z7743 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z700,Z5035,Z700,Z700⟩,⟨Z1657,(R Z5716 u38 38),Z1657,Z1657⟩,⟨(R (R (R (R Z2874 u87 87) u103 103) u117 117) u120 120),Z6484,(R (R (R (R Z2874 u87 87) u103 103) u117 117) u120 120),(R (R (R (R Z2874 u87 87) u103 103) u117 117) u120 120)⟩,Z3881⟩,⟨⟨(R Z941 u20 20),Z5320,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z5837,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6686,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,Z4439⟩⟩,⟨⟨⟨Z291,(R (R Z4827 u38 38) u76 76),Z291,Z291⟩,⟨(R u121 Z1277 121),(R (R Z5469 u53 53) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2280 108),Z6134,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3439,Z7306,Z3439,Z3439⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z4948 u53 53) u117 117),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u126 Z1544 126),(R (R Z5577 u53 53) u117 117),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2504,Z6324,Z2504,Z2504⟩,Z3651⟩,⟨⟨Z758,(R (R Z5197 u22 22) u38 38),Z758,Z758⟩,⟨(R u65 Z1704 65),(R Z5752 u38 38),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2947 57),Z6524,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4059⟩,⟨⟨(R u84 Z1005 84),Z5344,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1959,Z5868,Z1959,Z1959⟩,⟨Z3211,(R Z6845 u28 28),Z3211,Z3211⟩,(R (R Z4607 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4741 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1047 u22 22) u53 53),Z5388,(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5996,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u126 Z3303 126),Z6931,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4862 u50 50) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1363 u28 28),(R Z5497 u50 50),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2382 126),Z6190,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3505,(R Z7452 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z631,(R (R Z4975 u53 53) u117 117),Z631,Z631⟩,⟨Z1586,(R (R Z5621 u53 53) u117 117),Z1586,Z1586⟩,⟨Z2632,Z6394,Z2632,Z2632⟩,Z3754⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1758,(R (R Z5792 u53 53) u117 117),Z1758,Z1758⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6580,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4247 u22 22)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R Z4780 u22 22) u53 53) u76 76) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1127 u118 118),Z5424,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2136,Z6042,Z2136,Z2136⟩,⟨Z3341,Z7053,Z3341,Z3341⟩⟩,⟨⟨Z436,(R Z4882 u76 76),Z436,Z436⟩,⟨Z1427,(R Z5534 u38 38),Z1427,Z1427⟩,⟨Z2418,Z6234,Z2418,Z2418⟩,⟨Z3572,(R Z7595 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5014,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1638,(R (R Z5643 u53 53) u117 117),Z1638,Z1638⟩,⟨(R u100 Z2700 100),Z6440,(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3840⟩,⟨⟨(R u84 Z903 84),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z5817 u50 50),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u121 Z3048 121),Z6646,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4379 u38 38)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4804 u76 76),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1219 84),(R Z5455 u38 38),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2220 108),Z6102,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3386,Z7237,Z3386,Z3386⟩⟩,⟨⟨(R Z487 u76 76),(R Z4928 u22 22),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1495,(R Z5560 u50 50),Z1495,Z1495⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6298,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3618,(R Z7751 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z704,Z5041,Z704,Z704⟩,⟨(R u1 Z1666 1),(R Z5725 u38 38),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u56 (R u54 Z2879 54) 56),(R Z6494 u28 28),(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩,Z3886⟩,⟨⟨(R u84 Z947 84),Z5327,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1893 u38 38),(R Z5842 u50 50),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6708,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4467⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z4831 u76 76),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1288,(R Z5475 u50 50),Z1288,Z1288⟩,⟨Z2295,Z6152,Z2295,Z2295⟩,⟨Z3446,Z7338,Z3446,Z3446⟩⟩,⟨⟨Z557,Z4953,Z557,Z557⟩,⟨Z1553,Z5586,Z1553,Z1553⟩,⟨(R u121 Z2541 121),Z6340,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3690⟩,⟨⟨Z775,(R (R Z5202 u22 22) u50 50),Z775,Z775⟩,⟨(R (R (R Z1735 u36 36) u38 38) u50 50),Z5760,(R (R (R Z1735 u36 36) u38 38) u50 50),(R (R (R Z1735 u36 36) u38 38) u50 50)⟩,⟨(R u121 Z2951 121),Z6532,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4079 u38 38)⟩,⟨⟨(R u84 Z1009 84),Z5351,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1975 u118 118),Z5958,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6886,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R (R Z4635 u53 53) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4679 u50 50) u53 53) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1015 84),(R Z5371 u38 38),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u7 Z1987 7),Z5972,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3246,Z6892,Z3246,Z3246⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4849 u38 38) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1328,Z5481,Z1328,Z1328⟩,⟨(R (R Z2320 u46 46) u61 61),Z6168,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3456,(R Z7424 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z599,Z4961,Z599,Z599⟩,⟨Z1560,(R (R (R Z5604 u38 38) u53 53) u117 117),Z1560,Z1560⟩,⟨Z2590,Z6356,Z2590,Z2590⟩,Z3710⟩,⟨⟨(R Z782 u15 15),(R Z5214 u22 22),(R Z782 u15 15),(R Z782 u15 15)⟩,⟨Z1743,(R Z5768 u50 50),Z1743,Z1743⟩,⟨(R u121 Z2956 121),(R Z6548 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4107 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4746 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R Z5397 u50 50),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R u57 Z2095 57),Z6008,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3319,Z6976,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z389 1),(R Z4868 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1379,Z5508,Z1379,Z1379⟩,⟨(R u126 Z2391 126),Z6202,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3524,Z7488,Z3524,Z3524⟩⟩,⟨⟨Z644,Z4982,Z644,Z644⟩,⟨(R u79 Z1598 79),Z5630,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2661,Z6408,Z2661,Z2661⟩,Z3760⟩,⟨⟨(R u65 Z856 65),(R Z5278 u22 22),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1788 u36 36),Z5800,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u57 Z3021 57),Z6596,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4279⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4791 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1139 7),Z5430,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6058,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3357,(R Z7097 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z454,(R (R Z4889 u50 50) u76 76),Z454,Z454⟩,⟨(R Z1443 u76 76),Z5543,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2430,Z6252,Z2430,Z2430⟩,⟨Z3591,(R Z7694 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z687,Z5021,Z687,Z687⟩,⟨Z1649,(R Z5708 u38 38),Z1649,Z1649⟩,⟨(R u100 (R u84 Z2712 84) 100),Z6452,(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩,Z3861⟩,⟨⟨Z908,(R (R (R Z5309 u22 22) u53 53) u117 117),Z908,Z908⟩,⟨(R u100 Z1854 100),(R (R (R Z5824 u50 50) u53 53) u117 117),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u121 Z3059 121),Z6656,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4405 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4813 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z5460 u38 38) u53 53) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2269 108),Z6114,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3424,(R Z7252 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z493,Z4938,Z493,Z493⟩,⟨(R u126 Z1530 126),(R (R Z5568 u53 53) u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2489,Z6308,Z2489,Z2489⟩,⟨Z3635,(R Z7761 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R (R Z5047 u53 53) u117 117),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u65 Z1692 65),(R (R Z5738 u38 38) u50 50),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 Z2888 56),Z6504,(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R (R Z4007 u38 38) u76 76)⟩,⟨⟨(R u84 Z998 84),Z5333,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1919 u69 69) u103 103),(R (R (R Z5853 u50 50) u53 53) u117 117),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u126 Z3200 126),(R Z6754 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩,Z4555⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4715 u53 53) u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1019 84),Z5375,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u7 Z1995 7),Z5980,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3259,Z6898,Z3259,Z3259⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R (R (R Z4853 u38 38) u50 50) u76 76),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1340,Z5487,Z1340,Z1340⟩,⟨Z2336,Z6176,Z2336,Z2336⟩,⟨Z3471,Z7442,Z3471,Z3471⟩⟩,⟨⟨Z618,Z4966,Z618,Z618⟩,⟨(R Z1574 u15 15),Z5610,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R Z2611 u118 118),(R Z6364 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3718⟩,⟨⟨(R u79 Z794 79),(R Z5227 u22 22),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u100 Z1750 100),(R (R (R Z5775 u50 50) u53 53) u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 Z2960 121),(R Z6560 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4195 u22 22)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4769 u22 22) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1105,(R Z5406 u50 50),Z1105,Z1105⟩,⟨(R u121 Z2119 121),Z6022,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3325,(R Z6996 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4872 u53 53) u76 76) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1390,Z5513,Z1390,Z1390⟩,⟨Z2402,Z6212,Z2402,Z2402⟩,⟨Z3548,(R Z7578 u28 28),Z3548,Z3548⟩⟩,⟨⟨Z654,Z4989,Z654,Z654⟩,⟨(R (R Z1627 u28 28) u30 30),(R (R Z5634 u53 53) u117 117),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨Z2665,Z6418,Z2665,Z2665⟩,Z3793⟩,⟨⟨(R u84 Z892 84),(R (R Z5286 u22 22) u50 50),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u100 Z1794 100),(R Z5805 u50 50),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u57 Z3031 57),Z6622,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4327 u38 38)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4795 u53 53) u76 76) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1146 7),Z5435,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2187,Z6072,Z2187,Z2187⟩,⟨Z3375,(R Z7136 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z472,(R (R (R Z4894 u53 53) u76 76) u117 117),Z472,Z472⟩,⟨(R (R Z1470 u30 30) u61 61),Z5550,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2439,Z6272,Z2439,Z2439⟩,⟨Z3608,(R Z7738 u28 28),Z3608,Z3608⟩⟩,⟨⟨Z695,Z5029,Z695,Z695⟩,⟨Z1654,(R Z5712 u38 38),Z1654,Z1654⟩,⟨(R u56 Z2833 56),Z6468,(R u56 Z2833 56),(R u56 Z2833 56)⟩,Z3868⟩,⟨⟨Z917,Z5317,Z917,Z917⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5831,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6672,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,Z4431⟩⟩,⟨⟨⟨(R Z268 u22 22),(R (R (R Z4822 u53 53) u76 76) u117 117),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u121 Z1271 121),Z5465,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2274 108),Z6126,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3430,Z7264,Z3430,Z3430⟩⟩,⟨⟨(R Z519 u15 15),Z4945,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u126 Z1539 126),(R (R (R Z5573 u50 50) u53 53) u117 117),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u108 Z2498 108),Z6316,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3645,(R Z7768 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5056,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u65 Z1700 65),(R (R (R Z5743 u38 38) u53 53) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 Z2897 56),Z6514,(R u56 Z2897 56),(R u56 Z2897 56)⟩,(R Z4023 u76 76)⟩,⟨⟨(R u84 Z1002 84),Z5339,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1951,(R Z5862 u50 50),Z1951,Z1951⟩,⟨(R u126 Z3206 126),Z6784,(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4587⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4736 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1023,Z5380,Z1023,Z1023⟩,⟨(R u56 Z2038 56),(R Z5990 u28 28),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u126 Z3293 126),Z6920,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4859 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1358,Z5493,Z1358,Z1358⟩,⟨Z2346,Z6184,Z2346,Z2346⟩,⟨Z3500,(R Z7446 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R Z625 u15 15),Z4971,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u79 Z1582 79),Z5616,(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨Z2620,Z6380,Z2620,Z2620⟩,Z3735⟩,⟨⟨(R u1 Z814 1),(R (R Z5258 u22 22) u38 38),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1755,(R (R Z5785 u53 53) u117 117),Z1755,Z1755⟩,⟨(R u121 Z2964 121),(R Z6568 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4219 u22 22)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4776 u22 22) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1116,Z5421,Z1116,Z1116⟩,⟨(R u121 Z2126 121),Z6034,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3333,Z7024,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4877 u50 50) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1421,Z5519,Z1421,Z1421⟩,⟨Z2412,Z6226,Z2412,Z2412⟩,⟨Z3566,(R Z7591 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5010 u38 38),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5639 u50 50) u53 53) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2694,Z6428,Z2694,Z2694⟩,Z3833⟩,⟨⟨Z899,(R (R Z5292 u22 22) u50 50),Z899,Z899⟩,⟨(R u100 Z1845 100),Z5810,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u121 Z3045 121),Z6634,(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4343⟩⟩,⟨⟨⟨Z141,(R Z4800 u76 76),Z141,Z141⟩,⟨(R u56 Z1191 56),Z5441,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2212 u44 44),Z6092,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3382,Z7201,Z3382,Z3382⟩⟩,⟨⟨Z484,(R Z4921 u22 22),Z484,Z484⟩,⟨Z1485,Z5557,Z1485,Z1485⟩,⟨Z2454,Z6292,Z2454,Z2454⟩,⟨Z3614,(R Z7745 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z701,(R Z5036 u50 50),Z701,Z701⟩,⟨Z1658,(R Z5717 u38 38),Z1658,Z1658⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u120 120),Z6486,(R (R (R (R Z2875 u87 87) u103 103) u117 117) u120 120),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u120 120)⟩,Z3882⟩,⟨⟨(R Z942 u20 20),(R Z5321 u50 50),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5838 u50 50),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u108 Z3114 108),Z6688,(R u108 Z3114 108),(R u108 Z3114 108)⟩,Z4441⟩⟩,⟨⟨⟨Z292,(R Z4828 u76 76),Z292,Z292⟩,⟨(R u121 Z1279 121),Z5472,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z6136,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z3441,(R Z7322 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z547,Z4950,Z547,Z547⟩,⟨(R u126 Z1545 126),Z5579,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2507,Z6328,Z2507,Z2507⟩,Z3661⟩,⟨⟨Z770,(R Z5198 u22 22),Z770,Z770⟩,⟨Z1706,Z5753,Z1706,Z1706⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6526,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4063⟩,⟨⟨(R u84 Z1006 84),Z5345,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1963,(R (R Z5871 u53 53) u117 117),Z1963,Z1963⟩,⟨Z3229,(R Z6846 u28 28),Z3229,Z3229⟩,Z4615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4742 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1049 u53 53),Z5389,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2083,Z5998,Z2083,Z2083⟩,⟨(R u126 Z3306 126),(R Z6936 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4863 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1364 u28 28),(R Z5498 u50 50),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2384 126),Z6192,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3506,Z7466,Z3506,Z3506⟩⟩,⟨⟨Z632,Z4977,Z632,Z632⟩,⟨(R u79 Z1589 79),Z5624,(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨Z2645,Z6396,Z2645,Z2645⟩,Z3756⟩,⟨⟨(R u65 Z845 65),(R Z5268 u22 22),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1763,Z5794,Z1763,Z1763⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6582,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4251 u22 22)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4784 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1128 u118 118),(R Z5425 u50 50),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6044,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3351,(R Z7072 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z440,(R (R Z4883 u50 50) u76 76),Z440,Z440⟩,⟨(R u84 Z1429 84),(R Z5535 u38 38),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2423 u15 15),Z6236,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3574,(R Z7596 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z679,(R Z5015 u50 50),Z679,Z679⟩,⟨Z1639,Z5645,Z1639,Z1639⟩,⟨(R u84 Z2701 84),Z6442,(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3854⟩,⟨⟨(R u84 Z904 84),(R (R Z5301 u22 22) u50 50),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u100 Z1850 100),(R (R Z5819 u53 53) u117 117),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u121 Z3055 121),Z6648,(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4383⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4806 u76 76),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u120 120),(R Z5456 u38 38),(R (R (R Z1232 u72 72) u87 87) u120 120),(R (R (R Z1232 u72 72) u87 87) u120 120)⟩,⟨(R u108 Z2222 108),Z6104,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3388,Z7247,Z3388,Z3388⟩⟩,⟨⟨(R Z488 u76 76),(R Z4929 u22 22),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1496,Z5561,Z1496,Z1496⟩,⟨(R (R Z2478 u46 46) u64 64),Z6300,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3619,(R Z7752 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z5042 u50 50),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u1 Z1672 1),(R (R (R Z5728 u38 38) u53 53) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 (R u54 Z2881 54) 56),(R Z6496 u28 28),(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩,(R Z3975 u76 76)⟩,⟨⟨(R u84 Z952 84),(R Z5329 u38 38),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1894 u38 38) u53 53),(R (R Z5843 u53 53) u117 117),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6710,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4515 u38 38)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z4832 u50 50) u76 76),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5476,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2310,Z6160,Z2310,Z2310⟩,⟨Z3447,Z7340,Z3447,Z3447⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4956,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1554,(R Z5598 u38 38),Z1554,Z1554⟩,⟨(R u121 Z2542 121),Z6342,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3691⟩,⟨⟨Z776,(R (R (R Z5204 u22 22) u53 53) u117 117),Z776,Z776⟩,⟨(R (R (R Z1738 u36 36) u38 38) u50 50),(R Z5762 u50 50),(R (R (R Z1738 u36 36) u38 38) u50 50),(R (R (R Z1738 u36 36) u38 38) u50 50)⟩,⟨(R u121 Z2952 121),(R Z6536 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4083⟩,⟨⟨(R u84 Z1010 84),(R Z5364 u38 38),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1976 u118 118),Z5962,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6887,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,Z4647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4687 u50 50),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1016 84),(R Z5372 u38 38),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u7 Z1990 7),Z5974,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3247,Z6893,Z3247,Z3247⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4850 u38 38) u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1336,(R Z5482 u50 50),Z1336,Z1336⟩,⟨(R Z2321 u61 61),Z6170,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3458,Z7433,Z3458,Z3458⟩⟩,⟨⟨Z605,(R (R Z4962 u53 53) u117 117),Z605,Z605⟩,⟨Z1562,(R Z5606 u38 38),Z1562,Z1562⟩,⟨(R Z2607 u118 118),Z6358,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3713⟩,⟨⟨(R Z783 u15 15),(R (R Z5216 u22 22) u50 50),(R Z783 u15 15),(R Z783 u15 15)⟩,⟨Z1744,(R (R Z5770 u53 53) u117 117),Z1744,Z1744⟩,⟨(R u121 Z2957 121),(R Z6550 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4115⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R Z4747 u53 53) u76 76) u117 117),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5402,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u121 Z2112 121),Z6010,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3320,Z6979,Z3320,Z3320⟩⟩,⟨⟨(R u1 Z392 1),(R Z4869 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1384,(R Z5510 u38 38),Z1384,Z1384⟩,⟨(R u126 Z2393 126),Z6204,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3545,(R Z7491 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R Z650 u69 69),Z4984,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1601 u87 87),Z5631,(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨Z2662,(R Z6410 u28 28),Z2662,Z2662⟩,Z3762⟩,⟨⟨Z859,(R (R Z5279 u22 22) u50 50),Z859,Z859⟩,⟨(R Z1789 u36 36),Z5801,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u57 Z3022 57),Z6600,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4283⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4792 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1141 7),(R Z5432 u38 38),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 Z2166 108),Z6060,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3359,(R Z7128 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z456,(R (R (R (R Z4890 u50 50) u53 53) u76 76) u117 117),Z456,Z456⟩,⟨Z1447,(R Z5545 u50 50),Z1447,Z1447⟩,⟨(R u79 Z2431 79),(R Z6256 u28 28),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3593,(R Z7695 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z689,(R Z5023 u50 50),Z689,Z689⟩,⟨Z1650,(R Z5709 u38 38),Z1650,Z1650⟩,⟨Z2825,(R Z6456 u28 28),Z2825,Z2825⟩,Z3863⟩,⟨⟨Z909,(R Z5312 u22 22),Z909,Z909⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z5826 u50 50),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u121 Z3060 121),Z6664,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R (R Z4407 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4816 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1265 121),(R Z5462 u38 38),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6116,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨Z3425,(R Z7254 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z503,Z4939,Z503,Z503⟩,⟨(R u126 Z1533 126),Z5570,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u108 Z2491 108),(R Z6310 u28 28),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3641,(R Z7762 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5050,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u65 Z1694 65),(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 (R u54 Z2890 54) 56),Z6506,(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩,(R Z4011 u76 76)⟩,⟨⟨(R u84 Z999 84),(R Z5334 u50 50),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z5856 u50 50),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u126 Z3202 126),Z6757,(R u126 Z3202 126),(R u126 Z3202 126)⟩,Z4559⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4719 u53 53) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1020 84),(R Z5376 u50 50),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u7 Z1996 7),Z5984,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3260,Z6899,Z3260,Z3260⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4854 u38 38) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1341,(R Z5488 u50 50),Z1341,Z1341⟩,⟨Z2342,Z6178,Z2342,Z2342⟩,⟨Z3472,Z7443,Z3472,Z3472⟩⟩,⟨⟨(R Z620 u15 15),(R Z4968 u38 38),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R Z1578 u15 15),(R Z5611 u50 50),(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨(R Z2612 u118 118),Z6368,(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3719⟩,⟨⟨Z800,(R (R (R Z5231 u22 22) u53 53) u117 117),Z800,Z800⟩,⟨(R u100 Z1752 100),(R Z5777 u50 50),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2961 121),(R Z6562 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4199 u22 22)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4773 u22 22) u38 38) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1108,(R Z5407 u50 50),Z1108,Z1108⟩,⟨(R u121 Z2121 121),Z6024,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3326,(R Z6999 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z421 65),(R Z4874 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1391,(R Z5515 u50 50),Z1391,Z1391⟩,⟨Z2404,Z6214,Z2404,Z2404⟩,⟨Z3550,(R Z7588 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z657,Z4990,Z657,Z657⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5636,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2666,Z6420,Z2666,Z2666⟩,Z3794⟩,⟨⟨(R u84 Z894 84),(R Z5287 u22 22),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u100 Z1799 100),(R Z5806 u50 50),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u57 Z3032 57),Z6624,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4331⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4797 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1148 7),Z5436,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2189,Z6076,Z2189,Z2189⟩,⟨Z3376,Z7187,Z3376,Z3376⟩⟩,⟨⟨Z473,(R Z4897 u76 76),Z473,Z473⟩,⟨(R (R Z1471 u30 30) u61 61),Z5551,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u79 Z2443 79),Z6284,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3609,(R Z7739 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z696,(R Z5030 u50 50),Z696,Z696⟩,⟨Z1655,(R (R (R Z5713 u38 38) u53 53) u117 117),Z1655,Z1655⟩,⟨(R (R (R Z2872 u103 103) u117 117) u120 120),Z6472,(R (R (R Z2872 u103 103) u117 117) u120 120),(R (R (R Z2872 u103 103) u117 117) u120 120)⟩,Z3875⟩,⟨⟨(R Z938 u20 20),Z5318,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u100 Z1860 100),(R (R Z5833 u53 53) u117 117),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6680,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,Z4435⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z4824 u76 76),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u121 Z1274 121),Z5466,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z6130 u28 28),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3433,Z7295,Z3433,Z3433⟩⟩,⟨⟨(R u79 Z531 79),(R Z4946 u50 50),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u126 Z1541 126),(R Z5575 u50 50),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u108 Z2499 108),Z6320,(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3647⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z5193 u22 22),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u65 Z1701 65),(R Z5746 u38 38),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2940 57),Z6516,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4047 u76 76)⟩,⟨⟨(R u84 Z1003 84),(R Z5341 u38 38),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1954,(R (R Z5864 u53 53) u117 117),Z1954,Z1954⟩,⟨(R u126 Z3209 126),(R Z6808 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4737 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1044 u22 22),Z5381,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5992 u28 28),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u126 Z3294 126),Z6923,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4860 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1360,(R Z5494 u50 50),Z1360,Z1360⟩,⟨(R u126 Z2377 126),Z6186,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3501,(R Z7448 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z628 79),Z4972,(R u79 Z628 79),(R u79 Z628 79)⟩,⟨Z1583,Z5617,Z1583,Z1583⟩,⟨Z2623,Z6382,Z2623,Z2623⟩,Z3737⟩,⟨⟨(R u1 Z817 1),(R (R Z5259 u22 22) u38 38),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1756,Z5789,Z1756,Z1756⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6572,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4227 u22 22)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4777 u22 22) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1124 u118 118),Z5422,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2128 121),Z6036,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3337,Z7026,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z428 65),(R Z4878 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1422 84),Z5520,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2413,Z6228,Z2413,Z2413⟩,⟨Z3569,(R Z7592 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5011 u38 38),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1634,(R Z5641 u50 50),Z1634,Z1634⟩,⟨(R u100 Z2695 100),Z6430,(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3835⟩,⟨⟨(R u84 Z901 84),(R (R (R Z5294 u22 22) u53 53) u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R Z5813 u53 53) u117 117),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u121 Z3046 121),Z6636,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4355 u53 53) u117 117)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4802 u38 38) u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u56 Z1202 56),Z5442,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R Z2213 u44 44),Z6094,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3384,Z7214,Z3384,Z3384⟩⟩,⟨⟨Z485,(R (R Z4926 u22 22) u38 38),Z485,Z485⟩,⟨Z1487,Z5558,Z1487,Z1487⟩,⟨Z2463,Z6294,Z2463,Z2463⟩,⟨Z3615,(R Z7746 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z702,(R (R Z5038 u53 53) u117 117),Z702,Z702⟩,⟨Z1659,(R (R Z5719 u38 38) u50 50),Z1659,Z1659⟩,⟨(R (R (R Z2876 u87 87) u103 103) u120 120),Z6488,(R (R (R Z2876 u87 87) u103 103) u120 120),(R (R (R Z2876 u87 87) u103 103) u120 120)⟩,Z3883⟩,⟨⟨Z943,Z5322,Z943,Z943⟩,⟨(R u100 Z1867 100),(R (R (R Z5839 u50 50) u53 53) u117 117),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z3119,Z6702,Z3119,Z3119⟩,Z4443⟩⟩,⟨⟨⟨Z293,(R Z4829 u76 76),Z293,Z293⟩,⟨(R u121 Z1280 121),Z5473,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6142,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3443,(R Z7333 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z548,Z4951,Z548,Z548⟩,⟨(R u126 Z1546 126),Z5580,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2522 57),Z6330,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3663⟩,⟨⟨Z771,(R Z5199 u22 22),Z771,Z771⟩,⟨Z1712,(R Z5755 u50 50),Z1712,Z1712⟩,⟨(R u121 Z2949 121),Z6528,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4067⟩,⟨⟨(R u84 Z1007 84),(R Z5346 u50 50),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1971 u118 118),Z5954,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3231,Z6884,Z3231,Z3231⟩,Z4619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4743 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1054,(R Z5391 u50 50),Z1054,Z1054⟩,⟨(R u57 Z2086 57),Z6002,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3315 u120 120),Z6944,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4864 u53 53) u76 76) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1365 u28 28),(R (R Z5499 u53 53) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2386 126),(R Z6194 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3517,Z7472,Z3517,Z3517⟩⟩,⟨⟨Z635,Z4978,Z635,Z635⟩,⟨(R u79 Z1591 79),Z5625,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2649,Z6400,Z2649,Z2649⟩,Z3757⟩,⟨⟨(R u65 Z847 65),(R Z5269 u22 22),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1765,Z5795,Z1765,Z1765⟩,⟨Z3018,Z6584,Z3018,Z3018⟩,Z4263⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4785 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1132 7),Z5426,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6048,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3352,Z7073,Z3352,Z3352⟩⟩,⟨⟨Z443,(R (R (R Z4885 u53 53) u76 76) u117 117),Z443,Z443⟩,⟨(R u84 Z1431 84),(R (R (R Z5538 u38 38) u53 53) u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2425 u15 15),Z6240,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3575,(R Z7649 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z680,Z5016,Z680,Z680⟩,⟨Z1640,(R (R Z5648 u53 53) u117 117),Z1640,Z1640⟩,⟨(R u100 (R u84 Z2702 84) 100),Z6444,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩,Z3858⟩,⟨⟨(R u84 Z905 84),(R (R Z5302 u22 22) u50 50),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u100 Z1851 100),Z5821,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u121 Z3056 121),Z6650,(R u121 Z3056 121),(R u121 Z3056 121)⟩,Z4387⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4807 u50 50) u76 76),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1235,(R Z5457 u38 38),Z1235,Z1235⟩,⟨(R u108 Z2224 108),Z6108,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3390,(R Z7248 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4931 u22 22) u50 50),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1497,(R (R Z5562 u53 53) u117 117),Z1497,Z1497⟩,⟨(R (R Z2479 u44 44) u64 64),Z6302,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3620,(R Z7753 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R (R (R Z5043 u50 50) u53 53) u117 117),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u1 Z1677 1),(R Z5730 u38 38),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u56 (R u54 Z2882 54) 56),Z6498,(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩,(R (R Z3983 u22 22) u76 76)⟩,⟨⟨Z958,Z5330,Z958,Z958⟩,⟨(R (R Z1895 u38 38) u53 53),(R (R Z5848 u53 53) u117 117),(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R u126 Z3195 126),Z6712,(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R Z4523 u38 38)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R (R (R Z4834 u53 53) u76 76) u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5477 u53 53) u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6162,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3451,(R Z7357 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4957,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1555,(R Z5601 u38 38),Z1555,Z1555⟩,⟨(R u121 Z2547 121),Z6344,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3696⟩,⟨⟨Z777,(R Z5206 u22 22),Z777,Z777⟩,⟨(R u100 Z1739 100),(R (R Z5764 u53 53) u117 117),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u121 Z2953 121),(R Z6538 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4087⟩,⟨⟨(R u84 Z1011 84),(R Z5365 u38 38),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u7 Z1981 7),Z5964,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6888,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,(R (R Z4659 u53 53) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4691 u50 50),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1017 84),Z5373,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1992 7),Z5976,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3257,Z6894,Z3257,Z3257⟩⟩,⟨⟨(R u7 Z313 7),(R (R Z4851 u38 38) u76 76),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨Z1337,Z5483,Z1337,Z1337⟩,⟨Z2325,Z6172,Z2325,Z2325⟩,⟨Z3469,Z7435,Z3469,Z3469⟩⟩,⟨⟨Z606,Z4964,Z606,Z606⟩,⟨Z1564,Z5608,Z1564,Z1564⟩,⟨(R Z2608 u118 118),Z6360,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3715⟩,⟨⟨(R u79 Z787 79),(R (R (R Z5218 u22 22) u53 53) u117 117),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1746,Z5773,Z1746,Z1746⟩,⟨(R u121 Z2958 121),(R Z6552 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4119⟩⟩,⟨⟨⟨Z35,(R Z4750 u76 76),Z35,Z35⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R Z5403 u50 50),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R u121 Z2115 121),Z6012,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3321,Z6981,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4870 u50 50) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1388,Z5511,Z1388,Z1388⟩,⟨(R u126 Z2394 126),Z6208,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3546,(R Z7528 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z652,(R Z4985 u50 50),Z652,Z652⟩,⟨Z1606,(R Z5632 u50 50),Z1606,Z1606⟩,⟨Z2663,(R Z6412 u28 28),Z2663,Z2663⟩,Z3763⟩,⟨⟨Z864,(R Z5284 u22 22),Z864,Z864⟩,⟨(R Z1790 u36 36),(R Z5802 u50 50),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u57 Z3029 57),Z6602,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4307⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4793 u50 50) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1143 7),Z5433,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 Z2175 108),(R Z6064 u28 28),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3372,(R Z7132 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z459,(R (R Z4892 u50 50) u76 76),Z459,Z459⟩,⟨Z1461,(R (R Z5547 u53 53) u117 117),Z1461,Z1461⟩,⟨Z2433,Z6260,Z2433,Z2433⟩,⟨Z3595,(R Z7696 u28 28),Z3595,Z3595⟩⟩,⟨⟨Z692,(R (R Z5025 u53 53) u117 117),Z692,Z692⟩,⟨Z1652,(R Z5710 u38 38),Z1652,Z1652⟩,⟨(R u56 Z2830 56),Z6460,(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z3864⟩,⟨⟨Z910,Z5313,Z910,Z910⟩,⟨(R u100 Z1856 100),(R Z5827 u50 50),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z3069,Z6666,Z3069,Z3069⟩,Z4415⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4819 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1268 121),(R Z5463 u38 38),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u108 Z2271 108),Z6118,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3427,(R Z7255 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z514 u15 15),(R Z4941 u38 38),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u126 Z1535 126),Z5571,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2495,(R Z6312 u28 28),Z2495,Z2495⟩,⟨Z3642,(R Z7766 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R (R Z5052 u53 53) u117 117),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u65 Z1695 65),(R (R Z5741 u38 38) u50 50),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 (R u54 Z2891 54) 56),Z6508,(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩,(R Z4015 u76 76)⟩,⟨⟨(R u84 Z1000 84),(R (R Z5336 u53 53) u117 117),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z5858 u50 50) u53 53) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u126 Z3203 126),Z6759,(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R (R Z4575 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4734 u22 22) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1021 84),Z5377,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u7 Z1997 7),Z5986,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3261,Z6900,Z3261,Z3261⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R (R Z4855 u38 38) u53 53) u76 76) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1353,(R (R Z5490 u53 53) u117 117),Z1353,Z1353⟩,⟨Z2344,Z6180,Z2344,Z2344⟩,⟨Z3475,(R Z7444 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R Z621 u15 15),Z4969,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R Z1579 u15 15),(R (R Z5613 u53 53) u117 117),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2613,Z6370,Z2613,Z2613⟩,Z3722⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R (R (R Z5243 u22 22) u53 53) u117 117),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R u100 Z1753 100),(R Z5778 u50 50),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2962 121),(R Z6564 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4203 u22 22)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4774 u22 22) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1110,Z5417,Z1110,Z1110⟩,⟨(R u121 Z2123 121),Z6028,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3327,Z7003,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z422 65),(R Z4875 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1392,Z5516,Z1392,Z1392⟩,⟨Z2406,Z6216,Z2406,Z2406⟩,⟨Z3563,(R Z7589 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z663,(R Z5002 u38 38),Z663,Z663⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5637,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2671 56),Z6422,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3799⟩,⟨⟨Z895,(R (R (R Z5288 u22 22) u53 53) u117 117),Z895,Z895⟩,⟨Z1805,(R (R Z5807 u53 53) u117 117),Z1805,Z1805⟩,⟨(R u57 Z3033 57),Z6628,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4335⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4798 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5437 u50 50),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2207,Z6080,Z2207,Z2207⟩,⟨Z3378,(R Z7192 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z476,(R (R (R Z4899 u53 53) u76 76) u117 117),Z476,Z476⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5553 u50 50),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u79 Z2446 79),Z6286,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3610,(R Z7740 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z699,(R (R Z5032 u53 53) u117 117),Z699,Z699⟩,⟨Z1656,(R Z5715 u38 38),Z1656,Z1656⟩,⟨(R (R (R Z2873 u87 87) u117 117) u120 120),Z6476,(R (R (R Z2873 u87 87) u117 117) u120 120),(R (R (R Z2873 u87 87) u117 117) u120 120)⟩,Z3880⟩,⟨⟨(R Z940 u20 20),Z5319,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R (R Z5834 u53 53) u117 117),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6682,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,Z4437⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R Z4825 u76 76),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u121 Z1276 121),(R Z5467 u50 50),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u100 Z2279 100) 108),(R Z6132 u28 28),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨Z3437,(R Z7297 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z538 79),Z4947,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u126 Z1542 126),(R Z5576 u50 50),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2500,Z6322,Z2500,Z2500⟩,Z3649⟩,⟨⟨(R u79 Z754 79),(R Z5195 u22 22),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u65 Z1703 65),(R (R (R Z5748 u38 38) u53 53) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2941 57),Z6522,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4055 u22 22)⟩,⟨⟨(R u84 Z1004 84),Z5342,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1957,(R (R Z5865 u53 53) u117 117),Z1957,Z1957⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z6843 u28 28),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩,Z4595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4738 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z5384 u50 50),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u100 Z2067 100),Z5994,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u126 Z3302 126),Z6926,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4861 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1361,(R (R (R Z5495 u50 50) u53 53) u117 117),Z1361,Z1361⟩,⟨(R u126 Z2380 126),Z6188,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3503,(R Z7451 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u79 Z629 79),(R Z4973 u50 50),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R u79 Z1585 79),(R Z5619 u50 50),(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨Z2629,Z6392,Z2629,Z2629⟩,Z3741⟩,⟨⟨(R u1 Z823 1),(R (R Z5261 u22 22) u38 38),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1757,(R Z5790 u50 50),Z1757,Z1757⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6576,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R (R Z4239 u22 22) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4778 u22 22) u50 50) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1126 u118 118),Z5423,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2131,Z6040,Z2131,Z2131⟩,⟨Z3339,(R Z7043 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4879 u53 53) u76 76) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1425 84),(R Z5532 u38 38),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2415,Z6232,Z2415,Z2415⟩,⟨Z3570,(R Z7594 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5013,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1637,(R Z5642 u50 50),Z1637,Z1637⟩,⟨(R u84 Z2696 84),Z6432,(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3837⟩,⟨⟨(R u84 Z902 84),(R (R Z5298 u22 22) u50 50),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u100 Z1848 100),Z5816,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 Z3047 121),Z6644,(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4371⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4803 u76 76),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z5454 u38 38),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u108 Z2219 108),Z6100,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3385,(R Z7217 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z486,(R Z4927 u22 22),Z486,Z486⟩,⟨Z1490,Z5559,Z1490,Z1490⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6296,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3616,(R Z7749 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z703,Z5040,Z703,Z703⟩,⟨(R u1 Z1663 1),(R (R (R Z5721 u38 38) u53 53) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2877 u87 87) u103 103) u117 117),Z6492,(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R (R Z2877 u87 87) u103 103) u117 117)⟩,Z3885⟩,⟨⟨(R u84 Z945 84),Z5326,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1871,(R Z5841 u50 50),Z1871,Z1871⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6704,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R (R Z4455 u53 53) u117 117)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z4830 u76 76),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1282,Z5474,Z1282,Z1282⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6150,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3445,Z7337,Z3445,Z3445⟩⟩,⟨⟨Z551,Z4952,Z551,Z551⟩,⟨Z1547,(R (R Z5583 u53 53) u117 117),Z1547,Z1547⟩,⟨(R u121 Z2535 121),Z6332,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3689⟩,⟨⟨Z774,(R Z5200 u22 22),Z774,Z774⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5757 u53 53) u117 117),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u121 Z2950 121),Z6530,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4071⟩,⟨⟨(R u84 Z1008 84),Z5350,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1974 u118 118),Z5956,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6885,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4623⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4744 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1070 u69 69) u87 87),Z5392,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u57 Z2089 57),Z6004,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3317,(R Z6961 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z344 7),(R Z4866 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1372,Z5501,Z1372,Z1372⟩,⟨(R u126 Z2388 126),(R Z6196 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3519,Z7481,Z3519,Z3519⟩⟩,⟨⟨(R u79 Z637 79),(R Z4980 u38 38),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1592,(R Z5626 u50 50),Z1592,Z1592⟩,⟨Z2658,Z6404,Z2658,Z2658⟩,Z3758⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5273 u22 22) u53 53) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1779,(R Z5796 u50 50),Z1779,Z1779⟩,⟨(R u57 Z3019 57),Z6592,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4271 u38 38)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4786 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1135 7),(R (R Z5427 u53 53) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6052,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3353,Z7076,Z3353,Z3353⟩⟩,⟨⟨Z452,(R Z4887 u76 76),Z452,Z452⟩,⟨(R u84 Z1435 84),(R Z5540 u38 38),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2427 u15 15),Z6244,(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3579,(R Z7650 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z683,(R (R Z5017 u53 53) u117 117),Z683,Z683⟩,⟨Z1641,(R (R Z5649 u53 53) u117 117),Z1641,Z1641⟩,⟨(R u84 Z2707 84),Z6446,(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z3859⟩,⟨⟨(R u84 Z906 84),(R (R (R Z5303 u22 22) u53 53) u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5822,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u121 Z3057 121),Z6652,(R u121 Z3057 121),(R u121 Z3057 121)⟩,Z4391⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R (R (R Z4809 u53 53) u76 76) u117 117),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u57 Z1239 57),(R (R Z5458 u38 38) u50 50),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2225 108),Z6110,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3413,(R Z7249 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R Z4933 u22 22) u53 53) u117 117),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1498,Z5564,Z1498,Z1498⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6304,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3632,(R Z7754 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z5045 u50 50),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u1 Z1678 1),(R Z5731 u38 38),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u56 Z2884 56),Z6500,(R u56 Z2884 56),(R u56 Z2884 56)⟩,(R Z3995 u76 76)⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5331,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R Z1897 u53 53),(R (R Z5849 u53 53) u117 117),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u126 Z3198 126),Z6713,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R (R (R Z4539 u38 38) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 Z303 7),(R Z4836 u76 76),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5479,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6164,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3452,(R Z7360 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4959,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1557,(R (R Z5602 u38 38) u50 50),Z1557,Z1557⟩,⟨(R u121 Z2548 121),Z6348,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3707⟩,⟨⟨(R Z779 u15 15),(R (R Z5211 u22 22) u38 38),(R Z779 u15 15),(R Z779 u15 15)⟩,⟨(R u100 Z1740 100),Z5766,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 Z2954 121),(R Z6542 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4091⟩,⟨⟨(R u84 Z1013 84),(R (R Z5367 u38 38) u50 50),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1984 7),Z5968,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3244,Z6890,Z3244,Z3244⟩,Z4667⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29722 ok29722)
