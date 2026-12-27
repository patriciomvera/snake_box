import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s38937 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326211) (lf 57349) (lf 57349)) (node (lf 35736342732817) (lf 1080973869248479239) (lf 35736342732817) (lf 35736342732817)) (node (lf 9371810785588483047582) (lf 8265042165009354391606) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 105785658228184424395685918) (lf 7969732104954111623176) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 9731907717) (lf 3178801) (lf 9731907717) (lf 9731907717)) (node (lf 12282290339) (lf 8633850929201975492632) (lf 12282290339) (lf 12282290339)) (node (lf 7896134315035445444742) (lf 128656283091016) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870067985174806694) (lf 7674566191972782178324) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11879456905) (lf 3375461) (lf 11879456905) (lf 11879456905)) (node (lf 7449468967) (lf 1035927976698888220) (lf 7449468967) (lf 7449468967)) (node (lf 114362766885004) (lf 9150666042126304673878) (lf 114362766885004) (lf 114362766885004)) (node (lf 110621361574202983892762670) (lf 108862389141536) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 48930482233367) (lf 94560953008139) (lf 48930482233367) (lf 48930482233367)) (node (lf 9002857884217955877012) (lf 125355869110316) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151126) (lf 1103472079396962336) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147447) (lf 111063962566726) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1335429) (lf 3260685) (lf 1335429) (lf 1335429)) (node (lf 1008894837821472912) (lf 15301927012) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1153027620231151776) (lf 8412679167994082541622) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 140752589619408) (lf 7969849198544423469064) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 80999653353768227677749252) (lf 3309887) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 123155503644696) (lf 1400875) (lf 1400875)) (node (lf 12101460473106039095364) (lf 8855491107652069310536) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 2040009) (lf 882786897133862932) (lf 2040009) (lf 2040009))) (node (node (lf 14161191059) (lf 3285391) (lf 14161191059) (lf 14161191059)) (node (lf 35737416605713) (lf 15704342556) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027448519) (lf 9371981940512506298464) (lf 14027448519) (lf 14027448519)) (node (lf 8855513644349823500462) (lf 7674737337554715590692) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 119307817394325) (lf 900814488306286599) (lf 119307817394325) (lf 119307817394325)) (node (lf 1107986125593821334) (lf 9150666019036560490540) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332287348809) (lf 16443064362) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577650871) (lf 7674737351848366751806) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1409392645) (lf 3293463) (lf 1409392645) (lf 1409392645)) (node (lf 1351717) (lf 16644104312) (lf 1351717) (lf 1351717)) (node (lf 14161600707) (lf 9371999931821271629878) (lf 14161600707) (lf 14161600707)) (node (lf 15369789603) (lf 6272568601973985820684) (lf 15369789603) (lf 15369789603))) (node (node (lf 81605370723245044590002182) (lf 3293511) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 8855446045267516456984) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564270277) (lf 131956025983066) (lf 14564270277) (lf 14564270277)) (node (lf 1071986469458690218) (lf 104463671476246) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 810731505810817156) (lf 3449251) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 132504104607917) (lf 1080992560946429980) (lf 132504104607917) (lf 132504104607917)) (node (lf 123709085573321) (lf 1103472077786349576) (lf 123709085573321) (lf 123709085573321)) (node (lf 16175177937) (lf 8781532975879558823974) (lf 16175177937) (lf 16175177937))) (node (node (lf 14698111123) (lf 1144013269854748683) (lf 14698111123) (lf 14698111123)) (node (lf 1548469) (lf 8486403092794760036404) (lf 1548469) (lf 1548469)) (node (lf 123709622509721) (lf 16443621486) (lf 123709622509721) (lf 123709622509721)) (lf 140753864851644))) (node (node (node (lf 7231862348606289805445) (lf 3227941) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12148121765) (lf 1080987063388209159) (lf 12148121765) (lf 12148121765)) (node (lf 1026930679425286276) (lf 136352327729216) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15369543845) (lf 118756651761676) (lf 15369543845) (lf 15369543845))) (node (node (lf 1187857) (lf 3195219) (lf 1187857) (lf 1187857)) (node (lf 130303739076749) (lf 1144008871808172060) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698504387) (lf 136354877866086) (lf 14698504387) (lf 14698504387)) (node (lf 69826572574827) (lf 7305631313796454940698) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 118207768879251) (lf 123154362793995) (lf 118207768879251) (lf 118207768879251)) (node (lf 12148170899) (lf 9371765739143089799212) (lf 12148170899) (lf 12148170899)) (node (lf 6107586579) (lf 1103490769752735756) (lf 6107586579) (lf 6107586579)) (node (lf 2007251) (lf 11811930160) (lf 2007251) (lf 2007251))) (node (node (lf 2080595991) (lf 900825483422728199) (lf 2080595991) (lf 2080595991)) (node (lf 12953575607) (lf 8855419039062914973748) (lf 12953575607) (lf 12953575607)) (node (lf 14698561738) (lf 5903588682303826657288) (lf 14698561738) (lf 14698561738)) (lf 17249067233)))) (node (node (node (node (lf 548869) (lf 3514795) (lf 548869) (lf 548869)) (node (lf 87045020344130017658339344) (lf 1144024265575612488) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 175926223028256) (lf 9371846809433940754486) (lf 175926223028256) (lf 175926223028256)) (node (lf 6510338081) (lf 93467615510536) (lf 6510338081) (lf 6510338081))) (node (node (lf 13490135177) (lf 3309873) (lf 13490135177) (lf 13490135177)) (node (lf 127005875298467) (lf 8264961083723387158552) (lf 127005875298467) (lf 127005875298467)) (node (lf 8486466157489704943750) (lf 9371909869724328706120) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712081639) (lf 91269397528596) (lf 16712081639) (lf 16712081639))) (node (node (lf 14027202705) (lf 3506533) (lf 14027202705) (lf 14027202705)) (node (lf 12819243183) (lf 12885426204) (lf 12819243183) (lf 12819243183)) (node (lf 1695823) (lf 8486511200076538052698) (lf 1695823) (lf 1695823)) (node (lf 140203907735783) (lf 972865486751203360) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 48929945329673) (lf 100064886702108) (lf 48929945329673) (lf 48929945329673)) (node (lf 30239992635415) (lf 136350985551916) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415303) (lf 1103500666699710496) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986798679) (lf 130855172161606) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1597575) (lf 3211535) (lf 1597575) (lf 1597575)) (node (lf 1335331) (lf 15436144742) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 9371909859828724056118) (lf 1597507) (lf 1597507)) (node (lf 1153045214162190496) (lf 882780300064096264) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 9731940485) (lf 3440961) (lf 9731940485) (lf 9731940485)) (node (lf 10994736874783047434250) (lf 131951596797976) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 119310502125765) (lf 119861129461846) (lf 119310502125765) (lf 119310502125765)) (node (lf 1630363545429098570) (lf 936830092662407188) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 14161240211) (lf 3408241) (lf 14161240211) (lf 14161240211)) (node (lf 11215908654132681342992) (lf 981902372551442460) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040714439) (lf 9150621013826612281444) (lf 16040714439) (lf 16040714439)) (node (lf 1974385) (lf 93469628776486) (lf 1974385) (lf 1974385))) (node (node (lf 7969714099905612644488) (lf 11543085067) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12819341467) (lf 100067638165556) (lf 12819341467) (lf 12819341467)) (node (lf 48934106505241) (lf 1103489672657010736) (lf 48934106505241) (lf 48934106505241)) (node (lf 25233924214) (lf 972881979425620030) (lf 25233924214) (lf 25233924214)))) (node (node (node (lf 4630683653) (lf 3162395) (lf 4630683653) (lf 4630683653)) (node (lf 29140078338053) (lf 17046683659) (lf 29140078338053) (lf 29140078338053)) (node (lf 8338874188302428700867) (lf 8412616123096857378880) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772442819) (lf 7674539165976971395084) (lf 15772442819) (lf 15772442819))) (node (node (lf 1433745) (lf 3162443) (lf 1433745) (lf 1433745)) (node (lf 1351106279510458380) (lf 8855491081263790243864) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 119311039013001) (lf 126458870415456) (lf 119311039013001) (lf 119311039013001)) (node (lf 16175177963) (lf 114359276273686) (lf 16175177963) (lf 16175177963))) (node (node (lf 98966046916740) (lf 3187075) (lf 98966046916740) (lf 98966046916740)) (node (lf 16174686353) (lf 7379508371979579588652) (lf 16174686353) (lf 16174686353)) (node (lf 16175079633) (lf 16442785800) (lf 16175079633) (lf 16175079633)) (node (lf 17248952497) (lf 8781559997477323096102) (lf 17248952497) (lf 17248952497))) (node (node (lf 15944730714125) (lf 12214255623) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685058221) (lf 119858847760436) (lf 12685058221) (lf 12685058221)) (node (lf 123709622395033) (lf 1103500669115629636) (lf 123709622395033) (lf 123709622395033)) (lf 1720444884563640382))) (node (node (node (lf 319495) (lf 3227943) (lf 319495) (lf 319495)) (node (lf 15369412773) (lf 1053967664244621323) (lf 15369412773) (lf 15369412773)) (node (lf 56630687899719) (lf 8412697187890150195264) (lf 56630687899719) (lf 56630687899719)) (node (lf 13208400242012121219142) (lf 7674737324360576057356) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 5435957261) (lf 3178841) (lf 5435957261) (lf 5435957261)) (node (lf 8707709976289488486540) (lf 12080021532) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 129207314768067) (lf 139653681234026) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856897071) (lf 111061009776666) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 118209782145171) (lf 10200743943) (lf 118209782145171) (lf 118209782145171)) (node (lf 1466531) (lf 8855301941074556616748) (lf 1466531) (lf 1466531)) (node (lf 14430134419) (lf 1103478675661520916) (lf 14430134419) (lf 14430134419)) (node (lf 2023603) (lf 7453376415266868084784) (lf 2023603) (lf 2023603))) (node (node (lf 6375858207) (lf 12885426187) (lf 6375858207) (lf 6375858207)) (node (lf 106115691372719) (lf 8855473082258443518004) (lf 106115691372719) (lf 106115691372719)) (node (lf 794715) (lf 81372987424776) (lf 794715) (lf 794715)) (lf 17249018049)))) (node (node (node (node (lf 548875) (lf 3211529) (lf 548875) (lf 548875)) (node (lf 106113677910169) (lf 14362001419) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115691421857) (lf 125356540198966) (lf 106115691421857) (lf 106115691421857)) (node (lf 6510288977) (lf 108860778528776) (lf 6510288977) (lf 6510288977))) (node (node (lf 221195) (lf 3473717) (lf 221195) (lf 221195)) (node (lf 1368229) (lf 105563317338136) (lf 1368229) (lf 1368229)) (node (lf 40136939708425) (lf 9371927884122838220872) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892553) (lf 107762072190996) (lf 1892553) (lf 1892553))) (node (node (lf 1812111379) (lf 3424615) (lf 1812111379) (lf 1812111379)) (node (lf 16040452267) (lf 1035937872303685660) (lf 16040452267) (lf 16040452267)) (node (lf 7449747535) (lf 8855464095949909688410) (lf 7449747535) (lf 7449747535)) (node (lf 131407411994831) (lf 107763145932836) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10330573015638421454856) (lf 229383) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 11437512784544503578646) (lf 8855419034664868462636) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804116066455) (lf 1103489671851704356) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130791) (lf 13959413840) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1597587) (lf 3326223) (lf 1597587) (lf 1597587)) (node (lf 11476967587) (lf 15704580202) (lf 11476967587) (lf 11476967587)) (node (lf 5033746499) (lf 9150566945342316298294) (lf 5033746499) (lf 5033746499)) (node (lf 6778806339) (lf 8781541966586139164680) (lf 6778806339) (lf 6778806339))) (node (node (lf 253969) (lf 3178821) (lf 253969) (lf 253969)) (node (lf 15772000427) (lf 8265105198911463276568) (lf 15772000427) (lf 15772000427)) (node (lf 14027399367) (lf 128657222615126) (lf 14027399367) (lf 14027399367)) (node (lf 13355938164155175485482) (lf 7969714098252183502870) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 29139004465171) (lf 3539313) (lf 29139004465171) (lf 29139004465171)) (node (lf 132503030849709) (lf 1053962166686400540) (lf 132503030849709) (lf 132503030849709)) (node (lf 62128917192777) (lf 9150666050922397696102) (lf 62128917192777) (lf 62128917192777)) (node (lf 1657386792661942320) (lf 107763280150566) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 972865490711117960) (lf 900818890580885556) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12819194011) (lf 9371765743541136310324) (lf 12819194011) (lf 12819194011)) (node (lf 66526963769369) (lf 1103512762401538096) (lf 66526963769369) (lf 66526963769369)) (node (lf 17249018073) (lf 891820484667686980) (lf 17249018073) (lf 17249018073)))) (node (node (node (lf 11074084997) (lf 3326235) (lf 11074084997) (lf 11074084997)) (node (lf 10773132750418740527108) (lf 1117010364392734806) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 11953940559313576148996) (lf 9371846814931498893376) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 55531981545509) (lf 90169349013516) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1695883) (lf 3293515) (lf 1695883) (lf 1695883)) (node (lf 97318390292621) (lf 864785690750451740) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663051) (lf 139653010145376) (lf 1663051) (lf 1663051)) (node (lf 16175177957) (lf 7305766419586253045782) (lf 16175177957) (lf 16175177957))) (node (node (lf 47832447000599) (lf 3383707) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691421747) (lf 9371756731943835041836) (lf 3691421747) (lf 3691421747)) (node (lf 123709085524113) (lf 1103492968507588616) (lf 123709085524113) (lf 123709085524113)) (node (lf 974947) (lf 118758665027626) (lf 974947) (lf 974947))) (node (node (lf 2214830093) (lf 963870384875814966) (lf 2214830093) (lf 2214830093)) (node (lf 69823350956087) (lf 128654940913716) (lf 69823350956087) (lf 69823350956087)) (node (lf 1117015867454570648) (lf 1103500669249847366) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 140204310388927))) (node (node (node (lf 1368199) (lf 3162411) (lf 1368199) (lf 1368199)) (node (lf 8412526040113556504708) (lf 774702701744455704) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821732469624815622) (lf 8855464081656258527296) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15504007367) (lf 675621314274443284) (lf 15504007367) (lf 15504007367))) (node (node (lf 3288604689) (lf 3195229) (lf 3288604689) (lf 3288604689)) (node (lf 3288719403) (lf 1144013269854748700) (lf 3288719403) (lf 3288719403)) (node (lf 14027415693) (lf 8412697199984778100822) (lf 14027415693) (lf 14027415693)) (node (lf 61030076833839) (lf 7305793443383040573466) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7896026202252887867526) (lf 963853892201398296) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 169328347856932) (lf 8043681230626878980140) (lf 169328347856932) (lf 169328347856932)) (node (lf 1761367) (lf 1103478675795738646) (lf 1761367) (lf 1761367)) (node (lf 1108019663920054450) (lf 111063425695806) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10671579287) (lf 13422362631) (lf 10671579287) (lf 10671579287)) (node (lf 140200686117023) (lf 7379562420672666271798) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332690034775) (lf 7969669054559328321544) (lf 53332690034775) (lf 53332690034775)) (lf 9482770504547611443392)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326217) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123705863905425) (lf 15033491552) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115557105825) (lf 136351656640566) (lf 106115557105825) (lf 106115557105825)) (node (lf 141302345441489) (lf 9127575560) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1269899) (lf 3424567) (lf 1269899) (lf 1269899)) (node (lf 1450149) (lf 9150485864056349065240) (lf 1450149) (lf 1450149)) (node (lf 48933703852101) (lf 8855464086054305038408) (lf 48933703852101) (lf 48933703852101)) (node (lf 2040037) (lf 118757188632596) (lf 2040037) (lf 2040037))) (node (node (lf 5570224147) (lf 3391851) (lf 5570224147) (lf 5570224147)) (node (lf 1450033) (lf 14630469660) (lf 1450033) (lf 1450033)) (node (lf 6375989319) (lf 9372026973210245202010) (lf 6375989319) (lf 6375989319)) (node (lf 140203773452495) (lf 11006623780) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 88520954929289) (lf 125351036682251) (lf 88520954929289) (lf 88520954929289)) (node (lf 135802505322647) (lf 8634103141776224976940) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076770979996205891734) (lf 16443031590) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783959) (lf 7305793463174249873470) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 872488965) (lf 3162391) (lf 872488965) (lf 872488965)) (node (lf 12013854883) (lf 16107233392) (lf 12013854883) (lf 12013854883)) (node (lf 13624713411) (lf 8855446061760190873654) (lf 13624713411) (lf 13624713411)) (node (lf 7181459523) (lf 81373255860236) (lf 7181459523) (lf 7181459523))) (node (node (lf 385031) (lf 3162439) (lf 385031) (lf 385031)) (node (lf 8633859947400709554314) (lf 8265123213309972791320) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13490512009) (lf 123159932829786) (lf 13490512009) (lf 13490512009)) (node (lf 131407411962027) (lf 6494019608349008805910) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10182836929063844724740) (lf 3252619) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12953460909) (lf 1053965465221333020) (lf 12953460909) (lf 12953460909)) (node (lf 12396716473473078771728) (lf 9372063010803357253738) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 17248952559) (lf 118758396592166) (lf 17248952559) (lf 17248952559))) (node (node (lf 10404368998033136959498) (lf 12080734260) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 104466222497946) (lf 8855301945472603127860) (lf 104466222497946) (lf 104466222497946)) (node (lf 103972048137830297584074776) (lf 16443326538) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 2105533))) (node (node (node (lf 13221601413) (lf 3244321) (lf 13221601413) (lf 13221601413)) (node (lf 12148056227) (lf 1117012562409111559) (lf 12148056227) (lf 12148056227)) (node (lf 15369543875) (lf 125357211287616) (lf 15369543875) (lf 15369543875)) (node (lf 1603336999258325028) (lf 7305703363693911605260) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1433759) (lf 3244369) (lf 1433759) (lf 1433759)) (node (lf 97318390243469) (lf 1008900880973791260) (lf 97318390243469) (lf 97318390243469)) (node (lf 99740291233317385788735498) (lf 136354743648356) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676909) (lf 7674737329858134196246) (lf 15906676909) (lf 15906676909))) (node (node (lf 84023517546404981246148614) (lf 3539327) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3691405331) (lf 8043600165833586163756) (lf 3691405331) (lf 3691405331)) (node (lf 6107619411) (lf 1103512759717183496) (lf 6107619411) (lf 6107619411)) (node (lf 679987) (lf 107763951239216) (lf 679987) (lf 679987))) (node (node (lf 2214846491) (lf 1080963975187660854) (lf 2214846491) (lf 2214846491)) (node (lf 69823216672799) (lf 8412679166894570913844) (lf 69823216672799) (lf 69823216672799)) (node (lf 6376087627) (lf 134704670687320) (lf 6376087627) (lf 6376087627)) (lf 140754603065534))) (node (node (node (lf 79791760533807327459983364) (lf 3391789) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10846928735012479320070) (lf 1053925882802176024) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 118211393167559) (lf 119860189937736) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577781959) (lf 693635712783958036) (lf 16577781959) (lf 16577781959))) (node (node (lf 10805715085) (lf 3277151) (lf 10805715085) (lf 10805715085)) (node (lf 3154468903) (lf 963870381587218460) (lf 3154468903) (lf 3154468903)) (node (lf 14027366541) (lf 8412724221582542372950) (lf 14027366541) (lf 14027366541)) (node (lf 110621361578709332567834702) (lf 91270202834976) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 18143619768341) (lf 1080947482513244184) (lf 18143619768341) (lf 18143619768341)) (node (lf 103915996881045) (lf 9371846803936382615596) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232641470535) (lf 1103496267982045206) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023543) (lf 114362363281476) (lf 2023543) (lf 2023543))) (node (node (lf 18144022470681) (lf 1008916274136809479) (lf 18144022470681) (lf 18144022470681)) (node (lf 17114325167) (lf 8633941017687197483062) (lf 17114325167) (lf 17114325167)) (node (lf 69825364451415) (lf 90169080578056) (lf 69825364451415) (lf 69825364451415)) (lf 3227907))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 90117) (lf 90117)) (node (lf 53330676293661) (lf 1080973870792310856) (lf 53330676293661) (lf 53330676293661)) (node (lf 1581121) (lf 8486403093894271664182) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 8781388844198808289288) (lf 1843297) (lf 1843297))) (node (node (lf 10268778629) (lf 3211569) (lf 10268778629) (lf 10268778629)) (node (lf 15503515811) (lf 6715425574329711493144) (lf 15503515811) (lf 15503515811)) (node (lf 8486430125394151096454) (lf 131954818023496) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175128805) (lf 720657310548230164) (lf 16175128805) (lf 16175128805))) (node (node (lf 14026940553) (lf 3391845) (lf 14026940553) (lf 14026940553)) (node (lf 7449600047) (lf 1053942375476805660) (lf 7449600047) (lf 7449600047)) (node (lf 129756332376204) (lf 9372026971011221946454) (lf 129756332376204) (lf 129756332376204)) (node (lf 140203907735787) (lf 114359947362336) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 48929945346057) (lf 98959536390155) (lf 48929945346057) (lf 48929945346057)) (node (lf 1098981675319459988) (lf 126455380754476) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 103367511405016791359471638) (lf 1103478676466827296) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8523800679) (lf 114362497499206) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1597573) (lf 3293453) (lf 1597573) (lf 1597573)) (node (lf 1008911880453079192) (lf 15301640203) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9445602264933595480224) (lf 8486466144289054965814) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 123709555343520) (lf 7305793433487435923464) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 9887580933094851559428) (lf 3350935) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 58827026571307) (lf 125354526933016) (lf 58827026571307) (lf 58827026571307)) (node (lf 12101460469257547055112) (lf 9371999941716876279880) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1117024664420122824) (lf 7969885233938512265236) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 10403111059) (lf 3309935) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446957) (lf 16107044892) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040730831) (lf 8855491120846208843872) (lf 16040730831) (lf 16040730831)) (node (lf 9372026984762365821102) (lf 7969885242734605287460) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 119307280490633) (lf 900814492534374444) (lf 119307280490633) (lf 119307280490633)) (node (lf 1107989974220062870) (lf 9372062976718496792620) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 66526963769431) (lf 1103500667370799146) (lf 66526963769431) (lf 66526963769431)) (node (lf 9372063017957162926262) (lf 7969885257028256448574) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 2483134469) (lf 3326231) (lf 2483134469) (lf 2483134469)) (node (lf 29140078338083) (lf 16643981323) (lf 29140078338083) (lf 29140078338083)) (node (lf 15235342531) (lf 9372062982216054931510) (lf 15235342531) (lf 15235342531)) (node (lf 15772475619) (lf 6493929530858903093260) (lf 15772475619) (lf 15772475619))) (node (node (lf 1187979) (lf 3342663) (lf 1187979) (lf 1187979)) (node (lf 26941055082509) (lf 8855464059666025971736) (lf 26941055082509) (lf 26941055082509)) (node (lf 119310502109321) (lf 136354072559706) (lf 119310502109321) (lf 119310502109321)) (node (lf 1071986469458493610) (lf 107762206408726) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 83572884127876) (lf 3473785) (lf 83572884127876) (lf 83572884127876)) (node (lf 132503030833297) (lf 1144042956669141020) (lf 132503030833297) (lf 132503030833297)) (node (lf 132506252353743) (lf 1103473177297993736) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175177905) (lf 7453376409769309945894) (lf 16175177905) (lf 16175177905))) (node (node (lf 981871590588432522) (lf 900819985864507399) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1548461) (lf 8855337974269622157364) (lf 1548461) (lf 1548461)) (node (lf 119311441666201) (lf 1103489673596534846) (lf 119311441666201) (lf 119311441666201)) (lf 2089087))) (node (node (node (lf 1105927) (lf 3309861) (lf 1105927) (lf 1105927)) (node (lf 11611185285) (lf 1117015860944044039) (lf 11611185285) (lf 11611185285)) (node (lf 1630279) (lf 139650862661696) (lf 1630279) (lf 1630279)) (node (lf 9003074083391570215076) (lf 9396011020) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1140957193) (lf 3277139) (lf 1140957193) (lf 1140957193)) (node (lf 6936768500368374268044) (lf 819754091852234780) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15772246211) (lf 139653412798566) (lf 15772246211) (lf 15772246211)) (node (lf 62129856929871) (lf 7674566195271317061658) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 100615985504407) (lf 810731504870522904) (lf 100615985504407) (lf 100615985504407)) (node (lf 1499315) (lf 7379562415175108132908) (lf 1499315) (lf 1499315)) (node (lf 12470404365078690807826) (lf 1103500665357533196) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2007219) (lf 130853695766576) (lf 2007219) (lf 2007219))) (node (node (lf 6375596059) (lf 900825483422728203) (lf 6375596059) (lf 6375596059)) (node (lf 12953575599) (lf 9371927873127721943092) (lf 12953575599) (lf 12953575599)) (node (lf 14698561690) (lf 76974940848136) (lf 14698561690) (lf 14698561690)) (lf 17249067201)))) (node (node (node (node (lf 548871) (lf 3547567) (lf 548871) (lf 548871)) (node (lf 87046200935750735069642768) (lf 1144024264971190283) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1441187619047604256) (lf 117659958689846) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332690018385) (lf 96766150443016) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 7379382255801213173892) (lf 3375413) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8486322024707295297670) (lf 8412535036313332006936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646665) (lf 8265123239698251857992) (lf 1646665) (lf 1646665)) (node (lf 16175128777) (lf 93468420816916) (lf 16175128777) (lf 16175128777))) (node (node (lf 7674638256168252833928) (lf 3539301) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040468655) (lf 1053947873035026460) (lf 16040468655) (lf 16040468655)) (node (lf 5436465227) (lf 8855446081551400173658) (lf 5436465227) (lf 5436465227)) (node (lf 140203907735759) (lf 91270471270436) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 48930482233353) (lf 105557411463179) (lf 48930482233353) (lf 48930482233353)) (node (lf 34638307581975) (lf 139649520484396) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441649815) (lf 1103478676735262756) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798647) (lf 118760812511306) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1204363) (lf 3244303) (lf 1204363) (lf 1204363)) (node (lf 2617548835) (lf 15435874315) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 8265123229802647207990) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 8781532959386884407304) (lf 1859683) (lf 1859683))) (node (node (lf 11611021453) (lf 3473729) (lf 11611021453) (lf 11611021453)) (node (lf 11745468587) (lf 136349643374616) (lf 11745468587) (lf 11745468587)) (node (lf 13490512069) (lf 123159664394326) (lf 13490512069) (lf 13490512069)) (node (lf 1630363545429098538) (lf 972858889681436692) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 7748434236364146507923) (lf 3441009) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11216124826914795126800) (lf 1026938369496236060) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1071971074416656582) (lf 9150666049822886068324) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 62129856716849) (lf 96768163708966) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 972865490711134356) (lf 11543863340) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12684976283) (lf 7896026217641687826484) (lf 12684976283) (lf 12684976283)) (node (lf 66526426882073) (lf 1103490772168654896) (lf 66526426882073) (lf 66526426882073)) (node (lf 206716307161176) (lf 8781623061066245931070) (lf 206716307161176) (lf 206716307161176)))) (node (node (node (lf 4630814725) (lf 3195163) (lf 4630814725) (lf 4630814725)) (node (lf 55528894341157) (lf 1008923973335646294) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 8633977051981774651456) (lf 1613893) (lf 1613893)) (node (lf 15772442787) (lf 87970325725196) (lf 15772442787) (lf 15772442787))) (node (node (lf 1695889) (lf 3195211) (lf 1695889) (lf 1695889)) (node (lf 1351104630041640972) (lf 9371999915328597213208) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14027399305) (lf 128657893703776) (lf 14027399305) (lf 14027399305)) (node (lf 15906726117) (lf 118757322850326) (lf 15906726117) (lf 15906726117))) (node (node (lf 98966248267908) (lf 3219847) (lf 98966248267908) (lf 98966248267908)) (node (lf 132504104607889) (lf 98967589650476) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101206673) (lf 1103486371437723656) (lf 15101206673) (lf 15101206673)) (node (lf 16174948529) (lf 7305703380186586021930) (lf 16174948529) (lf 16174948529))) (node (node (lf 1946378261) (lf 12214919222) (lf 1946378261) (lf 1946378261)) (node (lf 1564735) (lf 123157382692916) (lf 1564735) (lf 1564735)) (node (lf 136904298930329) (lf 1103512763743715396) (lf 136904298930329) (lf 136904298930329)) (lf 1720444884563509310))) (node (node (node (lf 581639) (lf 3260711) (lf 581639) (lf 581639)) (node (lf 15369281669) (lf 1080989262411497483) (lf 15369281669) (lf 15369281669)) (node (lf 56630687948871) (lf 9150566950839874437184) (lf 56630687948871) (lf 56630687948871)) (node (lf 13208400242012121219110) (lf 972854491634925580) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 2214731785) (lf 3227993) (lf 2214731785) (lf 2214731785)) (node (lf 8707709974640019669132) (lf 1026919677798285340) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8634058124478159274122) (lf 136355548954736) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826572574799) (lf 118757591285786) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 118209782210711) (lf 10201653272) (lf 118209782210711) (lf 118209782210711)) (node (lf 1466515) (lf 9150449846254446313516) (lf 1466515) (lf 1466515)) (node (lf 14698569923) (lf 16442884116) (lf 14698569923) (lf 14698569923)) (node (lf 1859795) (lf 7674737344151785357360) (lf 1859795) (lf 1859795))) (node (node (lf 10805829787) (lf 12886040640) (lf 10805829787) (lf 10805829787)) (node (lf 106115691372703) (lf 9371981916323250487348) (lf 106115691372703) (lf 106115691372703)) (node (lf 745501) (lf 666607517949919240) (lf 745501) (lf 745501)) (lf 17248952545)))) (node (node (node (node (lf 286739) (lf 3227913) (lf 286739) (lf 286739)) (node (lf 123705863954585) (lf 14630469639) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115691323553) (lf 126456051843126) (lf 106115691323553) (lf 106115691323553)) (node (lf 6510288929) (lf 111059801817096) (lf 6510288929) (lf 6510288929))) (node (node (lf 352267) (lf 3522869) (lf 352267) (lf 352267)) (node (lf 1450151) (lf 8633941001194523066392) (lf 1450151) (lf 1450151)) (node (lf 48933703852103) (lf 8486511190180933402696) (lf 48933703852103) (lf 48933703852103)) (node (lf 16712081637) (lf 108861583835156) (lf 16712081637) (lf 16712081637))) (node (node (lf 5570207763) (lf 3457383) (lf 5570207763) (lf 5570207763)) (node (lf 12819226791) (lf 1053952271081603100) (lf 12819226791) (lf 12819226791)) (node (lf 5302214727) (lf 9150612001129799385178) (lf 5302214727) (lf 5302214727)) (node (lf 131407411994799) (lf 108862657576996) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 88520954929301) (lf 1105948) (lf 88520954929301) (lf 88520954929301)) (node (lf 11437512780695877238806) (lf 9150566939844758159404) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1108004270019068102) (lf 1103490771363348516) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16712130775) (lf 14496284760) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1597603) (lf 3178773) (lf 1597603) (lf 1597603)) (node (lf 12013838499) (lf 15704342539) (lf 12013838499) (lf 12013838499)) (node (lf 5570617411) (lf 9371927874227233570870) (lf 5570617411) (lf 5570617411)) (node (lf 7181492323) (lf 8781559980984648679432) (lf 7181492323) (lf 7181492323))) (node (node (lf 385041) (lf 3195205) (lf 385041) (lf 385041)) (node (lf 11745452195) (lf 8412679151501408124952) (lf 11745452195) (lf 11745452195)) (node (lf 114912455614601) (lf 131955757547606) (lf 114912455614601) (lf 114912455614601)) (node (lf 130307900334251) (lf 6272631657866327261206) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 29139004497941) (lf 3359091) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953460911) (lf 1080983764853276700) (lf 12953460911) (lf 12953460911)) (node (lf 62127843385361) (lf 9372063008604333998182) (lf 62127843385361) (lf 62127843385361)) (node (lf 1657386792661942320) (lf 108862791794726) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1269787) (lf 12080021511) (lf 1269787) (lf 1269787)) (node (lf 12013887643) (lf 7379562419573154644020) (lf 12013887643) (lf 12013887643)) (node (lf 66526426767385) (lf 16443228222) (lf 66526426767385) (lf 66526426767385)) (node (lf 1153058410315284696) (lf 7969930296323065118788) (lf 1153058410315284696) (lf 1153058410315284696)))) (node (node (node (lf 13221568645) (lf 3391773) (lf 13221568645) (lf 13221568645)) (node (lf 10773348923200854310916) (lf 1144031962157006934) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1459221259480481796) (lf 117660629778496) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 195719848542276) (lf 91268860657676) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 1302663) (lf 3342667) (lf 1302663) (lf 1302663)) (node (lf 95119232770189) (lf 900814488306286620) (lf 95119232770189) (lf 95119232770189)) (node (lf 12175256455500754599946) (lf 126459138850916) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1974509) (lf 7969849206241004863510) (lf 1974509) (lf 1974509))) (node (node (lf 47832447049751) (lf 3408255) (lf 47832447049751) (lf 47832447049751)) (node (lf 3557187619) (lf 7084369473998944649260) (lf 3557187619) (lf 3557187619)) (node (lf 132506252353681) (lf 1103496267042521096) (lf 132506252353681) (lf 132506252353681)) (node (lf 974899) (lf 130853293113386) (lf 974899) (lf 974899))) (node (node (lf 1946329101) (lf 963870381587218443) (lf 1946329101) (lf 1946329101)) (node (lf 69823350956079) (lf 131953475846196) (lf 69823350956079) (lf 69823350956079)) (node (lf 1117012018962432152) (lf 1103512763877933126) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 140754603131118))) (node (node (node (lf 1630343) (lf 3195179) (lf 1630343) (lf 1630343)) (node (lf 1368103) (lf 819738698689249304) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768226848774) (lf 9150611986836148224064) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16577847527) (lf 84672327663636) (lf 16577847527) (lf 16577847527))) (node (node (lf 5436088337) (lf 3162463) (lf 5436088337) (lf 5436088337)) (node (lf 3288719399) (lf 864791188308672540) (lf 3288719399) (lf 3288719399)) (node (lf 13624713357) (lf 8855419057754612645974) (lf 13624713357) (lf 13624713357)) (node (lf 69826438324303) (lf 7674737332057157451802) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7896026205551489900678) (lf 981868290710913048) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 169328347856916) (lf 8412616112101741101100) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232775721031) (lf 16442900502) (lf 52232775721031) (lf 52232775721031)) (node (lf 2040053) (lf 118760007204926) (lf 2040053) (lf 2040053))) (node (node (lf 12819095707) (lf 13422878792) (lf 12819095707) (lf 12819095707)) (node (lf 12819292335) (lf 105565330604086) (lf 12819292335) (lf 12819292335)) (node (lf 69825498701915) (lf 5903651732698609958920) (lf 69825498701915) (lf 69825498701915)) (lf 3162371)))) (node (node (node (node (lf 1106053) (lf 3178765) (lf 1106053) (lf 1106053)) (node (lf 123708011454617) (lf 15033171979) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197630113) (lf 139650191573046) (lf 141300197630113) (lf 141300197630113)) (node (lf 123709622460577) (lf 130851011411976) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1400971) (lf 3522871) (lf 1400971) (lf 1400971)) (node (lf 1351817) (lf 9371846792941266337816) (lf 1351817) (lf 1351817)) (node (lf 44535120437257) (lf 8634112164368642523208) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876169) (lf 9932881940) (lf 1876169) (lf 1876169))) (node (node (lf 10134659219) (lf 3441003) (lf 10134659219) (lf 10134659219)) (node (lf 35737416622125) (lf 15033171996) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449731143) (lf 9372063002007264231514) (lf 7449731143) (lf 7449731143)) (node (lf 140203773452463) (lf 130852890460196) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 119307817394327) (lf 128649974218763) (lf 119307817394327) (lf 119307817394327)) (node (lf 855784546461073558) (lf 9150611975841031946284) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1108004270018969750) (lf 1103489671985922086) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 17114783927) (lf 7969876249829001691198) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1409359877) (lf 3211543) (lf 1409359877) (lf 1409359877)) (node (lf 15235080355) (lf 16107044875) (lf 15235080355) (lf 15235080355)) (node (lf 14161584323) (lf 9371954895824997842998) (lf 14161584323) (lf 14161584323)) (node (lf 15504023779) (lf 7305577262904345001996) (lf 15504023779) (lf 15504023779))) (node (node (lf 385055) (lf 3211591) (lf 385055) (lf 385055)) (node (lf 1417261) (lf 8412697165899917639704) (lf 1417261) (lf 1417261)) (node (lf 119311039013061) (lf 125358956118106) (lf 119311039013061) (lf 119311039013061)) (node (lf 131407411765419) (lf 93468555034646) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10182836931262867980292) (lf 3375481) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11879686289) (lf 1080989262411497500) (lf 11879686289) (lf 11879686289)) (node (lf 101553901350691461298454544) (lf 9372063014101892137072) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175194321) (lf 11140841510) (lf 16175194321) (lf 16175194321))) (node (node (lf 10671579283) (lf 963869285632622644) (lf 10671579283) (lf 10671579283)) (node (lf 103366039781530) (lf 9150449850652492824628) (lf 103366039781530) (lf 103366039781530)) (node (lf 12691900407449987383320) (lf 16443375696) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 2007277))) (node (node (node (lf 11074183301) (lf 3277089) (lf 11074183301) (lf 11074183301)) (node (lf 15369281699) (lf 1026943867054456839) (lf 15369281699) (lf 15369281699)) (node (lf 15369576645) (lf 126456722931776) (lf 15369576645) (lf 15369576645)) (node (lf 15369789637) (lf 107761535320076) (lf 15369789637) (lf 15369789637))) (node (node (lf 1695903) (lf 3260753) (lf 1695903) (lf 1695903)) (node (lf 103915728511117) (lf 1035922479140667420) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893198019) (lf 139653278580836) (lf 13893198019) (lf 13893198019)) (node (lf 1941677) (lf 7969885235038023893014) (lf 1941677) (lf 1941677))) (node (node (lf 84023517546408279848181766) (lf 83571943604235) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12282405043) (lf 8264961094718503436332) (lf 12282405043) (lf 12282405043)) (node (lf 5839151171) (lf 1103472078054785036) (lf 5839151171) (lf 5839151171)) (node (lf 1666396739890462770) (lf 108863462883376) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 2214846487) (lf 1080963973643681803) (lf 2214846487) (lf 2214846487)) (node (lf 11732417495893667069982) (lf 8855401024664405458996) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6107586635) (lf 1103512765085892696) (lf 6107586635) (lf 6107586635)) (lf 140204243271870))) (node (node (node (lf 9740205138888510980100) (lf 3440941) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10847144907794593103878) (lf 1080947480969052184) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127008023060679) (lf 123158724870216) (lf 127008023060679) (lf 127008023060679)) (node (lf 15503777959) (lf 87970862596116) (lf 15503777959) (lf 15503777959))) (node (node (lf 11879456909) (lf 3318163) (lf 11879456909) (lf 11879456909)) (node (lf 4228243499) (lf 981884780365135900) (lf 4228243499) (lf 4228243499)) (node (lf 15906513037) (lf 8855446079352376918102) (lf 15906513037) (lf 15906513037)) (node (lf 110620845065368920025317422) (lf 7969741125347505913888) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 13745439023113) (lf 1080947480969019403) (lf 13745439023113) (lf 13745439023113)) (node (lf 1098981675319574692) (lf 117659287601196) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 47834326425623) (lf 1103500666028621846) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523817079) (lf 118760409858116) (lf 8523817079) (lf 8523817079))) (node (node (lf 35736342749209) (lf 1026930675263766600) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114325151) (lf 9150449851752004452406) (lf 17114325151) (lf 17114325151)) (node (lf 69825364418639) (lf 7231862342004387381256) (lf 69825364418639) (lf 69825364418639)) (lf 3260675))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 155653) (lf 155653)) (node (lf 35736342700049) (lf 1080973869248479243) (lf 35736342700049) (lf 35736342700049)) (node (lf 35738356162593) (lf 8633977046484216512566) (lf 35738356162593) (lf 35738356162593)) (node (lf 6510338137) (lf 91268592222216) (lf 6510338137) (lf 6510338137))) (node (node (lf 10268844169) (lf 3244337) (lf 10268844169) (lf 10268844169)) (node (lf 12282355879) (lf 98966247473176) (lf 12282355879) (lf 12282355879)) (node (lf 8486466154191170060422) (lf 136352864600136) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15504023753) (lf 90169885884436) (lf 15504023753) (lf 15504023753))) (node (node (lf 11879587985) (lf 3424613) (lf 11879587985) (lf 11879587985)) (node (lf 11879702699) (lf 1080963973643681820) (lf 11879702699) (lf 11879702699)) (node (lf 129755929673868) (lf 9372062999808240975958) (lf 129755929673868) (lf 129755929673868)) (node (lf 132507192090831) (lf 118757993938976) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 18143619751945) (lf 98965375057948) (lf 18143619751945) (lf 18143619751945)) (node (lf 1499191) (lf 128654404042796) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 16442982432) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800663) (lf 118760544075846) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1204359) (lf 3326221) (lf 1204359) (lf 1204359)) (node (lf 1008911880453079184) (lf 15301959780) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1153027620231053472) (lf 8855401025763917086774) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 140752589619360) (lf 7674728314962298044424) (lf 140752589619360) (lf 140752589619360))) (node (node (lf 9887652990688889487364) (lf 3375425) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 10994466657705893576714) (lf 126454038577176) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12101460473106039095304) (lf 9372026963314640552008) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1925227) (lf 891794096388620308) (lf 1925227) (lf 1925227))) (node (node (lf 12013723795) (lf 3342703) (lf 12013723795) (lf 12013723795)) (node (lf 62125695672337) (lf 16643981340) (lf 62125695672337) (lf 62125695672337)) (node (lf 13893198023) (lf 9372026976508780085344) (lf 13893198023) (lf 13893198023)) (node (lf 9372026984762097385646) (lf 8781541981979301953572) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 119307817394313) (lf 11543085063) (lf 119307817394313) (lf 119307817394313)) (node (lf 9076653868811560468630) (lf 7084369478396991160372) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348761) (lf 16443113520) (lf 53332287348761) (lf 53332287348761)) (node (lf 2039929) (lf 891817186132803646) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4630618117) (lf 3408153) (lf 4630618117) (lf 4630618117)) (node (lf 55528357404707) (lf 17046683655) (lf 55528357404707) (lf 55528357404707)) (node (lf 14161633475) (lf 109964048269376) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 82472767504396) (lf 15504007363) (lf 15504007363))) (node (node (lf 1187975) (lf 3457353) (lf 1187975) (lf 1187975)) (node (lf 11068262641749675245580) (lf 8634112137980363456536) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 13490495625) (lf 139652607492186) (lf 13490495625) (lf 13490495625)) (node (lf 1062978719843958954) (lf 108861718052886) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 98966248267922) (lf 3506553) (lf 98966248267922) (lf 98966248267922)) (node (lf 12953460881) (lf 1144046255204073500) (lf 12953460881) (lf 12953460881)) (node (lf 15101206729) (lf 1103475376321282056) (lf 15101206729) (lf 15101206729)) (node (lf 132507057660081) (lf 7674737338654227218470) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 18143888236565) (lf 900819990092513334) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953559221) (lf 9371846808334429126708) (lf 12953559221) (lf 12953559221)) (node (lf 136903762043033) (lf 1103490773510832196) (lf 136903762043033) (lf 136903762043033)) (lf 69826438225983))) (node (node (node (lf 73735) (lf 3162407) (lf 73735) (lf 73735)) (node (lf 15369347237) (lf 1117015861950873696) (lf 15369347237) (lf 15369347237)) (node (lf 56629748359235) (lf 8043744292016778559552) (lf 56629748359235) (lf 56629748359235)) (node (lf 1892455) (lf 130851279847436) (lf 1892455) (lf 1892455))) (node (node (lf 2214731789) (lf 3342675) (lf 2214731789) (lf 2214731789)) (node (lf 8707709976289488486564) (lf 864790088797028380) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15772377291) (lf 131957099724906) (lf 15772377291) (lf 15772377291)) (node (lf 69826572574823) (lf 91269800181786) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 118208171548823) (lf 819738704125280280) (lf 118208171548823) (lf 118208171548823)) (node (lf 12282388643) (lf 105564659515436) (lf 12282388643) (lf 12282388643)) (node (lf 14698602707) (lf 1103472078591655956) (lf 14698602707) (lf 14698602707)) (node (lf 2023651) (lf 7305766433879904206896) (lf 2023651) (lf 2023651))) (node (node (lf 4228112407) (lf 12885426183) (lf 4228112407) (lf 4228112407)) (node (lf 12953575583) (lf 8486511179185817124916) (lf 12953575583) (lf 12953575583)) (node (lf 14698496154) (lf 5682263782215928414216) (lf 14698496154) (lf 14698496154)) (lf 17249018097)))) (node (node (node (node (lf 155659) (lf 3383707) (lf 155659) (lf 155659)) (node (lf 87046201075363972919820304) (lf 14362001415) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 175926222913568) (lf 119858981978166) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332690018337) (lf 104462731952136) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1138699) (lf 3391797) (lf 1138699) (lf 1138699)) (node (lf 11879637157) (lf 8633895965198249279512) (lf 11879637157) (lf 11879637157)) (node (lf 44535120453701) (lf 8486484168583169130568) (lf 44535120453701) (lf 44535120453701)) (node (lf 1974503) (lf 96766955749396) (lf 1974503) (lf 1974503))) (node (node (lf 1204243) (lf 3359079) (lf 1204243) (lf 1204243)) (node (lf 11745452199) (lf 13422362652) (lf 11745452199) (lf 11745452199)) (node (lf 5436465223) (lf 9150593986731289870426) (lf 5436465223) (lf 5436465223)) (node (lf 140203907735727) (lf 8781397866791225835556) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10330573015638421454868) (lf 109955994845191) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 65424633159703) (lf 8412697176895033917484) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415255) (lf 16443015204) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986667575) (lf 130855440597066) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1597579) (lf 3260687) (lf 1597579) (lf 1597579)) (node (lf 2885984291) (lf 15436177510) (lf 2885984291) (lf 2885984291)) (node (lf 5033730115) (lf 8412697182392592056374) (lf 5033730115) (lf 5033730115)) (node (lf 6913040483) (lf 7674737322161552801800) (lf 6913040483) (lf 6913040483))) (node (node (lf 11610988677) (lf 3522881) (lf 11610988677) (lf 11610988677)) (node (lf 11611234467) (lf 139648178307096) (lf 11611234467) (lf 11611234467)) (node (lf 110514274869385) (lf 125358687682646) (lf 110514274869385) (lf 110514274869385)) (node (lf 1630363545428901930) (lf 84672461881366) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1220629) (lf 3457393) (lf 1220629) (lf 1220629)) (node (lf 11216124835161333678096) (lf 1026940568519524380) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1712209) (lf 9150639029324633423974) (lf 1712209) (lf 1712209)) (node (lf 202317723713616) (lf 7305703377987562766374) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 972861642219094152) (lf 1026915279751708683) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12819259563) (lf 8412535051706494795828) (lf 12819259563) (lf 12819259563)) (node (lf 66526963769417) (lf 1103496269726875696) (lf 66526963769417) (lf 66526963769417)) (node (lf 25233924184) (lf 7674737355146901635140) (lf 25233924184) (lf 25233924184)))) (node (node (node (lf 9463472261) (lf 3244315) (lf 9463472261) (lf 9463472261)) (node (lf 55528357404677) (lf 1035945571099918422) (lf 55528357404677) (lf 55528357404677)) (node (lf 55530236715075) (lf 8855337980866691924032) (lf 55530236715075) (lf 55530236715075)) (node (lf 8634112179769926238370) (lf 7305631306099873546252) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1302667) (lf 3244363) (lf 1302667) (lf 1302667)) (node (lf 1351106279510409228) (lf 810742494416699420) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14564270217) (lf 131956428636256) (lf 14564270217) (lf 14564270217)) (node (lf 1941739) (lf 10067099670) (lf 1941739) (lf 1941739))) (node (node (lf 1237015) (lf 3416479) (lf 1237015) (lf 1237015)) (node (lf 8855301943827497320592) (lf 8043591158634331406380) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16174948497) (lf 1103489669972656136) (lf 16174948497) (lf 16174948497)) (node (lf 141303419117745) (lf 107763548586026) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 18143888187405) (lf 12214255627) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356211759) (lf 125356405981236) (lf 35738356211759) (lf 35738356211759)) (node (lf 1117015867454570696) (lf 1103492972668338246) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 141304358953199))) (node (node (node (lf 1122439) (lf 3309863) (lf 1122439) (lf 1122439)) (node (lf 125906229502117) (lf 1144039658134208523) (lf 125906229502117) (lf 125906229502117)) (node (lf 98530627489893313900199942) (lf 8634085138372831739968) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13208400238163494748198) (lf 82473304375316) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 3288473609) (lf 3277145) (lf 3288473609) (lf 3288473609)) (node (lf 8707709976289488437388) (lf 1035926877187244060) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027415749) (lf 139654083887216) (lf 14027415749) (lf 14027415749)) (node (lf 69826438324327) (lf 10335535130) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 6715326495144419672198) (lf 10200743947) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1482805) (lf 9371810775139363586092) (lf 1482805) (lf 1482805)) (node (lf 14698569875) (lf 1103500665894404116) (lf 14698569875) (lf 14698569875)) (node (lf 1859763) (lf 8781623053369664536624) (lf 1859763) (lf 1859763))) (node (node (lf 10805829783) (lf 963875882433953856) (lf 10805829783) (lf 10805829783)) (node (lf 140200686117047) (lf 9150666023434607001652) (lf 140200686117047) (lf 140200686117047)) (node (lf 794653) (lf 82472499068936) (lf 794653) (lf 794653)) (lf 17248952513)))) (node (node (node (node (lf 548883) (lf 3260681) (lf 548883) (lf 548883)) (node (lf 123708011454623) (lf 14630871130) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197744817) (lf 128655075131446) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510223393) (lf 114358336749576) (lf 6510223393) (lf 6510223393))) (node (node (lf 614411) (lf 3359031) (lf 614411) (lf 614411)) (node (lf 1368201) (lf 9150449835259330035736) (lf 1368201) (lf 1368201)) (node (lf 44535120453641) (lf 8486529204579442917448) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175112393) (lf 111060607123476) (lf 16175112393) (lf 16175112393))) (node (node (lf 1812127763) (lf 3539303) (lf 1812127763) (lf 1812127763)) (node (lf 16040452263) (lf 1080973869248479260) (lf 16040452263) (lf 16040452263)) (node (lf 6375989323) (lf 9371972930014716657754) (lf 6375989323) (lf 6375989323)) (node (lf 140203773485263) (lf 114360215797796) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 84122774184073) (lf 229387) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015642841239) (lf 8486511174787770613804) (lf 105015642841239) (lf 105015642841239)) (node (lf 972895731106496662) (lf 1103492970386636836) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16712130743) (lf 130856380121176) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 7158066364012550996100) (lf 3227925) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15235063971) (lf 15704612970) (lf 15235063971) (lf 15235063971)) (node (lf 6644359235) (lf 8412724203990356328502) (lf 6644359235) (lf 6644359235)) (node (lf 6913024067) (lf 7969930263337716285448) (lf 6913024067) (lf 6913024067))) (node (node (lf 647185) (lf 3227973) (lf 647185) (lf 647185)) (node (lf 15772016811) (lf 8634040080386325397528) (lf 15772016811) (lf 15772016811)) (node (lf 14564270279) (lf 136353804124246) (lf 14564270279) (lf 14564270279)) (node (lf 130307900137643) (lf 6493992586751244533782) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 29139004465157) (lf 3391859) (lf 29139004465157) (lf 29139004465157)) (node (lf 16174686383) (lf 1117012562409111580) (lf 16174686383) (lf 16174686383)) (node (lf 12396644407632502259728) (lf 9150666053121420951658) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 202317723467824) (lf 111061815083046) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10404098780955983101962) (lf 12080701492) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 104466222563498) (lf 105565196386356) (lf 104466222563498) (lf 104466222563498)) (node (lf 12691792317210438467608) (lf 16443277380) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2105589) (lf 909835982688829510) (lf 2105589) (lf 2105589)))) (node (node (node (lf 10000375941) (lf 3178785) (lf 10000375941) (lf 10000375941)) (node (lf 10773348927598900822020) (lf 1026940568519524359) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1459221259681832964) (lf 119859653066816) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 195719848542244) (lf 7453232280287582666764) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1433735) (lf 3178833) (lf 1433735) (lf 1433735)) (node (lf 103915460059277) (lf 11543085084) (lf 103915460059277) (lf 103915460059277)) (node (lf 12175328513094792527882) (lf 128658162139236) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175177901) (lf 855766398881218582) (lf 16175177901) (lf 16175177901))) (node (node (lf 84022336846697872777953286) (lf 3441023) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3557187603) (lf 7379517379178834346028) (lf 3557187603) (lf 3557187603)) (node (lf 8855446076609906933904) (lf 1103500665089097736) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 811091) (lf 7453376411968333201450) (lf 811091) (lf 811091))) (node (node (lf 10477894764999764770828) (lf 1008906378532012043) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 69823350956063) (lf 136351522422836) (lf 69823350956063) (lf 69823350956063)) (node (lf 1117015867454455960) (lf 1103500669518282826) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 1153061708850118846))) (node (node (node (lf 1122313) (lf 3244331) (lf 1122313) (lf 1122313)) (node (lf 56628540137507) (lf 10200776728) (lf 56628540137507) (lf 56628540137507)) (node (lf 98531217821735768159698950) (lf 9371972915721065496640) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911047) (lf 7305604288900155785236) (lf 16040911047) (lf 16040911047))) (node (node (lf 5436219409) (lf 3211615) (lf 5436219409) (lf 5436219409)) (node (lf 4228259887) (lf 900819985864507420) (lf 4228259887) (lf 4228259887)) (node (lf 15906463885) (lf 9150566962934502342742) (lf 15906463885) (lf 15906463885)) (node (lf 69826438324271) (lf 7969885237237047148570) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7896026205551422750854) (lf 1008889888475185176) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 169328347742228) (lf 8486403088396713525292) (lf 169328347742228) (lf 169328347742228)) (node (lf 52232775720983) (lf 1103489670912180246) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007269) (lf 130854635290686) (lf 2007269) (lf 2007269))) (node (node (lf 12819095703) (lf 13422911560) (lf 12819095703) (lf 12819095703)) (node (lf 12819292319) (lf 8043645207327418089526) (lf 12819292319) (lf 12819292319)) (node (lf 69825498701911) (lf 84671522357256) (lf 69825498701911) (lf 69825498701911)) (lf 3187075)))) (node (node (node (node (lf 1138821) (lf 3195149) (lf 1138821) (lf 1138821)) (node (lf 123708011454609) (lf 15033524320) (lf 123708011454609) (lf 123708011454609)) (node (lf 869299194305052832) (lf 8043744286519220420662) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 141302345441441) (lf 7231979435594699227144) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 1663115) (lf 3162431) (lf 1663115) (lf 1663115)) (node (lf 1450121) (lf 117657945423896) (lf 1450121) (lf 1450121)) (node (lf 48933166948361) (lf 8855473093253559795784) (lf 48933166948361) (lf 48933166948361)) (node (lf 2040049) (lf 130851816718356) (lf 2040049) (lf 2040049))) (node (node (lf 10403094675) (lf 3457387) (lf 10403094675) (lf 10403094675)) (node (lf 62125695688749) (lf 15301640220) (lf 62125695688749) (lf 62125695688749)) (node (lf 7449862223) (lf 9371972933313251541088) (lf 7449862223) (lf 7449862223)) (node (lf 9372026984762366017742) (lf 7969849213937586257956) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 119307280507017) (lf 131948911755275) (lf 119307280507017) (lf 119307280507017)) (node (lf 1107989974220161190) (lf 9150620983040286703660) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1108003719927611542) (lf 1103490771497566246) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577781975) (lf 8781532989073698357310) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 2483101701) (lf 3227927) (lf 2483101701) (lf 2483101701)) (node (lf 15235113123) (lf 16107266160) (lf 15235113123) (lf 15235113123)) (node (lf 15235326147) (lf 9371972910223507357750) (lf 15235326147) (lf 15235326147)) (node (lf 15772459235) (lf 666609716973174796) (lf 15772459235) (lf 15772459235))) (node (node (lf 647199) (lf 3227975) (lf 647199) (lf 647199)) (node (lf 26941055131685) (lf 8412724187497681911832) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027399365) (lf 126458467762266) (lf 14027399365) (lf 14027399365)) (node (lf 129207851638955) (lf 96767089967126) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 99516071190675) (lf 3408249) (lf 99516071190675) (lf 99516071190675)) (node (lf 16174686381) (lf 1053968763756265500) (lf 16174686381) (lf 16174686381)) (node (lf 15101206735) (lf 1103458883646619656) (lf 15101206735) (lf 15101206735)) (node (lf 16175194289) (lf 130853024677926) (lf 16175194289) (lf 16175194289))) (node (node (lf 120407194820755) (lf 1026919677798285323) (lf 120407194820755) (lf 120407194820755)) (node (lf 104465551409306) (lf 9371810779537410097204) (lf 104465551409306) (lf 104465551409306)) (node (lf 123709622509769) (lf 16443441240) (lf 123709622509769) (lf 123709622509769)) (lf 2007229))) (node (node (node (lf 13221666949) (lf 3326241) (lf 13221666949) (lf 13221666949)) (node (lf 99517413499043) (lf 1035951068658057312) (lf 99517413499043) (lf 99517413499043)) (node (lf 13490495621) (lf 128655746220096) (lf 13490495621) (lf 13490495621)) (node (lf 15369789605) (lf 108861046964236) (lf 15369789605) (lf 15369789605))) (node (node (lf 1695919) (lf 3293521) (lf 1695919) (lf 1695919)) (node (lf 130304007577741) (lf 1053936877918584860) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698537163) (lf 128658296356966) (lf 14698537163) (lf 14698537163)) (node (lf 1957999) (lf 891795195900248086) (lf 1957999) (lf 1957999))) (node (node (lf 84023517546408279781031942) (lf 100064618266635) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1482931) (lf 8412535047308448284716) (lf 1482931) (lf 1482931)) (node (lf 5839151123) (lf 16442818572) (lf 5839151123) (lf 5839151123)) (node (lf 2023669) (lf 114361021104176) (lf 2023669) (lf 2023669))) (node (node (lf 4228128799) (lf 1116992772206690358) (lf 4228128799) (lf 4228128799)) (node (lf 11732696719620923834398) (lf 9371909858729212428340) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 52232909840411) (lf 5460866824533992112136) (lf 52232909840411) (lf 52232909840411)) (lf 17249067257))) (node (node (node (lf 9740205143286557491204) (lf 3457325) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10847144912193109417990) (lf 94568200896536) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 127008023044291) (lf 125357748158536) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143526599) (lf 7231844334202947633172) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14026940557) (lf 3342687) (lf 14026940557) (lf 14026940557)) (node (lf 7449468971) (lf 1008906378532012060) (lf 7449468971) (lf 7449468971)) (node (lf 15906414733) (lf 9150593984532266614870) (lf 15906414733) (lf 15906414733)) (node (lf 110621361578709332567638062) (lf 96767761055776) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 48929945346069) (lf 1116976279532273688) (lf 48929945346069) (lf 48929945346069)) (node (lf 1098981675319574676) (lf 119858310889516) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 52232641372183) (lf 16442933274) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147495) (lf 13154107460) (lf 8121147495) (lf 8121147495))) (node (node (lf 35736342732825) (lf 1035937874518523976) (lf 35736342732825) (lf 35736342732825)) (node (lf 140200551833775) (lf 109963377180726) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825364418591) (lf 7305649318299359805448) (lf 69825364418591) (lf 69825364418591)) (lf 3293443))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 286725) (lf 286725)) (node (lf 53330676293657) (lf 1144024264971190279) (lf 53330676293657) (lf 53330676293657)) (node (lf 175926223028272) (lf 9150485880549023481910) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510338129) (lf 8781397851398063046664) (lf 6510338129) (lf 6510338129))) (node (node (lf 13490069641) (lf 3260721) (lf 13490069641) (lf 13490069641)) (node (lf 15503646887) (lf 100065759117336) (lf 15503646887) (lf 15503646887)) (node (lf 8486466157489772093574) (lf 139651399532616) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1892581) (lf 738671709057744916) (lf 1892581) (lf 1892581))) (node (node (lf 14027071633) (lf 3457381) (lf 14027071633) (lf 14027071633)) (node (lf 11879702695) (lf 1144014369366392860) (lf 11879702695) (lf 11879702695)) (node (lf 129756332327052) (lf 8412724223781565628506) (lf 129756332327052) (lf 129756332327052)) (node (lf 132507192090799) (lf 130852622024736) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 48930482233365) (lf 100059182235659) (lf 48930482233365) (lf 48930482233365)) (node (lf 34638307680295) (lf 131952938975276) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311441748119) (lf 1103489671583268896) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800631) (lf 13288325190) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1335431) (lf 3162383) (lf 1335431) (lf 1335431)) (node (lf 1008911880453030032) (lf 15435874311) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1153027620096835744) (lf 9150548930943806783542) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 140752589553824) (lf 7969876220142187741192) (lf 140752589553824) (lf 140752589553824))) (node (node (lf 9887652997286160605194) (lf 3408193) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 90068884478223274941366282) (lf 128653061865496) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912455614661) (lf 9372062992111659581512) (lf 114912455614661) (lf 114912455614661)) (node (lf 61030076604459) (lf 909808494898135060) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14161207443) (lf 3375473) (lf 14161207443) (lf 14161207443)) (node (lf 62126769446929) (lf 17046683676) (lf 62126769446929) (lf 62126769446929)) (node (lf 16040714443) (lf 9372063005305799114848) (lf 16040714443) (lf 16040714443)) (node (lf 9372022478413690945710) (lf 7969930278730879074340) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 720660063086346376) (lf 11543830572) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12819341483) (lf 7379517383576880857140) (lf 12819341483) (lf 12819341483)) (node (lf 66526426882121) (lf 1103486374122078256) (lf 66526426882121) (lf 66526426882121)) (node (lf 206716307161176) (lf 8781541996272953114686) (lf 206716307161176) (lf 206716307161176)))) (node (node (node (lf 2483200005) (lf 3490073) (lf 2483200005) (lf 2483200005)) (node (lf 55528894275619) (lf 17046757502) (lf 55528894275619) (lf 55528894275619)) (node (lf 15235375299) (lf 8043681241621995257920) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 7305604284502109274124) (lf 15504007331) (lf 15504007331))) (node (node (lf 1302673) (lf 3490121) (lf 1302673) (lf 1302673)) (node (lf 1351106279510458404) (lf 9371981900930087698456) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14564335817) (lf 125359358771296) (lf 14564335817) (lf 14564335817)) (node (lf 1071985919098699946) (lf 111060741341206) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 810731505810817156) (lf 3539321) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16174817457) (lf 6715425585324827770924) (lf 16174817457) (lf 16174817457)) (node (lf 16174948553) (lf 1103478674856214536) (lf 16174948553) (lf 16174948553)) (node (lf 17248952529) (lf 8781541983078813581350) (lf 17248952529) (lf 17248952529))) (node (node (lf 18143888236557) (lf 900819985864507403) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953559213) (lf 117659824472116) (lf 12953559213) (lf 12953559213)) (node (lf 136904298930377) (lf 1103496271069052996) (lf 136904298930377) (lf 136904298930377)) (lf 1720444884563640414))) (node (node (node (lf 188423) (lf 3211559) (lf 188423) (lf 188423)) (node (lf 12148056197) (lf 1144037459715145824) (lf 12148056197) (lf 12148056197)) (node (lf 56630151028807) (lf 9150548936441364922432) (lf 56630151028807) (lf 56630151028807)) (node (lf 61029808136231) (lf 7305766414088694906892) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 3288473613) (lf 3359063) (lf 3288473613) (lf 3288473613)) (node (lf 8707655931444491223180) (lf 900818886352863260) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 129207314800843) (lf 136355146301546) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856897103) (lf 108861986488346) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 118209782161559) (lf 900803493189845003) (lf 118209782161559) (lf 118209782161559)) (node (lf 12282388627) (lf 8633941012189639344172) (lf 12282388627) (lf 12282388627)) (node (lf 14430134467) (lf 1103473178103300116) (lf 14430134467) (lf 14430134467)) (node (lf 2023635) (lf 7305793455477668479024) (lf 2023635) (lf 2023635))) (node (node (lf 6375596055) (lf 12886007872) (lf 6375596055) (lf 6375596055)) (node (lf 17114341567) (lf 8855446060660679245876) (lf 17114341567) (lf 17114341567)) (node (lf 120410617757850) (lf 5903624711100845686792) (lf 120410617757850) (lf 120410617757850)) (lf 17249018081)))) (node (node (node (node (lf 286731) (lf 3178761) (lf 286731) (lf 286731)) (node (lf 87046201075363972919787536) (lf 14362402902) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115691421873) (lf 123157516910646) (lf 106115691421873) (lf 106115691421873)) (node (lf 53332689952801) (lf 107761266884616) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 106507) (lf 3424565) (lf 106507) (lf 106507)) (node (lf 11208532105) (lf 9371765728147973521432) (lf 11208532105) (lf 11208532105)) (node (lf 48933166964805) (lf 9150566955237920948296) (lf 48933166964805) (lf 48933166964805)) (node (lf 2040039) (lf 104463537258516) (lf 2040039) (lf 2040039))) (node (node (lf 1543675923) (lf 3408231) (lf 1543675923) (lf 1543675923)) (node (lf 12819226795) (lf 981894675969933340) (lf 12819226795) (lf 12819226795)) (node (lf 6376005711) (lf 8486529214475047567450) (lf 6376005711) (lf 6376005711)) (node (lf 140203773485287) (lf 7305703376888051138596) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10330573011789929414664) (lf 109955994845195) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11437512784544503578662) (lf 8486484153190006341676) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 118211661586583) (lf 1103486373316771876) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114800375) (lf 118761215164496) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1335443) (lf 3293455) (lf 1335443) (lf 1335443)) (node (lf 2886000675) (lf 15704342535) (lf 2886000675) (lf 2886000675)) (node (lf 5570601027) (lf 8855419040162426601526) (lf 5570601027) (lf 5570601027)) (node (lf 7181475939) (lf 7969885227341442498568) (lf 7181475939) (lf 7181475939))) (node (node (lf 774698310208405636) (lf 3547567) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 129204227498147) (lf 8043744270026546003992) (lf 129204227498147) (lf 129204227498147)) (node (lf 119311039013063) (lf 126458199326806) (lf 119311039013063) (lf 119311039013063)) (node (lf 1630361895557480490) (lf 87970996813846) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 29138736029715) (lf 3482023) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879702701) (lf 1035947767908483100) (lf 11879702701) (lf 11879702701)) (node (lf 62127843434569) (lf 9371999958209550696550) (lf 62127843434569) (lf 62127843434569)) (node (lf 202317723713584) (lf 104464745218086) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 972865490711134344) (lf 1053936877918584843) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12819259547) (lf 8855256909476329340980) (lf 12819259547) (lf 12819259547)) (node (lf 53332287234073) (lf 1103500667773452336) (lf 53332287234073) (lf 53332287234073)) (node (lf 16712130777) (lf 7969885260326791331908) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 10000343173) (lf 3277083) (lf 10000343173) (lf 10000343173)) (node (lf 55528894275589) (lf 1080981567373705302) (lf 55528894275589) (lf 55528894275589)) (node (lf 1459205866317692932) (lf 9150485886046581620800) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1876069) (lf 7674566187574735667212) (lf 1876069) (lf 1876069))) (node (node (lf 1433739) (lf 3260747) (lf 1433739) (lf 1433739)) (node (lf 97318390292645) (lf 819749693805658140) (lf 97318390292645) (lf 97318390292645)) (node (lf 7969930299079227113608) (lf 136354475212896) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726061) (lf 130851950936086) (lf 15906726061) (lf 15906726061))) (node (node (lf 47830433718291) (lf 3359103) (lf 47830433718291) (lf 47830433718291)) (node (lf 1466419) (lf 8486313016404165951532) (lf 1466419) (lf 1466419)) (node (lf 132506252353737) (lf 1103490769484300296) (lf 132506252353737) (lf 132506252353737)) (node (lf 9445818464107209818288) (lf 108863060230186) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 2214830101) (lf 12214951990) (lf 2214830101) (lf 2214830101)) (node (lf 35738356211743) (lf 126455917625396) (lf 35738356211743) (lf 35738356211743)) (node (lf 1008925627905540248) (lf 1103496271203270726) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 141304358887615))) (node (node (node (lf 1237127) (lf 3326247) (lf 1237127) (lf 1237127)) (node (lf 125905692565637) (lf 1080992560946429963) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217785703672605851654) (lf 8634103152771341254720) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911075) (lf 7231799298206673846292) (lf 16040911075) (lf 16040911075))) (node (node (lf 5435957257) (lf 3342681) (lf 5435957257) (lf 5435957257)) (node (lf 1433647) (lf 1080962874132037660) (lf 1433647) (lf 1433647)) (node (lf 15906513099) (lf 139654620758136) (lf 15906513099) (lf 15906513099)) (node (lf 61030076833871) (lf 130852219371546) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 7895918115861830975622) (lf 10201686040) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 29140480991253) (lf 109962706092076) (lf 29140480991253) (lf 29140480991253)) (node (lf 981902380672499858) (lf 1103472078725873686) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1728691) (lf 108864402407486) (lf 1728691) (lf 1728691))) (node (node (lf 12819112095) (lf 1008911876090232843) (lf 12819112095) (lf 12819112095)) (node (lf 140200686117039) (lf 9372026952319524274228) (lf 140200686117039) (lf 140200686117039)) (node (lf 191321466421276) (lf 7305586267904576503816) (lf 191321466421276) (lf 191321466421276)) (lf 17248821441)))) (node (node (node (node (lf 548899) (lf 3293449) (lf 548899) (lf 548899)) (node (lf 106113677861009) (lf 15033171975) (lf 106113677861009) (lf 106113677861009)) (node (lf 141300197744801) (lf 131953610063926) (lf 141300197744801) (lf 141300197744801)) (node (lf 53332287299617) (lf 118756383326216) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1155211) (lf 3408183) (lf 1155211) (lf 1155211)) (node (lf 11879620745) (lf 109961363914776) (lf 11879620745) (lf 11879620745)) (node (lf 48933166964745) (lf 8634103157169387765832) (lf 48933166964745) (lf 48933166964745)) (node (lf 1974501) (lf 114359142055956) (lf 1974501) (lf 1974501))) (node (node (lf 3422740499) (lf 3359083) (lf 3422740499) (lf 3422740499)) (node (lf 16040583343) (lf 14362001436) (lf 16040583343) (lf 16040583343)) (node (lf 7449731147) (lf 9150639022727563657306) (lf 7449731147) (lf 7449731147)) (node (lf 140203773485231) (lf 118758262374436) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 119307280507029) (lf 1138716) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015642742935) (lf 8634085127377715462188) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108004270019068054) (lf 1103500666968145956) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 17114783975) (lf 15972810846) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1089541) (lf 3277077) (lf 1089541) (lf 1089541)) (node (lf 11476983971) (lf 16107044871) (lf 11476983971) (lf 11476983971)) (node (lf 13356277955) (lf 8486511180285328752694) (lf 13356277955) (lf 13356277955)) (node (lf 6913024035) (lf 8781623031379431981064) (lf 6913024035) (lf 6913024035))) (node (node (lf 253963) (lf 3342661) (lf 253963) (lf 253963)) (node (lf 15771984035) (lf 9371909843336049639448) (lf 15771984035) (lf 15771984035)) (node (lf 119310502125705) (lf 139652339056726) (lf 119310502125705) (lf 119310502125705)) (node (lf 131407411962059) (lf 91269531746326) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10182728842672787832836) (lf 3424627) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 132504104607919) (lf 1035951066443415580) (lf 132504104607919) (lf 132504104607919)) (node (lf 12396716465226540187664) (lf 9372026982006338224234) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16175194349) (lf 114360350015526) (lf 16175194349) (lf 16175194349))) (node (node (lf 85232590831888008332066826) (lf 12080021515) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 104466222563482) (lf 8486367063997741006900) (lf 104466222563482) (lf 104466222563482)) (node (lf 12691900407449987498008) (lf 16443293766) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 2105581) (lf 7969930297422576746566) (lf 2105581) (lf 2105581)))) (node (node (node (lf 11074117765) (lf 3211553) (lf 11074117765) (lf 11074117765)) (node (lf 11611185315) (lf 1026940568519524363) (lf 11611185315) (lf 11611185315)) (node (lf 13490495683) (lf 123158187999296) (lf 13490495683) (lf 13490495683)) (node (lf 1603336999258325028) (lf 96766418878476) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1695879) (lf 3211601) (lf 1695879) (lf 1695879)) (node (lf 130303739125901) (lf 981879282806915100) (lf 130303739125901) (lf 130303739125901)) (node (lf 12175328519692063694858) (lf 131956697071716) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1941733) (lf 7969876227838769135638) (lf 1941733) (lf 1941733))) (node (node (lf 84023517438318590189256710) (lf 3473791) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3691405347) (lf 100067101294636) (lf 3691405347) (lf 3691405347)) (node (lf 1728595) (lf 134699301978120) (lf 1728595) (lf 1728595)) (node (lf 811059) (lf 7674737340853250474026) (lf 811059) (lf 811059))) (node (node (lf 1302559) (lf 1026920777309929483) (lf 1302559) (lf 1302559)) (node (lf 69823216672815) (lf 139650057355316) (lf 69823216672815) (lf 69823216672815)) (node (lf 1794139) (lf 1103500669920936016) (lf 1794139) (lf 1794139)) (lf 140754603131070))) (node (node (node (lf 9739988966106397196292) (lf 3309867) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 56628540203047) (lf 981868287690506264) (lf 56628540203047) (lf 56628540203047)) (node (lf 118210990497987) (lf 117661166649416) (lf 118210990497987) (lf 118210990497987)) (node (lf 16040911015) (lf 7674539170375017906196) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731940489) (lf 3244383) (lf 9731940489) (lf 9731940489)) (node (lf 7449485359) (lf 12214255644) (lf 7449485359) (lf 7449485359)) (node (lf 15906513093) (lf 9371927891819419615318) (lf 15906513093) (lf 15906513093)) (node (lf 69826438291503) (lf 972862188216320026) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1253401) (lf 1035911486239457304) (lf 1253401) (lf 1253401)) (node (lf 99517816152213) (lf 8633977040986658373676) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106488855) (lf 1103490770423824406) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007221) (lf 108864805060676) (lf 2007221) (lf 2007221))) (node (node (lf 1318945) (lf 963880277192015879) (lf 1318945) (lf 1318945)) (node (lf 17114325175) (lf 8412580088802280210486) (lf 17114325175) (lf 17114325175)) (node (lf 69825498701855) (lf 87970057289736) (lf 69825498701855) (lf 69825498701855)) (lf 3195139)))) (node (node (node (node (lf 1204357) (lf 3244301) (lf 1204357) (lf 1204357)) (node (lf 864779649745617040) (lf 15301640199) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1153027620231151792) (lf 8265105215404137693238) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 141302345375905) (lf 7305766411889671651336) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1155085) (lf 3244351) (lf 1155085) (lf 1155085)) (node (lf 96768164659336) (lf 119856968712216) (lf 96768164659336) (lf 96768164659336)) (node (lf 48933703852041) (lf 9371981927318366765128) (lf 48933703852041) (lf 48933703852041)) (node (lf 1974473) (lf 7674728321559367811092) (lf 1974473) (lf 1974473))) (node (node (lf 12013707411) (lf 3162479) (lf 12013707411) (lf 12013707411)) (node (lf 62126769446959) (lf 15435874332) (lf 62126769446959) (lf 62126769446959)) (node (lf 14027448523) (lf 8855473106447699329120) (lf 14027448523) (lf 14027448523)) (node (lf 9372026984762366017710) (lf 8781532974780047196196) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 88520954912905) (lf 136348502523932) (lf 88520954912905) (lf 88520954912905)) (node (lf 1107989974220161174) (lf 9371999926323713490988) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1777753) (lf 1103500667102363686) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 7453376422963449479230) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630585349) (lf 3277079) (lf 4630585349) (lf 4630585349)) (node (lf 8338730055520019054755) (lf 16643981319) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624729795) (lf 9371981917422762115126) (lf 13624729795) (lf 13624729795)) (node (lf 15369789635) (lf 6051207673089068548108) (lf 15369789635) (lf 15369789635))) (node (node (lf 647215) (lf 3260743) (lf 647215) (lf 647215)) (node (lf 26941055131661) (lf 8634085116382599184408) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912455598217) (lf 128657491050586) (lf 114912455598217) (lf 114912455598217)) (node (lf 1071986469458690250) (lf 7305703369191469744150) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 99516071190661) (lf 3424633) (lf 99516071190661) (lf 99516071190661)) (node (lf 106114751766673) (lf 1080990361923141660) (lf 106114751766673) (lf 106114751766673)) (node (lf 16174948559) (lf 1103464381204840456) (lf 16174948559) (lf 16174948559)) (node (lf 132507191877809) (lf 7969849215037097885734) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14698143899) (lf 1116991672695062580) (lf 14698143899) (lf 14698143899)) (node (lf 1581245) (lf 109963242962996) (lf 1581245) (lf 1581245)) (node (lf 136904298930391) (lf 2007134) (lf 136904298930391) (lf 136904298930391)) (lf 1941693))) (node (node (node (lf 13221798021) (lf 3195173) (lf 13221798021) (lf 13221798021)) (node (lf 125905692565667) (lf 1053965465221333003) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369543813) (lf 131954281152576) (lf 15369543813) (lf 15369543813)) (node (lf 15906676933) (lf 114358605185036) (lf 15906676933) (lf 15906676933))) (node (node (lf 7600842271574581133446) (lf 3342673) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 103915460010125) (lf 1080958476085461020) (lf 103915460010125) (lf 103915460010125)) (node (lf 15772278987) (lf 131956831289446) (lf 15772278987) (lf 15772278987)) (node (lf 62129856929895) (lf 7969930271034297679894) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 100615582834835) (lf 117656804573195) (lf 100615582834835) (lf 100615582834835)) (node (lf 12148170915) (lf 8633895976193365557292) (lf 12148170915) (lf 12148170915)) (node (lf 6107586627) (lf 1103489670241091596) (lf 6107586627) (lf 6107586627)) (node (lf 2007267) (lf 118759067680816) (lf 2007267) (lf 2007267))) (node (node (lf 6375612447) (lf 1144014369366392843) (lf 6375612447) (lf 6375612447)) (node (lf 11732696719070564040734) (lf 8412697181293080428596) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 120410684874907) (lf 5682227753418909384712) (lf 120410684874907) (lf 120410684874907)) (lf 17249067249))) (node (node (node (lf 9740205143287027277830) (lf 3522861) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 88859811120685952352403462) (lf 8264916047727113371672) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127008023109831) (lf 126457259802696) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805726941383) (lf 7305631310497920057364) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10805715081) (lf 3514795) (lf 10805715081) (lf 10805715081)) (node (lf 4228243495) (lf 1026920777309929500) (lf 4228243495) (lf 4228243495)) (node (lf 129756332376260) (lf 9371981935014948159574) (lf 129756332376260) (lf 129756332376260)) (node (lf 110621361578709332299202606) (lf 107762877497376) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 18143619768329) (lf 1143997877296545816) (lf 18143619768329) (lf 18143619768329)) (node (lf 1098977826827436180) (lf 123156845821996) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 103367511432038939215151174) (lf 1103490770692259866) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147479) (lf 130855037943876) (lf 8121147479) (lf 8121147479))) (node (node (lf 53328528777241) (lf 1053952273028038728) (lf 53328528777241) (lf 53328528777241)) (node (lf 140200551833759) (lf 8043681236124437119030) (lf 140200551833759) (lf 140200551833759)) (node (lf 105784551419033653416149022) (lf 7674584199774221926408) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p38937 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39c1618043014144960f680dea247057c0955121886e118288fc47b0b313f7e0298fdea23b0c44393511b8586039c8345119a14209ee034827a905b01b488c40c1905a030288cc5c10b7a022a88bc5c90c514456084852101bd444e85380a4a2230ccc06f510f866a037a41bc921106d439e24a90f6904f03048738826a21b22e4407480380ca025440190eca21724c445788ad0819442610f8624a20f24d448748298182232c4145105812e0274281510380ba050a835c2f920d5440645d88cb9296232a87fc09b060a037a87ec34301bd43d60828220a123180c29a48bd818242440ab482b8182209c41589491272203c45e90f508d913ae04e84eaa1f7235429a50f9893614d287bc72b0a6d43d6004807a90830e2c42050f381f6141a878c039014943be4098874a1db142c0328431092a11ba418c831018143ae06088271292203c03d50e980ca05fc0ab50d78c1e435a873c94911aa14da872c81311b1438e41380c0a0db41b413d4935929a24d43ad50dd80ca4372870c8131109437e075807f80ca01fa86ec03d00ed436e0bf80eb05e6210284ec065210d41de202832c90db183c29d484180ca210447d886d04f2004c00390769083019440b8841213941f6060907d041d420600c80c121021fda43bc8fb10ed22d649c88b49187228c46150a7a14e030286cc82901813f9e0608fe70a69435e060853b1fcf3f9c41350d5a19e1032869c813103d0a9604982a4a1a3237c4518824a0f7025c07d82d920f5433e49f88a88fff1ffc46f50cd97a2432e5538133164143262ce819b0b2524fe4a0893e905f20bc06050c78d1a1c9a862c28d0739415682a8370a18715243a747cb8f0a17d43e550c18ef61ea285fc42720b703e4845494f92a2253c82d50618a46037a432c0f710c9033606380cd20c121c64a48870a17b24e443450bb90b2204e49c8812a15f01a485750b980ce0304848815ca16f10e428350b5811e0b0c05250b386e242c682a87a8a02b013c80a50af807601da82bd0570f5120764a5881ca0cf419c19550ad9f92240284fc09300d208bc84f82a710ce252c43950ab80d2427a854c09701fa02ba853c8271292206a846c0e705860caa432c097009a02ba401c8c30fff030440188308feb219443687f50ffe203c460908ca14b20ac060508da11a01ea851c9391179428643688fb1181427e117827aa13b01dc0028154a13702841949099903a220e4a58882a12f027484ac51f01bd424e84880c0a11f423c060483d927220f2848c83d127220aa847c82d20220552444c7ff11114236004846ea117025c8304839929220e2844c067007a03ac0bf908780ee41960609065101d213e490884ea0e741cc432508583c20552841c94910c9212e4a5884a9173252445c5081929620a283fc855041541f68328854a0f7015c0575079823605b241fc83f124221aa83bc15500ee41d641c90739292203a838c7ff10d941be4a98919929a2462836c86d01821ffc417506b845e09e2834c32920cf030444090659292209a831c299084d418602a80ae925b255c3978807900e24b2406c77b101a1f227e6c52d09fd226e134902490171dec7e6423b9016226a11cc23904761dc2406c80d129d417e0b383a0a0bb1df43d3505b8ef61f2a82cc7ab20af0dcc82ac93d111b2534446504f8eee413a402c93f100a22a4203480d901a24ec3d550538632101a828c78908d215fa827c35b06f941363ca903ea0971dec3d55049846600d2823c7870f952296452889592a22252822c77306ba0df2447c88f08122014454488b929e2544445504386a20dca820c151072140fe3f487b38ee61eca49bc9370eb540f62a6874e908f1e3c3ea48099012211a473c95111cd40ee1db83b906d20ae281cc941111d0cde1a5833701bd1cde39b87c0a06f00bc018864ca06b0c9c102840c861b0c3415c45618ac240ce2278019116225243f950318d9a139427f502f8f8e1cb44a78951124d40b63c383d1071d40ae1db83bb2053026c118830f0571409e04e8525087e13aa812c777078a0dea811c1932043046c0a0501f87860eea44ec949113940763f1901b878e1f0280cc0cb01b6088280bc07309061e74240501580da03fc0cf808aa02722fc808c921107d403e0398525201b120c805c6710cf21dc211ac3c106ba0dea119c233046a1dc22cac79d0b2a01cc2928482a01301cc2928480a00f01b408381a50992022a802c0ff03da066410f5003824215ba800c7650ed6165a7ffc50b0a713ff6018843b087a05241bb87709ff703fc0f6819904413fe607f806d034a130c0454ff783421752479c94911e53fd60c98ff38236050a113c0c501a60892111c227018e088a7f8c7730f1e1eca7f7c0d904493fb620c8feb820a0d327f4c53511723f9e4a488d48b37166c3b385949fcb187c3e04fe38a4201cc253843709053f6e2908fda9fc301b429084b309053f7e0368103097e022a7eec521096612027edc4b30aa93f663d486551faf24f4481c94d12053f563b08fd38db61f027e8c76f0ece0a1c1d045518ede1d9c0f881f3073d15062a0855101bd3f3e3bd86810dba3f363d487c91f9724ec7e4c951129d3f1e3bf85ab0f5504a609481c29f8b33342d18cb29f871e043d54fc18f563efe3a983709f7b0c8c39a4fbb846e0c341454fb986460b1a250c4690941) (ReplayFast.packedGroup 6 0x235a8a5c7752295484e3f687c0a423112c329463f8c8218fc01a520f8ece178287ec09501261ab2198c33121f948361e187c0a4171c3406f5209a19e1022903c3230591481618b8720a4070ea43e05201879610228ffc2b10d8147f615883b4a3f708c415c51f9812a024c8f951f7927e246a8fac339083d47ce31786aea3e301a446090a320e24294007827aa3df025428b88fea3db025c07c80dea3d710dc2548480a20f441c33550b7a16e13aa8f4c81d1175479e23791e5a21a01ea8f1c8391035478632186bea3bf00fc248846f221a01e28eec30b0e7e148c3905137824644da8edc025038547662e48622a30702848c1820aa3af07941c58154854f03b417c822f054d47562b285e0a3a703a402280a4a2fb1b2c8be51cda0b6015416d91cca3a318743e051cf807a01ea8a2c64b228919fe33e867f0ee1106620c905b00aa473616c9194a397036410f512b86120d32221c44308821dc27b8d12b1ee1106e20d84190f8147262908482a38f12bc24351c5823606540a151c38e161f4a8e0c5f1041546fe1ad837aa37b14442868f8d1f0219d48ddc4ab090546e628788fea36f03ec84551b580de07d406f51b38f3246c63f087d6a35f00e424d91ada01a01e28d5c6cd0d8946a616d80aea0ff20e483f51a78d92469638186c2a34741c483551a18326087a8cfc33910c9449603791248e9b00e48b947458e9a1d143e0519d81c600e403b519b88020d8c1dd519987ca037a8cbc6d30f8146560a1814b023e0dea8c9c7250e46464632186c4a31f185c29a518d885611b28c5c70501bd462608d8174a29b07d4037914ca30f05bc0188480a30b082c0519183903a215a8c0d0db08c145fe1cc83950ee145f631e86c4a2f720d440f51798d921b128bbd0e50a6942ee85d820aa2eb19848ab5173a01a01da8b8c521090145be1b8888d114e101a8b6c15720221fea8b5c7470e821f02170c2e105be1f028b4c8391065459e47f907ea2cb0c5c392516386ba0dac0a046fd91da1bf28b0c13722bf20dc3fd42a7857e00e4153515d902601ea8adc42b08dd44ee89d8224a2b307d4173c11b02d90b8e17387bf05c5455e21b84ab08c1455602b80f922a70b7c0575131885e24d288dc6cd0f814456017812506fa09c2889c66108c143e6409807ea1e3204c03b42a7854e43bc03b50e98d9e0ba2873d07500ed438e4568408a1b710f421d8770a13f0aec057509b83c623fa842c07720ea42127f8c7dd1fe142260f7821ea0ef1f84836c7990fa5403e073804305862542806c81107472074051439b87361da41d14ffd804644c24a8c08f21352536047911a9297023c889456180d241b22afc55f0ac12526039900c928301747fe493981ea439a401c51310051fd603587f4926f076c84445958b2a165a499c43f201d24be07790f890db143c436492585ea41da491c073222924860ed90e8923f076c86d491d811e43c248bc2f9213d01ee032807a80ef019403b407d80ca01f203cc06500f106d604881b484f301a413c40a5811e0292153c093054d06de04881b6837302440dc447180d611c2237c06b08dd028604780a089ab025426a446d80d611b223ac06b08e911ce035847284ff01a413f427d80d209f20aec06702b9055e033815682b3019c0ac415b80ce056a0aac06702a9134e04a84d289af025426b40a3811e028a053c08f014d0aa604982a889b3025426c4913928224da488c941122122664a08898920b25044824879929a21e2429c94d10a51fe649c87f891d724e447548619272218241ac939106923fe4a490e28fe725243f948c99292247a457c949119122b645788ac912722bc449487f915e21fa463c8ff118d2436497891c920f24bc48948c5925e231247ec92f120d1d6e4a8875a91f7254448b48a392a224322b1c8a30ac523e6451892491e3228c47e48ef914623ba46fc8a311bd22de45188b691db23ec491486391f6218a470c92111c1239649088f891c72484476485b9242216a2f7c94b0bdd20064a588008fef252c3fb48b3929622ca42fc94b10bd1d6e499875a8bdf23c42f7456391ca158a470c8e30ac5200647085628033200400c47fd8ffa00623fdc7fb00311fe63fc80188fef1fdc00c47f38fe60062835c06920d5421608a80672109451e0ec9146a08b0f04822430d81360c327eec0731fb93f6e0818fda86ff1ddc1bf43818eee0e02145c07105150ae604d82b8890701cc241416d80de05b20b9c06f02e505d60378174811701b404540af812e02ba0b8c06f02e105be037816e8cc71dd4331437d8eee0df21c1c77707050dee3bb837a8253026409441c38132070a242c0730909121e0398486890301cc24042358eee08d2804c43f20113fe60298ff89f7701c47dd515189f61f028a7c7e10f81453618b9060a2971b5c3e051498316082a83cc1ed00de064c83c5147812204440e281b4a28b192401a51438fe21f028a0c2cb227f224443ec92f10f944f602a8142a15f03b4857513b89f63f9289cc3c705c944de03781ed033205b289ac3c911071b6c1724873910621ca7e9c7ef078e3f4a899c6db09fd44c60188148a25f186c111512d8c361552244c07309112286381889f8fbe1f62434c8fb114110964348939113d107621287b9083944ae79a838b1d8d234e45188d2a253115c2a384fe909325244245127811e)) (q (ReplayFast.packedGroup 6 0x122c6f2c69708c1378644683709bbf18b43294ddd9bbe379c6ee81c71bc9377e6ef8de1039237ca6efc1cd038a377a8bdc0a322f604da9cdc06d011e02546f184f31c251cf618082f31c361cf4705535fa6c64e84245807300da00a400d939b1c224d7c9ca539b891601b4014801b092a12349cd53a3a72a38429d0c6a113e5479e00b800723cd4e7e01f8079273b11444598810a7374d7c707539980da383a9bec06f00da4df29cbc69d149d4e5624a849b1eed4e4e40788b908d94e46014801b0cbe11829c7c6d90f814e3686e880f04ee23fa8b7c35122dd477e21591dea71748fc92d5389a1c20caa9c3c8b3089d4e163c186e5205d4e0e0368e18a703385c0c08deca6fb4de49be8de900de01b49bfc1791bd94df6037937900da37da9bdc0250036050a9bcd37902fe061473653799cf605ec757415d84fe20fc0ae528da51a06da9bbc17b1d911d0606b80c50e814dd606980c504414dce0bd817f1d053e5e7c386671f2d4dc60398f86a6df101c9b6c8ad12b14dae00d80270dae1b6c138536987821f02992d32512d54d8e3509362a6cf01cc037806d1d8a38440bf8f00a47b48f41bd536580e201bc1ad83a0a6c700a400d869d0d32118406b80c50aaa01cc0368f831c2a3de424889f2a6c301bc0368ec91c2a05fc781535f8d321182979c0d7018a4bca9aec07100de0fb41cd535b902a22fc24a846d001201e28f8c2f323e14d6617985608feb1fd413d53578ed61dbc11f535586c64d4e1e183b6a6a307c49a7c58b033a05ba9a6c42b091e11b29a5c22b060209ea8aec53522ba23629a4c04d01ee022a9a3c50b09a6113c45a88cca68b14a424151c38fbe470a9a1c79b0fa94d0617b80e72149234626a86fb11da23420dcc5dd03714cfe03381e7105d4cf607c80aea677159c99cc4470ee14cde0c9816e922f13748ea48f98cce0254353822f0ac209ec48b886f064a23e437d5335840e4cce90487aca65b4cb43c091b307ee305a998c5bd0c424a542a0532f998217ac591532d8efe32ca92ec3bf24b94cae10e854b0c4d4ca65e68b1d02662a8a993c7eb0a9218a2992c993026626d2991c93d1206194a990c3bf0f814c7e384931d8f2e1f4a98dc7a10ee1406e3f7901aa63318bc32952e582ce1e849729314a62f1e6c1f692c6a62b15942f092450b394c4e0f79286a6231394282530f8f42164a986c90111f61aa2985c6df0c661aa2984c3d10811464604e809b23214c1e20f930586321cba981cf7f1c3612447c453019c0a3cc42488f32a5ff3ca479a86a71e794bf6482892aa5f718bc32a923fa47e242a97cc09701361b6413682eaa5ef09841c152f587961f52840c43121014bce39d85548e831d042aa52f18b7e1e4a977c21b084d4bb64cb85eb20822852975cfc90f914b8e04e809b22fa025c016801d0d9a4b8a8d2c6c923494ba636286c70d921c92973c6dd0f914b962e18596a5ab1b4c96a52e38a0a140c2a28460a5c3195496fc8fd11214b7649e87a8a5a70f1c04b809b06824b4a96dc35102660dca88fc79d223d4b6628b86ff8dfe23b441752d784963f6296ac09d012e15242815041813a02642f2496f932e25bc09989b88f1b1e34820466f8cde1dc2966c3c925994b4e36a82e8a5a317143c951a5813a026c8d252cf8c5e1952966c26105d54b163c092c4a597086c31252c98f324b1e3f187d6a58b0e443d5823b128d4b0e14b8426a4571ddc91552c18aaa140a83ac09d013241d293fc03924fe01e23c9c7930f6539260e681c51c9149561e39254a57f1e4c2e2903ea0eb15942f34755a0ea05522bfc7510eaa15fa95ec09305e220ba95dc06904561fca8ddc43723754ae60a584eaa56f025428a88fea56b0bfc0f490a4a56704fc1c152b18d4a0ae2957c7830f914ab608292ab83de037a954cf7b09363e3a953ce9709363a42952c529090d4a8e028808a929f253c49d52a19fae1ea294ac06f25294a7e94380df01320eea94ed1f70d554a6e3979299900e250a94bd2091f854a56039859aa3cb143424a91e508e54a4e15e82a4a52317742694ed7893e126c76b528f8d4e1352946c84f1042028a945c1e1022a06d284cc04321314a260248136a50f026c18780dea50b1b34360528381da01da940c7f7102149fe408881d123922f603388bca1df43bc152527d845e0a9293dc05f006949e611682c1054949de3f087d2a4eb03fc0d2808aa4e71914938c79f0ee10cfe19f83c70db649be05582e8a4db10b42158f6890e70bc419488730549426616180a521320caa935c58b24d307c40918174a48b1494922509383b6424c0ad52678f2a1eca932c6ab24c70f2c930c2a10769497e81c88a8a4bb0f841b183b4925b24b43e4525b8c5a195292cc66b24af228c48052558672109a929c29b035d4946130837aa49f1fa43e0414b8aca178a0a2c14b003e0512926c6e10f91492e1878400a4931dcc3f29196a48f1b243e05245887e120a921c905123549063f287c08cb31d5c32c523f91260dc291ec76d0cc548ee27291d4a4730d741dd523782ce1e842ce52358f420e7a919c3c504d20e0a918c7ef0c4148be3f587c0a45b0d441e88390a4570f143e0522986b60dfa913c3c506f9489627285e6a4471e840b3839ea4430ac480f521f8dc21ab290ec63d0d7d486e27285e0a43313842f052178fda0d1c21352159166) (q (ReplayFast.packedGroup 6 0x4ebc6fc474d8f9e09542458029003611841bc8a6501ae03143a64a6589ee1d1c4b9c6191bd51f3e12a848b09f213b40368379071a035c062807100de018c7368e891d2a38e40f3857d0072038c7288e851d0e3a343a585550c36069c9be897123aa37cc4b985dd1ce51ec66f48e93092a3a5a12ac06d06f20e34245807100de018c12a85190f623a5c70a8ec91e6e079c2be8e5123e23c549b08f03007a03ac03b880f117220e40ad8921001a00549c684748f630e3412a85190916006c036837900e601c40378025092a37a47028ded273639448f881e70afa37dc079860f0f9e189c3dc87b10fc229940a385d322aa0dea532c59f00c605dc2e0909314a24e5c52947cf80da47c46fb806f1bda15f40f3939b0a324e443a38deb00da01bc6f680711c0a167c03187b10baa29940bb83892126386c4068e0d0f9e299a12ac37900e63a4c7c1825523e306849bd425580da01cc708936704aa3c028aac76f0ed216727f6cea91c2212747bb4ea9892e123c707437986f23a92526c0d501a61fbc3f084009497146403181e70afa257c002c0ed05e623fc45e880f000a01da1bcd1f1071a4a5424580d7018a01cc03783790aaa4bcc52684971d8a15d45254a4da52a01cc038806f1f0a3b2c79c8f950afa199c3468a4c86f347c40398fed071a4a54038806f00da018c9b98e991f0a3b2c79c8f5f0a32124475481e70afa0bcc0768f7b0f72257c31288ff053e206c330915506f2398415d891ca6e701cc1c6929500e201bc036849d092e3ddc7498ec51b6e13dc0c1857512e20a7c0d786611fca0f0c1bc51f19fda0e3494a807300e201bc03691f11c1638447028ded1c2e14642b9848f05e6079c70784f71496152452784f91bc64dcc06980c5004a006c30f93ad2766087a9d6c95f00c605dc10d89ed06460c9c4a5800511794e5e1c4880ca3e301b46f44a4b8916035c062855514961ca42d6939714a13fb60368fed1bd23fb48f884971d3147c60398e929fdb47c475287b90916035c06a80c5004a006c3a585550c4a3fb41e48148a3e30e3494a848b01ae0314039806f00da3a948f88e111bda385c6a4848f0e8a383c2aa84f71fca4dce0d793ad1bed47c675292950916035c062807300de01b43a585551d523e147628db7093a15d40c18f7712e213dc7f281ae9d533a9494a848b00de01b424884971d523b2c7bd857d09ee3f940d791f112e13a960398ea526e6125c9dcc4951f1d4dce7c29371893e3e0a6e7cdcf09363712755c6db06993a9e1178560871b0e34753938286f3006c013837904e13aa63a38dc89d4f4dc424b8f929d4b01cc0368e111c2e124c70a4e8785e608ac1618e869d43031400d80ae9d0f252c0528467103e42f413d4e838f0239e685890429c7b009400d81488e8f00a400d877508c10e369c1838d09224dc21c6c7471c7a0e3212ac0290036122c230864f01d601cc0388025092a3ccc7288f13007a08ac86e881110be09541b681489ce33c0c24a8f009c7b01cc7c3848b092a3e4430c8f7d0052006c23087750dae37ae9d287c094bb009400d817702851d1e3a38a188e9b1a5c2aa4433911a410a1c6c0731d4a0e3424a8747091610cc75480d7018a01c42aa92f31d3a3a24333868d14b910ce245838d0922125c24a8432886b1a1c230443380de3aac7548e711d42186c741937301d613b42198ea71cf2144c2188df30bae134c4668e5110264374743443381d613e471e81c70e990e360368dea8713199c18090a5214611d400a8435086642e41c68389276f1e9c9dac75b12754eb60c0857712e11d1e301874700e601b49d68e10a76748ac0a053ad94721d1c24580d7018a01c40368e151c0a155497993ad1c354ec63b587650b314ebe120807100da0a7a9d6c6670d1a28a29d5c8c712894ea631d8662a6bf1fb49904de7911a0dd2468c039210d1d1e51c848b01ae0354062807300e2009c3a38e971d2635ac744855509221ca474884ed25e63a548b58e9d0a2610c4180866711a21a943538e8b07860ae23a3c7471bce06849d44de79f264d7c6f353a989164d7c2ea474789164d7c037874702ee16bc2ea91f0a5b305fc77f51f19d9605fc78247479472122c9af80d7018a01cc038806f00da018c3a381af12fa256c2d68f851d963ce47c78f050922076c2aa80eb1ef61eb4394873b0e9613b449d8f951ebe3e2c7e4851b0602199c21892d9108247c43e584748e8f1d1c245935f0b994e9e039807100de018c248803f1e663b147808f5b060203ac0ed8077101e204440b91ef103a22247c0832d09e2080c0518e5ca2273e0c6f2c4911ef11d1e51c848b274e3e44248848b01ae03142aa87471bc93946014801b2225379624580d7018a155424885710052006c6f280d7018a1554038806f00c63cc47618eff25e61d2c07581db1efe3d6403b851b0602199c40990a5002347c400884748e8f031400d8039007a39446da8e5b1e221d1c17080ae9ca300a400d846109f2198472853a780e63e0c9d280d7018a15540398db722d54e96012801b0782052251cc07314723e1a84fc2f3213e0caa770c1cd22f539369d28ee1039239329d2c1cd038a391a9d0c77b0f8d4d6627286bea1270e2c17f90929bcf16b45204a398a62379c51c4e2984564d626f3c48d092a01b46f38e28a3b710c42694df381a6476a6f3c0290036) (ReplayFast.packedGroup 6 0x1d2c9818f590a36199c17b832b21561bec15d92b11e990016008848b01ae034c062807300e201bc74380051e663b140bd897510824e547c1861b0aaa4bcc394874b1f123d6c17b80ed215e205c444832d08060892420c975002201bc0398ec51d0e05ec002803b091628e47c180ef12be3a1c008806f00e63b140bd810f091600ec002897514723e0c0778a4d1f0e079c287895d0c3a36dc062801b109229747ad841310821f041d483c31dce02bc94581c91cb9297603980711e66018c17988ff012602447a783b11dcd2936743801100de01cc762817b021e122c4ba8f8703ce29340ab85710052006c23086990b99293674380730916004401d800500de3b140bd897514723e0c0779011102a43747288f1292bb01bc0398ec500e23ccc031839b1ede0bfc1c5895d211d292e86787ac947301bc0398ec501ae0314031861b09f215549798e5d09da1d2c7c4808f01c63e0403b8f5b05ee145c40788ff03ce3e1a4bace87002201bc0398ec502f601b40968f85035a4a5474f8f8692c3079c0aa49258646103248fc61b26e9210606a80c50da63aaa002c0731e02210474380eb002200ec039806f000a28e44ba8ec4800b001452e4841800a3a1c008818501d60314039807100de006c0e681c5123e3d1476c8e691de6076c05782bb108241ec1688f211eae437411582f921dd210603780731db201c47a28f6b1b9a42bc420880f1f4221c41d8927d1ead247e039806f1d8a01cc0388f330022292c0e680731cba24940028e8700da0044096806f123e41ec1c181a72649247e6e98dcd018a006c05786db03b6126c0c280eb00e613cc6e78f671f621f0448f860f0a1e21041c28d9d1f3229344b04dd39b9a076c0c280eb00e6374c6ce850f0a163ed26e9c093012a3d541d888411f3d373603982f305fe0be47b283b11e9536760ed818501d600ec0319086949707140398ee6924b00143dc8627124925d60ed8a4a924b00147438011030a04b4039806f00da3e0c0d38a3912e906a60ed80eb1495001600281db00de01cc0ef8edc800b3a1c008818501d600ec24580d7018a06a42aa89251b3a00148b5807300de35dc6b0810f1dc1001606b80c5091615540c2807300de018c27c84f122d61dcc6bb8dc51b9a127404a8dd10b9a1d2c39d85711b56374c28b80049b3b035c062848b0aaa01cc0388d9d22d5249624580d7018a06a42aa8e8700223a543a58729030a03ac01d807300ee203c4088817109220744448e7d1cb2249473383a9228e391a74ac0d7018a122c0d485551d0e00440c280eb0076006c27c84f100ee203c40b888922a61d2c39480eb007601cc03880630e763a547508f431e8e0bdc8f74ea181d6031400d909e9d2b01cc7b4809500e601c40378f2d1d7e3d9c787810f24da4aea0d4ce8700220614075803b035235fe87888588353180c7438011030a03ac105807300223a1c0d481cd1cb906a60e2818501a6009427c8e951afe06a40e14e9f8aea25c20d4c4f1035237ae3b085e0835304b4037806d1bd606a44b54d7f80e635fc7788deb093a3bd274ac0c500360f0c0574e8780e601b47084a398c1e28e273ec1cd1cf908be049822f0fed39f607280a29cdf02bc28148f98082072409b4733906a21321c6c1cd23090de602080e51dc109563d393ab0945004606b8379018a122c7378555002209541c6807300e201bc03680631a9238447028ded1c1e14640f3857d08564bcc3a5873d2606382c333847511861ccc6f184f122d6384c75088f905aa3822737c01104aa01cc0368e111c1e123470a4733811e0bcc073883086f31ccc008825506f201cc0368e111c1e37dc246861b1c291cce3998603002209541bc838d00e601b40ef8d491bd238447078519091a10ac70a87411cde378c6f58ea1079238f2737c82500da018c04780e5008a20c417f82f91c1a382405181c7076237d23a0c06d00e638440378ded0afa146406b80d5118623c423a86010cca199c3e187411c3537ae30c915094cf4a6439647418e761c92399c01100e201b4702401180e601c40088f3300220de4039874114ce1ccc30c8e931b6e37aa399c73300220de40398e931e0206849ba473381ae299c062848b0aaa1ca4399803f00220e34039806303ee03ac0ef936725e61d2c03b8f89274e203c28e830112c223fa533c7330936004452ec0731f05292e0bf90bb00ed1d06399803f0936004412a8379071a122c06a807300de018c01391131d8a13bc3a081e71f024d9c78086db0d9a025428a80eb05723d3c17c908692bf203c03b47418c361d02399c01104aa01cc7bb438992861eb2008c01102ee125424882551d0e0e24008849104aa0de4037861b0e6639bc0bf8e7c8e67297400843898022124412a817700de3b0c9ba92d880231254248838d0a3209541bc848b01ae0314039807100da018c53381e70afa444c79883890aaa4bcc3a593031eb2199c076801100090e260388f310afa079c28c859f00c6152430d896b1dfe17042e580eb149e257c5258a5107121eb494c87329d0f4dec74f4e738bfe23c44214a6780de3b0a532c61b1dfd1ffe3ff853892e708ac13c47cf8dca19a23a6c6e507a24aba12ac48b0e8e0de406b80c500e6095427b874d1d2625cc2aa93a522d51d3612a848b09ee01b43a383790e9a37a44b9806d01ae03142aa8e510e96)))) (q (q (ReplayFast.packedGroup 6 0xc443914fb581de45727d8c5b126693e8607291829f3f046c88a495181ce25421c6c0e507191f3e3c187ce9f2303bc9ad4f81885a4d1a7bcc56525c93dc604793409ed701a495a4f6981d645227b3c0ef23c924e62888938900703bc4014dcd8d9e373247cc11111f13d9602190b48373078c0dc4f5d81d2028a7abc30925593d563f086249e9703a48d7486d81e621b26fac50b1be9297607d8a5c9cfb010473e4f4583da4cda7a1c12326a13cb61e89046923b038c48e4edd8fc63b72763c35d1d8d3c56365921c9e1f0f2497c4f038fce4bc2780c7df263d211e3ee88469dff1a3434f84828feb199c3fa4ef58bc61dbc1dd4ef38ed20ed2778c24b059526b677889ad0d9626ba778c6d90d9e29a2773c93f0f513b861b1839c9dbb0fb49a14ed98b86166a763c3c107693afe00f803108c13aee8fb87aa9d571cd494c87ac9d5341cc03b4ea58ede0e82750c35d07820eda238c42b08e13a7e0b9918903613a5629383110d761c823fad1e70fe93a1e3cc85650b2539c602d81489cd31e243bf87851a65399e54f85eb14e9396672b8c9f0dbe328a72bc6e50dc2326a72ad2fd0e5d39464bf880d12f9392e0ce84c92691391e11582ff04f1391602791c49c33191c01a4e13886e45c2706c7ed0e9d37d621684d2861b19d49a24237846e0c326f9c1ed01f246826e9c6cd0c92138c35f4dcf80764a0a38fc1f508011c7638e80dd0e3d373615882e49b3b1b943e48955113224441c787570cd52996316925b0dca496252ec2d1149b016405745a589320114286842b0b4a4d349c388ba8b4b126402280e90b4a28e622792150a6925d62d285ab199d257e02984c50115256e110901b043d2326011848090c31df431693230f5121069da87a88e93207c43082528e8f1d843ae859c8e87178c275438d80820e323a0c1cf04151cf640287ac8df7076c07888bc845f18643e04227854a21dc95e4159811e025472a40b785ee23fa031c7df0f81004606980c5043d0016008806d00c602dc002817b02fa385a002c0b7000a01bc0368ded092e3b2a05bc011025a018c9be817700da001403780b71bda125448f9376816f0044031817b016e01b4008812d00c64df40bb80052732123448f8e14816f018c008812d26fa05dc06980c5043e02dc0368063002205ec245812d26fa352430e9391264102de0318011025a4df40bb937480c70014008806f00da02dc6f6810f02b23854246850d1c1e1bec0f3857d0e82382c113874300da02dc245801100de37b408781591c2a0014286848d1c1e1bec0f3857d0e82382c117883b103a257c0388e051a9203540628063272239446fc822b0fee10c470984f30836378c07480a5117a0aec39e834c8e8702dc036800502b23854246939b1c1d1d06036806f1bda01c470282f301ea4e6c45e46fb816e4e0a117c0b700da0014008806f1bda043c4ae8e18844f011c14c8df882b301b403780b71bda01c47028005002204b41178e0f0856089c4219011118605640d38df712b6076c37d86030e82386237dc06d00de37b40ed800500e2381424580d7018a01cc031855525e61cf43a593031c16146c07880c082b300140368e0f08563aa470b806f1bda01c4702848b00e6186c97993030a36199c0ac8474844f0014036822f016e122c7548e17044e186c06b80c50aaa01c4702806f1bda004408791d71c1a3524069916b08220892113c06d016e00440378ded021e37dc0ed81570ae2089a117c01100da01bc05b8ded021e01c47028d49000a122c06b80c509f2378c02084ed1c26144c21886fb0aaa08bc41d91d70e8638340f08df5075245aa117c08f00e201b470280d500c6009c465881d0fee08bc26a822b1c121a946fc82b905760b3c05280e71c151d0e05b806d002201bc6f6848b000a1bec296810f02ae15c42bb8a391c2d1bee008806d016e13e46f1804100de37b408786fb1bee089c0ed8e7d0ae2207c41e81568df702dc0028011025a01bc036861b1c2e06b494a8e190ae625c2113c06d00de02dc6f68005002204b40d3897102b315f470c40b7816e03b40718005092a12440ac8f5d1eb213e472b4159816e03ac07180050922125c24580d7018a05643a58555044e13e45328f7a844f392c30d8e6082b302dc0718005092a031400d8dbb1cbe05643a1874923521f020accea500e6001424a9113016e038c72f80eb1ce236ec06a80c509fa106c1a682db23a2089a05ec86304a502de008803b00ee203c41c8005092a004403780b71d92043c4ae8f90816f21044af8811103a203c46480110076001424b848b01ae0354062807100de009c27c80b71d6e3b2c722861b0aaa4bcc27687290e963b3c0528ec71d7a146c33382f70df61a9c15d86a505723aea05bc48b0e8e203c41c80110076001424b80d7018a01c4037810f12ea186c2aa84ed22d629340ab8159016e02f40f08a5d1dd20ea47b84a5d901e22bc45c881100e2018c21884d308ea1fdc2eb82751be63b92526c005092a122c2b88a39a6c617324bac06d000a0044096806f035a4a547c9857d12e1257e0368011025a01bc0d3896a92bb079c2be81569083203c41c8005092a124424b801100de3dec7bc8ec3021e210430d8f7d1dfe15f44904841800a12440388f31092a3de440b8889101e2324841848b01ae0354062807300da009c2aa92f30e52) (q (ReplayFast.packedGroup 6 0x4fcc51893e718b94fce3f58549013a134431792cf120223f447d89430d521b743a7904b14824fcc630540b8a9249643f58a2127ce31624d3c54924b21fac4d393e716c94e962a492590fd626d49f38bb4a61b1fac2a4809d09a22f5c6748a471716336c63193f3049618bc3a7930d259d3f067e0940b274a2e1466a8ce704961dec3d5940d927a22341b887571fb14e960fb940d0d5a3364125862f259e240448588fb26b722b435486dd274a1d3a356c77b0f5624f44a38919115a103418c874f0dba1aa43568757057a4d6aa06cb890ef61eac49e89191dea1a345c1540b9f822f445ea9409a09624f448c8ef50d1a2f3a7e0cbd719d22e2c66d8cef04964b3c48588fd1126250c7e0540384be13449fe940327fe17b46658cc716fe092c31786890caa4fdc664540384be4ff4a0193fea80f0d1c20f5405a5be0dd2a01c5ed1996331c6678b7f2803092c3179148a7ff17b45e553fd8bda33429fdd36f27314fe63cf83a0a7ef240447d8ef4a7eb1bd4379810f0df5415682a8fc2a7e7085419b525fa4be0dd29f8c2371dc14fbe3d081670b2d4f9e1df935f26561d8c9f353ed868e38329f3c215066e037c70683e327cd4fae2a48626a7cf0c441da53e18a921882887c349221d4f5e3ce847b0b254f56143839ca79f1e3c3e9530d8dba4c3299cc77d0f51485612591d186a20dc2849c445267141ce1df91e69deb18cc37686a89dcf149c06f4343877e0d8c1f083b686631e7c770425f89a20f0c920825f0fbe4f6c927928b241a1d843ae87750bc61f4c1d886dd27aa28845188a41139618bc3c08ee70d51097e26e84e127ba0f0c920809d06863bd40df91d1279e424c2f68b27164a2c844c9877b04be0cc48398b1ca1270f0c04e8cd11432332c667877b04be0cc4663907385ca18bc3e5c2411fb10d0e26e84e127ba0f0c920809d05560ab41a190930bda2c9c592899301be41cc9eb814b07960fd458b87cb15ed424e04e83c327ba1384156834309ba490490a93e727c215243f5901b21263f548a986210eba16f40a5830d20e601bc2ce5215878649045208ccf20e6152490a53e1813a0f0c9ee84e1055a0d0c26e93e70a921fac9f08fd50c4249643b1875d0bc6167c0fb83b1037e41cc10f806f148e279c2e4839f275e4fa600289c4a7cf0ab415582a109ba13849ee809d09a2334450c8bcb19961dec06f803520e64f5c2f183f50aae1dac60791a906a2331c317918923e54f9628f8620a7c7111c32653e18fd648329efc51f0a4e1d3a9eec56d0382178a9edc3f70f361f5a9ecc36324e54f5e2f1876f26a54f5604e8527062e49ba871d0e312b1466e0e1919a9de73bcc3eb53d3981a0f4466253d186c60fd41da53cd87861fb41a082e505d247c417084eb0ec600c480f83b503e6070a12fc331279a097c172505586a241529e7c3c30a921fac90687630eba0ed49e7806f00e203541d08400a79f0cc493783170e9d4f361988035279702b417451d189ba0f0c8e883410ec60ba41da84f107c6431c8a9526f866249bc06f53c98e761f4a9e3c7990ee14f163c886809caf0f1c72b52d9a5b21eaa9e1c4eb0a3e141a9e0c0db080129e61018a78a77f17d467853bd83fa4eba9ddc3c723cd4ed648d890526314ece3ee90b49413001450453af87a24a5a954c3c3055600a48e187d709d60eb41fd8439253e02ac95440d78062008c0a340298052035a9d6c1f708114eae3b987e70f814e9e2b38034a74b0c6420650d5a1aa1e9a9cdc33d05d94e663c383d10f914e5e3c087a881af035c27553918fc24c72420c6330efa21029c6c52d0c4d4e0e3cb8680a66f4cdc5e44ebb8efa3aec9855377a68246868d08954a6eb1dac3b28592a6e71b944065367873e4d8e0f8812303854d860838554a6b741543d650bb87ce42ea9a8c5450c413b9e773891aa68f4cec2755345923224a439651478672451a9a0c7830dca1f1a99bc5e917954c7e98f8ce4a66b3a743958e96a6474a9c6f4531f8dca3372981d03906e9327637086ed1939347e37086ed1a3d4be637086ed19bd4bce2f985f519514bc637086ed17d14b962d185ad18ed292e525840ca5b3379c49e52bd806a0dac95ac5690ee14ac64568406a55b470c3ef921ca5531534283528b87f6493a90ac3c30fd649643e0931324294a0e07a8826a4fb4aa470b52418ee64902936c549216d49663f58626a49f1f7c3eb921d8eba1f02909c3c3055602743f6834123e213ac01480310872484c90e91d10a0e1d8c2a6919926a548761a091f1013a02ac06f91d107ca48563b19352a4270ec40e181eb084547c629f85271c1947be23d8e869d3f3a7c0d750bb8fc642ea8f3c773249d479636f8ce2929f253c3d551d788d219a28e8c3c72425395e19c82ec9943395c65051c58dc220323e5c5a30f9546be44990429f9724344ab87c88f971f2c7e58fc2a353117c1378662a34324fc8604343818a02ac1a18034a313244c48d50938a920d0431086272126460e10d85d2a2bb1b94957515583d6037a8a9c3411c190d0e2a683430a0e017c17649b1800a26c28a8d1f720b945263bd8fd8a28f09941765115a3ee487a4f9c00513e5444e65685a118f943be2d08cb0a1771f643eb87971d2942d63c787d6a15f04740a450ab8b462a7284fc1eb0449424e3a7868b2239423e19d82eca0e70aac0df80de8e47) (ReplayFast.packedGroup 6 0x211e1fc884706223b1aa27c77f289d16be2d78c84a913201c45554878f2e1f52a42c6dd0796211aa41c3cb05423b1aa40c567278d51fe0028a029f9b13447e6547d8ace1dc2a3dc6e1285951e6268844b09fd51de3709398a4970eec92583b6a8eb0c8c39754739146249a690c6df1a4151c618283b4a8df1b843c387c6a8db1b84191942ca8d7250c483866aa8d31b743e954679f7a305aa32c799286d518e370872ca4e31dd431d9270a8c30c8c402545f88b2198a94ed29d0f5151768a08370a8b71e043be8c12a8b317a463c545799a216b4643545599a216c45564d9d8f0e3672a28c3510f020e3a960c097013a030c06892c0a89f18cc36f86aca5cb5144972944ea8a751141da42b3804e08fc15980dea8a332ac66785a718f5513e65a85a1190930fe3bd87810efa30faa26c5272481512e31986df0d5551261db83b901365112a23c09901360ee2a22c36906d600d2a21c641047d51061f38420a7874f0c282543f8646101aa1ec305057150ee18887d4a8731dfc3c08c1ea86f1f8c1f387d680c71dd43688062a86b1dec82c54338dc24e82a18c77506d219043b84a6794ce412a932c6330dda499495753d58f3e4f529b7d36f0f9150be1f08ee0a85b4a6c860542b8dca1cb2930c36324c150a62948480a84f17e43e35303a60621eaa12c36307ee0edaa11c36307ee0ed2a10cccb0bda2c829f8d25d07c24fc2a0fc13306e9507623487cea05f14c43c186e50bea40ba9e7c24b0ef6506a920c7dd279d42ee1df90bb0fc649028b7c323049645baa0dd40d218148fe3a9923ea82b2d7c96d8a80a7e71b5490653bf8be64efa694c6331a514f7e3cf86470ee133f62fc85f319f94f3611b83b4a6b70d8c9f9811d07754b5e1dd83b7061f0c3c15c526fa3e21952927c8650a0d33e62fc8cf8a4271db41da52038b3e1eb28f8cfd70f4d43ce3ce8770a18f11a40a88ec4a08f0d8c1f983b48c1303c4714425f87a2097c309860508124db4823425f87a23f0c9d7893b0c123f2482340298052097c837ccbf0bd62c82014c69d005140ee2f58bc8913f1dcc1b187950ee100a644f825f0da643cc81d92ad04be47c4014852709d600c486383bf01b20f8c18881c3077100a612f86d321e640ec8f883bf0052409c04e84d12406147c2a684eb26be00cc22387630eba484c1f183b5046e1a048375213877e037c15c83e50769480e36993eca2a72df42f48b7ea1e71b4c90993cca16f1b548a9489fa4de4d6c44f8c610d2e1f7c9ed8bf31e02316c319878118b2493c96b8b64913f1a5c937935b04be493c3ef93db1e02480c36992a10a92496485b852723864f7c44f877906320f2c879916f19b2092c5c450f38da61f7c44f90f307964f7c18c8805900a1ea29adc69726b54a2e9458cc4a6b7097c9ad940998aa17ac584535b84be4d6c9d6ccc30bd62c929add4090c5e4eb42a487eb09a21b4c92c862103ee167ca0a877b0f5624f44a3891926b5506636e941786321d3aa0ac25f28273314a05c5eb164d502612f9403997617ac58e53ad84be4a8695085eb0bd22c6a954c3d122dd4a8665c85ed163145469509318a0df41bc95485e9199141be65c8cc5197a4544302906ea55b330c2f48ccea5531df43d4893d12323bd4945c5e919a149be5ea8bb524de4a2c7808bcf0c6615242689339127a251c48c88ad0d521b7444f83cb275a4962945cbd517ae49bc2a487eb09a218842cf9408a2a3454477a526f84be4cda837cef520de4eda8f8c25f249e47c2879c4eb08721b4c3ef8029013a227c1fc83fb01be1534879874ea49f1b4c3ef825f005202741e1920d255a493c945875d07f24aa493751f18fbe0efc1f387d91de6149c38691f109d542de27590b700464cf2a00c05f08c14ede37687830f8d490e1a893b686630a1c19851f180660ae281dc3bf0fda02742a4924326be496406e80db23e21d8c209903b076a070c01782b8a7e70d8c1dd93d10385490e275802324da4cac057519b8386466c1dc425f8da6097a920c3e71de546263ca839c84bf1a5c12f46ad88d2169c9f9469392362444334425f8d261f7ca0093db1e02097c3568b8519aa33749d28c148d5b1f7c35686dd27b63c042689403216a49041d485e30aae502c1a894132486334c3199188a8272e045c1862f23131e2c8c4540b89a22d5c9218c10a8071344a01940aa82306fc1fd85e30ece1f5aa01d24319a6500c66c52438c5e092c3549243259d500e3199402a81f24fc99c540b97022e245c1862f28074ce48fb86a8a40730645ab8c11182618bc1259202a8031a4c35686dd1e0213445e88bcf0c661aa448d893f1e022f3c99c869d17a94fce9f987aaa7ef228c49d53f392864f9e4838668a74b092c31692e1a5c24742900c1f724014c3631692038efa3f628c4d1890d51269e1a8878b0eb51ab63ef889f0fa61d9c3ae92030bc51a4e12f84d1134e4c343ba869526be2c345938ad516422ba45848693164a4e9458d85490fd6188492c859f03ee1ab29d2c4d10ef616b43d5893d12323bd43418b1ea61b269c12f84d115d24c345938ad516422c74125862f0d1219549fb8b1ea61b269c590825f134e2ba456a8b27163a500459249a78d2e269a829c5ed199d3f062f68cca94630f2c82949a789ba097ca01869d0fd61524310859f24b202742688fc1261a4e944d3940b0496))) (q (ReplayFast.packedGroup 6 0xaf4439506981260bc415e90689edf3ccc1c58f6eab7722dc4125529824654a2adcc04f028d56de0b98171018e007c04555b58a4a10fc244518f8926463aab9c6cb2ae51c0628e8700ab67019c0348392ab631cb46fa94d0ab5f4d2414f51398daa44e2ad6c11b02e156ae0fa8172a7cb4f942f055a9877e466476390ff083d50360b381aea47f50343a8923ea81b50343d4538981da4e2403d55a780be09c2ad2d50d006a04f41be55a3871e0e4c0f28156ab431dbc3b48596ab3f29f42d88b7ea9cf539c5c452738eee49caacec5ff036e212c47a559b8d9a479a97ec72d25fa194aaadd55b24994c1e372925b2b12240c1e58929260d556e1e5955a9cab1b9472a925aa95b143c0f494acab330f2c139839cab2f241c4ab5595878a46faac9c3c52b2309a48df558f89d21782ac6c2610469562e1df841eab134574856925aab0f03d42879068aabb18bc47e890d2aba1952a95c6e12a56108c18c942cab0b0f1c1a087ed08454d169a286a8ab071774772509583d602640839094a1ef03d487b50eb80ca43aaac0c03b0222071407581b72a6201e2abfc1e70aea54829a6c519269955f62868577269955ee289843108d955e608881d9036d3da630681df1ed1105e20b84110f8155de215848f089d55d635d8722aae718f436055718e061b02ab7c0ed00f555b632191feaad701cc03789d1138a3b644b2556984ee19aa4f6c9ed07a22742ab3ca192acb17b44c955638da642ea94cd2990f515586038806f0eda1d941d05281a50201eaaafc7df26855576978824105420b928fec3c323f9556e18c841ea3ff1b3c8ff526d8da649b28a3c3c7228d29963c18a649f2314347c8555582f25552a20c7e3288155661e29216a3531b6c8d44dcd878637327b2c0e71ec94c463669310a16b1f7485a55278782549a7a2c11b1e89555e3ca94baa27703f489d51bd8a1646f2aaac1db2a41554e24d803f00f155463f08626a16b1e3c3e9831721692c0e0fe8b02aa9f174c6de554d809e022a928c3c924a1552e3cb871b0fa9552636e872ca9731f84a5c554787921f02a5cc78f297155161b0837caa87041c830520b843a0fba904d2090f511c2e099905887e31c2c90543ef87e20fbc06f5441877e5102aa0c08902ce170c0d6553f9d32385c0bd8ecaaa7b025c04e8504aa77026404e85e6955f2abc945553982d2165aa87d50b2a1d54de0af83a08c83190412d828106ca08faa9ac64104b654ce140823eaa63212c4084cfd80ba051a67accfd19ea3432a80c36320bd51f63d0947c9cd339a4a80527386b649ca9bfc7070d814de69bc8df726fe37a295ac79d256954be04c809b0775548e04e9522aa5b542c98dc565263554ae1e5880aaa5307c40b74f5d808a3d72a93c35d06f954960f8812302d9548e21c8034aa43043c0ab4f4f86820bb27a6c3a1073a07d40b74e099e9a38242488f4e911f223c1b8522d8f0e48b2a8fc4e109fd54767b98f930f8a3e52a8dc79f2a161dc2a8cc03b00f1545e21b950caa2b0e84a89c1270ee154467af8f17057a3d42a87c7a1256954361af83610069542e1b2950a8e4f03240658726aa170d9c01a52f3952e16c463d4cf58bea33d2558d2f3156116be55585af199d53cea798c60aa131e842b483670ee1541e2ac85f920a1515ea2b8ceea61f4c3c3d0876f07392ae62ea92370b992ac665585f919712abe5578ab90bf22ac2a82c56d0bcd540e08f81210ee1309e3bd8c26aa031df467f53a1a3424e82a7fc7d10ee153f61e8880ca9f71554283519987c64662a7cccb7155a16a464354f798a631142d48a90a4c7498c92654f58b562aa2a79cc530b562a42a78ca9f0b5632a2a77c3d1101553b65b785b314f953ae64085b3154d53a62d98a9ca9cf2dec2d58a7ca9cb2dec2d38b6ea9c732042d38cb0a9c331142d38c52a9bf32a42d38c78a9bb13bc3e054db996a2aac2d48c84a9b31dec3bf8d02934700144d154d78e561ffaa6ac0c9018e1002a69c4370909534631786a8a99f054476554cd86121002931d26325e1532ea52837aa9930f4420354c78dc24a6c82543218fee0c8486c51d78dbe475aa62c3e72365530e3f08620a983434429c4bed9742092c5f654bf86464dba613c7850f0e309aa5ec8cb11ad52ee3f394b98b961eca88bc545222d50ee1fc943b076952de2a5853d01bd11ee2ce847b0ba952d62d18caca837092ca0d523fa47e1952a59c79d0ee238663228e18a7bf4f7c01a54b184820e22a57d1a12865253e3bd894e87130e2432a54ad85ea03d483454078fda501aa55c5a316f552a61918fbd0c2a1032a53c3f70f364f32a2ec35128b9529612c82670069417e3d0905ea9471b4c28354a190f2229aa4fc56724e552768688534a93722bc40d438991fa0e229dad3b525e1089e1788226a93303d4395949785ee419a921c7812485525628b84d2858f0a841634fd78f4e3f5c96751978fbe465a975d2eb124d4fee1e886e127f5239606088e50bfd4f361b193cd1dc1524e4858903115a24a420394850e5d348614883a09a3f347c6908d24a92342b4967548f89a21402679c5f30bea33caa2ec24b28b92abe2f985f5155d3f2e7e592f0a60700cc017856ea5e318bc35542cb84964c0c1654beba5e21b7c5f552dfa3a24b7c967548d86a24bee12592faa217442c39a548ba912101a422c88d1089) (q (ReplayFast.packedGroup 6 0x158c14383a1073a05ac3da86250c4239d4a5b83e9043d158e0038a7512da25a4b048131026a1ddc3ba9329154a1df431687a9127a240c92d886106de091c49a85eb085e158c00c48018f6a4cc2238c00705661ddc2cf9609100211c454285b3031218165df875d0ec21812400d6090b3e1d743b08a750b66062458686059a9212e42c944c584964e2a238c00702662a1c1a896090f0204c409a87770eea4ca43de87bb0c0a36642388d4905360a746c6824b14fa0bb417293490d221a7c25c84cb098a2a946db84ff0cce3a546e0447192da11c4245869100fa2a94407862d27164aec3d48861226224f2238c59f152e125c24e85ad1b6e36d42388aa1086e586c77f4605800e2a1c1a8896d12d21ef43dd8273052a0a4c1488d491b4a36346e782470496203c53e88390fe60b94ad186311f76225c348868d126a10bc23842b38eee2a7458b8133178d001e2cf812d000e0acc04481ad03621814b01886b1d521ef43da86910526107c189880105153aa6b01886b000e04b42cf82b3011206b43de87b5072e3406149841e90d70acc2cf8007011204b4b0e81b10c0a1a4410b821b2c2a1d743de87b50ec221ac06e8333083e0a7c1f782410b261dd43de87b51a0232bc6569307196d21ae159859f000e0224096961d036206b40f682170436037c43584dd254121ae00382b3011204b42cf81ad0eba1d8443591d50bce39fea17926890d70acc044859f025a001c0d8821b254120060f6875d0ec200bc2c981748c0b0acc2588089091605dcb0f8d491b76012403e881511c616d43058dbe8567001cb0a859f0eea1ef43da87730f760acc0398605010a020cb06865125ca3f6c351829b053a11fc213841f04224a1c172924e8ca3086c73f46058b3e04b40d681b103da086c10b96030ee64b9403987750f7a1ed4351847f01be0ccc8cc841e8567001c2cf812d0eba1dcc3b082b30362086c75442b38f7a1ed4159829d084d0ace2cf875d0ee61d8410d81990b324b92003c0070c0a020c159960d0eea118421c84292c2a1dcc351829b052a0a743328d8d1b3236946db8db904560bcc289827b214211d2159c7730c0a58540038085010619443ba86a305360a5414e8d8d0cca0acc6da80470eea1ddc6568a11178e283422682471b323694179827b162e219c09887f68567011c332806d0b3e1d7c3b187bb1b6a123c24c8db71b7636646d2847f08fa3f6c034822b05e65864a9e827b10ce41c440e8f651aba13c46dc8095085a1ff408682b3006919466da80070c0a58540bb87750ec61dcc3bb8c77190a2efc63e923f048e19441b786a3052a0a743328d9920be36945fe82f30f0209ec3d4886710d624f447189350b6a17a4089842f1001578e115915785e609ea88cc8111ecf207473e4ea98b264b9201bc1df0719001e6a496150c0a001c0bb803708e1354e286853488e31dd43b98db50d4619942388db7092e3d9c03e8dbb101e13b4b1044718cca583433a867b00b2017c6e08d991aba36349a580e31d5100de096859f036207dc6a496150c0a001c0bb87750ee61ddc24e8c77190a2efc6228c7d00fa578c40786a317fa48fc45c90830cca585c1238471079a36dc13d867b1b31001e3ba8773006e001c01d80410092011c6a68d3d1a821a8c8ab84f305220a6433284f91a9e35446a18d471aa6144c1798493223211ca302c0890b3e181409681b09fd314347f4957aac4f143c7da56259e422dfab11cf2115a9588645c957b1b711816302859f0112122c0bb875d0ec2164c6a48dbf096200ec03e8dbb102a182c47185b4ac3f12ac6da4605ac3e58543b98d01195607dc3ae87b518a632d43488caf267224ec4a38fc9115a10241e587d7196e18149a0555381de554ab0fc59f0f6a4d42b0ed577141d586e3da85430c414dfe3af87bb26fd5856b0a859f0f6a4f82b0cc7b504261892b0ac69f2c29585e3c09208ac2b1a34b0a92450ec2178495056158b3e1dcc972875d0ec2164ab09c3cb0fad58462d68cc6ac1f014c890560d8eea4482b05c75d0ec207b42cb56098ee61ddcb03cbd5155604cc59256058eee25bab01c7630f7a54baabbc75d0ec201bc03985989f8b0124abb4d018ee63f1468043a58f3e0e92a48d4912499580636786430d814a7631986df253943d60f590f4abff0f9c9d955fd86325572afdc323292557e61ff816eabef1f8c1e383ed23e957d61f3841eabe70fdc19852f586461cbc20386dd25e93c86125923e9dbb1b7476e4dff9bfe125c79055f181da4372af7c0ff0441543ea878034abdb1e643eb4def80ca37baaf5c35306e537be033806b1bdd0836307820cabd3019407682f10181579e20282f5201d5796ae190dcabc7059c0d655e18dc21aaa87bc51121ed577e433881d1ec9577608e81210bc5576e2a484fe8feb146c3fa539d807e10b49ce95d981c601ea418c1dd01e620c2aebc7d70e3957562908486aba71f8c1f787d69ceb188408386249c7739d471d4e7f8fde189273ace7f038e39d294cd2990e691d2602182c30e923d92443c85b110d4e069c0818b02fe3b2a233c06b08ce23faae8c11502ad573ea818140ab9b04540db55cb90ba572646f8534ab8f13b42f055c58bae070aae1d0e1065141f617a907c9aff35fc10755c1894e384a237c4310a2611baadfc03900f156f626885e09097212c42b4873845a) (ReplayFast.packedGroup 6 0x5b6e3cc87df0fa95b6636284f305d5349e67a8d26a6b31b349ac4fd38eba3f4ab6bc64b2d6d4a3602280e5038e4a32b6ac1a32a995b4e36782b107860baa917c6d3245d5b4638187d4ad9f0f841a196cd82460e7a445d1d111164e628c5c70723155b2e1e4950d07015b261e28382ad8f0f14aca805b209d32e61ad813f06fd1c263848cb8983b07f499947098efe3074384907719515b160b385c11fa24fbab61c7ad031a20244a256c180b601440d64d0b86b6417a384c709183b1dec6624709ad821c246858c1d1971522ea45872ea98b1b6caa35201879209848df50c5878a0d6caca90c5083d3196296862287db0fb48d94c1d8f02480460e8c65298a2fd2632d31718a93076900877f0f02307498b8c64a40708dc1d252018dba1de4b61852d0e5a24ac498893f115a46c490092031ea95b0e3f087792362188431383cb0b3e07dc99956c18efa32f2685d32d1a155afe591813317a54e0658c8133179125d64ba93810b6232aa773c09d00e20c5477355ef8f6e1efc20f553f8a8a141a9c0c97519693b267648e9702f63852681c5f11a0534666858cf31a314bf60f595eea15742ac5554dedaa7e4bf473681891bd94bf60c1817d1bd142ae8558aa0a3131d9c3b7839ea27f0d0420f4e2f9c4e126c7174d018fd234048c45067811e0bc415f90669d4f18b497e42f985f23a9a6fbd3811bed1c2e1a8870a858b0b1489f8370aa8f1ddcaa356bd8dbe1cb2b5dc6d90cc5580636e9572a60b1b3cb0082e50dba4c12b5cc6cf05621b12b5bc4e523555ad605780c901fa40c415c5053a0a62c92b59c7b709fe5ac68548504ad5f07acb479526ad5b1db43b2839cad57143c0f488fea5570c5c95556a982ee05149bc568f823a070a427c0f12d1d06de0e695e68013143c07485dd036e214442788d31042134c00480a2ad4f0c2c39f834ca37303cc8dc56a5878a413a947c42d251d5a8e38e87250a4e1b12b50c4df2d015a7e1ae837e8c03183c300569d8cca11cab4dc43709015a6646c8534ad2f00fc24d9664ad2b19d49525693833605bab48c4952cc9205e1298863102d5a3e17b90a4a2b71434246915aad1b038403d568b8c7a198a13fc1070e76148c13f565f886e597ab44c1df256d41860849060ad0f1f8c98e5685a022205403e5683871609e23a1c6b70e854d4e9a982b8ad031b348f0567f8fa21ae43b8567d9032237c49750d783be435ab3dc03f1f6959e628883032149463e286918ea0c30c2c830567781d6062c03c56758046022ab39c48d231959c64168554acdf10fc186512d8e7e155285cc57d08e509fe263912c82bb03bc875401383ea05d2007c50b085a1352006c1e500ce0e2c00690a5217242f4009827e801b0034007815ca5071cac9415513824a544a86bc50f21ad59b6395832aacd7077417a88feacd3024c17d90a4accf10fc7ee527ba1b649eab30d6610cce2304838934aaccb03bc03d5663833a3f7a753c0931d4d5986333842b0a3611d2337c6730cdd597e255830c9f67470c06f4e358f361f7c1fb83c10faa1c0c9e64e279c6a389c24a8fb29c6b12342488e348b5f16bc979d2f30b6616b4550565d86f6413c02d8142acb716c4663501fa6724fdc7214eaf8b1216143b84df79e0a37dc0c18eae9d6b3f0c61e4e438c5a19b271fc3c3203d0b0671f82c1057a390a71fce3f057e3ad2acfd59f171159660b281acacaf29f456a8133169557b63ef95ec95731ed43b987610c4e2ae26f0cde11bad49fe071927eacab01540a4565380ba05228e0c1e12022213c42d8157238206dab06c0592c19594621c8460ac9f0054236501fa03e07cc1da564d8ee20eb4362564b848237329e2c64327895536081954cac93123c54b5459a8b2322ab23c02100661182810c05d20414b3604e809b22f1287604b809b2599265e4cb85ed25aa28728a3c6d9228d591607a8872ac87025c04d87b70f720baaa97c3bf2a5d46463679190ac831b6c906510d80724434aec563fa3261b0ab1ec559134d42062899080ac771b5c960845b2a79393604d809906c6407a71dce4d1c7558e63f6922aac6f151c23048f5ac6623d2974c0d1019e027404d92e8ac6b071c10556339196134ab18c09b013258ba8fac3c723e90ee604d809907860ee2b17c3bf077148e604d8099078248e2b16c09d012e1514281562ba48a472428156298ad61782b10cc570bda2c228f8d1f12631587e1e182d106120eec0f980deac3b17b458e561b8786586c1569452ac3700d40e09448ac2b13742f05609813602748be560587920984172413186aa04c41b955a38eea1d7c3ae87730d460a4c340554385a221928b2c52722c94cc6869891ca5771344a68524fa4b619ac120913184e60a7a870c2730cd542c63ba8773050e1a8a850c6810d453bfe08781e702ad378624a8dd08cb3240c32c8de09b5b03bc0768dac865b43841964ea98f0225a685891d0912f1d5c1b84605917223a22b1d10d2af511c68d9907729863d5418b960b2a850ace158925c800f001cb02859f0eea1d743bb876126524c9415984710ac60624b0485b30b6218140998b0d16361a4444b869f163e2c9c591862d2672250c48387cf08c6164a302c7770c09158e00387770ac62a1244bd1b329860ffc1fe85408ac7001c53a856310d717b45504563800e0acc2388777264a58142cf875d0ec6))))) (q (q (q (ReplayFast.packedGroup 6 0x4aa84dd67323d2474a843c091213530de2ba8fac983f03b403282f70a36421a600cc01186e11a460f4cf9818e036c2aa4c8999f234722f9c5f30be23222baac3e723ef0efc1da4ba3a0ba47dca254ba18b4e2dea1cbc3972e052e762b2859697372e6c5d08ba32b122e72ba9c0890d455d465438c0b0b563062941c51125055d3e22b951eae9b00ec075818500ed5d2e04982f1214934ce08485549a5b34b46995101a3b64404abd5749856255ca871d0e322b95d1e2b985751da129362818a4d09fd5d16a5b80df0432189ab5dc2652d7554ce157864b2a655d0e042829eae831394b40573fadea1a02891c36722455cf607388bc871f0e3c2044be18bd62f82b9dc5ed17c9342604485c328192cde59b85eb1a115ce638791e0ae6f1ee42908620a19f102486790c0ae6b2ab4593813317ad2f8e5f18af0ae671ef43df80ff12b55cbe00d802500da5cbab98c71323c145d602f9174ae5f05240d6426384ae098c01a488781e20ca4443820ea7034e0454f4be38bd62f8a884ce7522114ffe33891baa7fb1f5ca6196d11ea931b69ff8ae896734ff45934abf98b61bb462e42fb85fe0bec79441ff83fe31b459c81fd157d5c5e07f8d3aae2b049400956f78e1e4a12b6ac7810ef630a268dccf51a353ebe0ec8faeada3041cb8b56cf8f065c52b41c3672d9d56060ec9580aaef0bfcb4150b98a3242e2238d57708e15a9e27096289c871df472155e9812657a28edc51323b544b6084912c8f231fa43c856738a1a59cab49c7df2da158d608496a6abb707b4b4955d98da6576aae8c5c12c3156fe07195bea2730d0489c559f80725762abac5272ae955fe0be957ea69b15cc9a65579838a55e2ab8c6c92ae139a63d28e689e9f1b547a755158fc25bdaa6dc4c92da952661b39514a7c31444a4c53a38efe1ab284cc0e7213146f628491bc9f3f007c7cf4e698ef639a27a7c3c71e9d3ace75994daa6571fbc9954e739ce65482709d0091c26140a824c05b20913ebe07296349f5b0784ae84ea59186206403b4e2d8c521edc27f4e2780ce0794417441583e64a1a207c40f082a1f02712c3110d7647ea711c7671d491bfe0f487c50dfd34ee69d8e27092e124c2478e249a7734ec711849d093238b2711cfad093e388a69dcd3b1f5d3e0e9d18f8296171b5c2a2845b09fd2a4e3f593e094f31fa4acf41ff94f207fc1038b0a94f329e4549572d863e1ba4397572b8a5a1cd2b94c767286d5b0e0a896c2a7971b6c1d993cb28895c9e25a830cae4b1cac7835723851208fab90c16f2aae05d2b8fc79b284a0d8c1fb9366a5374a6c3d4571d8dca202a75cc1771d715c6e2468e2eae331b943c192eaa6a317249a847918f221eca9c7c775271d5c5e29192aaa99f16aca6753eb9ea61fac109821907e21f4c3ae8f530a921b4c3f593f30052576c281913f80b24cf27dbc5c10b353d4e3f593ea9c5f18b43344d3b9c5e3eda69cc3c70fda44fa69ac531094134c67a98e65057e3d8a696cd2d1a621bb469a4d2d8dc21b946964d339a6634ec36f8d3891a3023c03280e311a144b6291912cae2b18cc376866a8fb7077c0ee894e8d8f037c38a85e50bc21d9c3b587db07621b1aafcc79b073a57e41d057138ba2153c2e9571189ca17842b6814300ba0154988570f8c5a4d04acbd5970f9d1b1636286bf2e1b0c4439254e98fde48aa975d2eb0e593a9e3728ea69d673acc2d394e89d672a5c2d58c769c83017423042c19d660b04720570b8dca4574acb866a908b05444225709856e08faa02d40524b55c1e77c8eb702fe3812b82c29f2e070c4c145568b83e61002acfc3c5203f0dec3b487b2914b17ac5b8438f914a0e3a205c40b2e061a845b7440ba03e5c0c5c48b6f08162e2c3488b8329571b94a1651ef8bda2b52836c3e11ef30d8c911440b8c06454c5c4840b16ca1f8ca5587992e062dbc2cf87291d0e47bc83687d708f20c5c91d872088172e24a558799203e3de45ab87810f52250c4a38807115a1cbc39a86dd0c2e5c1c2054f798b3e180cacf8b8929565c0c5b7860322a647bc7bc55f5842e5bfaa07c6cb2d15493e3f183bf2be944c6316895312aa240c488924ea03f5c0c5b786a117121a445c1877d0d362e04301959f011252ac18c859f281e2e2c98682412e0a44c480f570787961f6ab82c60308c63a1c8a9540f8dca503c30593a0a81f50aca07892aae07167c2d6853117121a3c34c8ff117062e045c5862d0dca1cb4753892b091e24443e755bb8a1a14da973c045089e56ec05148978496240c44688970ca91d46315875125ce1b02b80d6b70ed648928bcd14522f15bfe1a28426adfb076c10556fb830e4a22ac0c1852b015be60998b08ad6b18f4b5b86d72d164c44118805705a65ad2b7bc7970e331c643e950b38efa42caa8bc0732a2d4a3e28b928e9d73017406b84609d67027c1608eb305863ae26fdc039008601146fd56f588861202010c021005e050a8e5c0c923955bce02e9180ade32c7c5528133179d5bbe02c9180addb1fbc99056eb8dc24bc2b74c5190c1a15cc23686058c0a16d245dc7970fad02d645d881108da02d403c56e78a2a18342ff52918a2a4a429c9d6910a1a4e4a840c09521015b9603282f3210d4e9e09093a6a7bf0d6c93993deadc718fc13696baadc30474b6fc1eb03852116099818d108a410ab6ec7eb248d) (q (ReplayFast.packedGroup 6 0x4c56002952ca33300148cc5313800a543295dc005296d4a7e002950aa52b0014a525287800a511292fc005289148de0029312a1ff001487f5213800a4a1a907c005253d3d5e0028f56a3db00148f64337800a0cda06fc00501bd15060028540806b001401a513187823f1e3bb922e9d7b31ec6418c7d188a3f1c75e94b9152d3af63b98b0d0fc2320c0fe8ebd177e04ccb208b6f0496497c4924ebd800a1dcc3f08c8313ea211c89885eb13ba31e463b93dd2c8252dc9d993db2e422dbc3138bfd06465d840a88ebc9f8f001458687e1188a27d4642920f177e3c845b783c31f8e17ac63c94112c823f543b1875d2c2a50ecba24fc7988a2efc5868a971f8e05140998d6aa41f32143f087770782453c366964119024f6c5b78bfd06461e044f3929b18fe475e36e93909f8f32143f08a9703fa59045b78925108a22a436e893f20ee3f1c63b51d38db6453a8a2c203124944c61fd93b293bb00143c785bf13b941663249480a03b40243404fa5a41e49da7b7c70324ee1adc45087672ae20ec42f14efb9f021cb276cc4e50bc93b2636d901c98f731ec2f68b0c9ca31b7495d4dfb8bd631e2528c7df2a8d293e36d93ba944331e42f58b0c9433027ca4749f3900e57f439749dda7fa41da4ecc0a90a05274615892132d710dae1b5816123a526fe90d876b133d26d64949474933f1394b5b83b10bc9264e00297252b1e00d235bc76b0eca178435b927692ff1f84062910892fb00148a24977800a41049fe927692e304f44b1496b8afa23924b2c2192aa1258e00294ca923f001412c94a50c925d9a422c925291251d22c8c2a12c011226a1b875d0ece0efc2f09563229d03162e9879900e7052ca92931480e31c3c98e406f8dae141a036c5910f3e1222013c11b02dd0096a89816e800b27cc3508004803718cc8eb4005800a4a54ab28a190b7a27ca002c027108a01bc03880051442006c012897f1db20504039937d08260e6c4e88347149e25f44ec4027908a01bc03880051442006c012897f1db20504039937d08260e6c4e8806d1bda247c76495670c06031419c80af0632174c992848b1c72009c26087a91bf6250c403872f0a223ed46f44073908a25fc76c800512c64d74ab0896b000a01c4037839b079628841a3897f00e625dc3cf86810dba39424b1c9710efe25944b5896306a24c9482c497d932616ac38589b4908b006c012897f1db205044cf8a51137e25fc4be8a21000a01c4037806d1bda4df42cf81f708260e6c42289dc804f288400283390036009c138936b26fa1dd420d4ed9944200141e28ed905320e0a76cc97f26f538f62d596c292ff559c5108299046a38f44bf4ed5878a3b463f7821b0841290636b94e894531b34a744a2193e601b452080710d361a4414f8a21145209049864ec18d9a48aa4bfc00500de01b410d81a692f3549c0d0944092ef25f44bc897f26e625da758c6d32c712716099905692d727144b54e2386ba5d52529c6df28e9291e841880f2add283e286846c94130c7c4f34a0380723ed24ffc4ef0bc127f62d581fd2d85279e3be86df2535272e7d28ed493471b6c176489f9df60e2c75840d3816201e2008c7e1290d0016008896b2ace034c0028a0f246e227a069c06d00de27cc2e481af000a27fc06989b526ca272c4f389a313f9279e0fb89e70796585a069c06d00de27cc2e481af03ee279c0028071148e034c4e5839b0796433a4ffc06f13e617241b6972e93fb01cc0378ec51d9615cc76649ed8286549a44fc9f30b9201b403781af00e6227c76c89ed14a61f849a8489f83ee00444f9848b13ce585cab540d581d603b486a4005800a2902069c9e701aa034c1c283d10802227a008c17700224dec9be401182ee00424fdc7eb2a8d27162d58a0e9347227c03980711ede0e2c2bb8f38913f01bc5048ec10aee3dca002c00500de01c47119561113d001634e8699138a1a844f3806d13461e1c0028a0313f627fc9cc8957100e1cbc18c868f226227f24ffc07300e21b7437286e113fa4f144ff4a0980e601c40378ed09347268c3508a08938b1a849f449b1848208d24d1c68f0d321a743ee86a10ee6279c06a80c500e201b4002947f138a27f44fd89a3053e59041a649a38482496c485889323a226c413095fb13453b467b78ed0a46f01bc0388e2300e648da9b2c79b26c95de62969298aa8f1b54aa3546b8c5a51aabbbd3592eeb1dac90d4ed39f4a3b4abb9c76f2e4a0adc1dd548587661dc24e8c77f0f022742740c29121411b8ea4284068a5f1b8c297872c9c9f393c0e481c71d01393e71c81c51c9d5dc68998864a2ab02648aa576f8f6a1882bb6c7b50f7a109a2a8c0990aa25d9cb47576b8a3611cabb4c3c307694ec63d0859927621dbc85556d58efe5b52a87c50b0a6a434405250aba8fa543a7d4c97521553e967d2857d0aea3e8a7d2cfa50aee3ea2aa5c7e12a955d9e3b897258ada15ac01a4efdae4a3bf2939cf950e563d7a222c44524e55d9636d953eaec71444395853aaec30414209834cae635cc436253fd8fc24ff2bafc7a9127a246494d82bd0d5521ce3be86df26724a74986929b128621cc40380f50e594a763be929caebb5ae429391feaeb70c64b2556bb8c7a5aeabacc5530e9d54c6abc95312e995d5e2549244a1d30f0c15890e8a5ef0f2497b51e982f623428e9c1c10ada) (ReplayFast.packedGroup 6 0x6babc4c52326395b26133813f2d915e1e0fb91d8847f0ab411f57858aca4f5abc1cc170e162aa2bc0c7ef0436445aa7ad4f519655dfe3cb8976981f303c2d88a86aefb086c0d853bf878e0ce49775205a366481483b4c258efe1e046124c89a77e3222a98c5dd2a615dee0df85e4a4bf06fc2f341bb878600c400f936524be0aac0dd80de98471df461157738a4e2932bb3c35d24c9596eb2d8aa2aeb71dbc2c95755842a189a37fc51d0dfd5a2e1ae83c1046a5d14b45902aae8b0d741e0823523f60ed2b9fc05b00690f9606c82b907c942ee1af90ba87cb0f9476355a5804602ba611c77f0f02308a664d5a519915cbe3f088baae530ebc8d857258eea1b5c8a7522b8dae48aa9b6c3d129924db492656ef87a249329b5c1451c714b1e60785ed15ed482e963936b24165bfab71c5a7195928163bb835d046a549c12c8267027a386450256d18b662a8ab65d4410c45557ea8181429f6f059c7db470d87fa1c34aaf4be78bda2f9ab61c3e108395b06a2485e0ad5f56d427f55bd86c6499280dc6d920355426135825b00693c26ade8ef48a87154c2a191b49def1dd431e95089cd739ac77b81c71e11058e0b183f5073558c6ada8500aa731e84a9c4423866e108ab17ce171d320614782454d8a9a14fc06f561fa3921402112c0cb01b60892b0ed0372a05586e3cd83fea837506c6565601995e16ac55243ff87fe1f5aafdc6dd2abd574e81b9508ab530cf46e655a58bda2c7aac7c3bf07c2501a644cc891a0d55c6ab283a0a96b4ca41259656a4070d8c1f0834324ba4d8c9014cc7a96a331aab5c3f307ea037aab3c39d07420fcc8da556586b605bc08d837caac710dca1440a98a0617840549448aa6f13fcb778502aa57150ca209258aa1732dc2d58aaca9d3051474c54d9999a17b4591532da65a53629b3c36307c24d9c1a1549784324aaa9d8d65d004205a49d8548388ae13faa0dc5ab154550663cf828727fa1ddc64c93baa7fb0d9ca9b53cd8fc24ff29e5d33b23a94f161f08330a3270bd4b5551918f360fdc9e6971ea1e7057c0d64f4d82360e8265cd4991e9932661338cb8992f58746634c95a7325064a644bc3aa4e0d74812825904ce56343bb93a7140a4f14321813d16e528169d390f294031fbc10d952a8acf159c9e242018402544c5008c7d16de4f3c5df4201940a25fca85893d18fa2f0c1004c93ac2a1fbc91c835d077e409481581bf26ba313610e96fe989324ec7e4893d12325baca41924c97870d74481902504824b3c6404b7386ba0efc8128b1584ce40aca938b11823a050a502c2010d9a53a463d4a01990625fca89950b128631f410083bf14021b6ca868c809403250c40386cf140a2c545008b112dda17b46494b1585620cfc36783bf2ada464436e87110e26464c397919909c60c648fb93cb2c5d28164a18807127a240c372925b2eb61cba500c2b1077e1d8c3af83b52eba47fc1f18724931f5914396420197fa3254a898781218224ec4a38fc9112a22b45b9898f140a28046268bc3162a0f449cc8f2d283648b498484070a3a079c1009496931f31148608947115a24ec44a8fc9127a22343c083d127323cb43a6924d219e101c36e851d2ac6077c754904328a2073c4c7860896e732645b98c48992b31145fe9513190643044a388ad29920c8c64a48a5914a2b4a64ad58d16dd2dce1e890c11016251c36e86e50dc222b464a8c97299255b41918b72aac7558ca658b48aac72f04ab68bd0aac3167c549554b84361072a96c14b0aca54b48ea554789a24752a96c5d52a4a16562cd859508fa4912977c7ef25dd548e37094d0aa37190cb5b551392fe321aa86c6e113e5542e3d490c10f023022a65c32329914786388871301bd06a601e81a8a03b40748f0503d888625221a5c34b2079505e1f8941691f7240447d92f0a96f1e5ca1b54b386323732a52c7e1282244229fed3fd0fa54f3648f93cca91f07f44925489865e0cec06f4fef81923fbaa43c7b90fa951960f68172a883032c06d821ea5931f8c20987d687df4bb41f747198f321c62927c3fd2a953af6191929a9bf71dac3b7973e92ff25fcaff897f28ca25fc6fd8ebd18f537ee63b8eb318f62a5c642877f12fe12246428dfb262e2efc586870b17f944460578500a17700841c0497986961f8c1f887d88d8f0f9c4bc92c90d8d3dbeb9490bb0bc11b1e1f3963106ba4c5c7118ea1204a49a492794412a4e0b3cb608231060a084410b813d2dc200d415c84e90d8d3c061a291109d7b086ca204dfb87ce3a84b57944092ff25fc34e8ebc92ff31ec75e89f522622c346fd87df1ede504478093db27d625faa3fc7df248d00160029772a2ab00148aa53b1800a4ec22a8c0050aa1514e0029766a8930014b9253fd800a4ff2855c00521554126002904884c7001413146c7800a1b1aa22c0052da110560028414a7d700149f553cb800a4f2a887c005221d45e60029178a7d30014b6553df800a5b8a9d3c005274d38660028e18a78b0014a5953bb800a4f7a8c5c0052315425e0029096a4f7001493d5061800a4182955c00525553ece0028fb2a6fb0014b0f537b800a586a9b9c0052a3518fe002863ea57b001495e5111800a44429b5c0052ba54d96002945287df00141f7520b800a482a84ac00521294d7600295a8a6a30014ad243f1800a0fc2992c0052a45))) (q (ReplayFast.packedGroup 6 0x1b7c4f382a10cd60c6417182732b5d527e36f971b2d7951b63f094c4a88f1e64bc7497186ba25c20ddc02b03750d2e369834aa8771e649e654198fd65d62a0ac0f52ec518062878600888f1dac223518f81e6463a106c0f304192a263b48a88a7bf1524a5149d1878627429ddc3092ec14e4e3f491f4a6fb1f84b0d537b872a5c52415c06b10554a060329280a10301ac840506781ce419a9b6c0ed2dc94d963bb93baa3830d6cb2e4115822a4702941c2f725054d7604b937ca68f48e49ae51b983c65672782c49527251c2e3c0870a974b077cb734b4781e259aa3a1c1df237118060ef8600801b0bfc006400983c60022223c4470e851fd6b008ce08c7303b4af2463186021fd2106c1df0419113678793de87730ee49bd4389a88e4d9200dc78900350dbe023889506a256ccbc241cb889a18c4329412f8d220f940a287a50cca174c74c86872652433431781451d321eb41c4893d127624648fc8ae3025e073c0e981cb1e0a398477591cb288207ac8f6412f86de011c53a8b1715ee2644097877f0c712b8e0a28e9915d22a145d48bc70396533ca928eea95072e945d78b471506523c571532da82a2b72937c7eb27e5482e02e9194a11f56b40b88361244d3e7e54885b31889081e6658c15154e081c71e4dfb8ece37ea638c6db0156423a612c3c90db61ddc8a7969f29b24a849638781184a2fda1f2d58d07c911ee23d9000984b1b6c056805d05da141c18c977897ef57740a14b5f83fa4c225aec79d0eda2d7c9894a898ede5ca42f14a05a18254344a143e58d0e1a341f28bf715110f961f28a05184a335c6728af98c5e2b0e4d88fd8940b2814544ca890f3e0d6c14383a115f22a241ad879f050e0e741d081f507960f943bb8b5d02de32e408d862b24520904a6c94f5265a49bc6388ac3183a2cea544c3e515123e7c5b994f51926317a7cfcf9f17874bb45e14f9f95120f9462f869104022864649cb23182e312662483d119d92fe6025863895130f9454483c525da482ca6c4a8987ca2fe4a6c83c1247254541ae87970fc250ec54480df0a9653d461287a7128e22b43d288bb0796317c204869103ee174c3144c49983a2aa25fcc3e50d2253645fc835d04ce0f9434894d90f2e1ddc8c09346987330bc2f48c3897f30f041ae87970eee0e04b799346943316cc55443e587ca28645fbc23524720f04827825906b61e7c14393fd19321ddca0c8e190aa24b5a546ca8d190d286650c83e496bf11f43404b5d86b61e7c14383a10eee05a4581d49f24725e9257cc3c52b2a3e7cb2e4ab58b662ab250cc35b0f3e0a1c1ce83a103ea48e41e082352aca28061ad879f050e0e843bb8169293e4a521f2caf90d2208049b696d514322ad458183c525da5b24017803300620d741f292d7038615ac50087a71926325c624942094030f14bd58a0129c52c0e91c83c106ba25c411a968b006240ac06c96a703852ad6b6a823504822a343d3893d120633a49678cda951b169c65b4a19a6da1a441008af9156a28645b996d50f4e532c4a388ad16ba2fe45468b5f160624925aec943100e1b846248bf728ea2d72540c3d129fa3ef456e8c1d150128661008ab516e653aa164cfbd064614b420383cb1d8e0a848f98a1905912ad6b6a85a70b662adc5598ab518924302619c5eb18654db6502869104022be491c8bc326da53aca3694cba0961deca658c492096251c4568943100e31745c294fd1f79532e8258947115a5e8c5cc94cb18dd53ae60d87810f4e251c4568aad2f3a318a9b6c5b329da53ac5568a91150e0c8c3bd936ca8db3054a368b56af5b4a841e292ed2d925a9c01757a7962e17ac65457178aaa140257ccaf906b60a1c3cb83f707392be6a5b8af8aa5b099c02e838295f354b43cb86910eee48e41e0835d15f21f84544971712e208d401980230c8a40ac3b8945302515c5e348952d15f254541ae879707821f84a1d92391512037c3bb96f512fe1e9495d85d32f4e5c5c31452538ba65dfa57cc35d078248e43cb87770f4a2be44b89527046a173401980230c8a40aca2992692dc2494a57cd7ad0efe1e0457c9438af5b5eac4bf87a71286201cb1097ad0bda14c47de8ad4af5b1e9c4a388ad15422dfca478b1aaf571e9497257a9981a17ac57b4af98bda2be25cbcb970bda2b7297ac947115a250c40392f4aa5b54b4502d239140954b63cb86912a5a5e9c9a3d51507820d743f08a8924721e5ca1d90770eee4aec31391ed0a024d1c2b2866eaf4f0d743bb91812de6099cb4f552d8f4a54b49504b5b959e17b45ad57a58782258abd1d35118b151b65f9946d18355e86b5392a0abc31e043d38943100e24f448c8fd70c5e1b84a63898f931e5782aadc6e11252254caad872eaf3f31746248c62af3b2c9ca478b8aa9fb532439594fcaf370fec1fc920e962b2c5411a5799996205445534a8987f622ea539c07f0a1645da017d313005d0a0e53985ed151108fe141823eaf2f0a849ab5785825e18e23add35119b518e644a81510f1a0e4c11582ff04f6219c3fb86390ab61d6ab97c5bd2f094a5e94b93af07965cbc66d53518dc253f2017d351005e258abcac7b70f720b92905c7e124155e4e37694fcaf2329bc8fc8a6aaf1f16f49e6578d82e656ac0f68420958317b4560520b8f2e54549054971878225c4a93578b84363b5474fce9f03ea) (q (ReplayFast.packedGroup 6 0x250c40382271702334cbc98a530782336c8cb8cd6844f035410383e5031a20dc7e18947115a250c403893d12321e043d28fd723e2012c3568873118244c411348c199925e4c59c487390c646cc83b83cb0dba101c20492f1057a2b540fe8a7c90c717549508e87248a4752356cfc3128e22b44a1880707ca0354356869f044f089c64993512f391ab6245869f0d5a332443194d88d5b16f4356486394a63aecb5e8b7f0bd23e0241bcc5918b61ddc1e0887318be48bcb10418d840e0f943c080d510c63f0c4a18907100e27f48f889cd106e23040c68c9326a2527c67148c187921ddc52891d3118127f61308aa3163a07f460e93af0796336caf68c24939b3f0c4a183c907ca035434f88c10b7a1ab464986db26a247944f948c1a9b2332436d835690c7081c1f2878118b2316c58487a7127a250c4818907100e4c644318c451182527c62f48c18db60f243bb833d2aba1b7455f8c630fbe45ac3a74863927a240c96793190096250c4038c5b09161a7c62f8ebb2d7a17ac7c0483798fe5e4ca8946ada876034490245db968a5e4c59f44778ed25d6c23b9312840f1e0406a87a7127a223435686ef040e1e043d3893b112a24f448c888d120615c498c92cf0f1a2a1457481fd183a17b49d785da8f1b48542bd46ef98b22d9490a8bb48d5b1e043d3893d111a03540a7820705761e043d38947115a24ec44a893d12322234481857126324b3c2bd8a8515d207f460e93090bda176e1e58bd723662f2a2bdc04b23f218bc3c083512086091c92195b3085e044c3fe87fb10ee23842ed94d123e60bf41524207979a4ca4821414f8f021e9c49e888d176a2a4496d8b0881ab035460a80d51962053c2bd83e5184603543d3893b1f9209a462e8cdd07825a7c09682070d2e33943a6972519d115ee0a783e5184603543d3893d120633545538c5d1962337492d82412d3e2c8409689fc849b1514311414f81aa305406a87ad027724f44468bd1025f432c82140d5829e04bc1f280d5027615ea122c319054258120a7c12f07ca035409d83930d5a2ff461187a71276239c4a18907127a240c54389c9139a302c6088c1316ae3f5c31781cb274611a412682450de219b413c88670fee15740a785828d5b09841e485818daa0cf4a65412f81aa04ec09786870af71a5c1c9cbfd1816304ca278c16825f0354097836f975230447908b56825f1e9409d80d506de04bc351436f8f4a174c34686d506dd0e2e7dd829e86df36f45fe8c0b1822304c31793a308d21bb47c28c1b090e4b1cb9b914e831f09a411a40d5a26a3f0c4a188070f4a04ec2e980d507ca0dbc0c786ef044d0dbe34b80d50f020d648988c9686b326c47eb418d8792098436a833d05da02b43bb83c9245e4a845fb969e81ab44d47e18943100e241c3c087a50276174c06a818d028a04bc74c86a32de253ac13ac63314a61b7c5b786ad16f506363d285d315521bbc65940d58f4a04ec2e991351f8624ec44a8943120e24f448c87810e521a3434b818d1fae18bc8f891f90096051474c96f115c655941a882471e42490ca5a95b3085e044c19e87fd1ebe2224195908d01aa39849a48e16831b1e942e98aa30dde32b209dd135031a0f9461187a7128e22b44a1880702762a1c6098af703fa103418c869f182e294c94e8b5705422fd20c6c13b18161dfc34f91350f5a251c45689451012250c4038907127a223409d8c17150e2ea44e69035025e2bdc609813303fa30742358a0914a64a74af582a5031a21dc713413b82762a7409d91351f86250c403827507ca1a7c0c743578dbe27ca128c25110c623020c7ccb3195e294c94e89e7031e2dea13ac13b1f8624f44468bc725b62c5a09dd1351f86250c403836f07ca04ec34f8227954a2aa4529929d13ce29f40c7c2a106322fd209dd13506de0f94245869f0d360f0409d8fc3127a1e040c78a2b19a60d747eb862f23e2090449a804b07020d641ab812d29f9063e3c081511f8624ec47385810b0614644a288091286241cab28227108228ec66b834f1fae47c4120804b070204b40c7413b86da3f0c49d88950f021d642ae95b3027628ac6698fd717f247c209dc78102a23f0c49d88950eb20e4c2ad855d128a20241138275027628ec66b838b1fae00f406a92808277089c66b878102a23f0c49d88950eb20e4c13a8943120e11ac3c683cd2b66156c2ae8945101224f448c8fd723e247e4025818f0ff620dc09d436f8d2244d47e18943120e24f448c888d0f02122c34f836f154a2aa454286332aca1b7c98589e706a2474482192430cd619a4193822b008e15742bd9081079e4b121b7cfc3127a22343c09569044e28ac1b78bce844f05447e189451012250c40389070f0218ccab2846b14a64a7436f89e72d7a19ac193806904ea089c15281fb10ea38f40c8881300765992ab4cbd32d7e410a89acbf318a62a4489a87a50ba61bbaa67cc5b18be006c62246ef8dde56dca6751358d221a7c34d8c5b18be21cc62c4bf584c244d2377d4cf02e656b40f6962e840b17ac5fa418f82a238f40c781fb040a43aa235c6330dde11ac33455658c661bc4ab454fd8f4e2514404893b11ce054471e8583031e08142159280a9d70994171436f927a223449d91d106de410aa65c2e505da3eecad754a3839e2492728ce510e9d0e2e0fe8c1d07160642171c633253a) (ReplayFast.packedGroup 6 0x16c492195b30396044c2ac87f9119a218c62f94cf2bc256c48eb8c6290c71b6c3f5833d2bb2152472846ef8f021ea449e888d0ddd176624587810f5224f42198bb50b631e048a887a9127a240c967804b123247e4317893b112a0d4412395b3126a314c089855b206510ce2198bb4844f133c34595b481ab089c60a8227154e176406a85b10b66089c2cf8c5d190228d4665944719d20f44b0b81f70499176606a85ab1962089e1138a87044e03542cf87a50b665d445f98c0f17fa273cbd4943b0aca306c9eb8c13218224ec7e4893d12321bb477a93b7101613442ec91d527a5089e06a859f0f02089c43187a912763f2453a8e670bda2a84a528a93140d218e5488227844e03542cf886310d622dc4dc87810f52251c456893b1f9227f448b83d1261249340fe8a931645245e89888e1af3a33b245bc7810f52251c45685b116fe4bcc58d81fd124a1a7c666486b8f021ea44a388ad0b6216ac6558b1703fa4c242f5891690c703542d882270f02167c3d28f9f29e6315c4f587a910c624f462c891928762c2c3428c6309a23bd462d486396ca52345da89eb0f021ea4a1d913110c520de1f28c5a844f089c41b83c90eee03542cf886b116e1e043d4893b1f922a4c50448b79522089e41b8227116e03542d987810f5224ec7e488e107ca1a5c34d8c7f19061d3444f8c8691c3035434d8f9e844f03542d987810f52251c45688e1044e2c345af9512844f035447087810f52251c45688b70b5620dc11381fd2c2e4c241e58975283646cc66d49758f0218bc8a88fd9089609042f5891723663314bb2969f015a2fda48bc59f29e25294a8542278f52250c403890706da0aec58e862f22a23f641f2869f163e089c59148e1916e035441b87a51f3e53cc4f58c59288e245a45bc0d50b6220dc9798c570d3616c458d81fd0f021ea44a388ad081a0c6436d961707a233441e589430f4a25d41e4965b0c5e3f64aae82410dba5b6c612483781aa27145408a91150a1e043d4893b1f9224f4446859f0f4a410c4b7842f26521dd434d8eb3287649bc503442f8f021ea449e888d20863aa4023893b112a0d44ad989190c5e47e48a88247106e24d409885eb085e1fec00c88e1116e169c2274a81938a21ae4358a74938b03545408a83137316ac4e287810f52251c456859f153a2ba44dc81fd28764c245eb4a9d8b5627143c087a91276225449e888d0b3e0d4482b92db02fa25bc916943b164d27163c08bc7138a2c5a541c781176a27145844a8181aa16c43c08b1b179627161a889c49413474c503caad2dde2aa24fed2392875245e3c087a90eee49bc431d79f18bd20de02387a9127a246431791f922a2091c49a8113085e457c94442c7846a3b1c12082c6906324940e790428cff19fc2ce42e3940e572441842458baa164a103d6f9152107fe0b89378831b178c097c767236103560978c15031a1a1c09781ff01a9063609781ff031a081c1f282450f5a250c4038c1316ae294c60b4245825e2fca103c7ad127a251c4568a831822225c5ab41ff8d2e07fc898812f06de06360978207031a0f9406ac0d51826305c54e97a8840f06344fd81fe831b1eb44a18907025e06340ff83c304ca081c34386d90eea453c61f8c130d360b8c122418d81aa0f0c0ff812f0f5a24f4481888d1232063410388370f3a3044bd48a870db631c48ea814b122e1344a9291f3173a0a842de82e505d60cbc9a491552d5120de3d6893d025e246406a8c132f521df48ea84d1261609165d79783160907fe09792c6831b090413292cf15fe2eb4a0f8a8a829f1b84a6391c5286652b4396413b85ea561a097c0d50f02053c3d3893d111a09140c6813b025e2f441f28837157e07fa41bc7810f4e251c4568943100e20dc5408b9f1686523c565483795922d049de8d3683ff1e043d38947115a07fc41b8925172d04ee0c6814f048a04ec1f2826110c5227e1e1972490c71e043d3893b1f9233944a388ad184a33a43a68b3d158a2d7c69748379a4617b45a046ad88563c12128d037278d091609d9131048a053c0c6813b0f021e9c4a388ad0f4a07fc111840907963b1c75082372a4a1a7c2ea889e82771e040a7813b0f4d09160a783c3031a09143bb922f04a1176eb0e814284a307fc9d78a5119d109161e18781029e1e9c49e888d17a2474412082078d1a081a0c6cc5d029f1e0406a818d029e0f9412887a71286201c1228aa5048a1e0412887a712763f2449e8919029e0f940c680d514120f0441b424584a2053c1f2818d01aa1e9436c86ad10c6176c9a88ce3174609144f345db9892176a356c2bb0f0209443d3893b1f92250c4038907029e0f940c680d50f4a218c356414f831a03540a789fd04a21a1c3c087a71286201c552ca0910e64d444604a0994122a9455fd077240a148ca209550954b33249508a9daa8e3aea504d4d920ee481436b80cb0a465dca4fec14f0f021e9c4a18907127a22343d2818d01aa099434383c3040e27f49a8886319c61a6c171486387861a1c36c8775229e1a6c43149fd939a410c5e949cdad7e2aa2460cb8b14a6338a439cced2f26337a41bcc632ece316a356c78118c6317c4f289e918b6531c8e2943307b25594ac396bc8b031a1c62d42518d2e0632113c04b0dbe4a74b5e8669045a0944b3942078d3e16020c6c2070eee0f940c688371f86)))) (q (q (ReplayFast.packedGroup 6 0x33148ea84d126161a1c671442f8f021ea44a388ad127622547e4893d111a28ec6768bd307a253248679399245a1bd409886f30df509d63ba87810f5224f448c888d0f4a536463692a12c76590482185650fe204b43cc91d506d650c426884e1261600d413a8cc887b3563436d806107860f5c3c081530f52250c2b880d502ee0d642e0845b07b20a945e68bd32a1a2f5a152c7810f52251c456893d111a05dc82182a5039e10bc9848cda88b71b6c1e1914f2c0650ea226c25f0bda2c9a1ebc69707ad10ce04d809705d50f663c087a9128e22b449d88951f9224f4446899515d22c9c82183d12992433c9cc93f524590f5e0a9806101aa044c1ac83818f021ea449e89030592325a1acc17718da325c21785d882a70d640c7815286b331643c08af902a50b264d892ce844f3c3c113813f027a113422c802e844f09b436d8381044e1db4a2f422784da3c3c1c093e90eda46a20a9c06101aa054c11396210dde170434d86030ae227aca1d82c8844f01840a982272c420f0cb9286030ae21a6c164c7810f5224ec7e48943100e2c244f489e518be318c62286e128de4934297929b0e5a0f641eb85eb01ea239213ac63b2351089e030815301aa58842e086db07861e043d4894318b24544225953d287610cc62c415380c20354b1081138b822a4a030c0d5022601840a98275044e563422d859f05922a4c19042c98f021ea449d8fc928ee2a341e09724844f044c0a9806104ea167c3c087a912763f24113857b0ab611aa113c78100c218bc7ec82412d3e1e04089915108960354030815304ea0d642cf87a91286201c11382c9064208045d084991f790b26993905b27bd089e3c09151089609d42cf8545044e156c16483d12f0e433a164c78122a2112c3d48947115a250c403893d123221e45c582c919d915765919477164d156e2a294c288d715ec2cf878108d50d6636d87770792453c2cf87810f5224ec7e483590af611ae66d878d07a2493466b43598f022be213ac7a508d61e0457c8cc682a7054c0c7806082a7044c030855b0aba054c1ac87810f52250c4038b8119ae09d452987e119a61e5c97a43598f020d622aec153226201822add58d00c109d63ad8cd682a701840c7878106b2325a030c06102a6156c34b8275177e169c5e342758d0a09d22adc15300c21e0408987a9128e22b449d8fc9127a223406a90430ab6157434d832128ee2a34b928837039e24941e194e4906f2c5c2d38b0c8abb167c36b87eb264e4b542a4869503ee084c10c8c95081a505c546455b8f4a11ae34d92e4864332cc2d38c8282a701840a986970d0e09d63c087a91286241c5e38bd3179e006c34d8bbe82a7018441b811301aa1574435845b0d0e1e043d4893d111a410c4a388ad1286201c0a98275163e528c5c141538f021ea449e888d20863aa4023893b112a0d44ad98943120e2c8c6598a3b19be2e1c09881cf02a611acab28841048643542ad832088b71b5c2e4868508b62c2c2a2953f2b6a2194267486b8d361a1c3c087a91286241c1e1972510e64d446718c87003632da41bc55d00c21e043d48943100e241ca6c86870d36332463d96bd003614c465547f988d2168c3f9c5ed1955168e58b8b1f08d22c322aec69700c3044c06a855d00c21e043d485a30b3e24ec7e48bc70b4e2efc2a287f317a651dca618bd68fe755842d1cbc70b462f2a030c59f02ee10bc663857b0f021ea449e888d208604b47548241128e22b458e85450f1a335c3f985eb039e1b6c65d96172e9e0f2c1dc8089015a1174030478d8a8a1fac310457badc631f22aec11301aa1e341528bcd0f021ea44a388ad12763f2449e91f1089615743c087a91286201c5e9935117ae1f842bd8b4b14a64bd43cb8bce8af71b6c1e1920d13e61d74a34455d92321e043f585490da6576464a84d129a21b743a7831921aa07dcaa88bd6854b05dc15287810f5224f44469043128e22b42bd855d19ae1fce58e94a3170115763c087a9128e22b449d8fc9132e1fac2a486d30ab915ee3c08177054a1ea449e888d208615ec66b9351163a336c2f581cf19764ccc544929707965da466982a1174515ee36d87810f52251c456893b1f92265c3f585490abb32549f58cda854b1e043d4893d111a410c7548047127622541a895b3123218bc8f891f90aba52341239243026217ac0e7857b0ab64ccc3fc83cd10ea233415292f1292a47ca3c6cc6d022603540bb8c970bb33aa43c087a9127a22348218047127622541a895b31286231448c862f23e247e42ae948d048e490c2f681310bd6073c2bd855b16fe4ccc86a81530fe61fe436d83cd0632203c4588875119a0f0caae8dcf089e0a949f084a523b647ca2aec7811fae47c402587a9127a24648fc862f1276225444683512086091c92195b30f1a156c2ae916087232f845774153879e054c1c845b1a21e1d3a2acc0c3019e0d32089c55902261a6c34387810f52250c48394cf18a5156634b81128a9f5694280411398b2044cb10855922621e043178fd918be2d94baf86df106d089eaec86d30b92153ca9f8865044d10ce2198c5e8ab31e04b10811313f60f243d489430eee317c36d914f086754346314113ac421e043d4893d18b210cc37785d918a62ed4a70878122a21ea449e8903259e012c225891923f218bc49d88951286201c4838351048e) (q (ReplayFast.packedGroup 6 0x557a4e4ce011e4e125479142a7854e1b4cb1c82a68ab73d6c7ac84911c151136a718ce6865b156c67242a7865a28f41538a411392339a153c2a7065a1132153c3c5054e4bb4b64802f13f628d251ec32d284128d64e48a34854f100c1b6832d04d227241534a3586da0cb420182a6941300c40118142939f46541c1432d865a273c1e289c904d248cc8ca805d0dae48f2503c0c901b208824fec3c525de10742e68e9e939f0f144e78383027e0cb44e492ed005e27ee36b8459247927ce3bb923906ba514a4e7c269065a27263d283e50d450cb6201832c938b0f1484789b986b61bba4d5c5211a6525d61e2835b0f3e0e741f5835b0f3e55c23c6c3c50eee1e324b2c03b007238e2298ce590a61245e075820e916f5c1420f48758eee050c1b08121206e1dc2439c299046921ae3f78c4c90c71b849754841a0b65bfc057454f9f06153c6f28e14906f20dc70a84931c2120de24b93708eb708acaef91568deb1bd43ad48318bda2c02224c76d08911b1e9529240865b0cb4363478dad4a47043cf95028de756ac8d8430f861e3dea363d58d16e5176634c897e8abb1b6c4ad4531993a3292196c32d0d8e15742988ed5078a4bbc1e58319196a33bc3708785125915766758531878a4bbc3f795570b96407c14b978a865b0cb4829440b8fc65e243c6432d878a1fa4379903f14f23fc43c887690e3a0df42ec832d1a3e3e5470d8c7b093a125c7bf94d31f110cb61e287e90de629e481f876906fa17647f887910e3a0cb42988e591f2a04fc1e295f504c20a64057840b083e40a4698453194f209047f887e9078a14c42ae85a1195e32dc983922b222515762ae8f8f09ee479a196c3c50fd229e481f876906fa176409f8c8302ee0f1441895f504c20a6414880af065920c62d08cb2865b3e5470b8f5f1e72398418080ed065a46723c6cd3326c2109a3adccfb1a4a17e468c46f599e6340c68c46f38fd20f1482282350342418a2a7d395091a383a153cbd10a9e0a9a377c37b06fa016c7f9455b99ba33549838ce88a9f1a8467342a798ba153c1538ce70b3e0f143f492bf207e413453c876906fa1764bc58c8121de332a153cce70ab60a9a2aecf7b0aba49f22ecc19f2585157614d95d5061f385c2488f84854f0f1481f876906fa04fc53c87e902ee57d4928829905220a6c12c80af1ebe107c79c8e171cc20a9c1878f508ab7172ca10454f98ba1134673452f80ba3904018814289d740649b0444d889a5082235d20b0705116e6508ca2889b1a3c781844d211e1fa460a8c8119625e6466e8469298a3b14804848529a65754995854e889b0f14aca96a506b61e548e0811b1a4110be3d085c102ce2e721ecd3f70f510f5eaec952b09d50e4e31986ed276e15cc33442758112151413a43818d2256d21b7d03b15d10d664818919263251e4a6842c98ef61b84baf422792ca037a0e5c8af09a503564bf8bc480c3018460a806101aa089c0e582c90b825ea48ea907509a250ec60d86870ef64b7448c8ef518250b26030822706de0b241ac436f80c2072c1b7869b0d0e0e4a1b7c1cb0eea49bc113435997e6302c60b8b570efe0c8c4f3929b100a304c36e86e10796004460d42c98d2e072e06a8061044e072c16485c113fa306cbd491d509a2430449e89191dea0f9460942c980c2304431780d500c2089c0e58bf305925b5456142c98c5e5ea43f08a89298a0d64164859f034252c41bf42c98fc25dfc54982c886b33d54aa88f530b3e14b43d6894316ae201ca3341cb8396018460841cb81aa018411381cb0b825ea4549907528760d641b7436b9e422b3a1acc6db0786306c5028c16839701841b7806103961dfc60541cb80c2089c3d49151127a250c225891903961b6c60d8863182e0f0ca8641cb81aa018411397a903961b6c8a8844b2a7a1f849f5977f059318842a2839283971ea449e891923f2250c403888d120618bc7ec91510096112c2eb85c917fa072c4e48ba915ee091c09888630032305c1c988d32b621b74370939118350b1e18a87d484eb133c36d86912d5d089e03092c682a7090491f406184ea063c0a980610f022f443d4835120ae251c4568227058e2e1459094a319c90b1e34b827582a6018413a82c9044e1e043d48947115a24f443c8b8522623394191840707960b1a164c15300c22f4466a82a59e422e120a9d58d02a509d60308fc100c22c82113c06118b9054e0308c5d28422c845e883510f02415c36d83c30f021ea44a388ad039e4c24b0b8ce90796453c3ae91b080c30354030815307ae089c13a82a502ee17040c787810f52251c456893b1f9224f444682c928ee0f642ae8b8b10622f5a164c571164628f4a1d842e854b09d40c780d500c209d41eb81530f021ea449d8fc9127a246444694d928ee31b4950963b1d52410c120812d06d60a942268cd0854b4a842b286d70f324754a1884d109c24c2c01a8cc908be4ea213ac2a500c203542e0815307ae089c13a87810f5224ec7e48943100e0b24a3b83d907ca2302164c7810f5224f448182c919ad0a9606a806102a60f5c113838104eb0d643c087a912763f2413a94770b820f642ae82a517ad0f663cc943b0fc24bd44d5427599ae2f4c7908b86844f03541e183d9044e03540bb806102a60f5c1ec827507865c943c087a912763f2449e89190ae2157421794770bd6) (ReplayFast.packedGroup 6 0x226e1918e548d6733ac3708cee861f093415392a12d4e410401742a784ce4aca126c28d054e0c3c1ae82352a4e49441338b110d6640ac1db952703de0d7492880cd049a130444d4975a892486a44dc5450d9a141a187c30f0d420a9a187c2a70d3e0a343f88777061e414a3d7cc891a2a17a468e430fa2360182153c30f054e020414d89ce8d670d74a938b1124950c3e44d828d06ba08d4a938267061e1f9c3598143023a492c1db81ef0c491ace1ae9527046a099c44d830f0286047492883bb20561ddc3d795030d664eaa187c35d2a4e136c11a826704d2494491c889b051a1ddc4f681431412390408e902b24960edc06d81ef0c4625d46fb84812dba3acc1878a9893db0d74a93823504ce09a412c92512472226c3bb81430ba604748158aad2dba1a8a4e2c7e70f6525d63bb95a12002166c4b192b52391226eac6889b06ba2c5245bc69d0ba9226e11a826706ba0df40a18121023a22da3d1c0d9018e0d32377c1c32495136ea929159076d0a3626d828d0fc608d412c826113da388a26dc28d0fc63b0223bc77722350f163cc87150fa50e0e3b68a0126250a3614683832f0209121c1d7ad05190cb63248a00851b091434f83c5113621ac3f78245051a48cc97b96a507060df4976824104ce11dc98986a1015e2b2c34884572d4e151428084d1087e136c56286ef0b3e0f2c1968d2d19ce2b24486895719de309c3e4432dadaa0cb2377c86b0fde107c2108333042a037a146c2450f4608d41bb83c511361fbc8e086ef00560a341f583e90a8248c41e287a3238200ac44d886b0fde08d41bb86ef051a0fa41f580df0242585412283cb0d4209a412c8acb04c227b44e282410b3e16f44ba8ae3173634b438e83c5238200ac12283e907d615043f78627082634c2571ce69065b500c7eb832c851b107c146839a959728a444d47a3848a226c2a287a32462226a43ac1e71dd91e8e44d823504ce09a412286910d4216f43d18a2910e92b26a688d290d5111de2de84769137226ca934ac58536133a561d2e92155280627191aa93f721cc7c949b9992e3f5ca10489b846a099c0a195dd254121ce67a8d271a3617c4682459d896214022b3d71125410d862cb84b50b390a9e951808b009e0e0a122c245053608d2122c3612b260d8415387a106b609142b3887307420f149778777050e470451495d290e70f1497789b88acf0a9c1b087a1048a1fbc2b384132189159e1b08245054e159c2e0940c8acf1e841ad9595078a1bbc14683a086c30f141228fc7046a09143f782a7078a4bb443992ef084e0854561856706fa1dbc3b483610b3a0a9c7818269252a11f43514567848a21cc976823500b60f1497787ef084e085456182a71e0609a412c93a70d461e742b3859c8a630d6c2984245854e09143f492bf078a1ddc88d94c516e50d7e271917c848b091490082a7048a0d6cb6396a52b2a0d7caac8ff515890d7e1af8245054e1e841ad96c72d4a56541e287772b2209648c0889b2ba647046858167051a27ec04b809d01860344b8b49fb8f42460485593a727c65acc2cb8ff7084d226e15387a106b60f14ac887772d8e4604b5286cd0f821b34b5992c1248a11ac574435f848a565415383c514020a1c0158d0b23810916758889b048a0d7c91986a286bf0d7c13486a2848b4bb412282a7078a11f44fd838306fa0d8494a49fb854e091444d85678eee26ac02d837704b219c42b349ab8cf60a7a44dc245078a26ac976889b07060df483d83611592140421f9294913709149768af9248a0ccc19c91b7113609a413391210a0233e4491489ba48a0f1481289fb1592587a122c89b054e0f14aac8acb06fa1dbc3b48ae30489226e9768af915fe226c3514aff854e1da43b782452d920f14bd0802e93f70f144fd86a295f32f0c15345318dde34821afd2ed054e0f14812829f0ede1da41af86a32e0614c4af7841d027e00bc91e84371fee41e42cc4531ae0614c41454ae986b61ddc2ea93b095c72b2c1be876f0ed24322565d0791fee166a564d52d2a2d2b163d08d20958741e4aa2816c957f19c47574aad8c86159e95a856700692a96a768b8895433b7c76b8df0858305441604a91a69609ec1798f6c95070d0c1f08a79aa520e6a33bc677053d20de41b8a78948340249528f1493fb29047024975850e25d24f6c2b90192036406e9346938b41ec85f4531940e107222dc53108b50a9e1538234916f489495042a785360a9a235c09d09c600ba205c4610872140a153c2a7078a1ddc541887313fa0a9c1e2840b138a565485d846b116e503c35149c5854e09a420583c52b361a8a0c1cf3903063ada420cfed061d102e20582348f1b1b3c72b440b93fa1a3c15386430f1a1a1c13384eb0816080464244eb88c200c44f6440b8816098413389fd0d1e174c69d9009078a1404b5988412a4d102e1538a2904c2099c4fe868f1d66174c1538643078a1a1c43989c50eee13ac20584271bee29d4a93955f02861d9c018811d08c24894b5984f115212a760ae90eb01c6397a54cc20115312a465578e6a93fb27f411a48b78fd21a3c45b49fd854e0f143bb89fd15071fb492349fd84d25b2415383c505322a0c35189fd042e0844976802f23c2374a541c2a70fd23b02540cd3b18f529e67c293b91c2d290679984951e6d27f6b6189fc947b5a8c3604a3580ba))) (q (ReplayFast.packedGroup 6 0x161468777000a480413083c9019a01843678a1d005e1c3c346837b25ee31c48a78dd3262602b402e973909be1a44a7d413f852a153a017c005051a480403086cf143a0f2413087a5031e0a0c1bd92f7069204fc017846b070609a416886a308ae1674224426986920a0c0c787a52ea609a21a4c00507924bdc3bb828d2402018436780cd229e159a141c005240229440664269851a0014900806104c20e2c58a418f800a0a3490080610d9e2874134845908be4c4c9284005831e0012089c03d2d210016002868d022504f627096c08227001414184eb027a0d2496a85490da60d6c146877702261a7c3fc852f141200845fc83d6869304f400286d309d60a0c1a4869f116e176c3d0835b0eee267c91487270ff2099c99d90db2d61267e50480210a5e2fe45f0913d27851fe63d0835b0eee1c9c99d95368e4f1ddc91495d32529176e00e899e86931ddc141835b09d604f4685828117f24a8209ec0050f4a04f4ab082278d3e4b9209ec0050f4a04f44f685d315260a0c27589ed069239a43d3893d120604f43d285d3000a1b4c4dc94212542325c63d824126325a9c1139229089612141398a951a761d2c14f4349850613ac4f6813d06b61ddc4bf85db04e6089e5408943120e325c66487f91c8504f600286d309d60a0c64c813d0d3e089c4d88aff06921c9a4d8c0af01f61c9a113d2d50a921e6c386937d2386089a09ec9ed050613ac002813d1cd226c44dc413d8f4a173464c835b0f3604f4540893d1206265ca1092a1192e4b3cb5391c3048200d4914828117960e841ce81f5221d2a063d3905d0efe32ba4f6c69f00091c1631592108bb71e6cafc9037197113ae11a85db050627b43d2800522621c1411a82830ba244c4a9383c12472099c1ad869f05220a6c53c83f507e6153450484eb090a2a024f6c29113d929e653c83b693db099c12c835b0eee1e8456183a10c9205a491c92948e0b0a0c11a826704b200143649239078225c4898846b0c92374c4f687050522058c2a680df01524a82360d18b0d8125f64be9239006225c24cfc02d013a030ca9e9637149925f664c835b0eee342c91c828112fa42aa44dc99f259913a601a84e922f1176e002828308871e6c3ef83e58e061f4a147d74301bd0016002828306b61ddc147879f050e0f94321949908862c0c65c444387ca0a1c3cf87770c8652641ad839d0796167c3d2905f0bb648e411a92950d22110c9728a8d06421a043bd86dd0e22525c63292ea8bb7190c143879f0e1e4e0c348844309025454972428f800a0a0c146877717ea0a3c5cd889b0f4208d4a9382670bb52996ac4959914c92fe6b53864d2635226e4d8889a97372fd4141835b078208d412c8c992a4e2d7c91c8b9a958b151422b963115890dfe2a286a2851f2fd414183c1294d04f61ad813d051e0dfa5fac0050b3e0a0c1ad828d0eee48e411a9527048209641338bf517f2226c56193a72a7225f244dc7a52a16506ca7994e729ea226c3fa4bf9850648e41e0823504ce2fd44b886490d9a11ac5fbcdd30d8a1ce42918e6e97eb1e6c1fb82911dc12f860909538851f057c9fe828f03592f2e1d08e45053d2f0e8f09284800b0a345e1800505060d6c1e082352a4e470412c8121023a0edc96b83cb244a5024538932f28261deca304bc3850600141e0971f284a07048e04ba38efe1df46574ba1ad7a3f3475d4b9f8c5a19aa002c28306b61ddc64c9239078208d4a93897104b204f45cb8b9f0f3e4f64143833107ca38642218551000a0f2c34086dd101a504a5cfc28d05063264a93813d172e08d412c8241247225c41e0835b0eee2e7c9ad8b5f054219248558e690f4e24f443c940914e23ee49974b9f8506326491c823504b22e6ea24921912e12e5e11a83c124720d6c3bb919096e7112c296903095fb1b94a3a4ac18b8250ea53fc72d14f714b41ac4a7195aa17ac5be499f8ed654ea141c28d05060182097c6b72436267c09742838eee03341e08283123f1b348a74283878203343bb947f05051f3632487970e1e110c148938285070d741e0828307960edca93811d046a0ed415b82672472264c950428386ba0f0491c80cd0eee08d4a93826716e60a0c4b8813d2542446c48f87cd1ba50a0e14194d91f6229c457e8b5b0bd65184615923b287129c67d887812c2e51840fe8ad885070a0c3c08a7128c22b0453d4a7194fe17b45384b73851a5882393c72728312dae5a2823d16bf4b5c5a1968e968b0eec58d968e9687036415c8b1a968359143974b3f8dba5dda59ec3b508022c6e1da81f307752c56367960496130424895947106992c06999940893ff27fc1174aff8a92141cb288a4c95f3014c0454ae9899a1882066c3c101992b8e2348acb8b523e12564c06127592ab62f093ac9533405454c4a9590ca553428342c197f62a545b582c118cd2a66aa68628940303749e049cf8c5a19a492b8654861f0c3c97c931e88931dbc224426984d2503a39cc0c901961c9239bc30b06991bbe39c8736849b31f4b088cd8819b273c91c824d12e200c41ae828d019a1bba187cced23ca33a2042c085043206ba066c28d049a0d7491c8971139e0c3c89895272b1a1ddc06c80db019a5a2c3668dd30c921414362843b0cdd1bbeb1486ee93db0ad450049cfa47209344b880312b1a0d74153828d08d61384b4580d90ddd) (q (ReplayFast.packedGroup 6 0x454a418c0a9134e28a48608943100e100c5ad82bb078e30e499b923f04822cdc41882b126092cde860893b1f92250c40389070c5a50ac8ae86e526821f3c303942d03d201ac4ea813a906320c459b4b5b96b64f3c99b40a9815228a49638c6d1d5209045b5c3391b9902a6514904109ca269c36690c11286201c5b586432d025adc36e94d90e5a5dec15b852d015247825b5c9a70d9a1f0cbba83d6934f001434687ed1452269c1e392a116bf446c3b0921a934f28a46368f21134e2d162f68b7e934f28a4860893b15b22b6c5678acd0c5a269c2f4855724362b5a514cb450fde0f1c7ea921b14520ce4bd4836f2c963aa2582caef160a27348214b4594521b34b76876124362d0e4e7836e8e270ac4ab687131679087610a821c962b204403e4b0386c62b0a57fc7e126fa1e6c06687d2958b1e6c38782870d22099a1f2c7eb0f360f92561d1fd1462373254ac64326e52a065768be9169e45145f24a79976a3c845b24a1dab522d9250ccea906a253bc91694c907a23cb481686eb03ce1824b0b4a098c5a50724f9c6e5274527b63879076939f3c845384345868a0ccc97680de8c8f2f348218c10847f191c11f464d8c8e19324dcc6432ded26c63f7975486971fb41a544478a4e111a2a8c76f0aa102a606180a88dff0c0c37f436981e6435a11fc369047d264e820899283b30764946499f81f64d724bec61b1b7925c61588ef292c71c3c0084941a16e1b74aae491f9df6534247dcf2117ad22866fc84911e25221e17b94d6908f1fbc2e092ca8ff31d949fe863e8f9b4c94b60472781d2543a38bc2812e111c560cd86268d8b1e8453c452ba9a614aa33fc363077e0f8492e823714f119361b29722874b39fc1d2463985ea18e2324c29f083a06641cd464585424a722edc4bd098218822d8cbc708d22efa2cec3e71141087610e918a8a8305940d7452f89ca5ae226dc3c305625b6223dd6b708ef0abc4ba446ba6624672224c2f5080a221a0bac1b1035a07b40ba43d789ca4d6436287390a4629321ccccdf196611a4641437d856e0eac095803486bb28646414349956a321a153c1e71ce508e69818238851b5824066428ba5760ff48d8426982524d8c2cb42678c864072130c0cd0d85096647d92ce827b1edc33140cd8e2e1c5406f40858d921c0c70640218a8218a2002c005010a48e41e0835d00420a1c9fc904f237e046c12c826726ca0d2434793ac80430214347852f019a04f4010814b019a04f4010877706ba15949e380850f2e549423d87970cfe41da09ec0850f2e0d741e092390eee56344b882a7046a549c01986450f9a27cc5af4021800a03340109053010a1a449294021800a4ab41ae83c12a4e00840428777019a1e5c50490030ee2190ca368b5e810b02141468795046a099c12c835d24a2549c1e0923904c22d7c09e826884c3021414682610f2a1a7411a826706ba4944a9383c124721ddc366828b12e211ac3248dd312821b1439c852322210a2e042828d046a0f04145428d810a549c11a835d24a20f0491c8777019a211c3c7828d205647ec08e8963212658a45a242c199921b7ca10428d810a03343ee83c108ed09a604286990eee096413394490c9a4c4c3b8425188c254f2042d239078209448df826704b21ddc1ae80852156413cac882690c9a2824148950084d3094491c83c1237e099c12c8085209e4e9c002897d162209a2113d2bb0a0502161289201078246fc1338259209e0d7491c808516be40aca24811d2432258a042c251078246fc1338259247225d40429239051a25c41e08251237e099c23591312402089c71a86d3000a21cc89485cd1f250a361288085226248041e091bf209e089c0028e3504ce050c2e88b11024248944fd4085800a414c16083c104a246fc12c904f24020d741468b5f247240ac08e896309c2099ca248b432b221ddcb0a837d07e655ac95d8219010a065c1cc89411c590216298808486fb0b04128835d24720f048279201237e0a34815811d12c6099cac8974501920a14057839b032e2b1435142c1878209448df904f24020d741469239205604745048962851b09441308005078248048df8267209e48e4366828d12e211ac3248bf6851b050c588812104d348949d64261878246fc133920106ba1e6c1fb94252d9a2e5a128c3c10eee03348cb958d019a0a343cc835d078248e43bb825112e20df482c9481267647545b54251800a112414680cd07821ddc2ce879906ba0f0491c877704a209a412c929527960982134c35d07821ddcb4f90bb14120f5c134428d819a0f040028777051a1b6c8a79052851b001482985b106ba0f0491c828d12e20df401996a716bd0a3606687e1051a00142d8835d078248e4a9384db141200841348b4325ae52940e08b110ba64a5402e80550a8a1404aa884d109ba07dc8e5821f020a1c8415c87d905820f2c6708409114e2464673930b19d516c60028777078203342cec91f20a511261e080cd2e4a11222b4c6d30fbe1c0c8d2854d0b61159e281913f0c4d14c62e486a28a5f00149d644eb88be198a224c00520a50f5e2b2864d278d0f2689587d8871742d439043838186022a1bdc469139d0d2691c9448858f32d4670846919090a2e3ca8530850717249e6426980422d7a130cb432056070c128c56904a1063e1459703058d00be3ef93c924b1) (ReplayFast.packedGroup 6 0x50ac303934085475b3ca2582a3084a41aa567c7a71286201c5d042a3a8960a8c1ed405780ae4cf2562cac50e1e1edc98e4acd8dba2a0631e935894ff116422f929e94f725fc628410b8156042a514d1ef16fd28662c3917e93a3092c983467fa7e21e8433f49cf86c60f841df8d0090eb1edc3df842686cb0d9443a49b18d9a032c26f853d14990dee125837a933f14b42689132931f1dac3b78cb8931354a42f142618db64c44272903101560b5467c826092f3015c8544505a012384c28249718f0a3f2a4a0d0ad1bbd23ee1b183f723f906eeab581ba90eb095ca9947cb828648a23c6c28727f11d469b181af2dc206b2364c3630e2d1b0636486c085d3026c04b82e88e0b059cad0905e85174df43cd828a88bb02b422e97648e071b8453f4251803a00b4128459daa76585406f44e389c6520a03fd0e500fd15a602984608acf535491b447789c600d2211d0d32b3d0f9e730927f1c2d0e4625a8680843b1b84926886314f6254a102c20510ea3ab2102c1e103c63b32054cdd3250a0adc01a4085800a021403080a9040a08741c884230f021ea47908ea90482033423b8b431286201c49e89030d9a04bc27283e72e72112c6ef85ed172911de0428061040a0e4410e8ea90482033479080a9170d108e3c087a91e423aa449e89430482240c40380cd15be2d0c36684e507ce5ce42258ddf15b50e4610e8781010a02a43d4820500c20e441b78943100e24f448186cd025e1394b9c8be707ce112c6ef973a87cf40c42968b3f0e590e4610e8781010a02a43d48947115a250c403820500c22b941b78aef0d9a04bc27288312e722b345408fbd16e62182066c6cd07860ac4b6980ad01560cb404b928707122c6cbcd80cd0683137c361421d840a5ea40428061025e4b1a102c0a9010a0184102821d1e420d04754824106d62e2a1a0c08500c202a4102821d0f0202143d48f21128e22b40308ea91d0609041b58341039e4c245b2436b87860ac46e696d3065a025c0569287071228044cf43419e421e043d48947115a24ec44a8fc906822b4210ec7810f52251c456893b1f920dac1c88bef177a08745a8883117c508763d48943100e24f448186cd28ea08747de86dd09ca14b49ac870509fd0e463c087a9128e22b449d8fc90d9a0e441588bb529920f4418c87510f9637321c8c7810f52251c456893b1f920e442f58bb529924e6419186dd2eee2d321c8cbb927321b74bbb839086d72b945788aef29924e643a683230dba2bb4ab68acc840b02140308ba91e420dac1028b61106230ca102c08517523c841b5820500c2430449e8947111a22b45ab83e7247e073c12094b308190f9e1b98375069e0904561420580c22d4c418820486d70214790806115e62b3c58389890562430491f832d128e0904456836a86832b844c08adf0e9a2862054c08500c202a41a087df07860ac44b891a707f60fe426f856886d75b4c56180ad250d0d061a092a1010a018441880a886b32cfc9cc4341810a018405487eb07860ac49f9937f0ec62cf212fc2b1167906f696a85490fd61b342728b5f2062140c02c80ab05b60b543a7970122f206f48c540a981520214030825f25421c0c9ac8765137e5a4a12fc25f066f23ec5c5425f81520cdc0429621258e28a412f8ad8866f4f3c636421d9e422f8a054c08500c22d0c2a487eb0d9a13942b39030810b0014054808507ce1f8c8fa4085866e021410e834081530cdc0548b38868331b419bc33706b20dac19bc341010a02a460d835125f60cdc5c5436b8912273c1a0c0a906822f5a1accfd3286d0d2e36e8358868312241b74337a77e5cd4741421d843a3c845a2421d86d60d4497d8ad4810b021410e8337284230543c0898f1cf10cde1e383370fc60a9219bc3c70db602a4a099041247e090419c878d05ca02b423b421d843a2f42152c3e712e1087663680a9043902160548085054a0cdc7908b8b1e423dbc8a9433798da0a9605482a51e422e2c538812f17090a960548bd1043b2f5c097836e810b021463682a5015216747908b8a810b0cdc0428c15170a1e0444b893d2ac21e9a042d2d50152021410e9412866f4b540548bd1010a2f5a10ec3bf245e1d8496a85490fda0cdc4d89615137e087421140858a923d4c0428215082625e2054c0052182250c1a580a9127a240c967824106820f1c36d950d29b202a41a583c72182250c36d950d128224f448192cf04820d0460b888d17a64b6c9df8aa892834304054834b078e250c36d950d127a240c967824106822504a6c4341878e1b6c969834122723d3caae82ab01561b7485b853f22d646643b1958522aa0eda4a0c0a906960f1c86089430db6543449e888d12824efc5824941878e1b6c1a08549128102a600280a9284202a45e8834b218224f44468c152086263e9df90ca86970014201834b13a22cdc860893d12064b3c3178943100e24644c78b86966f27440548b8493a302a41a590c1127a240c9e78bd10c5e4b3c1648bd2931f1b844c7947a869700141a589d1145317b4b128c6c93a30d2cb118c6c86971b4c2a4834b0dba4fb21a5c5490da602a4860893d111a0d645e88f531e42086c99643378a9226c496a86d30696383452684dd066d269e056845d262120c627289bf13a10cfe15891fd2eba0cfc8cc40a9800a28a40548831266e3c84754824116d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb0492490530ef6454422590c11286241c49e89190c5e0a2466496cf0dda3c2413997970d550a2631786d30512193415091f30d56134436e84ff0bc2151c29f87610aca37ea430d2a10582265c5f0924920a6430449e891928923c24664868d0581109695082c1132e11eca1084250d063322212cbe10582492482980631672430449e89190c661bb440586ab07964982160cbe125425364160905317d233243be87a9128624ec4038fc913ce410459c86e5084a50b45668a2910c2325c9c78ba10fe22bbc34d8af128424b9450d8a17029d21865668a290db62fa466494d90582414c3be87a91286201c4f38b39285614b45f092a110c20d5c225903128412b36160905317d233243be87a912763f24a6c89e7167245749bb81e90dca250c4038907127a24641c294752c420a8c0b1942093cf0b048298be919921df43d48943100e24f4a6c800518da279c5148897192e294c98b962093cf0b048298be919921df43d4894329b22f8495086db13ce325c1ab88312841279e160905317d233243be94d925421dd476496211742279c566929a97d300146368be129b20b048298687192e3c8451486db17d2508450295f316712fa641892a0974358ec160905329b22f849508319064628a423d868704ca220ca10864519910b0634c8c9729b20014636868f0582273cb1042c199921e543b98be117421f743e0911b0db60b044da8a2897432ce437289b514521b6c3c1862d17c24a8441894212a1a255c5d04be197c22f8e0028c6c97c32f845f147f38fe62c5a5f0cbe506c62f846648be920a61a643ca869d192e5364125925b06462994a498b3897d32f945f08cc90efa1ea47908943192e201c5298be78d2e5362529d2a114a651d4566cacd28412f961df962097c32f845f1c3c314512f86002868f18da414c7908687192d2f2e54b8b0d02662efa095d44123964554892812a96831b643ba920c954311a47c24a95939a581cb78929d21990a36392828d0e412936b5590fa90c749344ab88071f9652445a0886289d3070427449cb8fde26261df914a8f0b1e1437094268e274ca404296068d8b1e2c3c18c428d7b272c76946b5ad5623522efc00517a1139e21692912936028a26fc1a319f905c62458ab729a61214aea803102e22a82239c77d28d64ce21afc6a509a90a3e780828e867f46342398f7f0cce3cc2159c111042f17748dc4191828a5474b9a8e9882c70f8410b95ef02c64c5c9e2958f24ba0ad4159833f03221afa19fc7a70e721b34526421786860f84149839b26c6058c98b93c52b1e0cb40c8c76b0eca17849b3416383220a4c0c883632a5e0d0c1f0816283230d0c1b1952f000a497415a83e1083a0cfc1cd92350322085c26f9154867f0d7c3da925d0d7a0d8c15a834326c64c6c2ef84e71312085c8aa4163867e0e6c0b1936309ce3c021afc3e1077e10841a1841f06c654bc0f58f0109ce497435a921d26cd0cfe1f083bf06c61b14a1741298c7a46a43ba83c310620ac48ff96b906be0e24943916524420cfc71f871302522a525dec3cb2725136e36c863d09b6503a5dcc8fb04bd2e861b186ed249a49941e5891b1dc2244487049b5912e26d25cdd42307ee521a4e4c9c91bfe127c2498dfc96ab2e9c1258b54972f54549be924f01bd0e0e00e8382972b1ea4860877d193d2586087896096ff259403c4b7380d6025428990a496d70bcc4b9432981e20b0c89381fd06511f2e3e58cfc928307d401347af90e602143d7452f8462001413843d792824d02196c6cd0a5e0f5a12fc3c30eea20c431e9749056246a41968389250e0c5c9108e3f04be04a4a7f434b8a921fac369834b0e9d2d7e3f7914a933f1cb44cf86a8921746bc48549698f0209044b44b5b925e52f46fa4b53951a33ba5a8c0e72e9524be285892e969b1234add4b45915e37d259ec839117215f428c964f12b92bce981823293975d1c4e54ad1890e5754b654ac79bba2bcc24a8e3a956f121c24280cb2ce92ac606f912503de46224e2c79513892abe72e8de30922396a541c51d0a363e1a4fdce931bd212447484945a66a3a32491c01f06ce4602450ca9b158e11a455b40d781ae050494f8f4c901b4a943e9480991423c423d3c5230e491d565418191828a064434d81910d32174c7598e9903221b5c3ba96ed050e1a5c1488293050a0a043aa9317228e02b4582892328923e5490d871c8eab595ca8882b925424c5c5684191950606441f082930fde562a0c8c145262e2cf43aa8691053a2cf435085d11f523a643aa8075156206443508fa907961a84b039735101a1a7c58241919b7a263c20e839b2d5a07dc0a6952903da178c01289fb0ef23e4c3d38aaf128a20240c84ab1852a1d5698b8a8305261d524c7c767131d1d561f08b3d0d422ac47d485d11ee63d7c76581e5028a3b2c70b83851bda3a646e7810f0ea92ac620e86a12a5207b40b781270bc63ea42e889239f262ac4945468192461a025a1cf330a323cea4a6c2f312992cf64e793c52b1e1a8a59bce971d2212347494b0789ce1782582c9cd2e6a1b94b78438b87164902579ce4f1dc6393c7248e7695e3451c05687750f425a0c31f836326364d9a577c3650c7a486c8d4944888f718f48d4847a95db1e0cb854ae5ab6a121422085e095b756d4aea94d309fd2b66145955095a31b5c31e83d6884b) (q (ReplayFast.packedGroup 6 0x1444070849b1c0a040407b80ff1e56394c77c872b0412183ca6041698916040c79b89fd1e66040407b80ff00d612347958e531df23cc40478209103605a479e82f70e863cea0b4c1691e7508f60ce8eb682d3040479580f71ca6040c79b80ff1df2082441288df0a1a038430781df0a721ca40b442099eca0a6c785416982063cdc286806b04123cd402980f71ca6023c07f8ef902023cac070829b1e16010c1618169103602920b4c0e11b322d1c47f8f2f05e23ca474a83ad0ce605a2104c05301ee394c04780ff1df2040479581031e6e143403580e1019603246cc843105363c2c0218f650586206c4a588af168e0bc426a8f2f1e521a943918721075a1f440b4c6872301040e07e81031ca6381411e919d02d23cf408181071df203f472981091e56038406580c9101e204440988af103a0824245823322323a2479d82690e7619d418692450e4210a479a86a50a2a1352134ce0500ca00e49808b4300ba2d4479482690cc214bc15d80a48413204440e823d02d23cf40818e0501fa394c0848f2b04120b9e93f8f6505760afc7858e251e51082679a82091e6612c479a820905ce3cca104c2091e72203c45c8547aaf611ee2b98f3a85cf3cd40b48f3d0206381407e8e532cbe1cec33a8f310e724e74327897e84130b9c79a82091e750b9e07e8e53020e3be40b48f3d22323a2417384af2cdd08260838ef9046603840848f2b01fa394c0818e05047a205442d880f00ca5a2417a82f11e5e3ca423d8209038e14fe1d88ee488f70424795823d0206381407e8e53063611aa173cf33047a031c5a1880f11720b9c2b88f3b167a3adc19fc197004d0b9e8c6957b05ce3cc211ec1031c0a019407e8e530072023c0838ef902123cac06380c31b3205dc0c59707030a0a2479c8e89004e046c2b8858b1e662d0c79d81df067e5a34407881311722d1c5a8918d08da3cbc7948f310852286411e805d00690cfe0818e05020e3be40c58f392e0e031c0bb81851d12009c2c5811b22064c020b4cf3b08f63ce40b481091e560bdc36e81031c0a019407e8e530072023c0838ef901c2031c28e81df1ee2428c40984c7067e4c0484e8103020e032c06381772e0e162c8c3433f9c0a3be4adf81772e0e061474480270ae2162c19f8f3288f705a479881091e560bdc0818e0500ca03f47298039011e041c77c80e1093a59dc4078f3b0a3a077c47f4425814a0afc194c3b11e5109a67b28f0a82d3042479582f70206381403280fd1ca600e404781071df203841348f330a3605a479c84972cee203c11988fe82d309a4799851b02123cac17b81031c0a019407e8e530072023c0838ef901c2031c0b483291ee2204c84e974d02ee5c1c1ffc0271d110ca608382331df105a60838ef902d208ce0ef8f3a82d309a4799851b02123cac17b81031c0a019407e8e530072023c0838ef901c2031c0618d991ee2436447f8813103a220484e974d02ee5c1c14483291d12161c2c681691e1608cc93d837719f90e2673e8e8884d3042479582f70206381407e8e530072023c0838ef901c25704134858b1e765c1c28e81df213909a6ae084a7019610dc80b826885cf13b479a4269820638140838ef91e72062c2b881091e560bdc03280fd1ca6023c07080c71e76183428e81df22ce23940e385d704d23b92160ce051e6e27f424d91bb1e610a2677c8e052e0e06141738e8880e701cc30a8611149501ce75586132215018e031828929b1018e03186dd00e62ce495086e50dc23324ba0942080c7018c1608c97010a414c1c4962100e62ce45278a2920e61b4ca6c83bf0fd200143478c6d13a233221c4c0731672018c9639399071228a41e180731672018c9639399071228a43c382c1192e0ffca1083d11f960a840028c6d11164dbc120831911050ffe03182c1192e0214829807316724a8496386cd106228a4839962127320e264a9888d0582325c03192c7242a2f8a160c7750dae0b041c490530fd24c821c4c6d700e62ce403192c725421094a108389000a31b475490c1048224f433189190ed618ec7848cc887134a841ff87750dae0b049af94d9084a50841df83cb08b2117c1c482a1253a1a1c6644425a7ba5ad431e96b7056e117c4c943ff97ce018c963807316721e1c95083ff249a1f2459f942087ff01cc8d08b38858301cc59c8063258e4a84b1083d10d32414c0308a810dba202a130c323255101ce14494d900c64b1c950807304c2325c3ba86d72c761f043f187dd2c42414c3c0806108f62a0451486dd1d7909860028c6d00c60214829877300e61f743e086db1452092c88d942125be4b1a039c2c100c6325c04290530f1e1ee43df800518da4a84350868f04a209843f992d100e509866648063258e098444883c3242a28a2130c62d18f60a24a6c92a111fa241c32a86530036092c225942104c228a2160c7b90512536403192c7168228a434386991992414c3c587a91286201c5298be485130ffc03180850d3a414a031cbe10582492482982891452109459c8063192e3c845f1442597c20b049249053051228a40028c6d279e0ffe34b8c9685134a841ff8b3910620a221ffc425192e2f84160924920a6265c52887df0f361c34636923f048231c41ff8fb28513109464b94210c5e2f84160924920a61b4c8a4824105122184056939a8513109464b92a117c2) (ReplayFast.packedGroup 6 0x8340bb84051e56040470297071ed204940b78f390b16062c79943ff9e76040c79b860f0a1e05a407095ca80bf040c79b8f3b0a1e000c0b480e1018e03dc07d80f91c0a3cac77c80650c1e077c1ff853b1e5e107420282f5041a2154479805f2d56421c2ff89ef1dca15c48ec95288a7704940ef937b072a15c40b685ff02ee23c442e820a87ff040c79b8f3b01f23be430780f701c23adcb8396fd10b2204c1ff44dfab023b92212cf35012a2d1a211c0030eda1da43b78d99057e521479443ff9c0a05a486f438980ba0da6002814885a7001408f84de8583142c79a4231ad1e3b92104c5712ce5017e1e58405168e10744f1400382063cdc0658d991e76000c3058f39004a3ccc25a805f2d2a121c6fd900a80bf12d42c485852079009679d80251e6a031c06480cb02063cdc3078ef923da394c04780ff1c0a01940828f2b0a1e05a402f82bb05860afc7858f291c4a47ec79e86a505ee1cac94189390bee1bf446e405f818e032406581031e6e183c77c91ed1ca603fc702816908462472012c1031e6e183c77c81051e56031c06480cb23da394c07f8e050a1e05a42188025123a207c40d90a3115e55ec2f884d2804b05a406482bb05860afc7858f2923f61a9426a86111199000e79d80031e660094729805f1df2044e07f820880bf023c03581031e6e143c0b480e10226017c0818f370a1e062c70281011e560bd41788f2f1e52163446b88cb103a08c479a8431252214fa118c0e101921aec7b28f0b23f60aec1d88389014d062e0818f370a1e05a40709699004f00e403a81f702d2040c79b80c70186366485188132b7e59dc0bb9707030a0a2479c8e890236009c2b887a10b0e59cc5078f310852017482487ca80bf3cf402f8f2b020238140828ef900d605a40818f37018e062c160886d11b22354409823111e656fc37b860102ee5c1c0c2857107fd0b0602f8f2b020a3be40808e0502063cdc287816901c21ba4b4c823182d2031c85188132ed642e4adf85711d6e05dc0c283fe83173be404781031e6e143c0b480e102271d0c87d405f811e01ac0818f370a1e05a407082f70e5650541b488d711aa3be440e96ab210e03fc7978ee51c0a00e4212402580063ccc0358f3b02d2040c79b80fb01f23cac77c805f1e6a02540128f3d05ee1cac1b4402581ee38140818f371e7605a408980251e61044e287967a804b3cd4218809501f23be40ef80fb1e5603dc702806b02063cdc287816901c2032c06480251e520bc4ba5880306d2428c332872908da1ce4390857322fa3ce4260897e804b016479a80f91df203ec79580f71c0a040c79b8025010e0b4c330852e810f38140898f0a804b10c404a81df00d6040c79b850f02d2038406580c7019236644078815103222e4b448b4710b6237c876846d1e5e14ec33285710afa1ca418f87390e423adc10787d10d7205dc012405f80be206446f816902063cdc28782c080bf03dc702810303163cda001c1031e6e3cec287800300be3cd40438e5301ee38142c688d91026062e279818a810f3cec0818f370a1e021c41288df0b19021e79d800300be3cd421f80c3010e381408080ff1e563be417b82f11e7a3ca435d90271eca39f47858e892bba08c4b9f46119026567a1c4c1c71dc9017e0818f370a1e05a4063858d11b2235c40988cb103a017c79580fb020a04047298ef91c0a39f401c95bf1d1259dc0bb97071e72162c013405f82d2040c79b8d9905ea0bdc1788f2f1e7a3ca43088e531eca3c2c118864d1e62017cacf8e0501fe184c1c48ef88c9b37d42ee853e8c27032c0618437095a00d424190170cfa540a308c0f71c0a3cf40818f372cbe062eb4b8f308007040c79b8f3b0a1e002c72980f701f2163470280651df2040c79b850f02d2038446a8003210e05dc0c597071dca3ce42c595288b1b05a40818f370583038429a400380ca236446a88130e86000c03c400b82063cdc79d850f02d20384047800b1d6e019c0f38fe684d347ac79c400b82063cdc79d850f02d2002c77c80ff14063812104ce05010f00e40818f370a1e05a47da400b811e040c79b8f3b0a1e05a406482090ae209a4457874300ca00040058e0502023cac0438f350e4e135415d82c3057e1a9478591fb1e51021e0328e05010e4022134c16902063cdc07090fa84133cec0ef808f02063cdc287816901c23f9c0fb816902060194702808713ee27e42c5862282d3040c79b80cb1b32122c0b48f39093e12642498e051e623ccc08080f701fe10dcb2f8f2b1ca63be42408f3d0e56185c17b8f3b04d2077c4a482090b1e019c75b426982063cdc0b48f3909323cc424f8e0500a6124c799843701864a1a104c1031e6e143c04780e10ffd05a60b4848b02063cdc06582692cbe5a5433a8f310ae2162c16092451d6e3cec08080f701fe3cd40ac80671e56394c77c8209103622bc4798743001e180417886a50f864474794426982d2040c79b80e10196030c6cc8f3d1e7609a479891bb086e47ac9ff8665157e19e42b8858b1d6e019c0f3858d0c223cac07d81051ca63be4b83860f0c263a2402e950316ba594a309c1cd20fe5552308c0c30c22394c02c92868c23040c79b8f3d0e563cec0f380670a22038404786ff1e5e0eb48338f288b1b040c79b851101c2040407b8f2b1ca60bdc04790a7041109a679d81031e6e))) (q (ReplayFast.packedGroup 6 0x27f407780b70277416c99e8e89003e01640bd85351e623adc46c842b02de428c2b8846c816f3664000817701423be40048101042a044c70280ef0fde100c0018f330a1a01ac170895b1e160b5c16e80b682271574432410180063ccc035800901423be40bb80010442088c0eb81eb03de100c7728f3b1e5e02440808865233e0aec09d8f2a8203000c79980a11df200040bb822103da3adc79d857d03d63b9404881ef1e5e075c80c8223140e143403580090a5a366470289fd01de05ec744905b08323b2469c8f2b25060bd479e90a50e4a428cb4e40b79e5641a47944045899a4d22001c00902ee000c25c93488007002429680a11df205dc0008d991c0a000c0228e8900aa416c36d81010206060c05b843f248a4024292879d0786256c3e081eb0c3a4ae41118643048a573a081c0551be6091481141018012028477c80451d1201547fa8e05096a060a05bd13320b5011670280031e62028477c817702f6062475b8f3903da162c1ca95db006212d4a948ee51b3205cc4c7849b2012121463b8f3524e23cec2f3897f0bba32442fa8b5a800700240508ef902ee00046cc80031d1205ec0c48eb71e7207b42c58395095205cc4c7900b29a5000e21b817720b613f44ad80db03da060c25491eb000616144a44009800205dc0228f3100123adc4af8e0502f6017c7444051800205dc1104009808a3cc405b8e05001214b44fe80a11df2394c0bb8050816f05dc000895e80a307b4053800100a100260508ef9016e3d147448e5302ee54a477281c903da05bc08680451e62002425484ad02023ce2004d0091e76002479a41018312381205bce53008a3cc405b8e890a5a028477c81770002257c70281891e72162c4fe8b4301ef07b402840b7808a3cc40bb80052041014601c8fb50c060882022ce5301d205dc00080450916123424d8f331c0a0a6c045829d1e16008c79582c31eca0c344118f3d11120bdcb3640459ca601447028045014e5a5c7da8811103a17b47ae40519ca603dc0118051016e3c2a07dd5db1d6d02de0748177016e0a747958f65103e209485188df21ee3cf41868f330a1a1694b3985351e7215c430185ce81ef394c0bb8001011602de26684b91e72169479940a78a1e3cea052c1451d1102860528eb702ee05e474480a11c0a013c0008181018e3ce2052c0a11c0a05dc0538123016e3cdc05280c38002257c79895290ae23d0c266829b053a3ccc9a48f0b1e56394c161909a816f029c04c80a11c0a05dc00084cb053655349a4829d1e163a247298f2b030e023c07281cd2bce449c79c8f2f10363d0c8a68f331e762d0c79e806b03be02da052cf39030e029474440a7814238140bb8001014e3a240c380c31e71035e00080c38186007c063c4cd0115030e2668f3b1d1200044af8f3100923b940e28d9925464d247858e5301ca139c79a829d1e56579c8938f2f103607d40b6816f269e28647998b43088e01ac84382f71e79029e0508e0502ee046c052c0052b7102860c28e8902ee017e0028144804b00140a3400b8856443423640038eda1da451a40018186031c0018769004a3be40008e5301ee38140058177030a0a24744835b00aa035a005c0011ca603dc70280fb1e563cec0128ef902063cdc0b480e100be002c794405f80ca077c287974b1026437a005c0011ca603dc702806501f63cac79d80251df2077c0818f370c1e143c001876d0ed21dbc0708d99290a0eb47728f2f0122101483e40019e76009477c81031e6e183c287816901c2023c29a88d711aa236c40e885b001608340518001008600e43a18f0b1c0a0a5c795831b014d002e02f8e89004a3be400580c7038e08c202fc1031e6e3cec0128ef90c1e143c0b480e100820734a4e80a2804b3cec06580c7019247b40828e531e56017c7448025109a02842118ee503c6072408881b48143009440f80c70192032c8f68e5301fe381401c80e10149009602f8e89018e032406591ed1ca603fc7028f3b000605a440995bf02f6062475b8f39072a3ccc012811280bf002c79d96e11dca078c00180c70192032c8f68e53011e03fc7028039020a3cac0818f371e76143c0b48a9d05ea0bc4013cf2f075a3ca2005c0030ede175c2f181031e6e3cec2878003018e0ebc79783b306c607a4794800b1ca603dc07d80f91c0a3cac77c95e90c1e101442d891702ee0a22005c003075e3cbc1d982fb1e523cec0f481031e6e143c070805f1e5604140808ef91c0a183c032800b2cd2009c799405f8006017c1d98f2901260ebc79782fb1e7607a40818f3701c2028470280ff1df2183c1ff8405039a083c7448177009e458a050c1031e6e3cec28781690072057202fc1031e6e3cec001816901c2017c729808f03163be407f81051c0a3cac032803904d2182c0128f391e660b4c1ca8eb70a7e573477284230a7602847979193103514fe308884c8a770ebc0014395824a162caed42d3804a3ccc79d81031e6e182c79c800303c6079c0f48ee51d6e3cbc1ca926a84d3062c77c805f1ca6044c79d418b80be394c0818f371e76143c001816901c2031c0fb860f03be062c797853b1d6e14fc79882690bfe23dc478883d10ba55541058e892e0e06041698f3884d33cec06585710afa15d41348f328a7f52747ae418b9e76077c0818f370c1e07dc02f8e530006038406383ff0416) (q (ReplayFast.packedGroup 6 0x21c798848f08c615dc0b78c770a8a133c02f819f23b105be004814d08c6166a0abc0091e72021c798848f08c6018c0ab8f370a8a09b40048f39010e3cc424780031c8a3814adf880f11724d3479d415780123ce40438f31091e018c301850d01d2083429a8e0511b23914851957d1d6d021e0048f390006055c799816f1e6e13e472982311e6a021c702847b0015021e13481571e6605bc79b80091e7212fc043826d9d6e15dc2cd8c7684d3055c799816f1e6e13e4729805d00123ce403186030006122c24b8e05010e405414d829d1d6e001477c8f0b1e56076c02182c31f42071c8578ee4846305bc0cac4ed1e6d05be0ab8f3300123ce4001850d0926065446c88d5102605bc79a84f31ca656fc7028e4500be067c75b8ef90aee076c0b4419582ae3ccc0048f3909261434031860304620654702423182ae3ccc0048f3900be067c8c78ef883c300147fe419581de14d20b7c0091e72124c851854682af0e240048f3900c6180c001810d0236047475b8ee503c205bc72984f91e6e057409d81571086237c0ca8e05202a188a0cac4f91e6e002479c80630c0603bc24f818882bb000c24584ad1c0a03bc0ae416f886e12ac08d8eb7023a3b940f08121023e04340048f3900c6180c0018d990276055c41e901110b220547d78ef9202a3814adf849f028f3cdc290894880133664004816f0462051c798805d086e0e24890811f0dae1414b15863b2569051e0a38063032a38140b78e530072038c301800304d23cdc30d8ef91e76077c1368f350a2a10b41448ee505a6245c16a82c111990b562018f351b32134c26a85d72d1e07cc79784051e5658d43d192ff07561d12169c00310b20b06409919c8513071c273426d80c6002411890090b82017a134c195014f029c702414782de394c0ca8e0500060aec0a3848b24fd051e0a38f3504d23cdc0048063032a381480485c107863cec0a2850f041a3cc402e912104da46520a3c2691e6e0aec03181951c0a05bc72980390012180c2858727041a122c798805d0712051c890426980c6366430c964082df000403181951c0a000c6cc908b0db605bc785803d04d23cdc30d84f1045e3be479d8f3505b60b5407581df0a2a02547958f2905e24272134c1951c0a09a479880a7814e0832134c055001210dc254838908c2051e08e81471dc905be031800121161b6c00481951c0a366416f822f1e763cdc287820d22ea3cc2004c063032a38143018f3300123cdc4fe850d01de14d408c88d880133ccc03181950c363be479d816f1e6209a40cb8eb70afa0022134c4f91ca601740318f3b0c363be40018b11028613b477295dd1e6a071c2ee8a7682df018c30d8ef91e76077c0ca8e0501d62d0c1188f3300d6180c0018491007e01e44078815102622e459e885b231a3adc48b85710236065cad6816f1282259c9be8f2f214a0f4c54d423180c6172402f420d80c606d630181a3800659f4aa941958346017a0c5c6872241062627982c10a69061e79b8e05093e27f42c58f3883073cf417b8f2a830356fc071900c82fb046c002965482f33814001807c82d322e441c846d002a055a0aec4f314e63cd20adc0f3000600e48d6407f81e6000c03f4159a3c63eb208cce05000643e208bc3771ce10026702800309f2394c2768f350012144c21880e302b2057423a919d03b6203c2338839115e24840ad84d5022e04643c586330de2441a0aece0501c600e40018ea4828f046c75b81e10242047c21b80031b32196c4a4900b1266540c2848521090a3cd479b8f3b0ae216242ee8fad1e72210c30588f10bfd04ee2ba8f3a8203000caa9881911be205447185b5125e15c40804103aee21402080d0091e69028678580031c0a1d2c79582c308d5021e0ca8fde8017125c004c5632b7d000e0508ef90012021c70281831e7206247448003000205dc0f6800a80a3537479a400b8202087a001c0031e6e15140508ef9010e3814004818303da0142004c0091ca6021c70280031e6e028477c81770002186c11081ed1e763adc081848b095e12ec7998b431e6215f4005410381423be4000817700063cdc30d82210446021c70281ed1d6e05ec7448101848a051205dc0050eaa05ca043c0031e6e028477c81770002021c05bc4c90163186c11088b719f1021e0018f370996021c79c80031e6e028477c8177000255340458e89003e00140be8bcb1d6e16cc0f6816f1e06581a043c0031e6e05dc0438e8909965532052c3111e51021e0508ef91e7205f47fd8eb68013000c79b80a11df205dc00080091c0a021c110861b1e72060c0c48e890a8a040a043c0091c0a01940018f3709f23cc40508ef902ee075c0f581ef03da3b9479d8f2f1d6e02440bd8e89239a3cac27880ed05ea3cd4216851510524a42004c0031e6e028477c81772692132400285451e7205147fd8e8902fa3ada001c0031e661434004852d01423be40bb80011b32040430180a5043e044c05b8e0513fa02c409d81770002028477c8101014a087c05b80b101761fbc2018d990012044c0018f330576256c17082dd1e56570c04340a58012028477c817703de07b41cd814726921a8434d80050e2602920a3c0a11df207b475b800902ee38140c1817b0c3a3a2482d94c5028902de080860300063ccc28680090a5a028477c81770002366410a81131c0a) (ReplayFast.packedGroup 6 0x1a1c3478f310b5e2a5c5428aa30932092c79b84ef14fa5ccc7f2404180123a240208f39000603940ef81cd0c1a461201bc0091d12366400084ed09de10fc2929017248a402404f84d10006159479d8b9d029608cc2aa8603046a08f401b8ef8847b07c47f2861f03320efc88442359c0a038c0db42339e763ce479893df0d121a0c2d7824d27de02146428ccf093a183470281991df108c62788e53041b038c07382099c0a080614e8f2a83c312bc25981b79e723cd40048e891c0a00ec00181b71e6e127c305850f014907660048e8903da07c426f8ef8836f3ce470281b70a3e0024744803b000600046cc84f109da13bc7298f31093a01e40c0880f102207340e4889d103a3be47729155213e0bbc201841b082e3cac79782e703d20f743e28f3c836f14b479c80091d12381401d80030a8a13c427685491ca63cc424e8181190649fc54b81cd2efa3114191910a832b158c03c4015836e0a6c0db8f0b00123a240ca810f1d6e005479b80410006000414e895f1e5606740cc82c31e723be430b82331f4106de70280091d123cdc0748041000645ca0cacf3701d200247448041000645ea00acf3700123a2402080031e623d2c7ae8e05103e428c41a801509323ce40ca8136802b3cdc798800300120054744419580123a2408781111d6e3b940ce8f432a52082479940159eba207c41a80e9251200549734187800606020b4cf3b01ee0e8c41d415b895240220acc6890b9903de0048e89000615c42c58eff1d6d028e260857100123a2400180f70146162c79d8eb703ce548441d9011103a2054adf8e051ff2056207bc19501ee05a470240f7830e056c07b8ef882b7002474481cd02b503de2b88f33030e03a400180091d12010403c850d101e22e42368015036e3adc0cd8f330a1a000407b41b780063e440dad011035f257479d416989e6394c0c38f330a1a15c40048e890002014c04581691e72166c0cc8ef91cfa43448c7416980123a240018ff9033a3be475b8e7d03b605a440d41878a5a15c479980091d12000424989fd1e7213cc7fc895f1ca63be40ce8e7d1d6e207c41e95548147122c92284391e76061c0d780a2830f122c8048571248a149421c84ed09e63cdc72980e90a1e068c75b8187035f014c21a41a3811e002474480030002043c0f388bd2a420bbc41d9155103a056673e8ef88147381424590090ae20024744803b00063b9427684f31e6e061c72980e91d6e07240ac80a28327002474481cd0082000c75b810f032620d409b419380123a2440f8e7c82fb002474495551ece20ea0a3c0091d1213b427881211e62394c40f8821103a023c072883d10b605f477281471e86599c75b85712aa905f60048e89000604447d785e903b1055eaaa8eb6828f3ccc03580091d12000c0008f3b1686077c08d90d92a420bbc75b81f1212d04f6004974d1d1104860048e8909e2047e73e8e52823715c42be80a72a523ada08bc00101363cec0048e89000651142918ef9082a03c40ef8ee5038a1774105884b2af104060048e89000606dc2028e53041e13cc2128854814f15cc2be823d1e7101460288437014e014c25684610d0e534a053cf3700a212ac8048f351c0a03bc0048e890076180c00180a71ffe43c446c40a780a23cdc21b84ab014e50a479e94d30902037400087290e563cac08085050f6e1b6c313834d0d1e460a080c43700b210d2053c437095612042848f371c0a03bc0048e890076180c0018f39093e02968bb807880a3014479886031e6e029479d850f0346381425b81a50ba61a3c55b40a59e6e3be402880091d123cc430180031e76143c0ef81b51c0a12dc804838d2ee2394a043c4b7033a461a02fd55321ca24ba02ac0950a163f9a028cf311e6e3ce424c86030006014425c90090205014670295530202206446f892f07023cd2004c0871e62014475b80091e6e3914053400980be014475b811b010e3cc40048f391c8a381424e816f00aa3be202fc1571e6614840288eb7010e3cc40048f3900c6180c001881511c6016c0f084810ae23914702849d0b72021c79880091e72014475b806302ae3ccc2408e451c0a12742c78483023636644a48671022e2a4c00281450326059c312813d0401016e2a2806280a3021c79880091e72000c028811d1dca016c02f8e05007e05e4407883902763eb202fc0a500c6002402f819f0c4502960288121023e00c40ab8f331b321484259894880b7048408f803102ae3ccc0438f3100123ce46cc848b0932051a028c0871e62002479c8051093a05f2028c14d00a23b9402d80a502fb05f470240a59df2021c79880091e72018c301800300ea05bc0d7881510b63ebc89e8e5280b7016c79d4025809e067c012405b80a23b940048f39000630dc808881500aa38140cf805e80ab021c798806300060004aa995bf1e6e394c30f908b298a5952028c067010e3cc40048f391e7615d40f382310286067c70280511e6e143c1064051adc2050c0cf8e0500c6086c2eb81eb02ae3ccc00180011b32148430f915505de01540a483c12276394cadf80e3101e4adc028405585de018c301800300aa016c7298f0b011e56fc071880f11ca21c428e9279014a3cf2118c009029a05f40d7814282fb013c1b44143828a050c02d823482df00fcb3b415782ae394c0b7817d1d6d05be03180091e72)))) (q (q (ReplayFast.packedGroup 6 0x3ccc2578f390c1a16d208bc19d1e7103ee05c8eb70402031e00082f505e20bdc7978f291e7a026c8a640b981720bbc01b8f3500823cc421680091d12012479d851503be0254001810f2aaa45b441d88cb018e38140be8e5302023cac03680fa820308a401b8f35052e3c2c1168f2905a20d7c15c40fb9e7600dc79a800105ea0bc417b8f2f1e523cf408b85230c0618342aa84c91e71031e8088815027901b63a5873b0305010602080371e6a3cec28a81df012a0024744800300da381401d80eb018e3b940f8909d01af026400082ef01be148c79e830305fa0ca479740c79c0a002474480371e6a54c479d406d818e00dc79a8f3b0a2a00247448fdf033a3ce430680d700da0acc772406d80a601b4245809901f63ccc21b84351fc503ee79d8fdf033a3ce430680c7006e3cd428a81df012a000c000806b05360a747858f2b01e204048b38f2f05ee453479e40d78ae215ccae08f3280db031c0368f3901ae3b9404c804103e203ecb318e0481f700dc79a8f3b0a2a077c0048e8900060004032803b01d601e44078815117222bcb44885b05de082c06f85230a423cf479984312af611bc2f886f109b1035e0368f391e7600dc79a80091d12000c08885dd2b0255e4702884d1fbe20f40ce8eb712ba555479985712b8101b60638f3b03be000c30680d70416039403640d790ae207427c8009023e3a22063c0091d12073403640b180123a240fb80031d6e06ac087934906f2394a051d3631dc901fe032849d01d641940b7406d89f2394a022c0091d12073400a404189f2064c7294037806e01fc79d4037808a394c0208ef900123a240e6801500da3cc402480370006051c0b48e0480ff010477c80451ca6002474481cd002a00dc0ad80f710762074090404580823be479d81df09e23cdc0208ef91e76183c28780b1018e3ccc07984f500da3cc401b8003000236641078403008a15c405180f7101e235442195530a6a14e44788e0509161ca4300804d10ca4d243e1882d078617148a1404589e23cdc0208ef91e76183c28780c71e6603cc01b8045201214d425b807f1c09031e2788f3700da3cc4246850d00823be407980091d12000c79d80b103be183c1058535038a236403f8ee52146381408d9672816301b479880370006216442a88130146554c70280b11e6612dc80440b190aa028c022800300da3cc442c88132aa638148518f3b00823be401b80092ce6046c0538b3d013f035c75b404580da3cc4245848d20123cca020c09f1ca613c401b8f37008a010479984b520110106001806d1e6202c470295531032237c40788b9102603bc0328045006e456c0638eb7008207b4772809101f6078c79d40fb8a1a01b4798809d0002429417780df0a4e3cf43748b4c818f00dc02280b7000601b479880b11c0a554c4078839035d02de0048e89021a043c07d40b1813e394c01b8001009a0694063404580da3cc401b80030146203caa98e05034a0112051c57100da3cc401b88b9107259cc79980f71e75011604f8e53008a00da04fc06d1e6200dc0048e89014615c404f81a501623ccc05b8f37002a03a4b39850d091a07248518ee511b2424497e40b7834a147c30d84c9116e4d82058c0b101d208c479b40b1813e000401b81a5096e028c2c58eb71e7614942b880091d1202dc0e480b11dca3cdc28781a2813f028c2b8809f011e00dc0048e890006000470280e302f2072477281810a4a10fc2c591551e763adc177810f03ce22f428e97271e790606702857100da3cc400480031e664c045bf880f11722d0c8c641799c0a038c0048e8900da3cc40248003016e05a69808180816f028c0048e8900da3cc40248169006d028e036803700123a2400080a31dca072400a80b702f2122c804930082f30004004803700da3a240518ee50392005405b8e051e6201240c340b7834a02da051c08f006e0024744800300823adc0878f3b03ce028c84a82ef02b63ccc5a1857d041a22f20adc4d1201208c40f040a3806e010475b8f3b03ce0024744810f00ce023c0368f310092000c0008f3701d2028c2878f330a4a40248aa848b096e0bbc832817881471234286895d0afa210c461918c80db00dc0048e89000613cc72980a302b63ccc2768f37002a03a40e681c91df23b947fc8e0513fa2dfc40780411d6e2cf479d40418246576a01bcf3b00da00dc72984d100823cdc0db8f39000613cc7988499161a022453a406d806e394c26880411e6e06dc0268f390c16143c04e80091d12000c00084f31e62012424c82330a6a2364851883d116a23ac9a6957f089e11542dd8f331d6e10a4042852500da4a7cab3423380823cdc79c84d1036e0024744860b0a1e000c0798ef9047a3adc2ba85eb054d06de70280ef036d010601b84f11ca500de01b8ef900823cea01bc4d1006e08d479d403780123a240018001049a10fc13684b31fba3f8401b82330ae23adc15a8ee511f245a47d642b5a04e190c04e81eb212a0ad45e1426d849a149479c80091d123cdc00a81c91dca08f475b8f3b01d2143c2ba81a2849b09b479884ed049909b67998f3904da0a2475b80091d1209a479d42899e72000c00081990116014cb248f3084db132c1264269aafe404c9a6424d80123a240e98014847b40149188ffa846707b40cc8f39000600046cc924501164a8c0298f0b000a) (q (ReplayFast.packedGroup 6 0xc0d7404580123a240878003036a22fa016ceb71e6600dc79a80091d12000c702803b008a01fc016957a80ff01140048e891c0a00ec75b810f006e3cd479984310a2601ac0138ef9012a000c4fe84971e7209fc79e8f3b03ce25748b6883b108608a446588c309aa11d435292ff0de222f407680e31e56394c168943c808b3adc79980418afa3cea016c8bf1186404440c80d32a41009e01380451ca60104798802d1e763cdc30781f700fe019c032806b1d6e38147999349033a188c14e965f1e563cf43958a610d3a1a3434b8a6329a61c140428a5a80ff3cec0138f370c1e03cc01b8f350a2a077c04a80091d12000c03f81cf22cd01fe01380451ca60104798807f1d6e021c04f965f1e7a0bdc17e8f2b14ba3ca204fc02d004e01147298f371e66027c4fe8493022e4d2204fc0371e6a10c440990a3004e3cdc07980091d12000c507809f2a323812043c027008a394c0208f3100b2025c79d8f370c1e03cc0ef80371e6a002474480030002216446c820b041e3ffc0e2831f015e3b9479582d105b2048c9b187cd26ae178203fc0271e763cdc30780f303be0024744800300fe3cac053872901623cf4043883d10b21d02043c0091d12043c0208f31005a3cec001808681630bbc01380451ca6010479880011b320c0c17e8f2f1e520b4427e840f0699029e0048e89021e0104798802d004e01147298f3b1e6e183c07980371e6a14540ef80030a72236446e88db107a23b442d955502aa55fc4ae820f0ae20e1479c8f3308060f348f594d314ba3cbc2948a010cca3cf497f87c30df101fe0048e89021e0104798802d1e76009c79b860f01e600dc79a851503be025400188871e7a01fc29c88d9107a021eaaa895d0ae2558c799407f80123a2408780411e623cec0138f370c1e03cc0ef8003063e083cb2f88591e6620f44ae4041804e01147298f3b1e6e183c01b8f350006017c702844b2ee100b679d80271e6e183c07980371e6a14540048e89091600b47988049085a28e2016c02d1e66009c0228e531e763cdc307815c805b122c01380451ca63cec79b860f01e600dc79a843100fe3cc40208f390ae6283c851802c80ff00dc79a84311e76009c79b860f01e61454001805f0a6a381446c809f2146283a020c48b004e01147298f3b1e6e183c07984c3023200b646c8188804f3cec0ef80371e6a0024744800300823cc40248027005a01fc24584c9095e381479980eb00f2204c5b9407f805a009c79d81df006e3cd40048e89000602c4063807f1ca6039473e838d103e206c40e85f1107a5a24059955500ca3ccc75b8e050a4203dc0f8808680ff02c4016802700823cec0ef80371e6a002474480b91e6601fc5b980fb107a029c98040b9805a009c01b8f3500823cc421680091d12012479d851503be025400180011b32148405c85710b1603dc75b883b2022019c08788cb01821fec37d80eb1e563814080804d066a59c207dc02700123a240208f3100923cec0ef80371e6a000c03f8b732146204c08a40c7805a00dc79a80411e6210b40048e891e7614540638e5301f63cccb1980b2822b01e4abd809f1c0903ee01b8f350a2a00046cc80b901ee58cc41d40c7885a39f4a4d84d2817345c4011852109f602e43dc920d015d02e611787c10aaa1f942e640b3804e00dc79a8f3b0a2a077c04a806b00fe4362058c0371e6a0104798842d1e7600247448ee50bba55e442888d32521029e725811b02ad01fe07580f1041100b601380371e6a01047988f3b0a2a077c04a80091d123ce403f8e05005a3b9405385d701664d8c05840b3806e3cd404a80411e623cec28a81df004e01fc702842d0006122c25996e91e65029e01b8f35012a01047988f3b0a2a077c0138f3900fe38143068003014e23a4059848b018e16d2059cf3900123a2401b8f351e760104798802d1dca025428a81df004e01fc702842d016202cc47a8ba4816736642b8857324d23ccc2909171090e11049ec40a7806e3cd40208f311e76145421681ca805b04440e285dd2df61cccabc40279e7600dc79a800105de02e42b880271c0a031c04f8f330a4245c4243802d0882037c0538f3901621a3c0f88ee50bce1774a6f8cc2814f009c7028f3b0172031c0008571013e3ccc8b8802301160bbc290802d01be06740538ee5032607cc7298f2f05ea0becaa18f2a814f009c7028f3b0172031c0008571013e3ccc8b880230116067475b80b3006e3cd40208f31085a00247448003038a04544679290813f3cec0048573023615f4053809f1e71031e25984c91e6615cc79c402781723cec01384b11e6615cc2638f38804f01d405c85710082366406393010a42121c33a86791e7a5bd418182fd004d031e0208075017215c417780091d123cc479d81f70002031c799852122e200b406f80fb034e00145e540c7800600247448049016601e440782ef006e3cd428a800123be2cf43328eb7018e3cac07d811f0a461cfc3d3828d12fd047e79e86e900da320a07dc0371e6a07c4ac181d8817302cc0048e8900823cc402480371e6a000c05c8eb701f6381408f8121027a3ccc9808194827b0bbc00085210b1645c4243802d236a3cbc33a83031e7904867028f3103ee00240018f390362127454b411f80123a240208f31009200dc79a8f3b0a2a000c2458079101e205445c88e3231a) (ReplayFast.packedGroup 6 0x1bc27695090cc5015e02b913f0cc501be820806f08be1f3412d9442818704bc7a9872081832fb469540bb8a1e0bd407a8a4c8173001454240b78dca282405ad4730e5902ce31e832c81631f9c03140a782c60212052c3c32b79028e8cc956b00c102862a983f0810f1e0c9b740798f061e24682403380f200a634b8087006600a204fc1972041022e3e08763076900ce36984e511365c04b6b86c309d206fc383918b0a9a2762014c6d3005201fc28184ff00b2441434f84611d7e00cc3e640298da602840144087810e1394369809f011502863bb9368813f0eac3e087770051022e2f180290ec24da2043c6d31bd61f041d585e480ff152403140798fd6018a03bc3c305da5e5405682ad006901b6368877526bd017e370886280a756ac3eb4051ac0e4daa024c1331751011613284da80831dd480d403787c200dcb5383b8806f1b5c13780ad1cad00c60b18bd0805b1b8453340278efa0f6433540158066008c138400b8956534a004d277062e46c2001c77d0d890006000800b000612ac79840038002122c0048e890056381401d8003162a0024744802b1c0a00dc79a842d000200ec2459386800300ac702800b004e3be401b8f35012a0024744800300020054798802d0ae23cec28a8031093a126c79c8f370b16148430d8eb70aaa043c0f3806d0e9622f40768f2a80633cec01680091d1200ac702803b0016000c018968501ed00c60168003001200547448f31152e00ac0d681612cb200dc79a8f3b0a2a10b4702803b089e22c445784d32522175c0e18ee4805b00b40188f3a805b010479b800b005a121c00a8f31005638140138ef90002127479c861b02b21552018c0091d1200ac702803b000601f401b8f350a2a002c016848100620054798842d004e3be440788af09a64a442eb8048808300dc79a80151e6210b40158e05000603bc24d955300be4e7c407864f115e25fc6fa85f31e7500b600a8f310056381400580371e6a000c2908f371e76126caa9805f18ee203c2f88b44802b00ac702800b086e00542b895c109023cdc2848f3b005a3ce424f860b008900b60058437002a15c4240942929a6009c77c8d99016e00b41ca819b28ca263c805402d80163cec2b895c11e6e14243328eb7005a079c0158e0501de3cf403280371e6a025479492ff05fa4cfc86c88ed11961c042fc84d6805b3cec75b81e7005638140778f3d00ca00dc79a8095005a203c40988492cf23cbc1d881b91dc900b60158e0501de0024744803b000601da00ac015005638140168f3701de00dc79a800b2cbe3cf428b80091d1200ec00180411e72127c03c881911be14d43058f3a808300ac7028f3701de0024744803b0016000c79d90e701ed005600a802d1e6e002c0158e0529a631dc24f8f390d1e173200ac02d0016014401680271df200dc0048e8923aa01047298503002a197c0e48ebf00935b7c7724041805a3cdc01b8f350016597c79e851700b24484301802b1c0a009c77c933d008a0f0c24f938f0c3a3ce2016c001001613e472995c10a4200dc79a965f1e7a145c0048e89005a3adc2c78f3b0bc245d402085550c06028c08881c9042d010601580a0805b002c27c8e530a4200dc79a965f1e7a145c79d802b1c0a038c0048e890076000c0f381a32a423b9441d81c9074500ae0168f390016010425680271df20004029808b03323adc09d80091d12043c01b8f3500563cdc28580950006597c14e8f3d1e560bdc07a88bd03ce3cea020c0370056040a016c02b0016009c77c8037096e06947fc93490a0100ae00580271df212cc015861b034a22dc7ed402b801612cc0158fe300a6062a015c00b096614840138ef9006e0024744800300563adc0f68199230e4d248ea8e5314ea4d8c0e48ee480573ce4798829b1e160024744810f00ce00dc79a842d0092025401687f7107600aa016c0371e6a10b40048e8900920104229810f0006091c09c802d106501060048e89116200b641c802baafe3cea005c02b005a3ccc0138ef9006e3cd40048e890006002c79b80411ff638144fe803b01de0652020c00b1e6e00ac0138ef9005a07b479980371e6a002474480011b32180c02081990226394c00a80e91fd207242458ee501860a22020c00b1e6e00dc79a8f330a2638144fe8044801700ac0168f33004e3be401b8f350006002c301861b1e723cec020807f0332381424b86052af501fe0138ef903da00dc79a80091d12000410f817302da54948ea81251dca489c2ee9380808300b403f8041004e3be40058001005a07b403f821f262e0024b52861b138a3a249ba930f0f4225bcb9a960707960fa42a1880b1f9e2c1203fc0271df2002c30d8f39005600b4799819902ce381424b854518ed002e01580271df200b40f680371e6a3ccc21880091d12000c0008ffb044238140cd803b1e72002c24b8e53016a13e44598fc51e6100ae799802b08f63ce2022c0091d12000c01d80ef014901060138ef903da000410f81732a520d0a015c571004e3be401681ed00120004aed819b0056049c09280bb025500b67998eb7008200b475b80371e6a3ccc022957b00fe20ec46591db0bae3cec2ee8ee5004e3be40f581e709160024744810f006e3cd428980950006070c00f92751e7209a42498f311e6e0a7427c80d71e565cf4729407f9e663adc0048e89021e))) (q (ReplayFast.packedGroup 6 0x3bd4657415b962e284450680d682b349b42814143823a050a0abc005179d05561088540828f0bc41169292827b225c4538929295104ee967800504962a1209cc33d069504be0048062825729f4094c7e7024f1dccb20412581964572069c12901a62ee2091c69918f904869d58062823f1a746414037848200da06bd0c10dc251ec4a185ed10164e8417a880701ae1cb2069c7e301a5046e0b1867e8233192c3644117a59a1b0208ac16327e101e63be807882271e6c5cd411184ae08fa081c7112d4103a650580e882034a1c1be40fb8ec2154207cc22b152103de3c1839281c3172413a4087a0821f32026c48b154900ae0b19202802f036463e869901f2005c015868704ca0f0c36b843318e2117c22c806314421a5c1dc871d07e60fd4ab592bb09ba4754295402b93ea321422f84590dae0d8c3ba86971906018c51086032dda013431f8687006a4c54a9a8c77054203dc015404d8c0628841b181c10ada052c9388c7701ee321a015c0e11945005e63e869718fa036407c80fb0c761a6422d871d0cba021c00b82951c363dfc78d80ed009601ec40888b308a210ac2168f89248a3e3200bcc7d0c76005c080802b1e362dacaef8e65012e4d2402687f88203380c7158e0716d6012c43388b308a210ac2168e31248a38ca00bc0ed002e3d04786804b00f620444598451085610b47a392451e91005e17981011e3e00fc00b956e820300f45238b6a810f31f431d87651ec60a4cb56942f0796021c5ca880b128e4ac46284087994e313c0438ce081f731f436b86970cc61a1c14c82910536116c38e80011c363d8c7bf803f2ade0bcc00bc80f1022420c4598279002e114207cc69900c63214b04863d06c61dd407c8c770f423bdca3e95090e2e503c22f92bc81f3058cb0486970252320c30185710efe1a1c3d48943128e201c45680f7141631445bc8b531f7a0c8c49294750e7a144418180e881ef1dfc3d4893b1f92250c4038b6f18fe4d04372915d295650ac2fd947505ea0c9429a89e313c21ad2074c0f305c5038e191807281c34a7464f40d998fa30244e389c30d2e1a643438c83180e300c57a80bba182250c40386e510164ddca55942b0bda02ea06bc0f50a1e2932069c3c70549032e31686e512a625544ab89031222201c6ef87cf091a1cb2063c78b0dca0f44a5f40c58f5224f44a18879100e030e7dc859128e90286050824b06460b3406181d306e9030e44688a703a22492050c24b10f621f481c88ab29460dd2038c339078e01be9778062806f0ce46e683c708060aec4e78343278a563c1f095f70e3a57bc20f841d1cae1fbc07c81eb044205dc324803701120c3c78d8f631eea18e470d4037a0da4f141a185cd0d4600dc14a8750804b2fac3974009804a12243f0800900e24f6c0304025804a001400493910e361f8445d9515208202842f181f325765544a4b960700124e44544806f1ad619ba050c56500de0094002800927221c6c3f088bb2efe545482086032822037c95d9551292e47b407f96070ba63a6c6f48e9709162594b13406f800a0514004977f0342554482087e127221c6ca0892ba80530424aa840258d1e00260128f5300120094aa880c70716410485a93b3257607cc76c400981960094aa880c700120364061400981960094aa890410142410401295511eaa03142e48ac100de00a400487670f3617842f192690d46069c14d84ed09de198a004d041004a554400492ba80530094aa880c70eca1adc01440c5804a410456c80252aa23d5426380c4819700943f087d924ee1d9c2f181f32aa241041fc92ba818f147c2918fa480df04bc01295511eaa1f847a9853d00521d9c3ae85e313fe01bc1d487d880df0094aa8853d000a3d54a6d95dd23ba030c18a80d2805300243909276804b00a400295dd004a1f84a0880cb0ece17842f180c70c4239d484a83f90fb201bc77380d39ce20a7a063c029000a031a065c029000a25dc063c1a1028900a63f093db005101463f093da80531f84014805080af35ac377405180ae014406380cb27660dfa065d3b30d461f8431091b10ece12242f181eb0b92087a063c051236646c43b385e324d21f843ec85e11d2a56d49d9800500ae034c0708219020e03fc07c86a309161c4c71c8e971d163a346f48e6d1d363a4c047850f05e2079c2be882a80a3034c0f780d70192032c0708219020e03fc07c93dd02da0144097838a80a3031c93b87670bc60ec483b92770ece1784ada8def0912001430185d700a204bc030405180a2581c0478e971d163a347368e9b1d263a7428882f103ce25aa06bc1ef00ae122482087e101ae51143e88621043e0a0c2e586a281af07bc244821f2482015c1bf87e10a621882069c48920821f8408280d300de07bc7ab830901ae49dc3b3859c81af0f0c3f085271faa1782037c1050fc246c43ec876706161784293806e81a71cdc1e440578fc2015c2f285e10ece1f5c1d4914a80af122482087e100ae490483b92770fb256d43b381ef0bc60ec4ab9806101a6086406b83f901be42541d493e5243a172432f854f1909035e3f081a50c420fe484a40d389121f8402b87d903de034c30d910881a7015c92087e10c421a6c06240578d2e149c02b80c7825e1c82037d04122aa4aac0c640578fc22d0400487650ed20c5434b8e952082138436b93dd00ae) (q (ReplayFast.packedGroup 6 0x481ca50892482bb018c521815d149e26a20aec0130b8e09142e5808f012626dc4b6899502660b2c4e58a2281b300145da40578d3e1a740bb80570d2e563c06c40578d3a15240bb958f077e0d1c3f686d30d2e1d3c0a2871300ad05060a2871300dd03660a280d8823b17542d78dbc81b317542d787131d31033e36990c2813b026c04e80cf01a258fa05bc09d08ed01be6b587c080b35194312404f88c201644d14049950e012457b40138d3a0014009904d00de057402780131fe241340378bb102e61fa43c98bab00c61a845d3816d016d01be009806f02fa2a12037c01302e605a43c88ff10fd21e4c82686a100de2f7406c8bc480df41343f487930f2205a40b9804f0d4201bc0bb811d01b2004c5df411d82e6004c3f487b30ed21e4c4dd8c77024a0f2c1df91f7076e107c210830503d643d495d923080df1a840bb801302e605a43f487910f26413434c8bd900de31f206cc17700df054406c404f800a05f4037801302e605a43c887e90f2641345d78a8502a2013c06cc4690b5205c476d95ad1d4501be00987e90f2600145ed401382fa004a027c6a11905004e009869d0fd21a8434c81731fe21e4c02794f919062aa42d4816e809f0db40b494e8802705cc0b4804f089601bc009890b1bbd004e3f487930d3232b43f48793009e004c06c86a10d3231f43c894d3023a05cc3d987670bea17e42348acb157a2aecae3923081b303640b9811d2682254c446806f00261fa43c9869915664b6c59540d982e6013c3f487910f261a8434c94d318fa11a47c3406f8d420474027844b02e601bc06c816d1d4d03663f487930f22013ca69801302e63fc482680d90d322a2c5718c2080df1a6408e804f089605cc3f487911fe21e4c826806f0c5a377c1eb8ea71202228c3e78607180101be00b8c21205e30d2009c141053a01bc3f48793009e1a8434c8ebf02820a740b0904d00260db4208965303550586aa5806282831fa43c9904d009e1a643508ebf02ea0db4b29411d8d42018c3f48169030204740b08a991d3104760c087e90f261e4402794d302f20db40b487b30ece3fc482681611d320174ad68141023a3e144508ecb1dd6054463b883709da178c7c98f8b0bba33da0c0c1610fd21e4c7f894f882f31a643f487931fe24134614804f089605cc61e862d0ca6242446386a1181205e461d85a11a6905e60b98ff1209a30f4316804f08961fa4329890111461ecc3bc879318521a8460484690cda09cc71786dd0036310448488c7030205e429684a10b521944547418182e61fa43c98ff1209a30a4234807502c2128c2d48a8e82f33fc48268c3d03020efc0bc41818482092c14f833916c105e6435904d1fe230243f487930f22534c3d987650ed2272414c91ff084e107c4d881ef07c6483a027cff1209a013c60d8699009e1fa43c9904d1816413402786a118222ff40b986e5009e1fa43d98779209a04941bd83cb23ea2d5a027c6a10f221fa43c9804f02f2060442095d5254a49f470d849d1efd060634c835118fa05cc2628a4f16dd05e6027817306da3fc43728c8702d21fa43c8879310821214aea8ffd2645013e3f4817306da05a414e82950536000413b818102f2013a0c0c1690fd21e4c8269695030240547488e991d26123c63b85771cda0664a324181877e109a0bcc35102d20dcc0b986e51fe222444628c8702e61fa414a80010cce1b9436e829d00ea3fc43c9817929f205f60b0806282f349cc252404f88063a747b18f1b202a013c92a8f0710ca42bc7328eef038e403a0b9c0630d321e4466981730f2241346098351077e1fa43d9877322363f4c66e92fb170505ce0028791179d05a60b4865100c505a60b487e90f661da409692270f225bc20b4c69d0fd21e4c0b486a10f661da409692271fe21fa45e38cb70d3205be6598c77195a04941e591f516f60efc4e841698fd21ecc3b4812d244e1a74350869902d22efc3f487b30ed2489c7f88bd717a62f3405b806302db14b4918416980c604b43f487b30d321a8434e8769244e1de43c88ff11fa605845828bcb26520decb2b41618fd24b2a0aec6991759056e0028bd281ef018c07b815b2f4e16ac3bf85a71cce28848379151089600141b78f2101c229c20adc0f72f4e03dc2d38a210d36500a07bc7a501ee113407b806302b618bc0ae90c1229224f44a188072ac20c8438182c90db653920aec06300122a320adc0f700c60024031859f0f4a3acc0ad865100c1056e546857b0d2e0c84370859f070a4304405893d128624ec1e58919100e3f24396852d06c618843dc93d5002e49942d38cae81ef056c3bf80630012167c07b950b19d25e0463187a9127a250c403815d19b645442258691001233a43178919152633a4676830f133e23020aec9190d2e2c2c3428ced09a24c2c67140f782b603dc0ae848b02c205a45118b1d143e334c06b868b19ad05a624586970d0a337c5138b1f1456035a0b0c6ed0c661dfc86093a1128615cc9f3415d891633545178a3316421a5c3428ce50176337207bc15b0916018c2cf80f7145e28cc590869119ba02ec5498ce481ef430449d8fc91286201c483893d1232240c031877f0916175c2cf9151259e03dc0258a9302ba1b8448f415d8d22337a0adc48b00c6002434d8cad196e1dec860893d123232c48a8815b089632ccaec868b09a2) (ReplayFast.packedGroup 6 0x1ea43be87ad0b3e28b4a1d411580c61ea40de8779022906f69df90c10f521df41f687ad19c60d24b978ab5281600420dcc0632ac21eb205dc75f0eea428201bc0370175035e01b80d6836f00dc8b641b5806e40ca0a7c037029d06c601b8c1e835f00dc30441a5806e4db20d1c037168d068601b884e832f00dcb554195806e42720c9c03711c9063601b90ea831700dcac34189806e38a20c3c0371ed5060e01b88bc830300dc4134019806e00620bec0370fed05d601b90d882e700dc47f416f806e42920b6c037105d058601b87fc82bb00dc2b04127806e157a089c037126d038e0498dbc812b1c743d3852309da5cc2039c24b25c1014ea09878f297601cc02986991575014e008848b28263c0c3c794bb00e61f7434c8cf10d1e4c5c68786c7185a014c8634073a65e025403994130fba049a039d413000a2f240398b7c812b5024aff941280e70c8c44b89b5114e1b8a02ad4b928250046a09801100aa25fc34f8cc080ab1a5c34d8c828023504c00880550d36227ca2c4055a82601540318cbb0fc24f6c0424055a82602546614011a82602540ae8073191e1a6c04a8b9318d60c8c52c80fb1a26092c0718c3106a248548b784c5112222341e583cf079a338443e890d100e229c166892501ca004436e870f0e62345c31786a90c2a0152008c0111a1a080c59a40e39726092c071811305423ee443d890524b657cc67040e397261b744da4073a826057407d816f1e4201cc07186dd0d3605b463440e382c20fdc9a1869b0fc23c8463480e31a0d058679080610d4a1a6c6348c2d006e1e041918f2114aa3aa44028e830f524a6c94c824306060f3c49e89470a2221e4456892501e620bc43b82a9240e07345964073988e0c8c4bf80fb02da1b740b087a9100a251c1e588ad00e624945ff8e83039e2c3a0b0c77d02c105b6191816d253501ce3cd87d50fc201cc645416f96e205bc34d8b8c82df504c0428b7102de1ea44a189070f360fdc03187e126861b747708273050e2e7c5c7416f8efa1a445c7416d80e61c220b0c68719190576a0980fb012a31e434d941319764c5c0428c3106a22e4c125938b0d2233820acc005179103ee002836e812b1a842ec4093800e35aa047c6750d45023688c974c80db154c36a80ab02b100de0ae8037127a02343d4877d145601b40478ac5011e057401b893d0f521df4515806d13da018a047c15d006e24f404a408d811a00dc49e815d272e00dc49e806d02ba277c3d487ad0efe1df44e98a2b13da275404285ad13ae1a6c4e3408d806e24f407d4037800a023c049806d02ba00dc47d8094806f0234120808f00da00dc20180cd06d502360b0808f111a01b401b840302ba023412f808502e905860478093111a01b40ae88fb21821ea47df89c081f743040ae409380da0234047809314461a5c0694093811e251c456817302ba054c036815d006e2c0c042408f82c221e4047809301f6288a0b0c9a9011e00dc43c8093240e1a5c51d40fb93523bc40b9406d80da057451991f9123624fc860806301f62922036ca3302da0574036891b127e02568608a4880db05b404a8a2b02de0584036416f94761a5c5114095812a024c0c1416d83021dd40be8a2b02de24f448c887902ba00dc0478093030e481c94e89af135a0f0c8a7816c830f1a5c04a809314de060e31986ae830305f4515816f127a24640ae80370806018404a809314d24a7431983f714d657ec358417d82de24f40ae8037080601843438a6907ee246487e86dd0022018a0b7c06301f705743d680f70b3e0234a1d403782ba00dc3d4815d0efa28ac3bd878113d203eca5b89de81f705743be8a2b278a27a2036c68714d900de4f4893d123200dc036816f01f505d64eb91d1137905be0ae8a232b1e021207dc15d14d6029cbc8406d80da28ea01bc9e9006e03ea0b4c0d30e390106020806281f70574042893d1232025404980fb243e512c87e8a2b0dba05a4b438a6c82d32464049944b02dd03ee519815d010a05a40ba815d010a288c394863d0d0e03ea0bac17514ad05a62f5899481f7018c048c009065900de0ae893d123227a40b491f9006e3c840028030806f27a449e890302d224648fc817d012205740b18bd1006e48fa048c08d012202543bb96c706b65654b52825d0482496c32a8a2b0c561e7c3b8818101f63ba20c0c79f0eee540c222803482fb057405389ae82d324f40b48175877e2d7c031416f8d0e28aa0b4c91902c629a40b090fd1dba29b20b0c15d012a024c88a90c082bb05d40ae816f135105760318a4302e605740b0896d011e024c903887f1262555ca5c868f0d3228aca3a86e513be05f4536416182c205a40bec08f012651720b0c1610d3a276a0b0c69d2aae25ea0aec17302ba290c047809303fa04cc0b082cb02d105e6031955715090576002898302de2604521817d0302261c047815d131605bc4c0809314861a744ce9207030621f4455840707960cc4515887b120a496c0bc418382ba262c0b7898114860c8c34e899c830300144c1815d131605bc4c0808f012606040c1914123a1060e191899d04961a5c4cc418182de2604002898306a2290c0478093058a05f612581798d3226620bac15d13d105ce00289b682e306f4031416f8786290c36d812082db266c2f68a5e82c3023c049816082d31a7434c8a6a82c3))))) (q (q (q (ReplayFast.packedGroup 6 0xa74149931926164bc43978e1b0002012c116892b124e01941c3891112263f243e781270f8e15e488041e18f06017a09cc11f0121035e4e78091800a2efc642809100c6035c63e9513010a3c8408a8943100e24f45b78c810db61c0c09c8c8281af3214048806303c2320434b90c11286201c641860328f61b8440593a105ea518c28780f501ae26340cb90fa81af1a5c64189f101ad07866428051190d0766370813e8123024463e8c85000a28844188b6f1e422efa048c697012105ee3a681168123018c31e8687012228820b0c6872e1904fe48d895524c50066031805119b252e43478cd300a233643ee80190d420584781880d03b2014466c86a112fe3c0c656846915463b145128773051604fc1b1897f003257e414a8e110a9e05ecb798e92827f25fc00c8367124604fc1d041d980a233643508cd312fe05847818cad08d21f7400c880d138a00149be833f26523a4a0b0c05119b228944ee8c1112fe2a8c669805119b21f7400c8cad101a1bcc863410d84d613aa028c05100c5042e00280c994e20dbc790940280db2b54a3a8b2280a3014403640a986de225c538406d810a0024a01869700124cbc05487e1229601b44dc83a712c501b6054863d0eea1b34971801928b60324a0784eb08b24a1c3b885570f5224f44468697010a02a4002812f00da1f84004801903920dbcbd481eb25ea410c1a8804715aa2e0c4d28935026202f631b8635017a0582064c00528b61a5c054812f00da002412081eb039101b63f08b4100121f84086812f00da07649718aff0a9602ac00c8115128e22b4367850726fa032411384392c261e9408581f704322c0420494f28217152c3149409080e0c6408584c30ad1076603686cf021a4df43f083c523660f0c1fe92e32e4a511c57f92bb0156189c28382271eae10e40274137ac5a0942036c06d021a1f8400c83f706c61f549ea95d680db4b54086870d0032470c1f2937d001201b406f410d810a002444f9402815304bc03040198f1e00640f080628033018c0ec8697025e1e3c3bc87650f2e1ea44a188c5127a223449d9725000a078c3cd81c900c21f8400486030f321d9c0f582410d36503c520844b00325ea41b78a21015232f4080c5eb163d02a6120940f0d9613ac3d48947115a24ec44a8943100e24f444683512b66410c0238a71025a1164b04943f124a51d47de81dd079a07dc36e86e70a5a14cc31492851e2a02a40b785d302020eac279810d106a05dc0ce8ac7026d00664738cb317a6337c60b8a37170e0c846608b230732320cb1e8243049212842bf813104aa18d428780ef0a72237c00c41eb8f5224f44a18879100e07ac75497a883d72d2c0618bd283c7018c44f81d883c300249d641d980c600243c793ad00c600243cd81c6831f08e40c741d38cce0002097c12f0fc626220e8c2a11529073666b8cd328963352027d401009d072eaa58754825f4c5c09781c7810a500a0dec299083906e6115815c834307bca66418b82ee33f40ff4087a7ba021a08bd3991e5a14741e88351115a224c11d84070812474481680f103be0622065c0050196062c62c40cb976a036436d81a10372318408a8943100e24f408b80cb18b6317c4f58063247e09041e18c71172e318c3819409106231720dcc0cb0d1e316a06cc0cb18b61a3c0c58c5916ca318479080d883171604065c11718be062c36e80cb18b21b7c62e8a812811062e0dc818b18c105b607a850f02d906e60dc8c6303420e1408b8c5f13ca06f440589430796201c1b181c716ca47f4bb4864518b9071e9bb81e9295650ac17a83250a1e071c1ed418b81961a6462c40cb819606e463140cb8342045c62f812518c2032c3508c44830f1e0c372862d11fa241c92d8b6b0cd5049637287c30c5a0e140de802726ee52ac986880b12862dac4838807217a1f3ca15850d01ea061a065c11718be1b943e1862d0342279400280cb024a2ed49a081e900c6072c63081bd004e52ac9e7894305fe201c0c5942a8397045c62f80cb268206842458005176a19943f3955724ce16fc62984690bf231545728145040e3a4a0d0cbf30342316c0e48c610ee6072c62c80630fce59045b28005274a2ed20e5c1c90d3231820e4c061010a316431e8117034206e419694088373018c004940883431a3c6308687010a316208bc0630d1a316c34b8c590c5a068434e8c61000a2ed40e490b306a22fcc0dc83c3127a240c32b92cf0896317491793df05621d7c05593d1022d072634b8c590482068419e869d18c20aec0dc893d0696287462e41a18d2e068434e8c608343001453c8c58829f053c4df93d4829f0724019833107ee0f2c34380f7050e045449e8665128e22b4000814f034250fc0e588971769072e63a91c518dd06865e98f2119ad053e0348115128e22b449d8fc91286201c1c2814f080e4ccc07882f304fa42f4442832b1716202c3ed86eb0341053e5b48b6d029e2d9a0e4c79f02c60d0c1f0925d046e0e920e1ccbf0dc2330208ac7ad022a06f407b8ac50f5204545d141bd8f5a430408a8a8d0f521dfc3be869119fd045603181bd2d8a070c3f0937d022a1eb42cf9108837b06f40e1c7a90efa430467190c103921eb42cf90c10f4a515c0e194548393504c3d690c1085e5cbc1a440f383ba144407983df038f21a40b641c382ce3f4488f41bd80c6) (q (ReplayFast.packedGroup 6 0x17c00b87750ee60a4c07780b50d4503c602f80210ee63accaa7407d80be1dd43dd825080bf580c078805f00fa018a082cdbf0afa35ca03ec7b5222d017e02f80f102ee122c010875d0ec61ef434f80890d220a4c14c8d4900023634115803d00fa203c841811d020a36cc1ce95771ae649a41db4105820a1d7c7ab81a122560e14bae89730e3a0c046e0411d81e21d74141806280bf03c410d875d2592104c0bb848b00421d8c3b08db3023a35241498299073a00046c6822b007a01f440790832aee35cc93485e300be36fa08ec199097213340cf8d731b6e36f42bb80e281e300843bb80f1023a1d5409f411d820a036c10f40f180520a4c3bb81450f7a1ed43b987bb01e22aac542811d00de014418c87750ebe1d743da87730eee1c4c9949735022a4f3c4a19657100e0cf44e6942d0e6a1b74582852d072218a208ec773004217447d48dbc81e31ddc0a280210ee603c42e88fa91b1206146b640f18f6a189c3da84c70c4903a66a48d850f7a1ed43dd8777030a047a06dc75d0ec607bc0f6839f027d03463b08b0680bf1dd43b987ae80431d743b1805f01a200841ce4029853a3522010c05f01b6059c01085710eee049a010c0290826017c1f480db02d60344010858b027203a455c40db81a2017c3ae87630741034602f82870041022e0788d7280bf0a4c14e80290666008434880170116034406d847f00be02c2045c029068a00843488017053a022c014813f02ee211c67c811d1b7504fe3ba87bd0f6a1dcc3dd8777028104f60038d6481170d1c014c0210d1a1d8c3de808b161200a46dd41239ffa3902014c02902ee00843488017053a0a4c08ec29901df19946a480011b1a03bc24a90dd1b6e203c33a908326963702014c0210d22005c14e82930116048c33285710ee636ec08e8d49000203bc24a849f005236dc6de8db30cea162c6e08d730a220032014c7a306124eec89580290801022e04587b50042048cb01813d03ea07cc0f782990d220a7409f87730eee04746b98d8d1a9236146be860302fe00f407581a915562a1484281c51d0504fe00b87752ba233e40b281a70e8e36ec23e8d49093639046da413d865e522438c8400811700846d982bb0f7a1ed43dd808b059e0b446ae829d052635246c6866500020bfc115827b10ce207448e41398d220082091c12302d600843b1878c82471d743b1812306120c1c1ce412380421d8c0918105050e417c10f412380420a1c34880e900c61ed431340e98eea1eec128805f8ebe1d7483086808043017c010806281af1c746968dc080bf1d8c3de830928e100863b9877501ae0a64091805f0d4616f409c80e9004104e63da960b0c49048e3b9877501ae0a7414c86a30ae21ddc0918d8d1a9200f40908127828a038a090c4c7098212d409041238ee61dd406b8333053a0a4c14c86a30eba1d842e1815525da0a3c23c8592824336dc6dd86ad1b69047e0a2806e81e335240bf8d8481d30cbc40040218f6a3fac01040d7853a02d206ac5711c8a162c07140b58f7635243a5869f1b76005c24f849b092a36f46da8db72eae583428140b19a9202466dd84951b6d017e3de87bb0866156200bc127002e31fa025c0050ea9005e04880170bb2321a00bc01700be00140588b48802f005c1a8805f009602440589073016a2d8c64183d10e9a438c4a9888d06e6073c56940b1809602441e18120802f017c02580910ee641cc05a8c83002e2d8c058920c816b02443b987e527e600cc45240178f861b9400b80d500d2035c1ea83d3016a4e2c92d83531202240c13c8fc9125241c49a0872d02da1cba05ac0b507a60f54034862d0dca1e0c12782471c8e219c43790bd118605bc193872f125224ac493890312223f246ef87cf268210ac8c6817d0af20d5448940b58c5a1b943c180e92e1e19a428780b481d3143428c938481af18b437292af21c6522cb8c895512ae03c40c38615122221bc3e788df1aa5035631686e500be1e0c02580910ee62bb433583d3120e24444ab892b26821cb439786070a1e0c9c29a88d5032e27e44d087e72419017e3e1805f0246320c37280d501ae012c048907301aa048c641805f17e20d8c04887950f86005c1258a6481af26d400b40d5800a2efa02fc0d500be31f4002804b01224e948398bb281ab0244063811e809702440258c830f7e4922025c00501aa03a402580d71766024436686db17a22d2457386e1108a07f40bc40e981ae03a45e240d581ae04f409c80d7174e012c06b8bb30c9e03549fd83230db62d2209ec6cd17a1035e06b813881d31edc9ed40d78122047c36d864f12fe035c5bc804b14f60c8c09e8897136a229c4948925080e3ef4181851101d1035e36d804b0f7e035c5b1824b0d9a1b4c6258c830dc24bec967834f0ea6241409f40d781221efc06b92491905035e36d8b6f136a028437086cd1625012e36d804b012209143df80d72b362f4206bc7bf01ae0244347804b0dae31f4acd8c0516ee4e9464d41398dae31f2093c68f0121012e025813882471a74048404b8096035c122805f12fe31f406a8c0906a24bec36d8b7880bf1a64048404b8122048c06b804b048a100c048868f18062f043c3835125f6017c5de8b74809718bc37087c30e521a9406b824508061efc3db80910cca1e0c38e81e107964e4c983955b083e2d5448189190632) (ReplayFast.packedGroup 6 0x189c0cd8d79092a35da01cc00700421ed43dd874f0d3e005c01c9695016100ee6e28dc7092a353201cc7bb0042001c34f868d029a1d1c92287b50e9e597c27f40278b3e00fa007c69f002d001e01080071a9236b401c8017004e003c0218dbb00020bcc01d880f1b7e143c02d403b800e00e46a48021008636b43de87b50f761ddc03d803b023d016e03287bd0f6a1eec84381731afa079c0a18d7300de54a401d85710242038a021c01700c61724bb7403faede018a01ccd49000e36ec24a849b007236d48ba8db68073003c010829e804f00846d2400f800e36ec1488021000e35246d680390eea1dcc351848b001e3eec6d28d8d1b42473c4078871028d003e3ba87730d46122c1398021050a36946c691cf1032237c0078051004e0af46d080630c0650546e0970d0a1214d2013d1cf1032237c408885f101e22e401e80211b4a016c028803d004236943af87bb0e563704b51970d2aea14a46dc8db721da009c239863704a5003e3ba87730d46122c6c691cf1032237c40788af117200f40108da5050a1d7c3da87bb00ba010c3528a3d007e016c3958dc12e1a55d429480d11b7236dc6df800f2af636d42b885db10e500fe3ba87730eee0aec0b1803f0646030201fc7750ee61ddc01f405d9b1a00846d282810916017c02e403f807e31ca02fc48b1b1a00f402f808b00fa36fc287818c81171d743da87d680fb0e5c6b981e71b7d017e0108da50e5637043b9876105e2368474a8aac80bb473c40c88df007a1dd43b9877717a634ac125805ba71202fc29b40438ee6035a01ccd49000e19ec3488091002d00362e48062800f018c2a28043001a00843ba87b50ee6005c02d86a30cca001c6a38d551a8200e46a6848f1a9e148433a867b1ab2350caf180630eb6219c69e88cb01fa13c46a8928f1a8a48dc31240399a8235540108d47002e1dd43de87730f7613e412882ed1a7a018c1618f650a7a152c026881f2c3242f406f95e30626350a003c00d00b6005c03e8521000e365c24e8d912d3600e42b8805d0279001e3ba8773001a016c01086a30cca01f433d86750a42010c045805f2d3600e4b06857100ba001c0578d6880bf005c021805b0eea1dcc00686a30cca01f433a867b01161274031875f0f7602d46cd808f2bc6025c27890830d7e203c02f95f100a211c42d48cb48117148403280211b5e376c6cf80ed05ee03e43ad8867217a358c46580fd09e258346ea8dc9251e145c6d1816f03ae484a03ec01701b603bc6de405b8eea1dcc351807d011a36fc0218d4900b60034010976d053e36346c28da5135637048588313007a03ac0ef82f715061c7c0458194811b1d743da87d300fb003401087750ee619dc351405b8ee6186c089819b0ba9010e6a48043098e01f4021805b001a008404680f10226069c4d5809e82271dcc083861b0aaa1734290874681e31dcc078861b1fed03c601089ab0042005c04f81770cee03c4089811d1b89044e01081271b4e360c6d88d710a360c0c089412780ca57c4407811d1b86361c6e5851b034504763ba87770245027e3b987470ba502360218773013e174c2c58017011a03c62488db6811b016c0068021053e19dc6da90b10119027e00b807d007a010c02d800d00421d8c0bb93d5033626ac33b808d1b6e12446e18da91b96361c0ee81b0811b1ef43da8021083e1dcc3af87bb0ec213b435f85e1159101f6021805b001a00843bb8d8b1b1e131c17a801700fa364c2488d9109da13e46ca8d5b0a2603c46b7809f1aca02340bb819b11a207746c0408d8ee6175430d808d1b0103c60108d8b05ea1dd43bb81e523d2234475c8d6480fb00844d5404380b61a4403e800d002e036c6de8017001a00840778d471a96353c17a806b091e353427684f91aa234f4289804301ce0b0c4a581e91aad03be00b80210f7a1dcc3dd849d092e37146d584f905da3584161846b02ee013206dcd411b26125c6cb40b58042351c24e8da880fb01f402d40af9ace1d6c71c408f9b361d6c6af407d804200344d5405f8ee61274af88dcb0b661acc673405b8eea1dcc02d86a2807f092c5dd400d8522003201cc775094e4482006c00d1b6a352403280211b4a03b43ba877700020bcc25e917500fa005ca008db709da03a424b80151b7200e46de82bb0a2609fc235894b1b0a07e40fd8950801b352401f805f1b8200846d2808f0eea1dcc148800100fa148425880170d4612746de800d201217342e98db90c3605dc28b8dbf1b0a077c0d2400d8cca35240108da501da37043ae87630f6a15c42c587d31b7e1e346b9851d03ce00340d282f91b66022c2b38da0811f017c01087bd0f6a109c0838d490522000403e85210962005c2aa849d12f901f60108da501da37043ba875f0eba1dcc7408db7091618c202fc021005236946a48db7007e124400b956f098e203c6de88b9269a36fa014c7750ee612c404740218052017c05a80210f761414b069009015e01f427f852129121d8c1688e3e815f02d402f80210f764024282960d015e13fa05acdb700be005c24a8dbb00be005c2488075016a01f43a595a320c2036c23580e99b6a13e46ae40db82ee036c07440b585320aec05a80af81de008402f9171004604243dd80af0a0903be084807d00be1ef43da874b2b464184b1a8523225a08548cc8420816b36ec14e80f102ee))) (q (ReplayFast.packedGroup 6 0x188201bc159005600e43c383d106a2018c00885cb0fce0c9c01b874d27323cb4375862503ee0e3c204888f1152062444c81e7245900de01c802b07a2018c00885cb02b2254c4aa8959111a22644569043245a1024096814d03ee06aa015c06300aa0042013c69d00464eb2008c0111ccd008e0139403006e03ec011811500a2504c4a18807127a018c9e78b7d197e00ac36d8703265d00de07d8023007204540028027128e22b4a01923f01920904581402b800e0144a0993cf24de2df2014c00724de018a013c0230d2e00e408a8943100e0144a098a151982009c0698b7d15fa00a2013c039022a0144a098697198224ec7e48943100e24f448c8cbf038651d45388687014a32f2011c0232812009c34b805128265ea499783d12e3a00a63438cbc802300a4015801700221a6c59640118052010c0158011002e32ec50986970d0a330401b8cbc805300141b78007008602140158011279e014c56b8115128e22b44a18807127a223401c806300520dd41b986db04820d3c9378ac316661c0c5984053808602140158011279e04544a388ad127a223401c801703fa04cc2068375063209045be86db0d3e0f0c6e68cc1140a32fa021ccc300561a8400b403b9b9a0f0c06682b106d64f44a44402b800a0dbc0bb8b19000a4e040318603004600ec225802b0e1216cc0289413286a412c38592d90eae0d4c49e89471206214c45680cb181a07f420684090796194c65d87490d2e075466081b3124a4d545be402b80564eb201dc02b275a001c0bb8b19000a4e04031860300461c242d98051282650d482592d9069e24f44a18947048222b401d889701962df40fe8ac30db60f0c937840d197e070cafe403b8b6605dc002938100c6180c38492d9048232ec34b86870dae503c65f8cc1159e32f2015c0631e0600ac01d8b290b52008c031848b02ee1a3c5688aa1165d00ee0bb8005028a0564099802b00c600ec65485a91d3100ee3f38792805700ac01c81fd163100e601194088057008c0bb800500c616fc0a281590052122c73d9441225e00ac6f48ff924ea232459b402b891601d4953969b0f61008e031800700861fbc07d803b004600e49d6811512763f2449e8919025e504c1b183bf24ba00ac917914b0542014cb7592651a1d014e5c893cf1a21010e0118163197d00fe00396408077008c03187ef07c247d201cc06301f6008caab869d00a61f0c54f868f02c61c7400281450052070c74e402982662c62011c02900464eb2014c0070042009e0428cba8047004c03185cb000a05142df87e90046303454f938102a20efcbc68e6c8047004c03185bf2f4d008603186d72dd9003e1c2808518b2003c1c2808500a2336a007c38500c202143c0800f000a1ea449d89471f92045c57585eb06b22f7a007c063000a0f44b8e8781241207dc7a98385010a2cec5e981cf1d05001e00380231c8a001c01080890052167c007875d0ee61d8425c8691052a37046db8599004d008e0038021011200a40078773004615c425c8691052a37046db802783a61fd2011c0930051008600b8029001e001c0108dc11b4a0bdc0118dbb007236dc247802705361ca46c6909901d100e600380231b7600846d2800f1b8200e4014875d0ee61eec290829b052a3634000803b2baa402413392e50cca36e4226875b0d4e35746d0803f042647b41558864807f00a42cf87b50c4900ee00380290b3e1d743b080d50b2d008e00b8029092612646db80231b6900e6014859f000e1ed43b985af1d6615c454c80e28053003c00380210f6a1eec014803f0e9e132c14d8dbd033a00e414a8dc10002162c01d86671b6d00fe01480070eea1dcc01f86a3052a0a6c332803b033a36f201fc007099a36f2013c00f000e1d743b98026805300a400384cb0eea1dcc01f86a3001e1ed401080cf00c500fe332800700520a6c265800f00420a5401d80831b7a36346e08d731b7e369400090070a3a079c0d78d848053003c00380210eea1ed43b987bb0e9e00a426686a3052a0a6c332800f004236346e08d731b7e36ec6d2800105ee14740f380f5037100ee0038021269236346d280010eb63572014c029001e00843da87bb0e9e1d743e987611bb636bc6bd85970c4237646eb8dd105ee147403381e70e5603d437a85e12012122c0c0402988c6003c01087b50f761d3c003875d0ee636f42668027852a02ea007c00f00c5008e00387752c1d003e0138017004236940118dbb01ea003c00387750ee61a8c14a829b0cca19d40008d8d1b6e0bcc3ad822b0a1a124c2468d5d02ba36f46da93491ff206746c281db1ae5009e01180070f6a2ba2011c545000e003c0108da50eea1dcc00b829b00521a8c6c68db7052a1994000875b2bc63574074886f269213c4215848f118636e46de8513033a041423a400f8a92001c3da800f099a009c6db9727004649d43134027800e003c26680171b7612346da8ff924b1003e6dd8dbd004e003c6db4027800e597c25c8db50932005a007c493001d001e003807f004d00e63b997131b79009e6a4803f0072009c00380210f6a1eec3a780431b76003c24d803b2cbe024201dcdc90b1600ea021c75d0ec235e41b08747002e597c24d8d74807f001c34f8039004e001c01087b50f761d3c3b99695007e34fc6aa85d30e2a173201fc0170f6a1dcc6f085d30b9a) (q (ReplayFast.packedGroup 6 0x1e9401d81030d4500aead48074801b015c04d805100ea1b6c34f8031001a02744d384e500565b02006c031010a003402b80890c9e007c1b68075005e05dc24582bb01ee018c22e85c901c2052485783e709e65412018c01100a201d40428057022a24f400f800d025a379c120869f0c9e00bc4468947115a24ec7e48373069e4cbca0497a7282617ac56187851641003602b809b010a015c006809700ea02ac04c80ad0db60d9404f80350062018a04fc08902be069c0d685c9213e08947f78ab12245026ebc080628133003402b848b003e021408a893d0112550407b80990896115c27984f90cb2018c12786030b92385c7c791bd1f69026602b80852a8201d40708062801b026402b80850c9e00bc044805702ee122c03a82bb01ee00341f3409980ae021403a86db06ca0224031845d0a8a172428190f3016d015e02b869f00c6151403a845d010a045449e888d003e0dcc3ab80750db6193c03181371206194c2258507226602ac04f809900fa026ca04409f80a2504c04dc4e50125026603a80630db6021408a893d1206223400f83730eae194c2258507015644cc1a78de70482193c09b8947115a250c4038ac30126004499785eb0e062c82049c6db2a3e0ee426e80a280af01d436d864f0d3e018c09b8051003e0db404281151286201c49e89cd2e6a049438196f1219a040c01c923f048200ea018c54509c500ae15796d6803f01440028085022a24f400f8bd100ea250c40386db00562f4c3818bd68057001400f8bd1010a045449e8075067a0d2c031401f80ea007c0b88085003e01d419e80310056110c36d82b10786411c9e890e9233602ac0dd918b068100ae7268074803f001400f809901362614b80802a803f00145e9808500ea0d9402b801f12ea0dba02bc11500ae250c40386db006a02b41b784e52436140c3b5852d2a924d6202bd6a706dd00c600280850062021403a8005022a250c02b8bd3078e04bc36d8a0517ad015e1e386db06720ba400287ed280e015c1f583e901721534afa93ed0dba462caae8bd0811b1784008407580ea0214031807b87c20efc768811a80eb018c02880750c9e042a03ac075010a045449e891912060d8c8ea806f09a218ac019923b0caa01ec0468ae115ba548c56f408d810a045449e889702b6177c1648081800a2f5a03dc07b010a045449e8903010229f409d8aa68103021408a893d0196251c456891903fa1034040808d170e225c0ad408d8646548c5c24081810a04544a388ad11c101d6040800500e902060428115127a44c401980a880f7193c002806300f601d401980c880eb02141b1864f00ea02047908bd3019204940a78bce8103021403a83630c9e2e1c09280c9029e2e0a03dc0850c9e10bc064407580a20cda017cd09005e018c1b192230796086c2178115128e22b40fb8409281100be031821b010a00da00ec115004100569a480810816141a003c699002a1f9c31380091fe21f9c3c7802f0b7e1a3c003869d2482171cb4a85cb2362005400b8129000a4eec03a854f269203fc1c1801d255501d67fc829f011a569a017c7e727b50076a268500802b3fc42e58005028a3fc485a878f2362171c2e5801507060fec95d40159fe21e3c9208005025216fc3478699236200bc00487e7003a005414f93db000d00be291810907de58d200ecff10f1e186c01792410a46001409485cb0b8e16fcb4a801d0d1e0e2c34c91b1002e00243f3855b13f625bcb2b8075003e15bc03d829f0516001a03dc979155e0afc70483ad00f501d68548aaf057e0b0c704852f101100763c78ff10c3600bc8d884ed00ea13b427c878f1fe242d48d885c70d32118427b801d07f6089a03ad2410a461e3c21d843d0d1e0e2c27b807481230774224408f8d360132003c007031d02360038af28117001ca9b4083800e49ba03fc007215501f600396ec80f7001cb3f4075800e5932037c0072635019600393d880bf001c906405d837e4d4a02ac24b2809013602186d7009a001c02a404d8042010c132804d00420904029800500ba032c028804d0f5a250c403893d10f2018401082410086030c5c5804d0f5a24f443c8943100e018401082410086030c49d8fc9000a2d5c754874d0d0e2d3a026c7a500a6014403080210482010c00b835d156a3e7c026877b018901765e9805ba0aa305a011c2650043001c021800500a6008402d863d00a2503c22c86d709d65824943805d0046018c86096ed1276251c0e48fc92f5205ec1b7405d800e0cb4a8d9359056e5124337405b80a6010c0108b230d0e18f4028832d0055008600380430042018202ad6ed00c5014e34b8043810a00b60168037801e3042016c017048a00b404296d1025e00dc49e888d2652191a01bd04b1d6900b6042802d00c6211c2bd402d805a02140978cdb129e0f2c03183bf1da100b601b80530f02071c0428043025e015482a87ab19b6250c49d8807112a335c03187ef0436211c3138cad0a5a17f42fd942b005a4a6439682f70dba1f14bbb9451173208ac192815c80ab00cc0e34053810a3042021c06300731fbc01f4037848a02145e6402b8bd60042013c69b002d008e02894128023008c9d680390022018caab8027005630bc57d87e702b21a6461680a1007e2d62015c027198200e401583d100c600442e587e7006e101c45588072e56) (ReplayFast.packedGroup 6 0x14b418c850309fe1984792803d1c622194bca8b40807b00f4af882bd045a205a001c6330012475421784d100061a4c9854031806e18cc00b802f00c6118c018814b23aa15947db85c10b2a13449a2852d0926125431191371c6d00a636e8a81005101163948063005e00240028145005a013432d832d00890136b5a804580521c7474e40439f563e6c78e8f3f2cc23e8a020c6db04c6522403b400d801a336201dc00d171100de0068ce080630034163402f801a4eb2016c00d2c0d00a60068d2c804f00342db4025801a32d2011c00d17a900860068c18803f0034677401d801a2c9200dc00d19d500460068a3e801f339c006c011001a09940078b412c86001400d81450d2e1a1c02884db02d20c3c74e400f8022003434b80230d0e099400d8051000a1e94b9a8b0510160f2c26d836303a25da2006c01b001a2a8c00e877b003e003400280cb003600440129329001e2c7460881fd022a482482b893d128e0f2c1a98853111a22b49aa8375081a06cc3a481d4803f018c01c8010803b01440068cda8037004400f80410042004400f8265003a250c4838b410d2e008c343801700a21e943f8802719c601146768ce90036504c2178cb6804f032c008801f16821ee413286970d0e1b64028877b004e202c40286dd061e0c6478a96bb09e60bb2013c011003e1a5c02887a516821fc43bd80210022007c132801d12763f244a18807127a246434b80230d0e009c1e586030022008c5a082652c861a5c34381770576014426d81691ef203dc187929b0e5a3e5418c80910c3a3bf2013ccdf014a136c672401f80420044006802d0052007a010c01100e2003434d869f006e007e0068cd700420d8c00f4021822a24ec7e48051001a336c3bd8011249a202cb8e8cd50dba55b4669401f822a24f448c800d00220f2c8fe93d52ed20a840e6401180c600940288011171600ec34b8ced148a1b5c03e80d9003e00844b48c1a803f0e1408a8943128e201c45694751f7a2494a1f830301e5004601d80110196007c365807c803f00ec3438011019600ec34b8051061e202c1e5801f00421a6c0de821b0099007e008807b01950046028803b0d2e007c860893d1286246440380310ed618ec187802f004e337c6728f09002100c601d86872182250c403890700a2100c030877b00760c3c0138011005e337c67283630c6601bc334869b073100be40583d507a64e848608943100e241c49e8919080601841c2877b28ea4a6c39689a517062e140b686332d9e468c35540278bd601b200fc03b2c121a5c00f802f0482009ca078a7f0d9618f4086811900fe1a1c0298017209624ec4738943100e0144196801100620404372950728ea2dea018ccdf2a0e32ca017c02700a6005c8258943100e24f4446887900761b2c31e810d2c1200943bd800525b20dc43ab8759069e0d4c021803100fe1a1c0278cdf2d7e00ba021c053002e00ec365863d021a58243bd80c3006201fc343804f13e62e0a013c03b004a1dec010824120aa016c0628b56803f00ec34b8043003e009a029c69b0075007e01d86cb0c7a0434b04877b0b4e007c08a8943100e014c1208687281e29fc08c807f16f632bc57e8cb280a7045449e888d00761b2c31e810d2c1200941b8834f009e00c403f404f80762dec0628cb2803f00ec60b8021003e2d5a021c025070a25a4010c69b004100ee006803b006e04544a18807001a00ec62c805119b62e0400280c90066335c191947515fa51ec36e8cd32e82335201dc063001a01ec0218c11001a0094002978126523a0a015c0890b925df2012c005001a2f3402880050d0e1a5c012863d065a0dba012c00500561a5c5e9869b04ca00744a1880716821ee434386d900a22f44012831905ca0a8494e8bce805700140278bd10056045449d8fc91286201c483893d12320e1401d877b06de2d2c03185d70c061a5c5e986e128f652bc926946328ea0c6418e832503d20f2c28790410546014c2b889b30325014e002868703962eda027c051000a18f41b7806315025adc34b89b102c100c615b8640805700ac365863d021a00141b796b50d36008412d8086805700ec0028bd100c2018c01587ef17a600c410d808e8077014404040238d36008a018d0c11286201c9c69462805f045449d88e71286241c1c285a708d24144334866d0b060c0413c883f12c100ae34a8052803f0904062400d810a0034015801f247e0904018803b009e018c03a86db00be0d8c1e18e4d0c9e1e948378c71065e015c58d82eb005e167427987670115015e1b18e4d0db60ab4168805707ea017202bd0ff09ba089a027c07507861b6c327804f05da220c83784e10ad602ac155925f0b3900ee03a8063010600c400f8085247e09041b183c31c9a00ac08a8943100e1b6c01d82ad0556015c17680ad015641bca2496150b3a028c02e405780ea1b6c18c82d10a0e14b439a8ce480771b6c031807d00be0d8c1e18e4d022a251c45687a52ed20b94175802f07960c6419d80ad09fe101c04994088063007c042923f04820d8c03a83c3005604544a388ad127a246448186db2632112c028806300fa032c018976914620b92018c06301060d8c72682a123e64bc4268830f226614f42a5956b27a900be1b1942324ba411c58d92bb0a9a1fc2015c01f02a601d436d802b00a20274053800d0c9e)))) (q (q (ReplayFast.packedGroup 5 0x140319557028a1f9c0178571019600a4347869d0d42499c010839919be335c4e68e9300aa002c804800f22662e1a010c00300c6008455180a1025500860018013000e07f40998e7b2396510430d8725090e3a5c4a2829d004100be0148063005a32b400980030fce032c0028bc7007e2dec050869d196500b6781800280571a8400140298d32000a009c063000600a400940219bd2008474940238056008c70f801b1f45008e00c80231c4100ae7cd8e1d003e3e62012c68f0005007634e8002802b385c7bd80231f09004e34c80130b7e1a84347800500561fbc2018145002a3a4400e8e970c36575474d92551cf63a4c28c81df00d6008c6f48865053a0a6c14a8e391d1a3a144a68000803b009400e8e93156e37a200ac005028a00ac34786a1002616fca698e93005a3a5c0108de9053a2be47fc8875002900b63508ebf005600140a280130b7e100c301861b1fbe13e427b8e9b1cf637a471c813701ca077c4b2804b031635fa015c0050062086c016869d000a00c410d802d005e012400980072e6a1a3cb7885bf00561fbc58289cd00660f2c8fa9657077e107c18c872f125224ac4468911006a1a6499440358c5a48542d887ce80670014018821b005a1a3cb78802b139a001cb9a8b050f061f244a98955120624449758699265218b46ef80250f9d00c63f780030d1e001c01483bf000a5cd4b788783242e109c2108b05139a0c641e5892c805f0014014896f002616fc025402b800a04b4350802b005900a62e58012802f119400b4025891a005a011c491002d008624a8016803f125c00b401d8936005a00dc49d002d00662478016802311a400b400f8a42471a006c01919b5002603381b6800700bc01180031062003a001c063005e008c01c800301961b6c09b800d0052006c00486e100be004400e80210f0e0f4410e401d82220f0c1b1801f003a052c1db83bb004a0f2c1508970803f15ac032401d837e070436d8041006a037426e80ad044d00460048063004600e400180cb0db60034014801b006e1e0c10e83d107960f0c1ab8957112218bc370801f003a0044010813106c60294bb481d912320a84488892904b24ed43e7824f048e527c21581b4805300cc0174023803e000c0068023007600bc019801b00c601ec06580a10039008e01780330036007c001800d0076092c004806300461b34010807d04c2032a011c00f0006003400f92df0041007e002802280071a5c00d868700050026031802f0012007a001c063005e002436b864f0e5200dc02281770d3600a4059800f0e3a18cc018800315b601e4334890f12222464495944b26165af439782a109a2) (q (ReplayFast.packedGroup 4 0x140068191008253e41e88020801b00ac00e810726c2013c01c8059004a121c35e804500860044019876900520014024804d22aa0ef47dd800d1fbe591cad3829e801b0094015801d008a008c14d800c808701243d34011805600740089360801b010c0068fa700323e72006c005028a2c1474740038006018a003c00d163d000e00380028027004c8444051a976000a027c9c5000501360098fea80975c8400140498026472a022cff10005010600994f6807f004c802403d8b8e000a01dc5cb000500e63f38002806f004c06540358026088a019c7b3000500c60068b22805f003458e402195ee0036031800b8016003c0018007000a2f5c60d8699001a1a3c67193a5171600460948002801f004c001802f01961f9c00580050d321a74350868f001e004460b8c11014200fc5ab40118006004434e869919ae00bc00580050d421a3c0078cdf0c5a01cc0948b868023004c001802f0016001434c869d0d421a3c00780cb0fce004466980a1007e2e0a008c3d100221d3437280c71b3a254c4aa888b00d22234488904302621f3c09a862d0179003e00980cb17522f4c5e78bcd00221d3431695968017000c00980050196018caab800b150a07f40098003000a018c0038bd70fce032c347869d02ae2f4c3728845007e2d2a005c0130006) (ReplayFast.packedGroup 3 0x3a747b18ecf1cca043c0738182801300647488f111d863df4087822b008e15d40f38009002e32ba00dc0290056004c00f860302ee3b147c385750036067c749957f108623bc013401b805200140d68e110036048c7bb401f842600b401f804b1d7e0054708801b1eed005600c801f1c1d004e109802d005600a47c98f850042004c01f804b1d7e0052009c06b0056009476581e70afa32bc00b8012804300ac0148005202a048c00a40139d9605dc0d68e9905360a5408795211e2e000441d822b008e05f2008c01100c50036006802d00c5003601a800d002300e4310400d820e004c012802b003a4d8402780450086))) (q (ReplayFast.packedGroup 2 0x429e8620800300340158029004a0074002801126c200b42438013003e006c00081ad02460052000c01b005200ac009801f00a21d943b38213005a00740bb8025008a0a6c0cf829d052a00040048ebf09ee13b427c8251012a023495d95c505de081400b8e631ec23e5c3ad8f18802f15cc28c8caf0cce) (q (ReplayFast.packedGroup 1 0x168c4c88a75162e18b4002400980c6002c59340058f9e5c3c48a89110bfa17e42fd88ad125640d4b9685ef02e90006000806300721892000c0630072) (ReplayFast.packedGroup 0 0xc00e8063006e00a4012802d000200ec01e86030012003c01780070062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38937 : (runProg 6 (evenMask 217) (s38937,get4 s38937 0) p38937).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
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
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h64 h78 h84 h92 h93 h102 h106 h111 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s38937 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3327,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z772,Z4501,Z772,Z772⟩,⟨Z1604,Z5447,Z1604,Z1604⟩,⟨Z2426,Z6802,Z2426,Z2426⟩⟩,⟨⟨(R u84 Z179 84),Z3545,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z945 84),Z4780,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1813,(R (R Z5668 u42 42) u106 106),Z1813,Z1813⟩,⟨Z2665,Z7077,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z366 71),Z3775,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1148 7),(R Z4961 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R u102 Z1972 102) u110 110),Z5814,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2851,(R (R Z7446 u28 28) u92 92),Z2851,Z2851⟩⟩,⟨⟨Z553,(R Z4055 u78 78),Z553,Z553⟩,⟨Z1339,(R (R Z5271 u42 42) u106 106),Z1339,Z1339⟩,⟨Z2212,Z6294,Z2212,Z2212⟩,⟨(R u57 Z3022 57),(R (R Z7748 u28 28) u92 92),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3376,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z806 u78 78),(R (R Z4566 u42 42) u106 106),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R Z1655 u92 92),Z5475,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R (R Z2501 u110 110) u111 111),Z6852,(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩⟩,⟨⟨Z268,Z3611,Z268,Z268⟩,⟨Z1023,(R (R Z4861 u42 42) u106 106),Z1023,Z1023⟩,⟨(R Z1839 u52 52),Z5702,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z7149 u111 111),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u65 Z422 65),Z3823,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1196,(R (R (R Z5017 u42 42) u78 78) u106 106),Z1196,Z1196⟩,⟨(R u71 Z2010 71),Z5846,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2874,Z7547,Z2874,Z2874⟩⟩,⟨⟨Z585,Z4205,Z585,Z585⟩,⟨(R Z1391 u92 92),Z5310,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2247,(R (R Z6454 u28 28) u92 92),Z2247,Z2247⟩,⟨(R u121 Z3060 121),Z7777,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3428,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z864,(R (R Z4582 u42 42) u106 106),Z864,Z864⟩,⟨(R u65 Z1700 65),Z5505,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2542 121),Z6905,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3649,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1082,Z4886,Z1082,Z1082⟩,⟨(R u116 Z1858 116),(R (R Z5765 u42 42) u106 106),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R Z2767 u125 125),(R (R Z7248 u28 28) u92 92),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R Z487 u78 78),Z3861,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1223,(R Z5051 u78 78),Z1223,Z1223⟩,⟨Z2061,Z5974,Z2061,Z2061⟩,⟨(R u116 Z2916 116),Z7611,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u93 Z644 93),Z4311,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5358,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2275,(R (R Z6566 u28 28) u92 92),Z2275,Z2275⟩,(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨⟨Z87,Z3491,Z87,Z87⟩,⟨(R u84 Z901 84),Z4661,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1762 u106 106),(R (R Z5615 u42 42) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u116 Z2602 116),(R (R Z6997 u28 28) u92 92),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z334,Z3699,Z334,Z334⟩,⟨Z1121,(R Z4936 u78 78),Z1121,Z1121⟩,⟨(R u102 Z1902 102),(R (R Z5781 u42 42) u106 106),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2827,Z7300,Z2827,Z2827⟩⟩,⟨⟨Z523,Z3947,Z523,Z523⟩,⟨(R u121 Z1271 121),Z5221,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2102 57),Z6074,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2952 121),(R (R (R Z7694 u28 28) u92 92) u111 111),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4421,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u93 Z1580 93),Z5394,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),Z6716,(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3337,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z779,Z4510,Z779,Z779⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5453,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u46 Z2458 46),(R (R Z6819 u28 28) u92 92),(R u46 Z2458 46),(R u46 Z2458 46)⟩⟩,⟨⟨(R u84 Z187 84),Z3550,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z958,Z4806,Z958,Z958⟩,⟨Z1817,Z5679,Z1817,Z1817⟩,⟨(R u116 Z2697 116),(R (R Z7097 u28 28) u92 92),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 Z370 71),Z3782,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z4981 u42 42) u78 78) u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1977,Z5818,Z1977,Z1977⟩,⟨Z2856,(R Z7483 u111 111),Z2856,Z2856⟩⟩,⟨⟨Z561,(R Z4064 u78 78),Z561,Z561⟩,⟨Z1355,(R (R Z5275 u42 42) u106 106),Z1355,Z1355⟩,⟨Z2223,Z6334,Z2223,Z2223⟩,⟨(R u57 Z3032 57),(R (R Z7753 u28 28) u92 92),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3384,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z811,(R (R Z4570 u42 42) u106 106),Z811,Z811⟩,⟨Z1659,Z5480,Z1659,Z1659⟩,⟨(R Z2506 u110 110),(R Z6860 u111 111),(R Z2506 u110 110),(R Z2506 u110 110)⟩⟩,⟨⟨(R u102 Z286 102),Z3616,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1049 u29 29),(R (R Z4865 u42 42) u106 106),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1846,(R (R Z5753 u42 42) u106 106),Z1846,Z1846⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7164 u111 111),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z431 65),Z3827,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1203 u20 20),(R Z5021 u78 78),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2022 71),Z5855,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2878,(R (R Z7568 u28 28) u92 92),Z2878,Z2878⟩⟩,⟨⟨Z594,(R (R Z4215 u42 42) u106 106),Z594,Z594⟩,⟨(R u93 Z1476 93),(R (R Z5317 u42 42) u106 106),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2251,Z6502,Z2251,Z2251⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7791 u111 111),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3441,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z881,(R (R Z4587 u42 42) u106 106),Z881,Z881⟩,⟨Z1706,Z5592,Z1706,Z1706⟩,⟨(R u121 Z2550 121),Z6927,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z321 71),Z3661,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4898,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1862,(R (R Z5769 u42 42) u106 106),Z1862,Z1862⟩,⟨(R u126 Z2800 126),(R (R Z7252 u28 28) u92 92),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3866,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u84 Z1227 84),Z5196,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u102 Z2070 102),(R (R Z5990 u28 28) u92 92),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u116 Z2922 116),Z7622,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨Z657,(R (R Z4329 u42 42) u106 106),Z657,Z657⟩,⟨(R u126 Z1544 126),(R (R Z5374 u42 42) u106 106),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2286,Z6614,Z2286,Z2286⟩,(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3501,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z905 84),Z4679,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1773,Z5626,Z1773,Z1773⟩,⟨(R Z2634 u52 52),Z7017,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z338 7),Z3725,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1126,(R (R (R Z4942 u42 42) u78 78) u106 106),Z1126,Z1126⟩,⟨Z1914,(R (R Z5785 u42 42) u106 106),Z1914,Z1914⟩,⟨Z2832,(R (R Z7356 u28 28) u92 92),Z2832,Z2832⟩⟩,⟨⟨Z535,(R (R Z4009 u42 42) u106 106),Z535,Z535⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5244,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u121 Z2125 121),Z6126,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2957 121),Z7712,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4431 u42 42) u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1584,Z5409,Z1584,Z1584⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z6738 u28 28) u92 92),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3352,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z790,(R (R Z4555 u42 42) u106 106),Z790,Z790⟩,⟨Z1635,(R (R Z5467 u42 42) u106 106),Z1635,Z1635⟩,⟨(R u46 Z2465 46),(R (R Z6841 u28 28) u92 92),(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3568,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z4828 u42 42) u106 106),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1822,Z5686,Z1822,Z1822⟩,⟨(R u116 (R u84 Z2702 84) 116),(R (R Z7129 u28 28) u92 92),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u1 Z392 1),Z3787,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1171 71),(R Z4997 u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1987 7),Z5825,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2863,(R (R Z7523 u28 28) u92 92),Z2863,Z2863⟩⟩,⟨⟨(R Z571 u28 28),(R (R (R Z4081 u42 42) u78 78) u106 106),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R Z1364 u28 28),Z5289,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2235,Z6370,Z2235,Z2235⟩,⟨(R u121 Z3046 121),(R (R (R Z7760 u28 28) u92 92) u111 111),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3390,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z843 65),(R (R Z4574 u42 42) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1672 1),Z5486,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2515 57),Z6868,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z304 7),Z3632,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u93 Z1058 93),Z4869,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u116 Z1850 116),(R (R Z5757 u42 42) u106 106),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R Z2745 u61 61),Z7198,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z446,Z3832,Z446,Z446⟩,⟨Z1212,(R Z5032 u78 78),Z1212,Z1212⟩,⟨Z2047,Z5866,Z2047,Z2047⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z7589 u28 28) u92 92),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R Z598 u92 92),Z4266,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u93 Z1487 93),Z5326,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2261,Z6530,Z2261,Z2261⟩,⟨(R u116 Z3114 116),(R Z7800 u111 111),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3449,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z885 u20 20),Z4614,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1735 u38 38),Z5597,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2570,(R (R Z6949 u28 28) u92 92),Z2570,Z2570⟩⟩,⟨⟨(R u71 Z326 71),Z3668,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1105,(R Z4924 u78 78),Z1105,Z1105⟩,⟨Z1871,(R (R Z5773 u42 42) u106 106),Z1871,Z1871⟩,⟨(R u126 Z2809 126),Z7258,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z503,Z3881,Z503,Z503⟩,⟨(R u57 Z1239 57),Z5207,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2074,Z6006,Z2074,Z2074⟩,⟨(R u57 Z2939 57),(R (R Z7648 u28 28) u92 92),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u46 Z667 46),Z4334,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1560,(R (R Z5378 u42 42) u106 106),Z1560,Z1560⟩,⟨(R Z2291 u106 106),Z6638,(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3255⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3517,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z915,(R Z4734 u78 78),Z915,Z915⟩,⟨Z1789,Z5640,Z1789,Z1789⟩,⟨(R u116 Z2642 116),(R Z7050 u111 111),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 Z342 7),Z3743,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1132 7),(R Z4951 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u102 Z1954 102),Z5790,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2838,Z7370,Z2838,Z2838⟩⟩,⟨⟨Z543,Z4014,Z543,Z543⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5250,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2189,Z6190,Z2189,Z2189⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7735 u28 28) u92 92),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4473 u42 42) u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1589,Z5431,Z1589,Z1589⟩,⟨Z2402,Z6760,Z2402,Z2402⟩,Z3315⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3359,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z802,(R (R Z4562 u42 42) u106 106),Z802,Z802⟩,⟨Z1646,(R (R Z5471 u42 42) u106 106),Z1646,Z1646⟩,⟨Z2497,(R (R (R Z6845 u28 28) u92 92) u111 111),Z2497,Z2497⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3575,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z4847,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1829,Z5695,Z1829,Z1829⟩,⟨(R u116 (R u84 Z2707 84) 116),(R (R Z7133 u28 28) u92 92),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u1 Z402 1),Z3803,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1182,(R (R (R Z5013 u42 42) u78 78) u106 106),Z1182,Z1182⟩,⟨(R u7 Z1995 7),Z5836,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2868,(R (R (R Z7528 u28 28) u92 92) u111 111),Z2868,Z2868⟩⟩,⟨⟨Z577,(R Z4099 u78 78),Z577,Z577⟩,⟨Z1386,Z5299,Z1386,Z1386⟩,⟨Z2239,(R (R Z6410 u28 28) u92 92),Z2239,Z2239⟩,⟨(R u121 Z3056 121),Z7769,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3422,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z851 65),(R (R Z4578 u42 42) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1692 65),Z5491,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2524 57),(R (R Z6891 u28 28) u92 92),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u7 Z312 7),Z3642,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1072,Z4876,Z1072,Z1072⟩,⟨(R u116 Z1854 116),(R (R Z5761 u42 42) u106 106),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2758,Z7227,Z2758,Z2758⟩⟩,⟨⟨(R Z464 u42 42),Z3854,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u84 Z1219 84),(R Z5038 u78 78),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2054 u38 38),Z5871,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u116 Z2909 116),(R (R Z7593 u28 28) u92 92),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4276 u42 42) u106 106),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R u93 Z1497 93) u125 125),Z5349,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2267,(R (R Z6546 u28 28) u92 92),Z2267,Z2267⟩,(R u126 Z3203 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3471,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z892 84),Z4641,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u102 Z1744 102),(R (R Z5611 u42 42) u106 106),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6985,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z330 71),Z3691,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1114,(R Z4930 u78 78),Z1114,Z1114⟩,⟨Z1897,(R (R Z5777 u42 42) u106 106),Z1897,Z1897⟩,⟨(R u126 Z2816 126),Z7273,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z517,Z3886,Z517,Z517⟩,⟨(R u57 Z1251 57),Z5214,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 Z2095 57),Z6026,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2947 57),(R (R Z7689 u28 28) u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z707 7),Z4358,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1572,Z5384,Z1572,Z1572⟩,⟨(R u46 Z2297 46),(R Z6690 u111 111),(R u46 Z2297 46),(R u46 Z2297 46)⟩,(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨⟨Z163,Z3528,Z163,Z163⟩,⟨(R Z938 u20 20),(R Z4747 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1796,(R (R Z5664 u42 42) u106 106),Z1796,Z1796⟩,⟨(R u116 Z2647 116),(R Z7065 u111 111),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z362 71),Z3754,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1141 7),(R Z4957 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u102 Z1963 102),Z5796,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2846,(R (R Z7413 u28 28) u92 92),Z2846,Z2846⟩⟩,⟨⟨Z547,Z4038,Z547,Z547⟩,⟨Z1331,Z5257,Z1331,Z1331⟩,⟨Z2200,Z6214,Z2200,Z2200⟩,⟨Z3018,(R (R Z7743 u28 28) u92 92),Z3018,Z3018⟩⟩,⟨⟨Z759,Z4485,Z759,Z759⟩,⟨(R u93 Z1594 93),Z5439,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2413,(R (R Z6796 u28 28) u92 92),Z2413,Z2413⟩,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3328,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z774,Z4502,Z774,Z774⟩,⟨Z1606,Z5449,Z1606,Z1606⟩,⟨Z2454,Z6805,Z2454,Z2454⟩⟩,⟨⟨(R u84 Z181 84),Z3546,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z947 84),Z4784,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1814,(R (R Z5669 u42 42) u106 106),Z1814,Z1814⟩,⟨(R u116 Z2693 116),(R Z7079 u111 111),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 Z367 71),Z3776,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1149 7),(R Z4962 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R u102 Z1974 102) u110 110),Z5815,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2853,(R (R Z7448 u28 28) u92 92),Z2853,Z2853⟩⟩,⟨⟨Z555,(R Z4059 u78 78),Z555,Z555⟩,⟨(R Z1340 u92 92),(R (R Z5272 u42 42) u106 106),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2213,Z6306,Z2213,Z2213⟩,⟨(R u57 Z3029 57),(R (R Z7749 u28 28) u92 92),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3378,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z807 u78 78),(R (R Z4567 u42 42) u106 106),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1656,Z5476,Z1656,Z1656⟩,⟨(R (R Z2502 u110 110) u111 111),Z6856,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩⟩,⟨⟨(R Z269 u38 38),Z3613,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1027,(R (R Z4862 u42 42) u106 106),Z1027,Z1027⟩,⟨(R Z1842 u52 52),Z5704,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u116 Z2713 116),Z7154,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u65 Z424 65),Z3824,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1197,(R (R (R Z5018 u42 42) u78 78) u106 106),Z1197,Z1197⟩,⟨(R u71 Z2013 71),Z5847,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2875,Z7548,Z2875,Z2875⟩⟩,⟨⟨Z587,Z4206,Z587,Z587⟩,⟨(R Z1392 u92 92),Z5312,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2248,Z6478,Z2248,Z2248⟩,⟨Z3069,Z7778,Z3069,Z3069⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3430,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z869,(R (R Z4583 u42 42) u106 106),Z869,Z869⟩,⟨(R u65 Z1701 65),Z5508,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2544 121),Z6906,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z318 71),Z3651,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1088,Z4891,Z1088,Z1088⟩,⟨Z1859,(R (R Z5766 u42 42) u106 106),Z1859,Z1859⟩,⟨(R Z2769 u125 125),(R (R Z7249 u28 28) u92 92),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3862,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1224,(R Z5053 u78 78),Z1224,Z1224⟩,⟨Z2064,Z5978,Z2064,Z2064⟩,⟨(R u116 Z2917 116),Z7612,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R Z647 u78 78),Z4321,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5360,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2277,Z6570,Z2277,Z2277⟩,Z3211⟩⟩,⟨⟨⟨Z88,Z3495,Z88,Z88⟩,⟨(R u84 Z902 84),Z4665,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1765,(R (R Z5616 u42 42) u106 106),Z1765,Z1765⟩,⟨Z2611,(R (R (R Z6998 u28 28) u92 92) u111 111),Z2611,Z2611⟩⟩,⟨⟨(R u7 Z335 7),Z3703,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1123,(R Z4937 u78 78),Z1123,Z1123⟩,⟨(R u102 Z1903 102),(R (R Z5782 u42 42) u106 106),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2828,Z7302,Z2828,Z2828⟩⟩,⟨⟨Z525,Z3986,Z525,Z525⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5235,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2105 u42 42),Z6086,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u121 Z2953 121),(R (R Z7696 u28 28) u92 92),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4423,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u93 Z1581 93),Z5396,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R Z6721 u28 28) u92 92),(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3339,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z780,Z4511,Z780,Z780⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5464 u42 42) u106 106),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2459,(R (R Z6829 u28 28) u92 92),Z2459,Z2459⟩⟩,⟨⟨Z189,Z3563,Z189,Z189⟩,⟨Z969,Z4807,Z969,Z969⟩,⟨Z1818,Z5680,Z1818,Z1818⟩,⟨(R u116 Z2698 116),(R (R Z7108 u28 28) u92 92),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z386,Z3783,Z386,Z386⟩,⟨(R u71 Z1165 71),(R Z4987 u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1981 7),Z5820,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2859,(R (R Z7491 u28 28) u92 92),Z2859,Z2859⟩⟩,⟨⟨Z564,(R Z4071 u78 78),Z564,Z564⟩,⟨Z1358,(R (R Z5276 u42 42) u106 106),Z1358,Z1358⟩,⟨Z2224,Z6358,Z2224,Z2224⟩,⟨(R u57 Z3033 57),(R (R Z7755 u28 28) u92 92),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3385,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z814 1),(R (R Z4571 u42 42) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),Z5481,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,Z6862,Z2507,Z2507⟩⟩,⟨⟨(R u102 Z289 102),Z3617,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u93 Z1051 93),(R (R Z4866 u42 42) u106 106),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u116 Z1847 116),(R (R Z5754 u42 42) u106 106),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7167 u111 111),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z436,Z3828,Z436,Z436⟩,⟨(R Z1205 u20 20),(R Z5023 u78 78),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2024 u111 111),Z5860,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2888,(R (R Z7578 u28 28) u92 92),Z2888,Z2888⟩⟩,⟨⟨(R Z595 u92 92),(R (R Z4216 u42 42) u106 106),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u93 Z1481 93),Z5318,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2252,Z6506,Z2252,Z2252⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7793,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3443,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z882,Z4594,Z882,Z882⟩,⟨Z1712,Z5594,Z1712,Z1712⟩,⟨(R u121 Z2551 121),(R (R Z6936 u28 28) u92 92),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z322 71),Z3663,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4900,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u116 Z1863 116),(R (R Z5770 u42 42) u106 106),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u126 Z2803 126),(R (R Z7253 u28 28) u92 92),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3868,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1228,(R (R Z5198 u42 42) u106 106),Z1228,Z1228⟩,⟨(R u102 Z2071 102),Z5994,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u116 Z2923 116),Z7636,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z4330 u42 42) u106 106),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1553,(R (R Z5375 u42 42) u106 106),Z1553,Z1553⟩,⟨Z2287,Z6626,Z2287,Z2287⟩,(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3503,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z906 84),Z4683,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1782,Z5630,Z1782,Z1782⟩,⟨(R Z2635 u52 52),(R Z7031 u111 111),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z339 7),Z3727,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1127,(R Z4946 u78 78),Z1127,Z1127⟩,⟨Z1923,(R (R Z5786 u42 42) u106 106),Z1923,Z1923⟩,⟨Z2833,(R (R Z7358 u28 28) u92 92),Z2833,Z2833⟩⟩,⟨⟨Z538,(R (R Z4010 u42 42) u106 106),Z538,Z538⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5245,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u121 Z2126 121),(R (R Z6130 u28 28) u92 92),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2961 121),Z7713,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4432 u42 42) u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1585,Z5411,Z1585,Z1585⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6745 u111 111),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3353,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z791,(R (R Z4557 u42 42) u106 106),Z791,Z791⟩,⟨Z1640,(R (R Z5468 u42 42) u106 106),Z1640,Z1640⟩,⟨(R u46 Z2467 46),(R (R Z6842 u28 28) u92 92),(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3570,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z4834,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1823,Z5688,Z1823,Z1823⟩,⟨(R u116 Z2703 116),(R (R Z7130 u28 28) u92 92),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u1 Z396 1),Z3789,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1172 71),(R Z4998 u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1990 7),Z5826,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2864,(R (R Z7524 u28 28) u92 92),Z2864,Z2864⟩⟩,⟨⟨Z573,(R (R (R Z4082 u42 42) u78 78) u106 106),Z573,Z573⟩,⟨(R Z1365 u28 28),Z5290,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2236 u111 111),Z6374,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z3047 121),(R (R (R Z7763 u28 28) u92 92) u111 111),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3412,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z845 65),(R (R Z4575 u42 42) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1674 1),Z5487,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2518 57),Z6873,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z305 7),Z3633,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u93 Z1060 93),Z4870,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1851,(R (R Z5758 u42 42) u106 106),Z1851,Z1851⟩,⟨Z2752,Z7203,Z2752,Z2752⟩⟩,⟨⟨Z452,Z3833,Z452,Z452⟩,⟨(R u84 Z1213 84),(R Z5033 u78 78),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2049,Z5868,Z2049,Z2049⟩,⟨(R (R Z2903 u52 52) u64 64),(R (R Z7590 u28 28) u92 92),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨Z599,(R (R Z4273 u42 42) u106 106),Z599,Z599⟩,⟨(R u93 Z1490 93),Z5340,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2262,(R (R Z6534 u28 28) u92 92),Z2262,Z2262⟩,⟨(R Z3120 u92 92),Z7808,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3452,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z887 u20 20),Z4618,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5608 u42 42) u106 106),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z6961 u28 28) u92 92),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z327 71),Z3670,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1108,(R Z4925 u78 78),Z1108,Z1108⟩,⟨(R Z1893 u38 38),(R (R Z5774 u42 42) u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z7261,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨Z512,Z3882,Z512,Z512⟩,⟨(R u57 Z1244 57),Z5209,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2076,Z6010,Z2076,Z2076⟩,⟨(R u57 Z2941 57),(R (R Z7651 u28 28) u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u46 Z670 46),Z4335,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1562,(R (R Z5379 u42 42) u106 106),Z1562,Z1562⟩,⟨(R Z2292 u106 106),Z6650,(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3519,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z917,(R Z4736 u78 78),Z917,Z917⟩,⟨Z1790,Z5641,Z1790,Z1790⟩,⟨(R u116 Z2644 116),(R (R Z7058 u28 28) u92 92),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u7 Z343 7),Z3750,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1135 7),(R Z4953 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u102 Z1957 102),Z5793,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2839,Z7378,Z2839,Z2839⟩⟩,⟨⟨Z544,Z4018,Z544,Z544⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5252,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2194,(R (R Z6194 u28 28) u92 92),Z2194,Z2194⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7737 u28 28) u92 92),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4474 u42 42) u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u93 Z1590 93),(R (R Z5433 u42 42) u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2404,Z6764,Z2404,Z2404⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3372,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z803,(R (R Z4563 u42 42) u106 106),Z803,Z803⟩,⟨Z1652,(R (R Z5472 u42 42) u106 106),Z1652,Z1652⟩,⟨Z2498,(R (R Z6847 u28 28) u92 92),Z2498,Z2498⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3579,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z4848,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1831,Z5698,Z1831,Z1831⟩,⟨(R u116 (R u84 Z2708 84) 116),(R (R (R Z7134 u28 28) u92 92) u111 111),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u65 Z415 65),Z3805,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1184,(R (R (R Z5014 u42 42) u78 78) u106 106),Z1184,Z1184⟩,⟨(R u7 Z1996 7),Z5837,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2869,(R (R Z7530 u28 28) u92 92),Z2869,Z2869⟩⟩,⟨⟨Z579,(R Z4107 u78 78),Z579,Z579⟩,⟨(R Z1388 u92 92),Z5301,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2240 u111 111),Z6418,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 Z3057 121),Z7772,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3424,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z853 65),(R (R Z4579 u42 42) u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1694 65),Z5493,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2535 121),Z6894,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z314 7),Z3644,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1076,Z4877,Z1076,Z1076⟩,⟨Z1855,(R (R Z5762 u42 42) u106 106),Z1855,Z1855⟩,⟨Z2761,(R (R Z7228 u28 28) u92 92),Z2761,Z2761⟩⟩,⟨⟨(R Z465 u42 42),Z3858,(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R u84 Z1220 84),(R Z5044 u78 78),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2055,Z5872,Z2055,Z2055⟩,⟨(R u116 Z2910 116),(R (R (R Z7594 u28 28) u92 92) u111 111),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u93 Z637 93),Z4280,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R (R u93 Z1498 93) u125 125),Z5350,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R Z2268 u42 42),(R (R Z6550 u28 28) u92 92),(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R u126 Z3204 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3472,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z894 84),Z4649,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u102 Z1750 102),(R (R Z5612 u42 42) u106 106),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u116 Z2589 116),(R (R Z6993 u28 28) u92 92),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u71 Z331 71),Z3692,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1116,(R Z4932 u78 78),Z1116,Z1116⟩,⟨(R u102 Z1898 102),(R (R Z5778 u42 42) u106 106),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7274,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨Z518,Z3895,Z518,Z518⟩,⟨(R u121 Z1265 121),Z5215,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2097 57),Z6046,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7690 u28 28) u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z710 7),Z4359,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1574 u29 29),Z5387,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u46 Z2300 46),Z6698,(R u46 Z2300 46),(R u46 Z2300 46)⟩,(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3530,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z940 u20 20),(R Z4748 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1799,(R (R Z5665 u42 42) u106 106),Z1799,Z1799⟩,⟨(R u116 Z2649 116),(R (R Z7072 u28 28) u92 92),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z363 71),Z3756,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1143 7),(R Z4958 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u102 Z1966 102),Z5799,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2848,Z7419,Z2848,Z2848⟩⟩,⟨⟨Z548,Z4039,Z548,Z548⟩,⟨(R Z1336 u92 92),(R (R Z5268 u42 42) u106 106),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2204,Z6218,Z2204,Z2204⟩,⟨(R u57 Z3019 57),(R (R Z7744 u28 28) u92 92),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z764,Z4490,Z764,Z764⟩,⟨(R u93 Z1595 93),Z5441,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2418,Z6798,Z2418,Z2418⟩,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3333,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z775,Z4503,Z775,Z775⟩,⟨Z1614,Z5450,Z1614,Z1614⟩,⟨(R u46 Z2455 46),(R (R Z6808 u28 28) u92 92),(R u46 Z2455 46),(R u46 Z2455 46)⟩⟩,⟨⟨(R u84 Z184 84),Z3547,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z948 84),(R (R Z4789 u42 42) u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1815,(R (R Z5670 u42 42) u106 106),Z1815,Z1815⟩,⟨(R u116 Z2695 116),(R (R Z7085 u28 28) u92 92),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u71 Z368 71),Z3778,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1158 71),(R Z4963 u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R u102 Z1975 102) u110 110),Z5816,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2854,(R (R Z7449 u28 28) u92 92),Z2854,Z2854⟩⟩,⟨⟨Z557,(R Z4060 u78 78),Z557,Z557⟩,⟨Z1341,(R (R Z5273 u42 42) u106 106),Z1341,Z1341⟩,⟨Z2217,(R (R Z6310 u28 28) u92 92),Z2217,Z2217⟩,⟨(R u57 Z3030 57),(R (R Z7750 u28 28) u92 92),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3380,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z808 u78 78),(R (R Z4568 u42 42) u106 106),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R Z1657 u92 92),Z5478,(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R (R Z2503 u110 110) u111 111),Z6858,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩⟩,⟨⟨(R Z270 u38 38),Z3614,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1044 u29 29),(R (R Z4863 u42 42) u106 106),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z1843 u52 52),Z5706,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2719,(R Z7155 u111 111),Z2719,Z2719⟩⟩,⟨⟨(R u65 Z427 65),Z3825,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1198,(R (R (R Z5019 u42 42) u78 78) u106 106),Z1198,Z1198⟩,⟨(R u71 Z2016 71),Z5851,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2876,Z7551,Z2876,Z2876⟩⟩,⟨⟨Z590,(R (R Z4213 u42 42) u106 106),Z590,Z590⟩,⟨Z1393,Z5314,Z1393,Z1393⟩,⟨Z2249,(R (R Z6494 u28 28) u92 92),Z2249,Z2249⟩,⟨Z3071,(R Z7779 u111 111),Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3433,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z871,(R (R Z4585 u42 42) u106 106),Z871,Z871⟩,⟨(R u65 Z1703 65),(R (R Z5588 u42 42) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),(R (R Z6907 u28 28) u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z319 71),Z3656,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1097 u30 30),Z4894,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u116 Z1860 116),(R (R Z5767 u42 42) u106 106),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2770 u125 125),(R (R Z7250 u28 28) u92 92),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R (R Z489 u78 78) u106 106),Z3863,(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,⟨(R u84 Z1225 84),(R Z5055 u78 78),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u102 Z2067 102),Z5982,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2920,Z7613,Z2920,Z2920⟩⟩,⟨⟨Z653,Z4322,Z653,Z653⟩,⟨(R u126 Z1539 126),Z5362,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2278,Z6602,Z2278,Z2278⟩,Z3231⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3498,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z903 84),Z4666,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1768,Z5617,Z1768,Z1768⟩,⟨Z2613,(R (R Z7000 u28 28) u92 92),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z336 7),Z3706,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1124,(R Z4939 u78 78),Z1124,Z1124⟩,⟨(R u102 Z1905 102),(R (R Z5783 u42 42) u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2830,(R (R Z7322 u28 28) u92 92),Z2830,Z2830⟩⟩,⟨⟨Z526,Z3990,Z526,Z526⟩,⟨(R u121 Z1276 121),(R (R Z5237 u42 42) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2121 121),Z6114,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2955 121),Z7698,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4429 u42 42) u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u93 Z1582 93),Z5398,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),Z6732,(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3341,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z782,(R (R Z4553 u42 42) u106 106),Z782,Z782⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5465 u42 42) u106 106),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2461,(R (R Z6839 u28 28) u92 92),Z2461,Z2461⟩⟩,⟨⟨Z194,Z3564,Z194,Z194⟩,⟨(R u84 Z997 84),Z4809,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1819,Z5682,Z1819,Z1819⟩,⟨(R u116 (R u84 Z2699 84) 116),(R (R Z7118 u28 28) u92 92),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨Z387,Z3784,Z387,Z387⟩,⟨(R u71 Z1167 71),(R (R (R Z4992 u42 42) u78 78) u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1984 7),Z5821,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2860,Z7500,Z2860,Z2860⟩⟩,⟨⟨(R Z569 u28 28),(R Z4073 u78 78),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1361,Z5286,Z1361,Z1361⟩,⟨Z2225,(R (R Z6362 u28 28) u92 92),Z2225,Z2225⟩,⟨(R u57 Z3034 57),(R (R Z7758 u28 28) u92 92),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3386,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z817 1),(R (R Z4572 u42 42) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1666 1),Z5482,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2509 57),Z6864,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u102 Z292 102),Z3619,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u93 Z1054 93),(R (R Z4867 u42 42) u106 106),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1848,(R (R Z5755 u42 42) u106 106),Z1848,Z1848⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z7178 u28 28) u92 92),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z440,Z3829,Z440,Z440⟩,⟨(R Z1207 u20 20),(R Z5030 u78 78),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2030,Z5864,Z2030,Z2030⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7581,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z596 u92 92),Z4231,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u93 Z1484 93),Z5321,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2259,Z6514,Z2259,Z2259⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7798,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3445,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z883,Z4602,Z883,Z883⟩,⟨Z1715,Z5595,Z1715,Z1715⟩,⟨Z2556,Z6939,Z2556,Z2556⟩⟩,⟨⟨(R u71 Z324 71),Z3665,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4921 u78 78),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u116 Z1864 116),(R (R Z5771 u42 42) u106 106),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R (R (R Z7254 u28 28) u92 92) u111 111),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨Z493,Z3875,Z493,Z493⟩,⟨Z1232,Z5200,Z1232,Z1232⟩,⟨(R u102 Z2072 102),Z5998,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2924,(R (R Z7644 u28 28) u92 92),Z2924,Z2924⟩⟩,⟨⟨Z663,(R (R Z4331 u42 42) u106 106),Z663,Z663⟩,⟨Z1558,(R (R Z5376 u42 42) u106 106),Z1558,Z1558⟩,⟨(R Z2289 u106 106),Z6630,(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3242⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3505,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z908,Z4691,Z908,Z908⟩,⟨Z1787,Z5634,Z1787,Z1787⟩,⟨(R Z2637 u52 52),(R (R Z7043 u28 28) u92 92),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z340 7),Z3729,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1128,(R Z4947 u78 78),Z1128,Z1128⟩,⟨(R u102 Z1951 102),(R (R Z5787 u42 42) u106 106),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2836,(R (R (R Z7359 u28 28) u92 92) u111 111),Z2836,Z2836⟩⟩,⟨⟨Z540,(R (R Z4011 u42 42) u106 106),Z540,Z540⟩,⟨Z1288,Z5246,Z1288,Z1288⟩,⟨(R u121 Z2128 121),Z6154,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2962 121),Z7729,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z736 71),Z4434,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1586,Z5415,Z1586,Z1586⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z6754 u28 28) u92 92),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3355,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z794,(R (R Z4560 u42 42) u106 106),Z794,Z794⟩,⟨Z1641,(R (R Z5469 u42 42) u106 106),Z1641,Z1641⟩,⟨(R u46 Z2469 46),(R (R Z6843 u28 28) u92 92),(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3572,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z4836,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1825,Z5693,Z1825,Z1825⟩,⟨(R u116 Z2704 116),(R (R Z7131 u28 28) u92 92),(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u1 Z398 1),Z3792,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1174 71),(R Z4999 u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1992 7),Z5827,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2865,(R (R Z7526 u28 28) u92 92),Z2865,Z2865⟩⟩,⟨⟨Z574,(R (R (R Z4083 u42 42) u78 78) u106 106),Z574,Z574⟩,⟨Z1379,Z5293,Z1379,Z1379⟩,⟨(R Z2237 u111 111),Z6378,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 Z3048 121),(R (R Z7765 u28 28) u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3415,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z847 65),(R (R Z4576 u42 42) u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1675 1),Z5488,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2521 57),Z6874,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z306 7),Z3635,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u93 Z1064 93),Z4872,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u116 Z1852 116),(R (R Z5759 u42 42) u106 106),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2755,Z7204,Z2755,Z2755⟩⟩,⟨⟨Z457,Z3835,Z457,Z457⟩,⟨(R u84 Z1215 84),(R Z5034 u78 78),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2052 u38 38),Z5869,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z7591 u28 28) u92 92),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4274 u42 42) u106 106),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R u93 Z1495 93) u125 125),(R (R Z5342 u42 42) u106 106),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R Z2264 u42 42),(R (R Z6538 u28 28) u92 92),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u126 Z3200 126),(R Z7820 u111 111),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3469,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z888 u20 20),Z4625,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R Z1738 u38 38) u42 42),(R (R Z5609 u42 42) u106 106),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6965,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z328 71),Z3689,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1110,(R (R (R Z4927 u42 42) u78 78) u106 106),Z1110,Z1110⟩,⟨(R Z1894 u38 38),(R (R Z5775 u42 42) u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u126 Z2813 126),(R Z7262 u111 111),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z514,Z3883,Z514,Z514⟩,⟨(R u57 Z1245 57),Z5210,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2081,Z6014,Z2081,Z2081⟩,⟨(R u57 Z2945 57),Z7667,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z673 u30 30),Z4343,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1563,(R (R Z5380 u42 42) u106 106),Z1563,Z1563⟩,⟨(R Z2294 u106 106),Z6658,(R Z2294 u106 106),(R Z2294 u106 106)⟩,(R Z3259 u125 125)⟩⟩,⟨⟨⟨Z141,Z3521,Z141,Z141⟩,⟨Z932,(R (R (R Z4741 u42 42) u78 78) u106 106),Z932,Z932⟩,⟨Z1791,Z5642,Z1791,Z1791⟩,⟨(R u116 Z2645 116),Z7061,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 Z344 7),Z3752,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1137 7),(R Z4954 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u102 Z1960 102),Z5794,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2840,Z7379,Z2840,Z2840⟩⟩,⟨⟨Z545,Z4022,Z545,Z545⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5253,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2196,Z6202,Z2196,Z2196⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7740 u28 28) u92 92),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4476 u42 42) u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u93 Z1591 93),Z5435,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2407,(R (R Z6769 u28 28) u92 92),Z2407,Z2407⟩,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3373,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z804,(R (R Z4564 u42 42) u106 106),Z804,Z804⟩,⟨(R Z1653 u92 92),Z5473,(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨Z2499,Z6848,Z2499,Z2499⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3606,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z4859 u42 42) u106 106),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1833,Z5699,Z1833,Z1833⟩,⟨(R u116 (R u84 Z2710 84) 116),(R (R Z7136 u28 28) u92 92),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u65 Z418 65),Z3806,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1186,(R (R (R Z5015 u42 42) u78 78) u106 106),Z1186,Z1186⟩,⟨(R u7 Z1997 7),Z5842,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2872,Z7535,Z2872,Z2872⟩⟩,⟨⟨Z581,(R Z4111 u78 78),Z581,Z581⟩,⟨(R Z1389 u92 92),Z5305,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2241 u111 111),Z6422,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 Z3058 121),Z7775,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3425,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z856 65),(R (R Z4580 u42 42) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1695 65),Z5498,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2538 121),(R Z6898 u111 111),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3645,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1077,Z4883,Z1077,Z1077⟩,⟨(R u116 Z1856 116),(R (R Z5763 u42 42) u106 106),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2764,(R (R Z7238 u28 28) u92 92),Z2764,Z2764⟩⟩,⟨⟨Z469,Z3859,Z469,Z469⟩,⟨(R u84 Z1221 84),(R Z5047 u78 78),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u102 Z2058 102),Z5954,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u116 Z2911 116),(R (R Z7596 u28 28) u92 92),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z638,Z4291,Z638,Z638⟩,⟨(R (R u93 Z1499 93) u125 125),Z5351,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2273,(R (R Z6554 u28 28) u92 92),Z2273,Z2273⟩,(R u126 Z3206 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3475,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z895,Z4654,Z895,Z895⟩,⟨(R u102 Z1751 102),(R (R Z5613 u42 42) u106 106),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u116 Z2590 116),(R (R Z6994 u28 28) u92 92),(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u71 Z332 71),Z3694,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1118,(R Z4933 u78 78),Z1118,Z1118⟩,⟨(R u102 Z1899 102),(R (R Z5779 u42 42) u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2825,(R Z7275 u111 111),Z2825,Z2825⟩⟩,⟨⟨Z519,Z3915,Z519,Z519⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5216,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u57 Z2099 57),(R (R Z6062 u28 28) u92 92),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2949 121),(R (R Z7692 u28 28) u92 92),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z713 7),Z4362,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1577 u29 29),Z5389,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2310,Z6713,Z2310,Z2310⟩,(R u126 Z3291 126)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3531,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z942 u20 20),(R (R Z4774 u42 42) u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1805,(R (R Z5666 u42 42) u106 106),Z1805,Z1805⟩,⟨Z2651,Z7074,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z364 71),Z3757,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1145 7),(R Z4959 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u102 Z1969 102),Z5800,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2849,(R (R Z7434 u28 28) u92 92),Z2849,Z2849⟩⟩,⟨⟨Z550,Z4042,Z550,Z550⟩,⟨(R Z1337 u92 92),(R (R Z5269 u42 42) u106 106),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2207,(R (R Z6254 u28 28) u92 92),Z2207,Z2207⟩,⟨(R u57 Z3020 57),(R (R (R Z7745 u28 28) u92 92) u111 111),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z770,Z4494,Z770,Z770⟩,⟨Z1597,(R (R Z5444 u42 42) u106 106),Z1597,Z1597⟩,⟨Z2420,Z6799,Z2420,Z2420⟩,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3335,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z777,Z4509,Z777,Z777⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5452,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u46 Z2456 46),Z6817,(R u46 Z2456 46),(R u46 Z2456 46)⟩⟩,⟨⟨(R u84 Z186 84),Z3548,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z952 84),(R (R Z4803 u42 42) u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1816,(R (R Z5671 u42 42) u106 106),Z1816,Z1816⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7092 u111 111),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 Z369 71),Z3780,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1161 71),(R Z4965 u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R u102 Z1976 102) u110 110),Z5817,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨Z2855,(R (R Z7452 u28 28) u92 92),Z2855,Z2855⟩⟩,⟨⟨Z559,(R Z4063 u78 78),Z559,Z559⟩,⟨Z1352,(R (R Z5274 u42 42) u106 106),Z1352,Z1352⟩,⟨Z2219,Z6318,Z2219,Z2219⟩,⟨(R u57 Z3031 57),(R (R (R Z7751 u28 28) u92 92) u111 111),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3382,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z810 u78 78),(R (R Z4569 u42 42) u106 106),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R Z1658 u92 92),Z5479,(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R (R Z2504 u110 110) u111 111),Z6859,(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩⟩,⟨⟨(R Z271 u38 38),Z3615,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1046,(R (R Z4864 u42 42) u106 106),Z1046,Z1046⟩,⟨Z1845,Z5707,Z1845,Z1845⟩,⟨Z2735,(R Z7160 u111 111),Z2735,Z2735⟩⟩,⟨⟨(R u65 Z428 65),Z3826,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1202,(R (R (R Z5020 u42 42) u78 78) u106 106),Z1202,Z1202⟩,⟨(R u71 Z2019 71),Z5852,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2877,Z7557,Z2877,Z2877⟩⟩,⟨⟨(R Z593 u92 92),(R (R Z4214 u42 42) u106 106),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u93 Z1475 93),Z5315,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2250,Z6498,Z2250,Z2250⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7781,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3437,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z873,(R (R Z4586 u42 42) u106 106),Z873,Z873⟩,⟨(R u65 Z1704 65),Z5590,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),Z6925,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z320 71),Z3658,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4897,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u116 Z1861 116),(R (R Z5768 u42 42) u106 106),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R Z2771 u125 125),(R (R Z7251 u28 28) u92 92),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z490 u106 106),Z3864,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u84 Z1226 84),Z5193,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u102 Z2068 102),Z5986,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u116 Z2921 116),Z7617,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z654,Z4323,Z654,Z654⟩,⟨(R u126 Z1541 126),(R (R Z5373 u42 42) u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2285,Z6610,Z2285,Z2285⟩,(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3500,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z904 84),Z4670,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1771,Z5623,Z1771,Z1771⟩,⟨Z2632,Z7002,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z337 7),Z3716,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1125,(R Z4940 u78 78),Z1125,Z1125⟩,⟨Z1911,(R (R Z5784 u42 42) u106 106),Z1911,Z1911⟩,⟨Z2831,(R (R Z7355 u28 28) u92 92),Z2831,Z2831⟩⟩,⟨⟨Z529,Z4003,Z529,Z529⟩,⟨(R u121 Z1277 121),Z5243,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2123 121),Z6118,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2956 121),Z7705,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4430 u42 42) u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u93 Z1583 93),Z5400,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2347 u111 111) u125 125),Z6733,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3351,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z783,(R (R Z4554 u42 42) u106 106),Z783,Z783⟩,⟨Z1634,(R (R Z5466 u42 42) u106 106),Z1634,Z1634⟩,⟨Z2463,(R (R Z6840 u28 28) u92 92),Z2463,Z2463⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3566,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z999 84),Z4812,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1820,Z5685,Z1820,Z1820⟩,⟨(R u116 (R u84 Z2701 84) 116),(R (R Z7128 u28 28) u92 92),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u1 Z389 1),Z3786,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1169 71),(R Z4994 u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1986 7),Z5823,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2862,Z7515,Z2862,Z2862⟩⟩,⟨⟨(R Z570 u28 28),(R Z4075 u78 78),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1363 u28 28),Z5287,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2230,Z6366,Z2230,Z2230⟩,⟨(R u121 Z3045 121),(R (R Z7759 u28 28) u92 92),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3388,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z823 1),(R (R Z4573 u42 42) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1668 1),Z5485,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2512 57),Z6865,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R Z294 u78 78),Z3620,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1056,Z4868,Z1056,Z1056⟩,⟨Z1849,(R (R Z5756 u42 42) u106 106),Z1849,Z1849⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7192 u28 28) u92 92),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z443,Z3830,Z443,Z443⟩,⟨(R u84 Z1209 84),(R Z5031 u78 78),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2036,Z5865,Z2036,Z2036⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z7588 u28 28) u92 92),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z597 u92 92),Z4239,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u93 Z1485 93),Z5324,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2260,Z6518,Z2260,Z2260⟩,⟨(R u116 Z3105 116),Z7799,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3446,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z884,Z4610,Z884,Z884⟩,⟨(R (R Z1734 u38 38) u42 42),Z5596,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2560,Z6941,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z325 71),Z3666,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1103,(R Z4922 u78 78),Z1103,Z1103⟩,⟨Z1866,(R (R Z5772 u42 42) u106 106),Z1866,Z1866⟩,⟨(R u126 Z2807 126),(R (R Z7256 u28 28) u92 92),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z497,Z3880,Z497,Z497⟩,⟨Z1235,Z5203,Z1235,Z1235⟩,⟨Z2073,Z6002,Z2073,Z2073⟩,⟨Z2928,(R (R Z7645 u28 28) u92 92),Z2928,Z2928⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z4332 u42 42) u106 106),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1559,(R (R Z5377 u42 42) u106 106),Z1559,Z1559⟩,⟨(R Z2290 u106 106),Z6634,(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3246⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3506,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z909,Z4711,Z909,Z909⟩,⟨Z1788,Z5639,Z1788,Z1788⟩,⟨(R u116 Z2640 116),Z7045,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 Z341 7),Z3732,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1129,(R Z4949 u78 78),Z1129,Z1129⟩,⟨(R u102 Z1953 102),(R (R Z5788 u42 42) u106 106),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2837,(R (R Z7361 u28 28) u92 92),Z2837,Z2837⟩⟩,⟨⟨Z541,(R (R Z4012 u42 42) u106 106),Z541,Z541⟩,⟨Z1296,(R (R Z5248 u42 42) u106 106),Z1296,Z1296⟩,⟨(R Z2131 u106 106),Z6178,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2963 121),(R (R Z7734 u28 28) u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z739 71),Z4443,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1588,Z5416,Z1588,Z1588⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z6757,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3357,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z801,(R (R Z4561 u42 42) u106 106),Z801,Z801⟩,⟨Z1642,(R (R Z5470 u42 42) u106 106),Z1642,Z1642⟩,⟨Z2472,(R (R Z6844 u28 28) u92 92),Z2472,Z2472⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3574,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1008 84),(R (R Z4839 u42 42) u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1827,Z5694,Z1827,Z1827⟩,⟨(R u116 (R u84 Z2705 84) 116),(R (R Z7132 u28 28) u92 92),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u1 Z401 1),Z3801,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u71 Z1175 71),(R (R (R Z5012 u42 42) u78 78) u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1993 7),Z5833,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2866,(R (R Z7527 u28 28) u92 92),Z2866,Z2866⟩⟩,⟨⟨Z576,(R (R (R Z4084 u42 42) u78 78) u106 106),Z576,Z576⟩,⟨Z1384,Z5294,Z1384,Z1384⟩,⟨(R Z2238 u111 111),Z6386,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 Z3055 121),(R (R (R Z7767 u28 28) u92 92) u111 111),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩⟩,⟨⟨⟨Z35,Z3417,Z35,Z35⟩,⟨(R u65 Z849 65),(R (R Z4577 u42 42) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),Z5489,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2522 57),Z6880,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 Z308 7),Z3641,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u93 Z1067 93),Z4875,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1853,(R (R Z5760 u42 42) u106 106),Z1853,Z1853⟩,⟨Z2757,(R (R Z7217 u28 28) u92 92),Z2757,Z2757⟩⟩,⟨⟨(R Z462 u42 42),Z3837,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1217,(R Z5037 u78 78),Z1217,Z1217⟩,⟨(R Z2053 u38 38),Z5870,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u116 Z2905 116),(R (R Z7592 u28 28) u92 92),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z621,(R (R Z4275 u42 42) u106 106),Z621,Z621⟩,⟨(R (R u93 Z1496 93) u125 125),Z5347,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R Z2265 u42 42),(R (R Z6542 u28 28) u92 92),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u126 Z3201 126),Z7823,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3470,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z891 84),Z4627,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u102 Z1739 102),(R (R Z5610 u42 42) u106 106),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z6982 u28 28) u92 92),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u71 Z329 71),Z3690,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1112,(R Z4929 u78 78),Z1112,Z1112⟩,⟨(R Z1895 u38 38),(R (R Z5776 u42 42) u106 106),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z7268,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨Z515,Z3884,Z515,Z515⟩,⟨(R u57 Z1250 57),(R (R Z5212 u42 42) u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2083,(R Z6018 u111 111),Z2083,Z2083⟩,⟨(R u57 Z2946 57),Z7668,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z705,Z4347,Z705,Z705⟩,⟨Z1571,(R (R Z5381 u42 42) u106 106),Z1571,Z1571⟩,⟨Z2295,Z6674,Z2295,Z2295⟩,(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3524,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z935,(R Z4743 u78 78),Z935,Z935⟩,⟨Z1793,(R (R Z5663 u42 42) u106 106),Z1793,Z1793⟩,⟨(R u116 Z2646 116),Z7063,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z361 71),Z3753,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z4956 u42 42) u78 78) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u102 Z1962 102),Z5795,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2843,(R Z7392 u111 111),Z2843,Z2843⟩⟩,⟨⟨Z546,Z4030,Z546,Z546⟩,⟨Z1322,Z5254,Z1322,Z1322⟩,⟨Z2198,Z6206,Z2198,Z2198⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7741 u28 28) u92 92),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z758,Z4477,Z758,Z758⟩,⟨(R u93 Z1592 93),Z5437,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2411,(R (R Z6783 u28 28) u92 92),Z2411,Z2411⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3375,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z805 u78 78),(R (R Z4565 u42 42) u106 106),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R Z1654 u92 92),Z5474,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2500,Z6849,Z2500,Z2500⟩⟩,⟨⟨Z247,Z3609,Z247,Z247⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z4860 u42 42) u106 106),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1836,Z5701,Z1836,Z1836⟩,⟨(R u116 (R u84 Z2711 84) 116),Z7147,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u65 Z421 65),Z3818,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1191,(R (R (R Z5016 u42 42) u78 78) u106 106),Z1191,Z1191⟩,⟨(R u71 Z2007 71),Z5844,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2873,Z7545,Z2873,Z2873⟩⟩,⟨⟨Z583,(R Z4114 u78 78),Z583,Z583⟩,⟨(R Z1390 u92 92),Z5309,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2242,Z6434,Z2242,Z2242⟩,⟨(R u121 Z3059 121),Z7776,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3427,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z859,(R (R Z4581 u42 42) u106 106),Z859,Z859⟩,⟨(R u65 Z1698 65),Z5502,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2541 121),Z6903,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z316 7),Z3647,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1079,Z4885,Z1079,Z1079⟩,⟨Z1857,(R (R Z5764 u42 42) u106 106),Z1857,Z1857⟩,⟨(R Z2766 u125 125),Z7241,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z480,Z3860,Z480,Z480⟩,⟨Z1222,(R Z5048 u78 78),Z1222,Z1222⟩,⟨(R u102 Z2059 102),Z5962,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2914,Z7601,Z2914,Z2914⟩⟩,⟨⟨(R u93 Z641 93),Z4306,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5353 u42 42) u106 106),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2274,(R (R (R Z6558 u28 28) u92 92) u111 111),Z2274,Z2274⟩,(R u126 Z3208 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3489,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z897,Z4659,Z897,Z897⟩,⟨(R u102 Z1757 102),(R (R Z5614 u42 42) u106 106),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u116 Z2598 116),(R (R Z6996 u28 28) u92 92),(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u71 Z333 71),Z3696,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1119,(R Z4934 u78 78),Z1119,Z1119⟩,⟨(R u102 Z1900 102),(R (R Z5780 u42 42) u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2826,Z7283,Z2826,Z2826⟩⟩,⟨⟨Z522,Z3939,Z522,Z522⟩,⟨(R u121 Z1270 121),Z5218,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2100 57),Z6070,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2951 121),(R (R Z7693 u28 28) u92 92),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z714 7),Z4367,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1579 u29 29),Z5391,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2339,Z6715,Z2339,Z2339⟩,(R u126 Z3292 126)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3534,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z943,Z4777,Z943,Z943⟩,⟨Z1808,(R (R Z5667 u42 42) u106 106),Z1808,Z1808⟩,⟨Z2656,Z7075,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z365 71),Z3763,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1146 7),(R Z4960 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R u102 Z1971 102) u110 110),Z5810,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2850,(R (R Z7445 u28 28) u92 92),Z2850,Z2850⟩⟩,⟨⟨Z551,Z4046,Z551,Z551⟩,⟨(R Z1338 u92 92),(R (R Z5270 u42 42) u106 106),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2210,Z6266,Z2210,Z2210⟩,⟨(R u57 Z3021 57),(R (R Z7747 u28 28) u92 92),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z771,Z4498,Z771,Z771⟩,⟨Z1598,Z5446,Z1598,Z1598⟩,⟨Z2423,Z6801,Z2423,Z2423⟩,Z3326⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38937 ok38937)
