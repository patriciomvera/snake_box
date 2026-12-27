import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s34646 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490133) (lf 90117) (lf 90117)) (node (lf 2886000675) (lf 1144000077460652056) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385788735498) (lf 15436611686) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132506789404901) (lf 8191237155624174780436) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 684626317392527492) (lf 3408255) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1342097980609806346) (lf 105565331357750) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 981901281160872082) (lf 16643981398) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 140203773485231) (lf 936859785516154954) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1812111379) (lf 12214255623) (lf 1812111379) (lf 1812111379)) (node (lf 417827) (lf 1080990364876013670) (lf 417827) (lf 417827)) (node (lf 999920078253867210) (lf 8855446081551400173658) (lf 999920078253867210) (lf 999920078253867210)) (lf 17114783927)) (node (node (lf 14564139161) (lf 128649974611979) (lf 14564139161) (lf 14564139161)) (node (lf 106115691372719) (lf 131952938975318) (lf 106115691372719) (lf 106115691372719)) (node (lf 15504023779) (lf 7231790286609372577804) (lf 15504023779) (lf 15504023779)) (lf 3277079))) (node (node (node (lf 1138823) (lf 3408225) (lf 1138823) (lf 1138823)) (node (lf 125905692565667) (lf 12886147096) (lf 125905692565667) (lf 125905692565667)) (node (lf 1695823) (lf 136352327729238) (lf 1695823) (lf 1695823)) (node (lf 1630363545429098538) (lf 936849887629803542) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 6346382602072256233604) (lf 83571944112152) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062946280693907596) (lf 123158188490848) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9003002017000365523092) (lf 128658162139236) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192107241) (lf 7969930299621600002122) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5704425477) (lf 1572999) (lf 5704425477) (lf 5704425477)) (node (lf 101717107957927) (lf 1080963977670688822) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825498701911) (lf 1103463281693196296) (lf 69825498701911) (lf 69825498701911)) (lf 1941725)) (node (node (lf 121506572230797) (lf 119855827861590) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953526449) (lf 1035953270164340836) (lf 12953526449) (lf 12953526449)) (node (lf 128108474425509) (lf 7453178237092054122508) (lf 128108474425509) (lf 128108474425509)) (lf 3260711))) (node (node (node (lf 1409392645) (lf 3391851) (lf 1409392645) (lf 1409392645)) (node (lf 12282355879) (lf 139648178307096) (lf 12282355879) (lf 12282355879)) (node (lf 14966972619) (lf 1053968769527660646) (lf 14966972619) (lf 14966972619)) (node (lf 16175177963) (lf 828753601907441700) (lf 16175177963) (lf 16175177963))) (node (node (lf 1302673) (lf 116558702215179) (lf 1302673) (lf 1302673)) (node (lf 12819243183) (lf 16644276344) (lf 12819243183) (lf 12819243183)) (node (lf 66526426882133) (lf 981901273039814740) (lf 66526426882133) (lf 66526426882133)) (lf 811059)) (node (node (lf 84023517438318590189256710) (lf 622599) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653869361651925142) (lf 14228488276) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1144037465621479630) (lf 134704671424600) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3162371)) (node (node (lf 1826975) (lf 1117012563415990362) (lf 1826975) (lf 1826975)) (node (lf 15235375299) (lf 12214435894) (lf 15235375299) (lf 15235375299)) (node (lf 56631493189671) (lf 909828289194442764) (lf 56631493189671) (lf 56631493189671)) (lf 3408183))) (node (node (node (lf 73735) (lf 3391859) (lf 73735) (lf 73735)) (node (lf 11879620745) (lf 9371954879332323426328) (lf 11879620745) (lf 11879620745)) (node (lf 123159329751184) (lf 16643981388) (lf 123159329751184) (lf 123159329751184)) (node (lf 110620845065368920025317422) (lf 972878686393663536) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5435957261) (lf 1409031) (lf 5435957261) (lf 5435957261)) (node (lf 12953460911) (lf 1080980469271363668) (lf 12953460911) (lf 12953460911)) (node (lf 136354006204568) (lf 8486529211176512684116) (lf 136354006204568) (lf 136354006204568)) (lf 2007253)) (node (node (lf 1261056275853262856) (lf 15436144742) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 12819259547) (lf 131952938975308) (lf 12819259547) (lf 12819259547)) (node (lf 123710025179345) (lf 891813890416492552) (lf 123710025179345) (lf 123710025179345)) (lf 3293449)) (node (node (lf 12953297041) (lf 1117021358502264843) (lf 12953297041) (lf 12953297041)) (node (lf 12027664488512300269574) (lf 9371900852629469298742) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 135805726941351) (lf 7969732111551181389844) (lf 135805726941351) (lf 135805726941351)) (lf 3342663)))) (node (node (node (node (lf 155659) (lf 3424599) (lf 155659) (lf 155659)) (node (lf 11476967587) (lf 981879286968041496) (lf 11476967587) (lf 11476967587)) (node (lf 981897982089117834) (lf 17047224446) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175145191) (lf 7674755343157132083220) (lf 16175145191) (lf 16175145191))) (node (node (lf 352267) (lf 10470088715) (lf 352267) (lf 352267)) (node (lf 15772000427) (lf 100066027814966) (lf 15772000427) (lf 15772000427)) (node (lf 1531272257522516036) (lf 126458467762266) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 9372026984762366017710) (lf 999917876880851032) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10403094675) (lf 954863185621057590) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 1144042958682570858) (lf 12282388627) (lf 12282388627)) (node (lf 999919527894007962) (lf 9372063002007264231514) (lf 999919527894007962) (lf 999919527894007962)) (lf 206716307161192)) (node (node (lf 10404368998033136959498) (lf 116557292945492) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 140200686117023) (lf 1026940573351444570) (lf 140200686117023) (lf 140200686117023)) (node (lf 15772475619) (lf 7969660049559096819724) (lf 15772475619) (lf 15772475619)) (lf 3490073))) (node (node (node (lf 1204363) (lf 3375461) (lf 1204363) (lf 1204363)) (node (lf 125905692565637) (lf 1053947876122378264) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449747535) (lf 1053962172457893978) (lf 7449747535) (lf 7449747535)) (node (lf 131407546245323) (lf 7453367393773962166294) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 774704907278172292) (lf 1116976279532273688) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3288719403) (lf 131954281513072) (lf 3288719403) (lf 3288719403)) (node (lf 52232775720983) (lf 128658296356966) (lf 52232775720983) (lf 52232775720983)) (node (lf 132507191877809) (lf 8560289163674697580624) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117108257235077) (lf 116561118134283) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802505339063) (lf 12886310988) (lf 135802505339063) (lf 135802505339063)) (node (lf 69825364451415) (lf 1103478675661520916) (lf 69825364451415) (lf 69825364451415)) (lf 1720444884563640414)) (node (node (lf 121506572181645) (lf 128651921014870) (lf 121506572181645) (lf 121506572181645)) (node (lf 5033730115) (lf 1053968768185483366) (lf 5033730115) (lf 5033730115)) (node (lf 130307766132901) (lf 6272640659568023879692) (lf 130307766132901) (lf 130307766132901)) (lf 3195179))) (node (node (node (lf 4630814725) (lf 3162479) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 8486457120597125791768) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040845519) (lf 1117021363334217834) (lf 16040845519) (lf 16040845519)) (node (lf 16175177901) (lf 855785095410728998) (lf 16175177901) (lf 16175177901))) (node (node (lf 1433739) (lf 119857237147659) (lf 1433739) (lf 1433739)) (node (lf 16040452267) (lf 119857237147724) (lf 16040452267) (lf 16040452267)) (node (lf 66526426882073) (lf 1080980466318360660) (lf 66526426882073) (lf 66526426882073)) (lf 2007267)) (node (node (lf 100615985504407) (lf 14228185172) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953526455) (lf 15302230116) (lf 12953526455) (lf 12953526455)) (node (lf 1144037465621381278) (lf 1103500669249847366) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3252619)) (node (node (lf 12819095703) (lf 1026943867054456843) (lf 12819095703) (lf 12819095703)) (node (lf 11953868503918561476612) (lf 123157516910646) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 131407277777123) (lf 7453340366678639755276) (lf 131407277777123) (lf 131407277777123)) (lf 3309887))) (node (node (node (lf 1122439) (lf 3375481) (lf 1122439) (lf 1122439)) (node (lf 15637717129) (lf 12886311068) (lf 15637717129) (lf 15637717129)) (node (lf 131956429430928) (lf 125358553464916) (lf 131956429430928) (lf 131956429430928)) (node (lf 140203907735787) (lf 7969930285327948841008) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9731940489) (lf 11543347211) (lf 9731940489) (lf 9731940489)) (node (lf 11879686289) (lf 126454307012694) (lf 11879686289) (lf 11879686289)) (node (lf 52232909840411) (lf 9371981933915436531796) (lf 52232909840411) (lf 52232909840411)) (lf 8121147479)) (node (node (lf 10268893321) (lf 15704342539) (lf 10268893321) (lf 10268893321)) (node (lf 12752076954) (lf 981901278542774356) (lf 12752076954) (lf 12752076954)) (node (lf 15101305041) (lf 7969876220142187741192) (lf 15101305041) (lf 15101305041)) (lf 3244301)) (node (node (lf 15100747921) (lf 1144050653854679160) (lf 15100747921) (lf 15100747921)) (node (lf 98531217821735768159698950) (lf 1144014369366655030) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266394278) (lf 7969786154746709934100) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3375437)))) (node (node (node (node (lf 548883) (lf 3440987) (lf 548883) (lf 548883)) (node (lf 15235113123) (lf 1080958478770372632) (lf 15235113123) (lf 15235113123)) (node (lf 8634058124478159274122) (lf 136352327729228) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712016101) (lf 8560226080294565445652) (lf 16712016101) (lf 16712016101))) (node (node (lf 1400971) (lf 136348502523915) (lf 1400971) (lf 1400971)) (node (lf 97318390292645) (lf 1053942378832674870) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307530437) (lf 139652607492186) (lf 119311307530437) (lf 119311307530437)) (node (lf 9372022478413690945710) (lf 1071978769453793374) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 12013723795) (lf 981884780365135883) (lf 12013723795) (lf 12013723795)) (node (lf 417813) (lf 100067101474870) (lf 417813) (lf 417813)) (node (lf 15101305045) (lf 8634112177562782056544) (lf 15101305045) (lf 15101305045)) (lf 136905775325369)) (node (node (lf 120407060603027) (lf 1008922873824018516) (lf 120407060603027) (lf 120407060603027)) (node (lf 17114325167) (lf 1117012565899018330) (lf 17114325167) (lf 17114325167)) (node (lf 15772442787) (lf 5682272791614206427148) (lf 15772442787) (lf 15772442787)) (lf 3244315))) (node (node (node (lf 1597587) (lf 3506533) (lf 1597587) (lf 1597587)) (node (lf 56628540203047) (lf 10201251864) (lf 56628540203047) (lf 56628540203047)) (node (lf 6375989319) (lf 1035951072483262560) (lf 6375989319) (lf 6375989319)) (node (lf 131407411962027) (lf 7969930271034297679894) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 385035) (lf 12886179975) (lf 385035) (lf 385035)) (node (lf 3154468903) (lf 14228357204) (lf 3154468903) (lf 3154468903)) (node (lf 47834326425623) (lf 131957099724906) (lf 47834326425623) (lf 47834326425623)) (node (lf 1085498367919587504) (lf 8781695132953935151192) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 954846693886673028) (lf 123158187999243) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015642841255) (lf 123158188621920) (lf 105015642841255) (lf 105015642841255)) (node (lf 105785658223678075989245982) (lf 1103490770423824406) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 140204310388927)) (node (node (lf 4228112411) (lf 136347495612427) (lf 4228112411) (lf 4228112411)) (node (lf 13356277955) (lf 1117021361992040554) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229092) (lf 8560036924712169029644) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3211569))) (node (node (node (lf 13221568645) (lf 3342703) (lf 13221568645) (lf 13221568645)) (node (lf 15637733541) (lf 1008889885857857560) (lf 15637733541) (lf 15637733541)) (node (lf 62128917192721) (lf 14227767372) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856929895) (lf 936849888703545382) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695879) (lf 128653330300939) (lf 1695879) (lf 1695879)) (node (lf 1450033) (lf 128653330301004) (lf 1450033) (lf 1450033)) (node (lf 66526963769369) (lf 8486484175180238897236) (lf 66526963769369) (lf 66526963769369)) (lf 2023635)) (node (node (lf 819742003801809030) (lf 704523) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 16711622839) (lf 16644407416) (lf 16711622839) (lf 16711622839)) (node (lf 1585320401457315920) (lf 5460866824533992112136) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3482023)) (node (node (lf 12953313437) (lf 1117015861950873696) (lf 12953313437) (lf 12953313437)) (node (lf 125908377182341) (lf 131953610063926) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407277777095) (lf 7969903243938975268876) (lf 131407277777095) (lf 131407277777095)) (lf 3178821))) (node (node (node (lf 1122313) (lf 3473785) (lf 1122313) (lf 1122313)) (node (lf 15637880969) (lf 11544002646) (lf 15637880969) (lf 15637880969)) (node (lf 6107619411) (lf 136353669906516) (lf 6107619411) (lf 6107619411)) (node (lf 132507192058063) (lf 909834889216999492) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1187977) (lf 123156846174304) (lf 1187977) (lf 1187977)) (node (lf 132503030833297) (lf 1026943870812586080) (lf 132503030833297) (lf 132503030833297)) (node (lf 1558295504352788506) (lf 1080983764853276758) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 8523800631)) (node (node (lf 119309428007063) (lf 16643981319) (lf 119309428007063) (lf 119309428007063)) (node (lf 69823216672815) (lf 1053958872580833364) (lf 69823216672815) (lf 69823216672815)) (node (lf 6913040483) (lf 5534689831825006821388) (lf 6913040483) (lf 6913040483)) (lf 3211535)) (node (node (lf 1008893188419813520) (lf 85772108136472) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 126457193447558) (lf 9371981917422762115126) (lf 126457193447558) (lf 126457193447558)) (node (lf 9076870067985174806694) (lf 972878684514615316) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178833)))) (node (node (node (node (lf 1138821) (lf 3277151) (lf 1138821) (lf 1138821)) (node (lf 6778298373) (lf 8264961083723387158552) (lf 6778298373) (lf 6778298373)) (node (lf 44535388872717) (lf 1053958873923010644) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030076801099) (lf 828753600967917590) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 9887797105876965343236) (lf 819738704125280280) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 130304007577741) (lf 12886179916) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510330671253) (lf 131956428636256) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129856716849) (lf 7674755370644922777670) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7748434236364146507923) (lf 1080963973643681803) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 1008906383632629814) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826911) (lf 9372063005305799114848) (lf 1826911) (lf 1826911)) (lf 1121531563521802424)) (node (node (lf 8043492070650799079562) (lf 1035944471588290644) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9371810785588483047582) (lf 1053965469650600032) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1603338648727339044) (lf 6125012663782550487052) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3195173))) (node (node (node (lf 872488965) (lf 3457383) (lf 872488965) (lf 872488965)) (node (lf 10847144912193109417990) (lf 126454038577176) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14027448519) (lf 1035953271506518116) (lf 14027448519) (lf 14027448519)) (node (lf 1071986469458690218) (lf 828753601236353050) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 647215) (lf 1278091) (lf 647215) (lf 647215)) (node (lf 7449468967) (lf 15302099044) (lf 7449468967) (lf 7449468967)) (node (lf 103367511405016791359471638) (lf 139654083887216) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 974947)) (node (node (lf 30238650343447) (lf 131954281152523) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802505322647) (lf 131954281644144) (lf 135802505322647) (lf 135802505322647)) (node (lf 140202833862863) (lf 1103500667102363686) (lf 140202833862863) (lf 140202833862863)) (lf 140204243271870)) (node (node (lf 6375858207) (lf 1026940568519524363) (lf 6375858207) (lf 6375858207)) (node (lf 13624729795) (lf 1144050656337707128) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 7453250294686092181516) (lf 1892455) (lf 1892455)) (lf 3391797))) (node (node (node (lf 11074183301) (lf 3457393) (lf 11074183301) (lf 11074183301)) (node (lf 12416508041) (lf 8265123213309972791320) (lf 12416508041) (lf 12416508041)) (node (lf 12396716473473078771728) (lf 15301640268) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 69826572574799) (lf 1071957877524906022) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7600842271574581133446) (lf 139648446816382) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 167133284016144) (lf 1008922875233304660) (lf 167133284016144) (lf 167133284016144)) (node (lf 136904298930329) (lf 8634085149367948017748) (lf 136904298930329) (lf 136904298930329)) (lf 1728691)) (node (node (lf 48929945346069) (lf 15033171979) (lf 48929945346069) (lf 48929945346069)) (node (lf 136902151184537) (lf 119858310889548) (lf 136902151184537) (lf 136902151184537)) (node (lf 193520556769360) (lf 828744803935240200) (lf 193520556769360) (lf 193520556769360)) (lf 3178761)) (node (node (lf 15101075615) (lf 1053967664244621323) (lf 15101075615) (lf 15101075615)) (node (lf 1026937276495052932) (lf 1144014369366573110) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407143526599) (lf 8781695091172493295628) (lf 131407143526599) (lf 131407143526599)) (lf 3211591))) (node (node (node (lf 1188963496369373188) (lf 3219847) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1044936279761125512) (lf 128654404452458) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 14295916739) (lf 15301640278) (lf 14295916739) (lf 14295916739)) (node (lf 140203773485287) (lf 972886383511928902) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1712273) (lf 136350985551883) (lf 1712273) (lf 1712273)) (node (lf 132504104607889) (lf 1053967667600113764) (lf 132504104607889) (lf 132504104607889)) (node (lf 121510733373595) (lf 1117018059967332438) (lf 121510733373595) (lf 121510733373595)) (lf 17114800375)) (node (node (lf 119307280490633) (lf 17046683659) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953575607) (lf 119858310889558) (lf 12953575607) (lf 12953575607)) (node (lf 7181492323) (lf 6272559594774731063308) (lf 7181492323) (lf 7181492323)) (lf 3326223)) (node (node (lf 1008911880117485712) (lf 1035913686403563544) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 58829979623499) (lf 1572950) (lf 58829979623499) (lf 58829979623499)) (node (lf 66528037642343) (lf 7969849205141493235732) (lf 66528037642343) (lf 66528037642343)) (lf 3375445))))) (node (node (node (node (node (lf 155653) (lf 3539285) (lf 155653) (lf 155653)) (node (lf 3422871587) (lf 105564660236312) (lf 3422871587) (lf 3422871587)) (node (lf 120410416439491) (lf 15705047146) (lf 120410416439491) (lf 120410416439491)) (node (lf 136904835916005) (lf 8560172037099036901396) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1138699) (lf 3441023) (lf 1138699) (lf 1138699)) (node (lf 10994736874783047434250) (lf 12215091254) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1744981) (lf 17046683734) (lf 1744981) (lf 1744981)) (node (lf 140203773452495) (lf 972891881070067792) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1812127763) (lf 12214919222) (lf 1812127763) (lf 1812127763)) (node (lf 417811) (lf 1144040759659315302) (lf 417811) (lf 417811)) (node (lf 999920078253867162) (lf 9150593986731289870426) (lf 999920078253867162) (lf 999920078253867162)) (lf 16577781943)) (node (node (lf 7969822186296669536392) (lf 131948912148491) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115691372703) (lf 136350985551958) (lf 106115691372703) (lf 106115691372703)) (node (lf 15772459235) (lf 7305577262904345001996) (lf 15772459235) (lf 15772459235)) (lf 3293463))) (node (node (node (lf 1204359) (lf 3440993) (lf 1204359) (lf 1204359)) (node (lf 11611185285) (lf 954868684320047128) (lf 11611185285) (lf 11611185285)) (node (lf 5436465227) (lf 139650862661718) (lf 5436465227) (lf 5436465227)) (node (lf 1630363545428901930) (lf 972878684648833046) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 702640716170477700) (lf 981868290710913048) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1062944631225090188) (lf 125357211746404) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002018649834291348) (lf 131956697071716) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 132507192107185) (lf 8191291228506517274698) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 117108257235091) (lf 1572875) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107957911) (lf 1116992774689718326) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332690001951) (lf 1103463281961631756) (lf 53332690001951) (lf 53332690001951)) (lf 16376496348)) (node (node (lf 10537312397) (lf 119852807929867) (lf 10537312397) (lf 10537312397)) (node (lf 106115624272048) (lf 1053967668673855588) (lf 106115624272048) (lf 106115624272048)) (node (lf 130307497681093) (lf 7674539165976971395084) (lf 130307497681093) (lf 130307497681093)) (lf 3309863))) (node (node (node (lf 2483134469) (lf 3441003) (lf 2483134469) (lf 2483134469)) (node (lf 15503581351) (lf 1035911484024651800) (lf 15503581351) (lf 15503581351)) (node (lf 16040714443) (lf 1080990367291932774) (lf 16040714443) (lf 16040714443)) (node (lf 15906726117) (lf 972878685588357156) (lf 15906726117) (lf 15906726117))) (node (node (lf 1433745) (lf 116558702665812) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 17046929534) (lf 16040468655) (lf 16040468655)) (node (lf 48934106603545) (lf 1008922871206690900) (lf 48934106603545) (lf 48934106603545)) (lf 679987)) (node (node (lf 84023517546408279848181766) (lf 1105996) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076626847213796245654) (lf 1409110) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008928926708908190) (lf 134705074077790) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3187075)) (node (node (lf 10671579287) (lf 1117012562409111563) (lf 10671579287) (lf 10671579287)) (node (lf 8338874188302428700867) (lf 116560447045686) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029808136231) (lf 936849886958714892) (lf 61029808136231) (lf 61029808136231)) (lf 3424567))) (node (node (node (lf 188423) (lf 3424627) (lf 188423) (lf 188423)) (node (lf 15637815461) (lf 8855473066865280729112) (lf 15637815461) (lf 15637815461)) (node (lf 131955422773392) (lf 17046683724) (lf 131955422773392) (lf 131955422773392)) (node (lf 110621361578709332567638062) (lf 7969876242132420296752) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 3288473609) (lf 1409159) (lf 3288473609) (lf 3288473609)) (node (lf 16174686383) (lf 1117009266290393172) (lf 16174686383) (lf 16174686383)) (node (lf 136354476007576) (lf 9371972926716181774420) (lf 136354476007576) (lf 136354476007576)) (lf 2023543)) (node (node (lf 10268893333) (lf 15435874315) (lf 10268893333) (lf 10268893333)) (node (lf 12819194011) (lf 136350985551948) (lf 12819194011) (lf 12819194011)) (node (lf 15101321433) (lf 972878683709308936) (lf 15101321433) (lf 15101321433)) (lf 3326217)) (node (node (lf 15100780689) (lf 1144042956669141003) (lf 15100780689) (lf 15100780689)) (node (lf 12027736546106338197510) (lf 1026920777310191670) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407143297191) (lf 828753600833699860) (lf 131407143297191) (lf 131407143297191)) (lf 3162443)))) (node (node (node (node (lf 286731) (lf 3490135) (lf 286731) (lf 286731)) (node (lf 12013838499) (lf 1008900884732313624) (lf 12013838499) (lf 12013838499)) (node (lf 1053955576127045770) (lf 116561118134348) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16712016103) (lf 7969903248337021779988) (lf 16712016103) (lf 16712016103))) (node (node (lf 614411) (lf 1105931) (lf 614411) (lf 614411)) (node (lf 15772016811) (lf 1008906382558887990) (lf 15772016811) (lf 15772016811)) (node (lf 1531272257522515988) (lf 128657491050586) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8855513644349823500462) (lf 1044953873154637912) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12013707411) (lf 100064618528822) (lf 12013707411) (lf 12013707411)) (node (lf 1466531) (lf 1144046257217454192) (lf 1466531) (lf 1466531)) (node (lf 15101305051) (lf 8486529217773582450784) (lf 15101305051) (lf 15101305051)) (lf 206716307161176)) (node (node (lf 10671595675) (lf 116554004594699) (lf 10671595675) (lf 10671595675)) (node (lf 12819292335) (lf 1035947772606201946) (lf 12819292335) (lf 12819292335)) (node (lf 15504007363) (lf 8191020978444014092300) (lf 15504007363) (lf 15504007363)) (lf 3522841))) (node (node (node (lf 1335435) (lf 3391845) (lf 1335435) (lf 1335435)) (node (lf 1026915284114751620) (lf 1144019868669952024) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5302214727) (lf 1117012567241195610) (lf 5302214727) (lf 5302214727)) (node (lf 131407546245291) (lf 7674728322658879438870) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 253969) (lf 1143997877296545816) (lf 253969) (lf 253969)) (node (lf 3288719399) (lf 136352328024184) (lf 3288719399) (lf 3288719399)) (node (lf 48934106488855) (lf 131956831289446) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507057856721) (lf 8781650092559614853200) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 117108525670533) (lf 12886007894) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107859607) (lf 116561118855252) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825364451359) (lf 134702523645972) (lf 69825364451359) (lf 69825364451359)) (lf 1720444884563640382)) (node (node (lf 990878240020267148) (lf 128649974693899) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5033746499) (lf 1080990365949755494) (lf 5033746499) (lf 5033746499)) (node (lf 128108474179749) (lf 828753600296828940) (lf 128108474179749) (lf 128108474179749)) (lf 3244331))) (node (node (node (lf 9463472261) (lf 3244399) (lf 9463472261) (lf 9463472261)) (node (lf 11879637157) (lf 9150539907251877609496) (lf 11879637157) (lf 11879637157)) (node (lf 8781650092566125297862) (lf 1144042961098489962) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906676909) (lf 882806693175001126) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695883) (lf 123155772080139) (lf 1695883) (lf 1695883)) (node (lf 12819226791) (lf 123155772080204) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769429) (lf 1117009263874195540) (lf 66526963769429) (lf 66526963769429)) (lf 2007251)) (node (node (lf 6715326495144419672198) (lf 14227767307) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115288719513) (lf 15436447846) (lf 106115288719513) (lf 106115288719513)) (node (lf 1144036915530023070) (lf 1103503967784779846) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3260675)) (node (node (lf 14966579351) (lf 1035951068926492768) (lf 14966579351) (lf 14966579351)) (node (lf 11953940561512599404548) (lf 125356540198966) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 128108608643271) (lf 7453376395475658784780) (lf 128108608643271) (lf 128108608643271)) (lf 3326271))) (node (node (node (lf 1237127) (lf 3408249) (lf 1237127) (lf 1237127)) (node (lf 12416589961) (lf 1409180) (lf 12416589961) (lf 12416589961)) (node (lf 1728595) (lf 126458065109076) (lf 1728595) (lf 1728595)) (node (lf 132507192090831) (lf 8191327243009885143088) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1187981) (lf 116559775957003) (lf 1187981) (lf 1187981)) (node (lf 16174686381) (lf 128653330301014) (lf 16174686381) (lf 16174686381)) (node (lf 1558297154224275530) (lf 8855491114249139077204) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 8121147447)) (node (node (lf 12416393367) (lf 16107233392) (lf 12416393367) (lf 12416393367)) (node (lf 11946770586) (lf 1008922876307046484) (lf 11946770586) (lf 11946770586)) (node (lf 15101272273) (lf 8191246156226359771144) (lf 15101272273) (lf 15101272273)) (lf 3260685)) (node (node (lf 15101075609) (lf 1144050653250650123) (lf 15101075609) (lf 15101075609)) (node (lf 127007486173379) (lf 9371927874227233570870) (lf 127007486173379) (lf 127007486173379)) (node (lf 8781695141208057757862) (lf 855785094202769428) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3391821)))) (node (node (node (node (lf 548899) (lf 3473755) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 1116987275789402136) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388921925) (lf 139650862661708) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712081641) (lf 8191327227616722354196) (lf 16712081641) (lf 16712081641))) (node (node (lf 1663115) (lf 85772108619800) (lf 1663115) (lf 1663115)) (node (lf 130304007577771) (lf 1080963976596946998) (lf 130304007577771) (lf 130304007577771)) (node (lf 121510599237829) (lf 125359358771296) (lf 121510599237829) (lf 121510599237829)) (node (lf 1974385) (lf 1071984267011932264) (lf 1974385) (lf 1974385))) (node (node (lf 14161207443) (lf 1026920777309929483) (lf 14161207443) (lf 14161207443)) (node (lf 303125) (lf 954863188104085558) (lf 303125) (lf 303125)) (node (lf 15101304989) (lf 8855473106447699329120) (lf 15101304989) (lf 15101304989)) (lf 136904835801273)) (node (node (lf 14698127515) (lf 1008922871206674443) (lf 14698127515) (lf 14698127515)) (node (lf 17114325151) (lf 1144034163663290458) (lf 17114325151) (lf 17114325151)) (node (lf 1876069) (lf 7231799293808627335180) (lf 1876069) (lf 1876069)) (lf 3277083))) (node (node (node (lf 1597603) (lf 3359079) (lf 1597603) (lf 1597603)) (node (lf 10846928735012479320070) (lf 119856968712216) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7449731143) (lf 1053965470992777312) (lf 7449731143) (lf 7449731143)) (node (lf 131407411765419) (lf 8560226081394077073430) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 385031) (lf 12886179851) (lf 385031) (lf 385031)) (node (lf 4228243499) (lf 1278038) (lf 4228243499) (lf 4228243499)) (node (lf 52232641372183) (lf 136355146301546) (lf 52232641372183) (lf 52232641372183)) (lf 1085498367919390896)) (node (node (lf 954848892909928580) (lf 125357211287559) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015642841239) (lf 125357211877476) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025195727) (lf 1103475377529241626) (lf 123710025195727) (lf 123710025195727)) (lf 140204310257855)) (node (node (lf 6375596059) (lf 139647037456470) (lf 6375596059) (lf 6375596059)) (node (lf 13624713411) (lf 1144042959756312682) (lf 13624713411) (lf 13624713411)) (node (lf 9003056068993060733092) (lf 8781397853597086302220) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3244337))) (node (node (node (lf 10000375941) (lf 3375473) (lf 10000375941) (lf 10000375941)) (node (lf 12416589991) (lf 1026904284635775000) (lf 12416589991) (lf 12416589991)) (node (lf 12396644407632502292496) (lf 704588) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 69826572574827) (lf 972878685722574886) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1433759) (lf 131951865233419) (lf 1433759) (lf 1433759)) (node (lf 167129056133136) (lf 131951865233484) (lf 167129056133136) (lf 167129056133136)) (node (lf 136904298930389) (lf 9371927890719907987540) (lf 136904298930389) (lf 136904298930389)) (lf 2023603)) (node (node (lf 819742003734659206) (lf 1138774) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136901614297241) (lf 17047060606) (lf 136901614297241) (lf 136901614297241)) (node (lf 193520556818520) (lf 828743704423596040) (lf 193520556818520) (lf 193520556818520)) (lf 3514795)) (node (node (lf 15100797085) (lf 1117015860944044043) (lf 15100797085) (lf 15100797085)) (node (lf 125358554259650) (lf 136351656640566) (lf 125358554259650) (lf 125358554259650)) (node (lf 131407277777063) (lf 8191264172823892541452) (lf 131407277777063) (lf 131407277777063)) (lf 3195205))) (node (node (node (lf 9739988966106397196292) (lf 3506553) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 828759099600830600) (lf 119858311430234) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5839151171) (lf 139652204838996) (lf 5839151171) (lf 5839151171)) (node (lf 132507192058031) (lf 936856486981271620) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11879456905) (lf 125355869110283) (lf 11879456905) (lf 11879456905)) (node (lf 12953460881) (lf 1035951070067343456) (lf 12953460881) (lf 12953460881)) (node (lf 12765570287405265141786) (lf 1117012562409111638) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 7986798679)) (node (node (lf 10268876937) (lf 16644104312) (lf 10268876937) (lf 10268876937)) (node (lf 69823216672799) (lf 1080980470345105492) (lf 69823216672799) (lf 69823216672799)) (node (lf 7181475939) (lf 5682263784414951669772) (lf 7181475939) (lf 7181475939)) (lf 3244303)) (node (node (lf 1008911880251736216) (lf 954848893110747160) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 126457663250566) (lf 9371999931821271629878) (lf 126457663250566) (lf 126457663250566)) (node (lf 1908841) (lf 999900282278887444) (lf 1908841) (lf 1908841)) (lf 3211601)))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (node (lf 1315106069256880132) (lf 8486322012608304431128) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1495239061920104516) (lf 1080980471687282772) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 61030076604459) (lf 7969741119849947774998) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 9887797105876965343236) (lf 105563317919768) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 130303739076749) (lf 116561118724180) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834406084) (lf 136354475212896) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129454063665) (lf 8191264204709729747014) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1220629) (lf 1116992772206690358) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578662) (lf 1026920782142144566) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332690034775) (lf 9150639028225121796196) (lf 53332690034775) (lf 53332690034775)) (lf 9187586568371679461560)) (node (node (lf 10537361557) (lf 1117009264881107028) (lf 10537361557) (lf 10537361557)) (node (lf 106115691389105) (lf 1080987067414872160) (lf 106115691389105) (lf 106115691389105)) (node (lf 1603336999258325028) (lf 6272586616372495335436) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3162407))) (node (node (node (lf 1409359877) (lf 3309929) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 128653061865496) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966989007) (lf 1053967670016032868) (lf 14966989007) (lf 14966989007)) (node (lf 1071986469458493610) (lf 7453250302382673575962) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 81605370723245044590002182) (lf 10469605383) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449600047) (lf 15436316774) (lf 7449600047) (lf 7449600047)) (node (lf 103367511432038939215052822) (lf 139654620758136) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 974931)) (node (node (lf 47830836387863) (lf 136352327729163) (lf 47830836387863) (lf 47830836387863)) (node (lf 135801968320663) (lf 136352328155256) (lf 135801968320663) (lf 135801968320663)) (node (lf 140202833862815) (lf 134702926594110) (lf 140202833862815) (lf 140202833862815)) (lf 140204243140798)) (node (node (lf 1302683) (lf 1035947770123173978) (lf 1302683) (lf 1302683)) (node (lf 14161600707) (lf 12886392886) (lf 14161600707) (lf 14161600707)) (node (lf 61029942616135) (lf 8560054939110678544396) (lf 61029942616135) (lf 61029942616135)) (lf 3424565))) (node (node (node (lf 13221666949) (lf 3482023) (lf 13221666949) (lf 13221666949)) (node (lf 15637880999) (lf 9371927857734559154200) (lf 15637880999) (lf 15637880999)) (node (lf 132506252353743) (lf 15435874380) (lf 132506252353743) (lf 132506252353743)) (node (lf 69826438324327) (lf 8191327237512327004198) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1187857) (lf 139648446742539) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 1026937273742819412) (lf 11879702701) (lf 11879702701)) (node (lf 136354476007636) (lf 8855446078252865290324) (lf 136354476007636) (lf 136354476007636)) (lf 1108019663920054450)) (node (node (lf 48929945346057) (lf 15301927012) (lf 48929945346057) (lf 48929945346057)) (node (lf 16711622809) (lf 123156845822028) (lf 16711622809) (lf 16711622809)) (node (lf 123710025212121) (lf 7969669054559328321544) (lf 123710025212121) (lf 123710025212121)) (lf 3211529)) (node (node (lf 10537345169) (lf 1080989262411497483) (lf 10537345169) (lf 10537345169)) (node (lf 125358554259588) (lf 8043735279319965663286) (lf 125358554259588) (lf 125358554259588)) (node (lf 131407143526567) (lf 828744804740546580) (lf 131407143526567) (lf 131407143526567)) (lf 3227975))) (node (node (node (lf 1188963496839159814) (lf 3416479) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1044936280432230536) (lf 131952939335792) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 14295916691) (lf 15435874390) (lf 14295916691) (lf 14295916691)) (node (lf 131407411994831) (lf 999907981276201030) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14027202705) (lf 139649520484363) (lf 14027202705) (lf 14027202705)) (node (lf 8855301943827497320592) (lf 1080989265364385892) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122610245066955) (lf 1144040757645852758) (lf 122610245066955) (lf 122610245066955)) (lf 16712130791)) (node (node (lf 119309428007061) (lf 9060401228) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953575599) (lf 123156845822038) (lf 12953575599) (lf 12953575599)) (node (lf 6913024067) (lf 6493920523659648335884) (lf 6913024067) (lf 6913024067)) (lf 3162391)) (node (node (lf 1335331) (lf 1053928084913078296) (lf 1335331) (lf 1335331)) (node (lf 58829979639883) (lf 14631305306) (lf 58829979639883) (lf 58829979639883)) (node (lf 66528037642341) (lf 7453367392674450538516) (lf 66528037642341) (lf 66528037642341)) (lf 3391829))))) (node (node (node (node (node (lf 286725) (lf 3359063) (lf 286725) (lf 286725)) (node (lf 6644097059) (lf 11543969816) (lf 6644097059) (lf 6644097059)) (node (lf 129207314800843) (lf 16107700336) (lf 129207314800843) (lf 129207314800843)) (node (lf 15638257893) (lf 8191246162823429537812) (lf 15638257893) (lf 15638257893))) (node (node (lf 106507) (lf 3473791) (lf 106507) (lf 106507)) (node (lf 11745468587) (lf 100066027733046) (lf 11745468587) (lf 11745468587)) (node (lf 48933972369429) (lf 123159932829786) (lf 48933972369429) (lf 48933972369429)) (node (lf 140203773452463) (lf 999913478834339920) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5570224147) (lf 12214255627) (lf 5570224147) (lf 5570224147)) (node (lf 1499315) (lf 1080992563899269226) (lf 1499315) (lf 1499315)) (node (lf 999920078253801626) (lf 8855473103149164445786) (lf 999920078253801626) (lf 999920078253801626)) (lf 2039929)) (node (node (lf 1269787) (lf 136347495530507) (lf 1269787) (lf 1269787)) (node (lf 140200686117047) (lf 139649520484438) (lf 140200686117047) (lf 140200686117047)) (node (lf 15369789635) (lf 7453151215494289850380) (lf 15369789635) (lf 15369789635)) (lf 3326231))) (node (node (node (lf 1335431) (lf 3490145) (lf 1335431) (lf 1335431)) (node (lf 15369347237) (lf 105563317518360) (lf 15369347237) (lf 15369347237)) (node (lf 5436465223) (lf 1026940574693621850) (lf 5436465223) (lf 5436465223)) (node (lf 1630361895557480490) (lf 999900282413105174) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 774698310208405636) (lf 981868287690473483) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1062946280693858444) (lf 126456723374182) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48934106587207) (lf 136354743648356) (lf 48934106587207) (lf 48934106587207)) (node (lf 132507192074449) (lf 8191327260602071187536) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 117108525670547) (lf 1573003) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091751) (lf 1144014372453990454) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825498701903) (lf 1103466580496564236) (lf 69825498701903) (lf 69825498701903)) (lf 2089087)) (node (node (lf 14832345237) (lf 123154362794070) (lf 14832345237) (lf 14832345237)) (node (lf 1597507) (lf 1117018063457157220) (lf 1597507) (lf 1597507)) (node (lf 125909316706469) (lf 8191048000041778364428) (lf 125909316706469) (lf 125909316706469)) (lf 3326247))) (node (node (node (lf 4630618117) (lf 3457387) (lf 4630618117) (lf 4630618117)) (node (lf 15503646887) (lf 1143997876692156440) (lf 15503646887) (lf 15503646887)) (node (lf 14966972615) (lf 1117019164310962278) (lf 14966972615) (lf 14966972615)) (node (lf 15906726061) (lf 828755801064947750) (lf 15906726061) (lf 15906726061))) (node (node (lf 1695889) (lf 10470088790) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 116558702215244) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769431) (lf 1026937269984608340) (lf 66526963769431) (lf 66526963769431)) (lf 1666396739890462770)) (node (node (lf 84023517546408279781031942) (lf 622603) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651826838) (lf 14631141466) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1144037465621479582) (lf 134705745166440) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3195139)) (node (node (lf 12819095707) (lf 1144034161180262490) (lf 12819095707) (lf 12819095707)) (node (lf 1613893) (lf 12214517814) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798918) (lf 972878683977744396) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3522871))) (node (node (node (lf 319495) (lf 3506547) (lf 319495) (lf 319495)) (node (lf 12416491657) (lf 9371981900930087698456) (lf 12416491657) (lf 12416491657)) (node (lf 1080987069898670224) (lf 14227783764) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 110621361578709332299202606) (lf 7969885249331675054128) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 5435957257) (lf 1409035) (lf 5435957257) (lf 5435957257)) (node (lf 132504104607919) (lf 1144030864054665300) (lf 132504104607919) (lf 132504104607919)) (node (lf 1117015867454554264) (lf 8634112170965712289876) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 8523817079)) (node (node (lf 84122774184073) (lf 15436177510) (lf 84122774184073) (lf 84122774184073)) (node (lf 12752142506) (lf 139649520484428) (lf 12752142506) (lf 12752142506)) (node (lf 15101321425) (lf 999900281473581064) (lf 15101321425) (lf 15101321425)) (lf 3178765)) (node (node (lf 15101075613) (lf 1117024657037197323) (lf 15101075613) (lf 15101075613)) (node (lf 12027736550504384708614) (lf 1035927976699150390) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 135805189808295) (lf 7969741118750436147220) (lf 135805189808295) (lf 135805189808295)) (lf 3195211)))) (node (node (node (node (lf 548875) (lf 3359067) (lf 548875) (lf 548875)) (node (lf 11476983971) (lf 1026915283241828376) (lf 11476983971) (lf 11476983971)) (node (lf 1053962173398212746) (lf 119859653066828) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 136905372803301) (lf 8560199058696801173524) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1155211) (lf 119855827861515) (lf 1155211) (lf 1155211)) (node (lf 15771984035) (lf 1026920781068402742) (lf 15771984035) (lf 15771984035)) (node (lf 1531270608053633044) (lf 131956025983066) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 9372026984762365821102) (lf 1071975470918910040) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14161191059) (lf 100061329932299) (lf 14161191059) (lf 14161191059)) (node (lf 1466515) (lf 105565331488822) (lf 1466515) (lf 1466515)) (node (lf 14832853205) (lf 9150612004428334268512) (lf 14832853205) (lf 14832853205)) (lf 206716307046488)) (node (node (lf 120407194837147) (lf 981901273039798283) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819292319) (lf 1053962171115716698) (lf 12819292319) (lf 12819292319)) (node (lf 15504007331) (lf 8559955859918876213260) (lf 15504007331) (lf 15504007331)) (lf 3162395))) (node (node (node (lf 1597579) (lf 3424613) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 10201169944) (lf 1368103) (lf 1368103)) (node (lf 6375989323) (lf 1144034165005467738) (lf 6375989323) (lf 6375989323)) (node (lf 130307900137643) (lf 7969885235038023893014) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 385041) (lf 100066028216374) (lf 385041) (lf 385041)) (node (lf 4228259887) (lf 139650862907518) (lf 4228259887) (lf 4228259887)) (node (lf 52232641470535) (lf 136354877866086) (lf 52232641470535) (lf 52232641470535)) (node (lf 132507057660081) (lf 8560289168072744091736) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 702645114753925252) (lf 12885606411) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 135802102669479) (lf 12886310998) (lf 135802102669479) (lf 135802102669479)) (node (lf 105784551419033653416149022) (lf 1103489670777962516) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 1720444884563509310)) (node (node (lf 1302559) (lf 131948912230411) (lf 1302559) (lf 1302559)) (node (lf 6644359235) (lf 1117019162968784998) (lf 6644359235) (lf 6644359235)) (node (lf 130307497435301) (lf 7305658327697637818380) (lf 130307497435301) (lf 130307497435301)) (lf 3309867))) (node (node (node (lf 10000343173) (lf 3285391) (lf 10000343173) (lf 10000343173)) (node (lf 12416508069) (lf 9371900836136794882072) (lf 12416508069) (lf 12416508069)) (node (lf 1712209) (lf 1117024661869101168) (lf 1712209) (lf 1712209)) (node (lf 1080994218402152620) (lf 891813892429758502) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1302663) (lf 125354795368459) (lf 1302663) (lf 1302663)) (node (lf 16040452263) (lf 125354795368524) (lf 16040452263) (lf 16040452263)) (node (lf 53332287332377) (lf 1144030862041071700) (lf 53332287332377) (lf 53332287332377)) (lf 2007219)) (node (node (lf 711652314142883974) (lf 704519) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 136902151184567) (lf 15704883306) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843297) (lf 1103509466550960216) (lf 1843297) (lf 1843297)) (lf 3318163)) (node (node (lf 14966841503) (lf 1053965465221333003) (lf 14966841503) (lf 14966841503)) (node (lf 11953940565911115702276) (lf 126456051843126) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 128108608643239) (lf 8560181039900245147660) (lf 128108608643239) (lf 128108608643239)) (lf 3350935))) (node (node (node (lf 1368199) (lf 3424633) (lf 1368199) (lf 1368199)) (node (lf 15637881009) (lf 11544002636) (lf 15637881009) (lf 15637881009)) (node (lf 5839167571) (lf 128657088397396) (lf 5839167571) (lf 5839167571)) (node (lf 132507192090799) (lf 972881985465417790) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11879456909) (lf 119858310889483) (lf 11879456909) (lf 11879456909)) (node (lf 106114751766673) (lf 1035947771532460122) (lf 106114751766673) (lf 106114751766673)) (node (lf 1558297154224275482) (lf 9372026969911710318676) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 8523800679)) (node (node (lf 14563877015) (lf 16107044875) (lf 14563877015) (lf 14563877015)) (node (lf 104465551409306) (lf 1026937274816561236) (lf 104465551409306) (lf 104465551409306)) (node (lf 1013431976714764496) (lf 8191327221019652587528) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3326221)) (node (node (lf 15101075601) (lf 94568470216728) (lf 15101075601) (lf 15101075601)) (node (lf 113263053914246) (lf 8855446061760190873654) (lf 113263053914246) (lf 113263053914246)) (node (lf 9076843046387410583718) (lf 882806691967041556) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3457357)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 100065759117336) (lf 1351717) (lf 1351717)) (node (lf 44535388921869) (lf 116561118150740) (lf 44535388921869) (lf 44535388921869)) (node (lf 1117024664621465828) (lf 8560262109091584475156) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1155085) (lf 85772107710475) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 1144014371380248630) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510599237781) (lf 126458870415456) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129856913489) (lf 8191327250706466537534) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013756563) (lf 1035927978913873974) (lf 12013756563) (lf 12013756563)) (node (lf 169328146415636) (lf 100067101556790) (lf 169328146415636) (lf 169328146415636)) (node (lf 14832803997) (lf 9150639026026098540640) (lf 14832803997) (lf 14832803997)) (lf 1121531563521933528)) (node (node (lf 14698143899) (lf 1008922874092453972) (lf 14698143899) (lf 14698143899)) (node (lf 140200551833775) (lf 1026943871886327904) (lf 140200551833775) (lf 140200551833775)) (node (lf 57731139018789) (lf 7453160222693544607756) (lf 57731139018789) (lf 57731139018789)) (lf 3293467))) (node (node (node (lf 7158066364012550996100) (lf 3408231) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 123155503644696) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449862223) (lf 1117015865776078944) (lf 7449862223) (lf 7449862223)) (node (lf 129207851638955) (lf 8191327228716233981974) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 385055) (lf 1278087) (lf 385055) (lf 385055)) (node (lf 7449468971) (lf 14631010394) (lf 7449468971) (lf 7449468971)) (node (lf 103367511432038939215151174) (lf 139653681234026) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1085498367650955440)) (node (node (lf 954848893111279748) (lf 125357211287563) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 100617327796375) (lf 126456723505254) (lf 100617327796375) (lf 100617327796375)) (node (lf 140202833862875) (lf 1103492969715548186) (lf 140202833862875) (lf 140202833862875)) (lf 140203773386943)) (node (node (lf 4228112407) (lf 139646433148939) (lf 4228112407) (lf 4228112407)) (node (lf 14161584323) (lf 1117024660526923888) (lf 14161584323) (lf 14161584323)) (node (lf 9003074083391570215076) (lf 828755799320117260) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3309873))) (node (node (node (lf 11074117765) (lf 3408241) (lf 11074117765) (lf 11074117765)) (node (lf 11879637129) (lf 1035911484024733720) (lf 11879637129) (lf 11879637129)) (node (lf 12396716465226540220432) (lf 14630469708) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 69826572574823) (lf 999900283486847014) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1695903) (lf 136349911933048) (lf 1695903) (lf 1695903)) (node (lf 1369155862660497424) (lf 136349911810124) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 123709622493337) (lf 8412724220483030745172) (lf 123709622493337) (lf 123709622493337)) (lf 1859795)) (node (node (lf 1253401) (lf 14630838362) (lf 1253401) (lf 1253401)) (node (lf 12953526425) (lf 116559775957068) (lf 12953526425) (lf 12953526425)) (node (lf 193520556818512) (lf 7969660047360073564168) (lf 193520556818512) (lf 193520556818512)) (lf 3547567)) (node (node (lf 12953313433) (lf 1144037459715145824) (lf 12953313433) (lf 12953313433)) (node (lf 116561454579844) (lf 139650191573046) (lf 116561454579844) (lf 116561454579844)) (node (lf 135805324288199) (lf 8560199054298754662412) (lf 135805324288199) (lf 135805324288199)) (lf 3227973))) (node (node (node (lf 9739988966106397196292) (lf 3539321) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1044936280432230564) (lf 125355869569124) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 5839151123) (lf 14630469718) (lf 5839151123) (lf 5839151123)) (node (lf 140203907735759) (lf 972885284000301124) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14026940553) (lf 128654404042763) (lf 14026940553) (lf 14026940553)) (node (lf 16174817457) (lf 1053965468576858208) (lf 16174817457) (lf 16174817457)) (node (lf 122610379350219) (lf 1080987063388209238) (lf 122610379350219) (lf 122610379350219)) (lf 7986798647)) (node (node (lf 12416393365) (lf 16644137080) (lf 12416393365) (lf 12416393365)) (node (lf 1432179319744348190) (lf 1117009267364134996) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 6778806339) (lf 6051198665889813790732) (lf 6778806339) (lf 6778806339)) (lf 3260687)) (node (node (lf 1008911880251736208) (lf 1008892088639291416) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 1035941177349128326) (lf 1572940) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129454243941) (lf 1044936278552674324) (lf 62129454243941) (lf 62129454243941)) (lf 3244369)))) (node (node (node (node (lf 1335429) (lf 3342687) (lf 1335429) (lf 1335429)) (node (lf 11611185315) (lf 8855256894083166552088) (lf 11611185315) (lf 11611185315)) (node (lf 1495239061920104460) (lf 119859653066838) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 58830516477995) (lf 7969786155846221561878) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 95118293082253) (lf 10201653272) (lf 95118293082253) (lf 95118293082253)) (node (lf 792728653582860428) (lf 12886179926) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9003002018649834406036) (lf 139653010145376) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1657386792662138960) (lf 8191327255104513048646) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 5704425491) (lf 1144014369970962486) (lf 5704425491) (lf 5704425491)) (node (lf 11437512784544503578646) (lf 1035927981396901942) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825498701915) (lf 9372063008604333998182) (lf 69825498701915) (lf 69825498701915)) (lf 1121530463204868280)) (node (node (lf 10537361549) (lf 1117009263874179083) (lf 10537361549) (lf 10537361549)) (node (lf 12953575609) (lf 1117015864433901664) (lf 12953575609) (lf 12953575609)) (node (lf 1603338648727093284) (lf 7231817308207136849932) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3211559))) (node (node (node (lf 2483101701) (lf 3342697) (lf 2483101701) (lf 2483101701)) (node (lf 12282290339) (lf 131951596797976) (lf 12282290339) (lf 12282290339)) (node (lf 16040730831) (lf 1117018064799334500) (lf 16040730831) (lf 16040730831)) (node (lf 1062978719843958954) (lf 7969786158045244817434) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1187979) (lf 10469605387) (lf 1187979) (lf 1187979)) (node (lf 11879702699) (lf 15704752234) (lf 11879702699) (lf 11879702699)) (node (lf 1777753) (lf 1035944469373550668) (lf 1777753) (lf 1777753)) (lf 974899)) (node (node (lf 47832447000599) (lf 139650862735486) (lf 47832447000599) (lf 47832447000599)) (node (lf 7010591510958326464662) (lf 139650863038590) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 140202699612367) (lf 134703329247300) (lf 140202699612367) (lf 140202699612367)) (lf 140203706269886)) (node (node (lf 1302679) (lf 1053962166686400523) (lf 1302679) (lf 1302679)) (node (lf 15235342531) (lf 105565330784310) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616103) (lf 828759097855049740) (lf 61029942616103) (lf 61029942616103)) (lf 3473717))) (node (node (node (lf 13221798021) (lf 3506545) (lf 13221798021) (lf 13221798021)) (node (lf 15637733513) (lf 8412724187497681911832) (lf 15637733513) (lf 15637733513)) (node (lf 132506252353681) (lf 15704342604) (lf 132506252353681) (lf 132506252353681)) (node (lf 69826438324271) (lf 8560199070791429079082) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1140957193) (lf 100067101958198) (lf 1140957193) (lf 1140957193)) (node (lf 106114751783085) (lf 1035944472997576788) (lf 106114751783085) (lf 106114751783085)) (node (lf 123159866671256) (lf 9150593983432754987092) (lf 123159866671256) (lf 123159866671256)) (lf 2040053)) (node (node (lf 48929945329673) (lf 15301640203) (lf 48929945329673) (lf 48929945329673)) (node (lf 1116998273120780440) (lf 126455380754508) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 123710025212113) (lf 8191029983444245594120) (lf 123710025212113) (lf 123710025212113)) (lf 3227913)) (node (node (lf 12953297049) (lf 1144039658134208523) (lf 12953297049) (lf 12953297049)) (node (lf 1630279) (lf 8265096208204882935862) (lf 1630279) (lf 1630279)) (node (lf 127008828350631) (lf 7969669061156398088212) (lf 127008828350631) (lf 127008828350631)) (lf 3260743))) (node (node (node (lf 10268778629) (lf 3359103) (lf 10268778629) (lf 10268778629)) (node (lf 1044936280432214152) (lf 136350985846904) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 14698569923) (lf 15704342614) (lf 14698569923) (lf 14698569923)) (node (lf 131407411994799) (lf 1044943977549987910) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1204243) (lf 105565331185718) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 1144039660147687524) (lf 1466419) (lf 1466419)) (node (lf 122610245066907) (lf 1144046255204073558) (lf 122610245066907) (lf 122610245066907)) (lf 16712130743)) (node (node (lf 12416393353) (lf 119852807847947) (lf 12416393353) (lf 12416393353)) (node (lf 12953575583) (lf 125355869110358) (lf 12953575583) (lf 12953575583)) (node (lf 6913024035) (lf 828743704692031500) (lf 6913024035) (lf 6913024035)) (lf 3211543)) (node (node (lf 2617548835) (lf 1080949682677350424) (lf 2617548835) (lf 2617548835)) (node (lf 99739700883462732043010058) (lf 15033958496) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1621357445551800420) (lf 7674728321559367811092) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3424597))))) (node (node (node (node (node (lf 548869) (lf 3408215) (lf 548869) (lf 548869)) (node (lf 11208532131) (lf 94568201240600) (lf 11208532131) (lf 11208532131)) (node (lf 129207314768067) (lf 16644571256) (lf 129207314768067) (lf 129207314768067)) (node (lf 136905372803303) (lf 8560181044298291658772) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 221195) (lf 3506559) (lf 221195) (lf 221195)) (node (lf 11611234467) (lf 954863187030343734) (lf 11611234467) (lf 11611234467)) (node (lf 46734814781461) (lf 125358956118106) (lf 46734814781461) (lf 46734814781461)) (node (lf 9372026984762366017742) (lf 1071971072872398928) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10134659219) (lf 100064618446902) (lf 10134659219) (lf 10134659219)) (node (lf 12282388643) (lf 1117021360918298730) (lf 12282388643) (lf 12282388643)) (node (lf 990912328639266970) (lf 9372026973210245202010) (lf 990912328639266970) (lf 990912328639266970)) (lf 1693419988264484952)) (node (node (lf 1270031589404983306) (lf 139646433067019) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 140200686117039) (lf 1008926174841929818) (lf 140200686117039) (lf 140200686117039)) (node (lf 15369789603) (lf 7674512144379207122956) (lf 15369789603) (lf 15369789603)) (lf 3408153))) (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (node (lf 15369281669) (lf 1035933477612863512) (lf 15369281669) (lf 15369281669)) (node (lf 6376005711) (lf 1035947773948379226) (lf 6376005711) (lf 6376005711)) (node (lf 13355938164155175485482) (lf 1071957876451164182) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 774704907479523466) (lf 1008889888475185176) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1433647) (lf 128655746629738) (lf 1433647) (lf 1433647)) (node (lf 52232775721031) (lf 139653278580836) (lf 52232775721031) (lf 52232775721031)) (node (lf 132507192074417) (lf 8560262142076933308496) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 117108525703317) (lf 12885524491) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015777091735) (lf 1573036) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825498701855) (lf 1103473178103300116) (lf 69825498701855) (lf 69825498701855)) (lf 69826438225983)) (node (node (lf 14832345229) (lf 123151745466379) (lf 14832345229) (lf 14832345229)) (node (lf 4765294659) (lf 1144039661221429348) (lf 4765294659) (lf 4765294659)) (node (lf 130307766132933) (lf 8559982881516640485388) (lf 130307766132933) (lf 130307766132933)) (lf 3162411))) (node (node (node (lf 4630683653) (lf 3506539) (lf 4630683653) (lf 4630683653)) (node (lf 127005875298467) (lf 8412670144302153367576) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040714439) (lf 1080992566315188330) (lf 16040714439) (lf 16040714439)) (node (lf 16175177957) (lf 828759099599880230) (lf 16175177957) (lf 16175177957))) (node (node (lf 1302667) (lf 10469687307) (lf 1302667) (lf 1302667)) (node (lf 12819226795) (lf 10469687372) (lf 12819226795) (lf 12819226795)) (node (lf 53332287348761) (lf 1035944469373567060) (lf 53332287348761) (lf 53332287348761)) (lf 2023669)) (node (node (lf 100615582834835) (lf 1138764) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653868811560468630) (lf 15033794656) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9371954918371161129118) (lf 134706147819630) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3227907)) (node (node (lf 14966579355) (lf 1144034160575987723) (lf 14966579355) (lf 14966579355)) (node (lf 55531042086981) (lf 119858981978166) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798886) (lf 1044936278015803404) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244351))) (node (node (node (lf 581639) (lf 3252619) (lf 581639) (lf 581639)) (node (lf 15637880997) (lf 100067102130230) (lf 15637880997) (lf 15637880997)) (node (lf 1080987069898670224) (lf 123159530176596) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507192090855) (lf 7969903263730184568880) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 5436219409) (lf 1409163) (lf 5436219409) (lf 5436219409)) (node (lf 12953460909) (lf 119857237147734) (lf 12953460909) (lf 12953460909)) (node (lf 1794139) (lf 8855473099850629562452) (lf 1794139) (lf 1794139)) (lf 8121147495)) (node (node (lf 119307280507029) (lf 15704342535) (lf 119307280507029) (lf 119307280507029)) (node (lf 12752142490) (lf 116559775973460) (lf 12752142490) (lf 12752142490)) (node (lf 15101305049) (lf 1044936277747367944) (lf 15101305049) (lf 15101305049)) (lf 3195149)) (node (node (lf 12953264273) (lf 1144046255204073483) (lf 12953264273) (lf 12953264273)) (node (lf 12027736550504854511622) (lf 1116992771199778870) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9076870068535266394310) (lf 828759098391920660) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3342667)))) (node (node (node (node (lf 286739) (lf 3391835) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 1053936881006100504) (lf 12013887651) (lf 12013887651)) (node (lf 1053962173196812426) (lf 128655746220108) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175145189) (lf 7969930269934786052116) (lf 16175145189) (lf 16175145189))) (node (node (lf 1269899) (lf 123154362793995) (lf 1269899) (lf 1269899)) (node (lf 8633859947400709554314) (lf 1035927980323160118) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1531272257522401300) (lf 136354072559706) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 9372026984762097385646) (lf 1044957171689521246) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10403111059) (lf 981884783385329718) (lf 10403111059) (lf 10403111059)) (node (lf 417829) (lf 12215222326) (lf 417829) (lf 417829)) (node (lf 14832853149) (lf 9371972933313251541088) (lf 14832853149) (lf 14832853149)) (lf 136905775456473)) (node (node (lf 10537361555) (lf 1008922871206674439) (lf 10537361555) (lf 10537361555)) (node (lf 17114325175) (lf 1080983768879988826) (lf 17114325175) (lf 17114325175)) (node (lf 15772442819) (lf 8781316788803793485836) (lf 15772442819) (lf 15772442819)) (lf 3195163))) (node (node (node (lf 1335443) (lf 3457381) (lf 1335443) (lf 1335443)) (node (lf 56628540137507) (lf 116558433779736) (lf 56628540137507) (lf 56628540137507)) (node (lf 7449731147) (lf 1026943873228505184) (lf 7449731147) (lf 7449731147)) (node (lf 131407411962059) (lf 7674755344256643710998) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 647185) (lf 100066027552779) (lf 647185) (lf 647185)) (node (lf 7449485359) (lf 1278028) (lf 7449485359) (lf 7449485359)) (node (lf 52232641470487) (lf 139653412798566) (lf 52232641470487) (lf 52232641470487)) (node (lf 1085498367919587536) (lf 8781650096957661364312) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 954848893111279762) (lf 119859653066763) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 135802102669463) (lf 119859653738586) (lf 135802102669463) (lf 135802102669463)) (node (lf 105785658228184424395685918) (lf 1103500665894404116) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 140204310388959)) (node (node (lf 2080595991) (lf 136348502523990) (lf 2080595991) (lf 2080595991)) (node (lf 5570650179) (lf 1080992564973011050) (lf 5570650179) (lf 5570650179)) (node (lf 9003074085041039229124) (lf 7453232280287582666764) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3178801))) (node (node (node (lf 11074084997) (lf 3309935) (lf 11074084997) (lf 11074084997)) (node (lf 11208532105) (lf 981868287690981400) (lf 11208532105) (lf 11208532105)) (node (lf 62128917192781) (lf 1144050657679884408) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 909828290939273254) (lf 1957999) (lf 1957999))) (node (node (lf 1433735) (lf 126454307283046) (lf 1433735) (lf 1433735)) (node (lf 16040583343) (lf 126454307012684) (lf 16040583343) (lf 16040583343)) (node (lf 66526426865689) (lf 8265123246295321624660) (lf 66526426865689) (lf 66526426865689)) (lf 2023651)) (node (node (lf 819738705199775878) (lf 1106006) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12416639129) (lf 16107536496) (lf 12416639129) (lf 12416639129)) (node (lf 53332690018385) (lf 1103512765085892696) (lf 53332690018385) (lf 53332690018385)) (lf 3449251)) (node (node (lf 10671595673) (lf 1080987063388209163) (lf 10671595673) (lf 10671595673)) (node (lf 125908377182403) (lf 128655075131446) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805726957799) (lf 8781541968785162420236) (lf 135805726957799) (lf 135805726957799)) (lf 3547567))) (node (node (node (lf 1630343) (lf 3449251) (lf 1630343) (lf 1630343)) (node (lf 15637815433) (lf 116559776546900) (lf 15637815433) (lf 15637815433)) (node (lf 6107603027) (lf 131955623329876) (lf 6107603027) (lf 6107603027)) (node (lf 140203907735783) (lf 999903583229689918) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14026940557) (lf 123156845821963) (lf 14026940557) (lf 14026940557)) (node (lf 132504104607917) (lf 1144034162589548634) (lf 132504104607917) (lf 132504104607917)) (node (lf 1558297154224209946) (lf 1026940568519524438) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 8523800663)) (node (node (lf 101715094462601) (lf 16107266160) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564735) (lf 1035944474071318612) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 8560262102494514708488) (lf 1859683) (lf 1859683)) (lf 3162383)) (node (node (lf 864778000343957648) (lf 10470227992) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 1035941177349128326) (lf 9371954895824997842998) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076870068535266164902) (lf 936849887495585812) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490125)))) (node (node (node (node (lf 1106053) (lf 3244383) (lf 1106053) (lf 1106053)) (node (lf 6778298403) (lf 819738700836945944) (lf 6778298403) (lf 6778298403)) (node (lf 42336231399437) (lf 1008922877649223764) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925227) (lf 7674584207470803320854) (lf 1925227) (lf 1925227))) (node (node (lf 1206973497100812292) (lf 85772108652568) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 130303739125901) (lf 1573020) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311307415701) (lf 128657893703776) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856913457) (lf 7969930296323065118788) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14161240211) (lf 1080963975187660854) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 981884785868357686) (lf 1499191) (lf 1499191)) (node (lf 1008927827197329564) (lf 9372026976508780085344) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 1121531563521933496)) (node (node (lf 14698111123) (lf 1026937269984591883) (lf 14698111123) (lf 14698111123)) (node (lf 140200551833759) (lf 1035951071141085280) (lf 140200551833759) (lf 140200551833759)) (node (lf 1603338648727339076) (lf 7674521151578461880332) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3326235))) (node (node (node (lf 1089541) (lf 3424615) (lf 1089541) (lf 1089541)) (node (lf 10847144912192639614982) (lf 125354526933016) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14027448523) (lf 1144037463540351072) (lf 14027448523) (lf 14027448523)) (node (lf 1071986469458690250) (lf 8560262110191096102934) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 647199) (lf 1277963) (lf 647199) (lf 647199)) (node (lf 4228243495) (lf 15033663584) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038939215151126) (lf 136355548954736) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1085497268139327664)) (node (node (lf 1237015) (lf 128655746220043) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 128655746760810) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025195679) (lf 134702523793446) (lf 123710025195679) (lf 123710025195679)) (lf 140204243271902)) (node (node (lf 6375596055) (lf 1008926169741606923) (lf 6375596055) (lf 6375596055)) (node (lf 15235326147) (lf 1144046258291196016) (lf 15235326147) (lf 15235326147)) (node (lf 9003074085041038983332) (lf 7305676342096147333132) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3326257))) (node (node (node (lf 13221601413) (lf 3441009) (lf 13221601413) (lf 13221601413)) (node (lf 15637815463) (lf 1143997876692238360) (lf 15637815463) (lf 15637815463)) (node (lf 101553901350691461298487312) (lf 15033172044) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 62129856897071) (lf 1044936279760633894) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1695919) (lf 136349911810059) (lf 1695919) (lf 1695919)) (node (lf 1369155862660497424) (lf 139648446742604) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 136903762026649) (lf 8486511196778003169364) (lf 136903762026649) (lf 136903762026649)) (lf 1859763)) (node (node (lf 13745439023113) (lf 15033491552) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711688377) (lf 11543429196) (lf 16711688377) (lf 16711688377)) (node (lf 1585320401457315920) (lf 8559955857719852957704) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3383707)) (node (node (lf 15100797081) (lf 1144037459110920203) (lf 15100797081) (lf 15100797081)) (node (lf 125357547602052) (lf 100061330112566) (lf 125357547602052) (lf 125357547602052)) (node (lf 128108608413863) (lf 8781559983183671934988) (lf 128108608413863) (lf 128108608413863)) (lf 3162439))) (node (node (node (lf 1188959098322862084) (lf 3187075) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1044931881714614408) (lf 126455381196902) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14698586323) (lf 15033172054) (lf 14698586323) (lf 14698586323)) (node (lf 140203907735727) (lf 1071964475802632260) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1450129) (lf 131952938975243) (lf 1450129) (lf 1450129)) (node (lf 16174686353) (lf 1035953269090599012) (lf 16174686353) (lf 16174686353)) (node (lf 122610379350171) (lf 1117015860944044118) (lf 122610379350171) (lf 122610379350171)) (lf 7986667575)) (node (node (lf 14563877013) (lf 17046757502) (lf 14563877013) (lf 14563877013)) (node (lf 11732696719070564040734) (lf 1144030865128407124) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 6778806307) (lf 6124985642184786214924) (lf 6778806307) (lf 6778806307)) (lf 3293455)) (node (node (lf 1008911880251703440) (lf 1026906487148806168) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 1663051) (lf 14228652116) (lf 1663051) (lf 1663051)) (node (lf 66527500755045) (lf 1071957876316946452) (lf 66527500755045) (lf 66527500755045)) (lf 3342673)))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 1597573) (lf 1597573)) (node (lf 15369281699) (lf 9371765728147973521432) (lf 15369281699) (lf 15369281699)) (node (lf 1495237412451287052) (lf 128655746220118) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1630363545429098570) (lf 891813891356016662) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 95118293049477) (lf 10200743947) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062946280693907620) (lf 119859653607514) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9002984002601856041108) (lf 126459138850916) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1657386792662138928) (lf 8560262136579375169606) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 5704458261) (lf 1572871) (lf 5704458261) (lf 5704458261)) (node (lf 11437512780695877238806) (lf 1053942379906416694) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332690001999) (lf 9150666053121420951658) (lf 53332690001999) (lf 53332690001999)) (lf 2007277)) (node (node (lf 14832345243) (lf 1144030862645379156) (lf 14832345243) (lf 14832345243)) (node (lf 12953575601) (lf 1144037462198173792) (lf 12953575601) (lf 12953575601)) (node (lf 128108474425541) (lf 7305604284502109274124) (lf 128108474425541) (lf 128108474425541)) (lf 3227943))) (node (node (node (lf 4630585349) (lf 3359083) (lf 4630585349) (lf 4630585349)) (node (lf 15503515811) (lf 136349643374616) (lf 15503515811) (lf 15503515811)) (node (lf 13893198023) (lf 1144039662563606628) (lf 13893198023) (lf 13893198023)) (node (lf 1071985919098699946) (lf 972878684917268506) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1187975) (lf 116558702633044) (lf 1187975) (lf 1187975)) (node (lf 11879702695) (lf 16107405424) (lf 11879702695) (lf 11879702695)) (node (lf 53332287348821) (lf 119852807929932) (lf 53332287348821) (lf 53332287348821)) (lf 811091)) (node (node (lf 84022336846697872777953286) (lf 139650862661643) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651925158) (lf 1409100) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140202699612319) (lf 134704134553680) (lf 140202699612319) (lf 140202699612319)) (lf 1148553160883421374)) (node (node (lf 1564831) (lf 1080983764853276683) (lf 1564831) (lf 1564831)) (node (lf 14161633475) (lf 1116998272918945846) (lf 14161633475) (lf 14161633475)) (node (lf 57731273252903) (lf 882806691430170636) (lf 57731273252903) (lf 57731273252903)) (lf 3359031))) (node (node (node (lf 1105927) (lf 3359091) (lf 1105927) (lf 1105927)) (node (lf 12416589989) (lf 8486511163792654336024) (lf 12416589989) (lf 12416589989)) (node (lf 131956429430990) (lf 16107044940) (lf 131956429430990) (lf 131956429430990)) (node (lf 110621361578709332567834670) (lf 936849889374634032) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 3288473613) (lf 12886310923) (lf 3288473613) (lf 3288473613)) (node (lf 132503030849709) (lf 1053958871507091540) (lf 132503030849709) (lf 132503030849709)) (node (lf 1117015867454554264) (lf 9371954912317672259668) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 2007269)) (node (node (lf 1261056275853262868) (lf 15301959780) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12819259563) (lf 128654404042828) (lf 12819259563) (lf 12819259563)) (node (lf 15101321437) (lf 828753600028393480) (lf 15101321437) (lf 15101321437)) (lf 3260681)) (node (node (lf 15100780697) (lf 1080992560946429963) (lf 15100780697) (lf 15100780697)) (node (lf 56630687883331) (lf 8486457137089800208438) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805726941383) (lf 8191029990041315360788) (lf 135805726941383) (lf 135805726941383)) (lf 3293511))) (node (node (node (lf 10268844169) (lf 3383707) (lf 10268844169) (lf 10268844169)) (node (lf 1400875) (lf 139649520730238) (lf 1400875) (lf 1400875)) (node (lf 14698569875) (lf 16107044950) (lf 14698569875) (lf 14698569875)) (node (lf 140203773485263) (lf 1071965575314260038) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1543675923) (lf 105565330522123) (lf 1543675923) (lf 1543675923)) (node (lf 450611) (lf 1053968767111741542) (lf 450611) (lf 450611)) (node (lf 122610245001371) (lf 1144050653250650198) (lf 122610245001371) (lf 122610245001371)) (lf 17114783975)) (node (node (lf 14563877001) (lf 125351037075467) (lf 14563877001) (lf 14563877001)) (node (lf 17114341567) (lf 128654404042838) (lf 17114341567) (lf 17114341567)) (node (lf 7181459491) (lf 7010429357724455305228) (lf 7181459491) (lf 7181459491)) (lf 3227927)) (node (node (lf 2885984291) (lf 1116978479696379928) (lf 2885984291) (lf 2885984291)) (node (lf 99740291179273090748661770) (lf 15302393956) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1621361844068098150) (lf 7969876226739257507860) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3473749))))))
set_option maxRecDepth 524288 in
private def p34646 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e8a1bbc2b703623d9c1bb879f8f3e219c3e350138da21cea808c52116f11f9e3e687e68f1b21dc3c6500f810a037c0218096a01b023c0e39000a01706f406c500980a23b6a803c2c90d21401622285f0846b019411a477581e20206034808081771dd405d500381f610e406c500181f63ffe21d80d8997f12cc65f42e185c203627fec2e301b13fee34c84549ff302247d04ff78fae1d627fac78f0fb13fce1a7833e9fa30eac7e84f819f0202ea7f8c2b11ecd3fbe3ec87e590f21f927f5c091057a0362206c09308191dbe03080bb0ede21dc3ac8077000a3da2178c2f101b13e1e07b81f08fb702ec7c381408ee702ec3b7877310ee219c3ac87db1fd60f82208c09308213fb603682bf01b13fa60d880871fd13fae00380769eef0c647bb4fe982063f9e18c8fa09fb33f64208409b8072026a7f2c75d0f553f8e071842b0e913f86211806107560f8a7efc06107c53f7607184310b7e1d227edc7f108a93f6601380d89edf3dbc05d47798ef202ea7ebc72706ed3f5624b84dc9fa702ec3b788770eb201da7e8c61b08013f3e3ae87f48e9301843a44fcd8ede02ea7b4cf690469218643d88610d8905ee02c817b025901ce03080729f971d743d9407b80c201ea039c03d00e53f260308f609f1f018401f80749eef01847c7881b0f4608cc00780051eed3e3e03087610f063e3a7c0cf8104713f1e3bf87909ef3005405d8f790e891eb640d87ac9f8b041c7e1c06b039605323eac8670fa91f863e687e08f2b206c3ca474d8e9a02ea3b8c77101753dee05d8f7b030d3b9e05d84591dce1dba7e0c2c30d5d3efe03080dd012e01d47dec75d0ed13eee081813e9f7311c428d84ec850302241404fb78fee1f343b64f5788de133c7ab47538ea620027dac4690aa53ece37287089f632204407c87b101d21b6437886c8eef1ddc05d480b9016209c44347fb90f61fea7d7c6090d6d3eb61a483a29f571bbc290872c9f5317dc7684f5f81d63d7a43ec87f10fa3d4a7d3c43d01b1028607480a08f4f21dc3d34fa58402170c11d4fa390ce1e7a3aec8670eb93e8603180bb1f0e05127cfc0f90ad607da7cec7a91f1a0b523b3c8790ecd3d8e7b182d49f2b3b0c4144f718d8a3dc44144f8590f21ea27c0cf850f3d1e6e0328f948e9b1dbc43b87648143023402580a08e871e6c3d187430e9a1d643ef8f809f371dcc05d474981761dbc3b987430e921d643ed8f819f0201da7ccc8670fb53e5e3d1881b0fbd3e5610082349f270eac25983e89f230364014814c9e1701347854f8f80e6000c09f4f8d90f21ec27c5c0931f1310dc06c4f839f0602ea3bfc8670efd3e1e3bf8f8590ce1dca7c1c7751e0e04fa3dac74d0f693e0600383e29ebf02340d18f5e8ef721dc3bd4f6180e602ec7b087588f2721343c94f739ee61e6a7bfc1af027d3df643b879a8f1f21e43c747d790ee1f5a7bdc78f1ef321e43b84f6f9ede1dda3c0c781109a1e827bbc13f00e63dd63bd8f7390ee1d627b8c87f10bd3dbe1198f6d8e9a1e8a7b5c881108321ec4204f698f4602ec3a687769ecf08041194f6585a63d8e05d87af1ec321dc3b74f5f80a6028242cc8850d3e1d463a888589ebb03a40404f5b8dca1cac762cec50e0d3b263728ec89eb307ac50647c58cde1ce23aac7550f893d5e2458f5590021c2c3a9c75310e51d5e3ab887c9ea71b943964f5190d61ee643d87b88eaf1d5c434870a9e9f03e40fa4f4d8dfa1b741a687189e971b7430987169e731b7479c4f498dca1c2a7a3c7fd09153d16378872c8f7f21fc3df4f438ff621ec4104f41827a0c72431c8630d891ff643787fc9e7f1be439c47898ea61e2279ec7f9101b21fc4064f3b901a21fc4344f398c0e1c523a7c74f0f860c7279bc6c5102221bc4314f358ff2201643f88049e670d9c1b4830b051d1eee43787ba9e630be417280d89e5f1a843914f2d84220b241474f2b8dee131c09e84b69e530b141474f278e521a7443e887f10a53c963838f238aa211a6436886f1045117e22f80c508d13c8636f85af0e42126a78fc46d09113c7600d803107a9082e105820906d53c6e1b3836b01220824163828e9e33111477b4f1786fe0d9a770c3b91dc13c56049843f07721042789c163020e04b2788c79b10ee1eba787c0c1018a150a786c0c501aa07c21f6c06f07d93c2e03480f102e60202784c7dd1e0f21343c04f0587de172e2e585d50db53c0e06580d100693c06037843f07d93bfe37c85409dfb03c40de816903dd3bee35786b705863be622480d89c0b10ec77b4ddf9c26377c2558e049def07042a1471b8df61c6a77ac0f1037a05a40f84ef381e201a40bf80809de305d409a41f9817e03340fa41f383f203040f9471d8dba1c72777c6dd0df21c62776c5651dd710ec2334ee981ee0bea773c8770fe13b9637c86ff0c293b8e161868e9dc3024c21f84089dbf15a4391455d8aba1c8a76cc09307663b6276ec4390a8b01bc1d883ee8a83151406a85409db701a407a80809db310dc2044ed788720fb276ac6eb09a21c2a769c3f90c453b4638485991d9f21ac415c87b10553b361fc84f09d97178c75b4ec98e123b1e3958ec590d23b0e43f887c9d831ba4264870a9d7f045c0cc4ebb9d76336c75ec4c119e93aee26284cb19913ae623c847b00693ade10682c504913ad628d847109d53ace5fc84c517f9) (ReplayFast.packedGroup 6 0x191439151158fa61fca889c86b0e1544462c385850069443e23b8500a21b1b44280510b8116022431142f185be0bc2884c6c70e45441e33b80d883a7078c0e980d8a20b049c24e51038c1a1c5a880c2890c7143fe2c185b0a1fb0a241b250fb8fda204a87cc2ef0d6543de104828ea1eb022c04290eaa1e7022c04490dea1e3189438390ef90da210a876c2e7074543ae227841ca1d31ccc1b350e79f72439640890e390da1c2a870c37f0e71437e2b98624a1bb11bc27850db80ca1f7c7cc8f6d1f36002c11a50d9811a03ac06c50d780ae028a86ac3ab21a70f8c7fb8076a1a311140dd90c509fa078c2a14fff838203e47ff50cf80c612cc4328f090289433601f90cb81c601da3d1c5890c6d0dd63bb87a306e9432628581990036028a025c04b01453e360878f8ca18f05a40a650c589fa3afa861c6950b761982860c1b5063204fa833c0e1008a419a838c64320e13e760ff8f9ca17f1d6403b4f6f810e019415b81b11edd42f60de839f03ed42ee25481448647053c1918ed6a17307240a6502b8d52119a2c8c59120553a8e27385429d3710ec2a44e999d36109c2188e989d373a8c2128e9a8bb317642ef86daa16f16e41f950b184020ac414187ab1f4642c285ac053014542ce3708722a1630c647f8432f8a2a1c8a191c323065e0ef61de83bb0db53dee04482b31ef542be7b98234a15b0c647dd8781046542ae7cb8234a1533fec1ea5039834e1c8a77ed0391df9429e42490a5902213aa851c6750e6d42867b98232a13f0ec476b509d80d6072406c509b8aca07da822c2b12089426633f8736a12f160c2d750958cd218ea849c2e70141402e035900a8d5b1ab4391509181ba00e403a508f81ae1182846c1b1030d422e1cc830506d542261be80d8a10f0b040e690009df3073477c50858d1e1a34841c5890c7942061d383e0a0ff19ac06c507d8f9a1e9283dc10702a541e60a6907780620fb2827c449209d41d615585bd0d2e198277cc2cf1df141ce22283f2a0e3160c31e506f8c8218f2836c107029941ae1d89069888a0fb2827c735209d419e20c80989b97372c2df8dd4a0cb05ac0a850638f0208ea830cf070029417e21c84608d571aac391505d87620fb282dc5ad0e4541661d883d4a0af00cc1eb5055800e0f82829c6dd0e45414625981449fb7209c7ed504f859e1a3a826c63d0b061644115504584024112825c7350a950a6e14d8722a0931d7403b5047888e1512822c7a70505410e0278080a08310e41fa503f8ae23b4281ec2cf2077111c06c503983ee144c0d54f9d85523e7414150378e6a152281ac735059e0e62819c80d09d5408e1d883d6a00703bc0524ffb876e0ed436d4fe980aa0a6c0524fe38366209a7efc0751eea3dfa7eec8250aa13f4607c84609f9b0d240fb4fbf80a6068c81143458f3a3e14141433d867a1b4c1a24fa584723e5e7cb83e29ed301947b44f8180ca3e02782c06f1e093e4e02680809de3039c7fd487f81163f8a43dc2ab1fb91d0e033874286ef01941bb487981ca114a43bc08b1fa121be15b8fe890cf019c7d24865885a3e4a431c0851f7d217e7598c0690b701bc8014851884a3f7a04dc0850135213e02c8ef080ef018403b407980c201e203ac06100e9061e0438186846701941194189810e06221f2c06707c90f8e03383e2812f021404b43ff81160ffa1f0c06707c10fa603383e887cf019c1f3423780ca08da11dc065047508e60328238828b018c0a2414180c605020a1c063028504fe031813e87fb022c1fe4099810a0262426c44f08350a0e04482828803022c200484990de218a41bc86f106d202643788088f8721bc3e1482d90de20b23f5c87b0fd51d1e4338746904f21dc7e6474190ee1d023f1c87710911f3e43b87e28f171f3c3c54825904e209240ac8271029200641388008fdf209c3f7484590b6211241cc85b10711fb642d87ec905f216c417474b90fe1d2a41fc87f107d20ce43f88328f9b1f34428483d8f9a20f240ec7cd10391fde3e687f69037206c427483b903620ea40cc84d10311d1643c87448fa721e43e9479990f21e62362c8650d891d2e42f86c4802b1d2c00a47478e8e00523a2c74500291d063a080149fe301947f84f7f8206018c7bf4f2d81223cb2794c0911e5140c62b18f188e371b7438d4ed780de3b5a776c0f91dd9102604984088153023405440a5811a02922d8c6df0b613b2e0368eca8817024c205440f8126103a124c06d04910a3e048828e8e2b1b7438a449d8dc212720a5c06b0295054e0358152814f0234053414d80d605322d7c6df0b5d16de36f85b68b671b7c2d945b58dbe16d2251c6e10945127e370849e89371b8424d44a18dc2128238bc6dd0e2d1c6636e87189d7f023c75f4199811e06621f8c06f07e10fce03783f29e731bec79c4f0187723c02817c0511de53ade0368eb6a05b01ac0de816b029540ae2c78034a053041c0a7c06b029d409e32086b6a04b06f40a8c06b02a1408e07580a3811a028a7c6c06b037a05a40a547a99f1a1ea27ddc1b100ca0c647dd4e058aca3812810c1551ebb012c0348f5c87df008c01883eea03f1a9480ec56b08cd406e2b38722a03307042b181f087eb01bc1fa47c78efe1f1a80bc563202b07042a44f678c8a0a823e4c6690e791e8e40d87c88f3f0adc03281b106ea1e7c7b347958f2a)) (q (ReplayFast.packedGroup 6 0x255c4a1844f0c2625aa93fc5bf1d1d49f637e834d0e2d49ee08f848ea4f301cc3ac8231104d483e7e582d49ad70dbc1a3495b81a203344ad4d5d80de01ac0348d6d1aba12ac6b545578aae0d5c2ab80cd017e0d6c0fb45578aae483c035806f1d1239ec71284ab129d483e06880cd0e32256e37c85488aaf256c9078556a4ef08ec3c08144a41f034406685488aaf155c0aa80cd017e483c06880bf08c23a1293ac0bf01a21182907c35703ed35966b28e2502ae37ca2abc5570e26256c06880cd00da152472a855712b649d406680d10a921c4c0378e85241e39ec2e18e90a4eb155c389895b01a203342a480d1017e3a14233860712c1155e2ab892103ba22d2938c06f1cf5226e7ee872c8aaf256c25e88a71156226c93488990e2e1b4c450855706de49c22abc8a7019a02fc1b3818503e2155c0c988211146203c7dc52719e8a3f767ee8886a4d31bf438b489b8e22488c44d495b92b61be49348713244649c2939c06f00da19bc2f75271819a02fc0fb526f8a1e1c8a936c06d00d60e3c935c305068d49a637c871712b6034406680bf00d6184c2338e21113a07dc930894f027a240a4adc4d706b6256a933c64b0b6d4996037806d24c716042f6495b81a21be405f8027002e1c5c931846712b618441ec495b9ce62524308895aa4c71be47a5520f81a202fc907526180da01ac1c2833c9e6b11b492f8f351e55497e08f9164a4bb18cc31a85e6a4b70aac7b447438e8608d292cc30506cd495e0fe9255857208d2929c453209341243fa5251803e009c01680331d72127a927c44707e9493606280c30e6a1a42925c3b3081149263808738a48f13a40c44fd783720aec7eb5245835e040c0a2524380c606dc3bb524187821b6a91fc163029948f627f8ee0a4770ac411d523980b60f5a91bc11302a548d60da8144a467110c31783c1081548c6422881293ef27dc08f8ada9f2301ac7c8522f90d620ac2cb522d8cde48ae37f8736a4531b9c38346c18d820c527a8c5730b2d1ef638083850e751af62fd86bd105e166435c86c10e123d4418a46bd8f7a21c418a86bd0e11489e0df9192a44b147491286bf0d76187c7b58728a44b14748bb92208b371b9438344878d7e121c2cd522386ae1c5a8a0c5b10b5e01748a051458ae6451430f52218a3a13aa90fc6510af2187a90ec0570151420e04980912105486e1d1921985a21a7a42bc82d10ad485e26b8718a15f42bc03b5215900a12da3e2c6ff0f89365e049808f0a1e14126c9d2151b2e104c6c95215882a105c71552138df61c5a908c13d1c49483e3528466a41b3b0c39550958c824252905c3c724131b14903c8010911481640086c4a4070bd435b52018c7a18fc320868ea3ff193c39551f78a1647da8fec64f0e7147ee046809105de479a8fcc5730b3147de049808f0a6a14128fac3f90c3d47ce1fc84eaa3e313348f7c46f0915230e049808f0a1a47a244bc897023e230a7a0c6f71e8147b623684c3091547ae1fc8624a3d311dc28345c98b921b6a8f3c6490541435621590d48eab1d5438450958126024484a48758dd621d23a7c74f110521d618e870b0eab1d5443a51e58a3a13b28f1c8491105478633486b2a3bf3dd409f51dd841e084436d51db8db608441b551699d6a131428d880f22d1476604482a90eed475e2a480c108c93fbe21583ab07d23fbc20051d580ca07f43a051d3885e0eac2e183e8a3a3022c2168826a39f0adc0dc8f9aa39b1bb439551cb81ee47260df80d8a38f03dc8e2c1c101b1470e22383f2a38317ec65551bf8bf217dc65151bd8caa32da43ec87d10d146ee2b98ed0a37317ec8dbc59d236b3b3c38451b38ae6166a8d8ceb704ed46be8c980d9011e0daa4adc943078e256a8d6c415082636028d5d0ef0c4146a634f91a78ea221c28d2cd8902b635c27d8cfb109d9468e204863ea34303e40758d86a33f186c7ce519d8072105404c519b89d20ff27e3c1571f8d46662f18248a32f3f3c22a51958aca11828c9c091058e03628c8c0e300e9463e07f81031ae546363a2875a8fb7018c3ed4fc781fe06bc0c38fc702813f967f28280a317017401a51898b16461e38186da8f530aa416987a90501461615481ff0505460e21985bb07c5460634c82d6a2ff070c0878152a29310fc8a4517d8c4245ee1b7917984fe0d928bbc815110e204c42286530c3e45d635c8728a2e70a6407680a4a2e30694391516f86f20c141b2516d88923b8a8b5c4d90e3945a64108552a2cf15c42cc516588da12fc24551638b8e45864198828a2bf12fc8aec5211f56456e2a99159904a221a8abc3570e3945562888722a207144424d41358dfa440a097c135003604ba8a9c6530e5545461638398a29f11dc24d514d8c821c8a8a5c3590e3145261dc83f4a28f192c39151458b2e450e416884287b7191c35b43d387a6007c1ed514187660f5289fc7150d9e16c287fc60d21fd44f640987ed083d44ee28e8552a273143423b849ca26f1fec41585970d7e1222279c52909e544d623687fb091144ce23b84a0a2631b7c391512f832606aa896c2f50d61447e88f9128876b1b542d885af00ba0ed41ea512b85120daa894c6530c45449e2c18636a24b1b34391512386de0d9a890c50f2235447e41f87e8a23b20842a8511b8326140a88cc51d09dd3d1e043808b21ba11bc7a38810a22f) (ReplayFast.packedGroup 6 0x2124421535b83d613829acc65523994d5e0dd80d8a6ab442439d53538b7e3b129a8c2250b694d3e11285b6a69b2b042fd8abea697132c25f89aea6931b94768534790d61c1a9a2c22505494d0e16486b4a1df43bc8945341897e2fe299fc2c90d614cf639e873b0dfe4bb299dc6f90e754ce626584bf19014cde25f8a30a66b0d6c26e5333837607d2998c2c90d193ebe7d78690a4a70394929432382e20c8a7bdc1b11ef5458e2fa9162934b17dc4d252a38dda4a8a8c0c0e72301473e03291cea3af10ec8eb50cf836e433a861c4332185431e0de90c6a15b0adc856532f81ea3e4a778c4291de14cb636b8366a58f191496350bd81ee42f2021c043013148963299224a65706cc92350bb836e42ea8e0c5f72381472e16091caa193144c86444f388e213ca43bc42b10ed219e15a886690cb019c43253158a1e4c52986c50d26194b4e21192d2a59b071c96652bb838e4aea91fc1bd247d485e1ac9216a65317d48b35199859a466281ac1cd206943fe32390fe8137037404d51278c86449a862c1c721893cb63188f2ca64f19243209325264e031405380a52626007c20753278c921904992840d08164c4c00f80a8a64b25b498f80a4a6471034205847726430ecc250511b881a102c1df911aa63f007400f931d851e035c205531b8e421cdc39e86d106c6140a98cc5c30e854c5e043808b0112203441f90f30c4a26e435f84f0a62b064c28253138e424bfe0c991fd8a061b641b5496d8186031414780330815107620e896c92f3112416480d892db2394324896c92d3113c2a8495d811626ac75a89bc92971b4c1b248f5a3da1d4c760488f8dd23d548f646238c4623cc32188f4883b10744b4864511c9188e325864513b110764a28721010e022c042862311ca192c8fe8843108e21b43f7881521ea107c20e83c5089a223c98a83c71246252c4eb899312ba126c235847709e226da4aec4bd12ba4bfc4e9494b8e4225e42b681e5097a252c46b92ff8bf6166a447c62311ca192c8fe8845110a1464447893f0ca61ca4377892ca3fb022c04490f322522772447c9450c462394325808b010a211c42287ef110a43d420f888f0ca625e2447c9590a3225e439492870de21bbc4d8895d1e9a07944574623928a022c044888f0c96237c1bf92ff262e21cc423931323fa188a98bc519010e022c3f7881521ea13bc477853511d94c4e37186ff0df2258c47c93098bf21c2297fc08b01121cf439d864f0dc61bfc37c862312c623e442185f9134f21b4384488f8c2e1a4c4a2808701160214044864d26121894421884710da1fbc40a90f5083e1074226888f262a4bfc98984f108e2269a98ac8cd126a07944e453138e420f1c97f88cb136e264c986c19325ad4bfe390856d097a252c49181e525fe235a447c08701161464277888f261a24c446589b706fe064c988c739261f1b4c78b488f8106112439a930d111e24c446589b70a7e064c1b481e1050a0362986c535119207944975309810e022c04486bf0af215cc4b189350dfe0dfc39c873b0c9e188c42387ef102a43d4278930913914c2e30187170bd2179c222905d049a16ca4aec9591297134c4ae83c712954c2629a89b8a60f0c1419f530586b61c728f6c11f23d94c0e2698718a603182c4ad52ff8bf61c3297ed0e51d694bee1ab895aa5f31bec91150e18dfe438297bc38524914bd64b08236a5e71b5c2f652f18b06190c2d843e5874e0f92977c0ef014d4bb622182c90c661a2a3a1c9610e854bae22481cd0e6a151a91dc20124754ba602c8132a5cf0f1c8d94d1d8a221272379c6f30dd21bbc68e52e58e060fc2971d2e1195e194465a52e18caa194c65452df947e17e451c52dd86d60a4478d52db8bea17ec65651bf994a46fc64f48638072218a074c1fd056e08ca025c0e900954b665368a75078e29ba96bc4770a054b562c680349d8b1b947628728a5a70ea420983fca5a317449274f29841a3ca2967c0490b2a0f2a966c44109fe151a965c5132531464601d9190a59307241cc4689840e0922343c68701ae1a22963c289053d458e2b891670caa458a773c2ad01ce1a6c77352c5883201140708425074e4b1484087d91f321f4c3fa83c9099a114a962c419008a038426184c70792445422952c38986131c2648cdca45f014404049a58dce15c49178708932326944c884c51311269626584c113494a4e9498708914f229c25f88a0a4ab170c92a52c188de122295fc7570e514af63ce82329d47158475152bb89fe06628ecc2810f5a4762240c4810db54ae618c890aa56f13540f752b5836e4ace2598140a56306641b352af8c5a0a3a956c75900e94aae2b59274a55316042d752a783fa08ca952c19d01454a8e32a85c4a5431ba4385529f84023da23cdc2b10f354a7643e8fb2a5371e643d852998c921c8a94bc6f90e294a5633c8738a4db064c92c42058e0249b2101c20504061d2a949c74b10d14a462c085b0a51f1f943ce45ef856e3dda2f5c5ef0d9e17aa946c00d07d14a2e35586ad04f54a26917870ca50f1b943945285873a07da941c1fd24b549ce37f9272a4ff0344013927ea5031434391527f8c82102a938c3050685434e1a8926892c3004c00290d28aaf155c490495b8df21c5a2abc3570aae1c5c37d895b12c249c4036927f1ca925ae32385ae928715c42cb45578aae))) (q (q (ReplayFast.packedGroup 6 0x503e08f89eea81b3ca498346078c0e1c5aa05c2c906c93ff617b8ffca8131bf430983510e2d4d561228ff285bf1be439b421185be08449aa8a690a1e442488d53f1889a193c35744038dce4fc2108c21125fe0b7c2018a6ea80f113432786b2a6fb0154054440384224bfc16f8a7905be084497f93e308064fb4205843708864c7498f8a7d088610dc36f87230d5e13e42f9836906de29fc9be8a7688070b7c10892ff07ee501c9f183f714ea29f453f92d920a629a427c916f08060dac1b48a6711021b5c1b786f10e56193c32d938914ed501e97f8a7514fe4b643728a69080621ac38584c114e1100e2b9882b10823d44201861ea80b1b4c91152ff8a1e4bfa920c3bf2481500e17a8aeaa63f1834357531d8c024dbc2f5824b0d693ebe21b84430fdf183c357441b8af2196c30f44038be6193c896420f9f5e4c7c9928f290126446c0c980d701aa100c781850303563ccc10786d1026248fc0ba81dd06860e62108c2df04224d8c537421185be3ebc108827f07ee4c749b18a7926c629d486f8843108e20b43f78a6d25b2106aa00c44301b1480e381930688373d4420d85f3089a480a98ec2df1f5e0844992827f07ee2cdc5948b33263a29a29e9c46b09154c761e390df0a1e064c0d588430a06046c3fe846b091947f621b84430c261aba7d7c02f00624c72108d31f27da102c781821104120f542da4ad580aa028a16fc09326c62b5416f91fd20a613e41b4836b060a4f4c7d7937f0816009c17880d9054203bc30986b69f5f0b7c7d78398a7a7030406a840b003e028c9e951fda3fa4d8ca009355153550068fe936315aa3ebc54d51fda6c647f49aa8aa715aa4d8c16f91fd12960e4ca00935527d248b45558aa1154a2a0426585790dce0bfc385886b10c211b454e54018126142c884840b004e0bc486c82a0a3fb47f49b18ad51f5e2a9a8fed40126c62b547d782df27c62ab45558a991542142c58391fd0d9a1b1c36486df032a0d9455183990ae60f1ca0193fd09822a72a01c5f30bee2a9412285eca8034d8c56a8faf0a9a500ca0042df8186035c16f840b0542007c0514faf85de2bac14f82a100aa028c06180ef1f5d500e17593dea8034d8c5509363154e4d8c5558ad526c6132c5518aad153215cc1e393fd0be60bac14f82a10d6e088c9ffc0ef01454ff62cb8ecf0b354fee400848ea7f34b9c1758215053d2b5656a82eb15d6102c9fbc3c10c1e45029f7c27d00960a929f6c3c107664f9e30785aea6df160430085b0960f142c3914aeb886e4dba56acad526c62ac256ad3e726aa0bbc56a93ef0c264fb256ad3f727ce4d54177827f26c60fdc56a8ad1078e2c1c58486e515d61c2c43587fb091e0c4c9f9c70b10d620ac3fd848709112b5686f8843108e20b43f793f310da15cc56a8ad70dca4fe454282ff109211b456353f986f20e8c1a5870b099e27c29fbd36315714d561bf93550e7613e498753f5886e102a9f9c3c725ce107c10a809505494fc62fb8708a7df181c97c53ed8d6e1ac421b90069883269462053eb878e26929f4c38f0e021cea9f3d363153609fc9b183f7154e2a8c54c90df078e210c423882d0fde4b9c20f8215012a4eea9c4c6072711343617586b699f3343425f8cf8a7cb0f1c78f5189860a46229f1c3b9087e102a9f0c6d906cd4d8e287819326c54f7e112829ea6a30ecc9a853dd8332422a9edc6d306d5252e4a5873aa7b306ec0df8368a7af3cdc91053d586ca07140cc53d385d60a827d7cfaf21f14f460498eb9093612741d993cf824a00d29e6c6e90dd62fa2990c093006a04b499053cb8be60bac35a53c99926134451b53c781aa0e62234c55308d21c1a677c52119dd4f162fd8cb2a737007c1d9939aa7871b9487153c186920cf29cdc49b0942135c610c10902592efe6158c45186a30845df846f27354476407911ca77f132c64953bd85fe0c529d8c02727614ece23793b29eaf047c7ab53bb85d60a929dcc83f10a54ede3758708839f073c06c53b5837e0d9a9d9c70b10d61fec407848b21ba046c0c281aaa7630344208473f871e1cfa9d7d2210a3a20544438728a52715e437392928e7f1c0439f535d8af21bb49ae53ad891a4eae4008830a7531bfc2f853a787820ecc2d753a5842208242d84ae78a422b9a9d1c6e509964e868729220a73f17e49c5935fa6be220a75ec4cb1d794e760e1810f03314e6e75a82ff273315e479b46c38d86122a99ec37f26794e5e2fd869ea72b061492cc37924b12bae2608aea934f269c421539390d61c329c8c36f030a0d9a9a7c611269d4aa630192a8a71f210442a869ca71b180c97c538b8dda195439453898df6179a9c3c6530cb632aa713c13d1c4d4e16329865b19cd4e0e28e85211981280608f8a00a66f133499b4fc789663f1a9c0c4c518c930a66198c491832312c9b88c28a44311bc910537188de48843729370a6ff1be48514f3d88de437479e8488a2134424851537d8cb63b229bdd13710d54de61c79258a6ef1b4c1b3537584d21ada9b9c0e71fb54dc679d8708a6df110c3594f559eaa123a9b6c4cb091d4dae17682a4a6bb4d74313487d90fa1c2a313c5790cb6189a9b4c2e705494d9e9708cb0a6cb18142d853638a061b2c3914f5b8ca63d6a3abc7571f554d8642288850e5537ce11485b49bd737ac6fb87271be54d7e4368fb2a6bb) (ReplayFast.packedGroup 6 0x29e4369836506d60dbc0c28cf9101e2da4278847116cd33e63e0886b06361c2411685f30bd5313e6248b6d16ee269c5b74c498c9243e2620c211002a10341888b2a986b0e641b249a78dca17dc4d3841a86db0c141b64c2da36a3d42613c4c525f9121620d8f6b223500561088a73002a0844613848498570bfc9054485890a00549168933189230ec60783c71881121600a8933042230ac539848498570844613d37f081924ce108837f184e1cf2313d2071061121610884850afe0054206840f01ae03140198031003e2efc052828f21461b8c36980d5245a0fdc61587210ada0dac25e81850332189c4998b911e7a0f1c6084c2b94d2144c8844bbf84220c442064485977e1212613c44308192efe1088a738c8e3eba362c37f0e7a252c221867727f61042242c01527d248b410883f7081a103c06b80d50886428c9bf803300621cf436986e306fe12143908649264e0a3c1b5818503321b145df8933099613045bd4933926617dc9d98c26926724cc435870716c62e444b6c3c71e7924ce40790dd165d1b1631393bf19f1189e5d293b3171112161088015081a110c39e837f081e00c4019801f086e2bac35793e901aa054c9bf80c501ae0bac147826d04de136c242818303ed121685186d3026644240cf836a8623192461a4015842200543248647081a103c21b8031003e0ecc24286c5285204c41888bb31942061c5c68a0f16fe047c2948e0086230fdc1088f15002a1c8432493270c8e103406b80d5086e103c018801f006612141e084430d8a4e24188856d097a0a3c0498627126625b41e381e503323ccc1cf86b50be63d44414883f083629da362c211002a1c843249327090a103421b856d097a035c2078033051e007c01880d507ee1b149ad896d92da077c09881ab030a2cbc79e83c716511b1610880150c92191c2428311174a2e243728f571eb22cca242c0150c922d341088015081e0f0420684431e2a12149c4864901ae00cc147864707ee1b14499857314e650945a2846f012a2c745cb82ff0de24f5a539cb2f012a2cd2499cc87012a2e82362c64916a5121610880150c920fdc2428bb3185a2e32242c3f70422005432493270c8e1034221840f0066035c14787211266035438f8a73185645bc36286e5240611bc627857316b62c641e382ff0e9612143fc848ca4072e1c26586e516b22c5c1e382ff0e16121443587fb26d930ae019828f07820efc78a8c2b1a2b46241cc836518531b4c53cc6090bcd29ce9018ba492670fdc20680d7081e00cc1478b3d22de2e4c5cf8bb914fe132c59286eb2765005610889330029061e1e38c5c802b005453982111852061c5c68a791761312e08f848a94f31b947ab8c4b03ca29e2625caa703be28a2614cb0903ca312a539c015042229cc1fb8bb3171a4c4c6148d14a6272e6437292210a3a132c9b88815101e17cc4438821188b1ca49f88550985b2e64614d3a3176129ce1088015081a10dc22190f907ee103421b8443279630a200ac015042224ce8fe840c8c4f2d645ae809588de15e432d86ed0836189c4218881109230b4395401584223ebc10880950afe061c00a457f886e103200ac3f7081a103c06b80d508862bac0198031074a0a3c3578311002a2cec295c1e514f900562f9852b05ea005425e856d0a2625b2295cb2f03ca29ca188ca7f03ca2cf20c3c2111889005623786e50b36438c435886910221fec98b84eb21ba122c2958121023a0c440c388610f2615fc2b98933002931162068c3585d62baa615c3f7262630ac6228c34a6270fdc9fb8b468c4f15e4237880f1082218486e93130c4d4fde9d18b2e988b488428e8815110e311488dc65b0dda1ca2618c59b10d6505c6184095812a08449fb840e812b084488d80948d8b2e4423793eb0ae6204c40a884521be09fc8b78b2305fe1bc436253a185fe218488952e7878e44da901cb8927462e528bdc2452405313e23785730dca488428e8811102620544248845110e0bf486f917b1ea5025604a821107ee2cf45978b3127462cea61ed08b1e650256108809505de304e575840c812b08446098094985b0dbc17e836498270fdc20684370886304c61a8c3d185648844088813105a211486f827f27f23042609cbfd0dca132c9d08c250ae630341e393cb27f9025610883f7189e30dc61f84cb185a304c23783c709121ffc41787ed108a4b9c20f90df042a025413f82a2a7f700cc147531384fe4c4a7d7d3ed1f5e10429f5cb9124422e729eec4430d5d4c4e0c282fd06d5446ea01840c92db06649ee836884230844390931327f6507488d896d06fe2a6a98dc4b31b154c4e10893fb0e4250744b6837f0e3e50b49f5511b8e424c4c88d844326354fae3248b3b245a1924a178b2927d62cd2a17c6470c922cca4b6d27f0c92024c39e894b088619dc4b680d8a85b1be499d937f0e6e102c91983bf0a060d8436d542b86fe252aa14c72109b215b2a10c83b0fbd4fee1088649284250a29f9d3fb106112161e3857306264fcc97384851ee150a63248a6aa84f0bd435a5425860a45bc1bc86fd069a3ca419f54238a421ca2a10c721041e4c4aa0fc6fd069a0cfaa0ec1950726404c2814833906621a27d4c5710dce3ea2a0dc2ff0dea1d2aa0cc2f50745505e420841a9f833f0435b54158c1e1adaa09c4cb156d50461a984dd0e29)) (q (ReplayFast.packedGroup 6 0x1bac59b8aa1165e0fe4594473f87f233ba23dc6df060a0e3c380937906ca062c39f828f23ba11ec9f4473f871e0c141b280d70592150c39f48f18a2a2ea49e58f3b11e24f5a9f6c2bd051d23c65d48b3111e22e741bf8f3f0892150c9f3c1c719ed4f5e79d8ba916622e7437c937ea79f184494b4f3b9752145479d93cb88ee230c98681930a7a141c20580330d8a1b4c59893b186fe3ccc1b4938d85921ce279dc515271a14649d884a1024e2e645c38b5b14162dec1fc84711d823cec27553b3860a0e3c38089a7068d4ec69c68ba927360dfc598539b8db21b441b381c72723150c54fc4490e7111ee23d86d90da214541c7937906ca071c7948347260e05340b88a9ea71b14545d4938d0942049c5cc8b31170e2d6c5058b7b06fe3b044a5873d10d609fc32788411da53cb61b28f2d0db54e365d486d116624dfe1bf873a975314545d4847711864c340c98507088233dc2a453278ca6113c99353718c8e4f9a9adc3b308154d563299286975315045d4533d8dbe0c2c2c386daa63f0fe49124ba997522d4a61fc515187d33be28d911d1d692ea66778ba91e2a4c7c5a25321889e32325d4d32119de3c545c6851d175145f62278cb09d5715e432d917d23992ea659b8baf17622d7c227938d0d0e2ea432a845f1d554c866778f1526422e345c78b590ca6113c5bc8521098a4c9e7ee9286a6432d3498fcb4f244a0fe459f531d8e0609142c086050bd133be6778b9ea62f1c0c9aa4cef99de2e1a989c6d109221c5291cc379060a0d1c983834b029947f628a86d50b0e16149e784a099df2e6478a8b9b16b60fe46774c3d8ca60fe47698c3d0c3e09fc1b786bf06d2061476651798a524a1a8bbd1a91f65444e1829178a21317b42f490f9888e0fb278ac5151a2b191c8984cf781a607347994cef96f611c4294917709d530fe26b8a9e987b194c30f86b90e5530e63059212986f143c99281aa8e37182c38d4c3184fe30be182838f06c930a61e085ae984f143c10792fe984b45bc1bc940c97e704f41ab8e24977f0ecc2074809901220425d0ccb10bf63282599d33d28552c7637286eb17e50c467948ff2802b48e42068311002a2d3254fc1270945085e32786b0832b131463e4015802a085c0ca851109a615b421b857f081611dc1d99102832b065410b840d081e007c1df8033086e110c67c91fd0c9208ac06b83c11e2a4e24627824926fe3d641fb8b5316622cd4242851d165d197628e8cee832b005423b850d0a06065410b930d2736102c21b844319f2481c26b80c503e1085e00a86e1012648e49d882170a2215fc2b684d5081a103c06b80d5006600c400f83bf0766197499084a103361c8c324828f0d8a3ccc84586d32145085e91c840f07660efc00f80332762005454f9239081a110c21b821718922c7210bd239002a085c20783bf07661454250812700664ec400f84e327a129f612a85ea842f085c53e458d8e06163436d4b1d842e2aaa551c5290a3a33da54fc51527a229ce250812709c5269e79483648d8b0dac1b382c7051d085e91c93b1002a2a7c206840f086e110c0198031003e0efc624865d0d8a085a32ec51103ca07ac9904217881e00cc20680d7086e110c624828f22de0ecc1e083bf074a007c53993b11e2a1b841fb8aa30a2a4f442508723097a046c20e8c49166615cc6248ba10dca269c385886b10d221b43dc88410f7e437c30f865d163a0bfc4308315042e086414087ab1f461e6c18f8063020a1d1a58ecb1d162e30a458c4ba198922d4a599cba70dca1c2c435886d17122e544208bbf08361b4c53c8ba095471034207803307660efc00f803127622a8c390940295474c84250817709352a7e91c93b1002a103420780d70066007c1df83b31546428c3698a9f0a2243e4250819b06d64424324828e953f428c37183f7153e14549e89109097a1924550c70b10d6203c5988b2f1d6a2cb254fc3f715422a7c6138a9c954748e420783b3077e00cc20680d501ae005437080931546144487c84a103361c8c324828f18792a8e91c840f07820efc00f8033081a110c06a80d727623c5400a83f715462ccc28a93d1097a302437289a722261b8442090df04fe34546004b3380621b840cc8aad134e2a948c4839926ee29e2551d239081e0ecc1e0801f00661034221843727623c5400a83f7154614549e884bd166619246178b3307660f041fb8c310dca1c2c435886d1082106c1e083f7186e309461c8c2998522efa61bc649263a3002618c64927ce30fa617cc37185e4c742d785f318612cce1088b329547103422184371e2a0fdc5508aa3155a2a7c323931d0a3a121455250f981aa144487c52fd8dae0d9295bcfb50e1548e600a86e10a1a1c8c324930d14d5482e7678706a40f143423b849b22720ecc91c52038b0e087c2d851b58c8e160430085aea1f3031421b92b70ad93ebe1e2811b09413cf6370864925013106286847700ba01642504bbf8a3a2044441911912674e447a942118c8e4fb200ac01504222efc5b842119266084479e8c409eb3184c1ab82f504e93cf62068443086e184ca134e018cb6106c7b591cc99f3191c98f4c4f8dba0c1437e86da926708445398c41126600541088f15081a103c06b8437088600cc1e08c49051e313c6248b74989f10dc221916f18922c4c37582ff086e110c62483f7189e) (q (ReplayFast.packedGroup 6 0x11b4904544998ca131c517544798ee130c51a544581aa07daa21ca090a0d510626e8718a853113c2ac4ec79d8e1c2aa02c6e921cd4e6606a8460a617160498553818c9e146416f52fb81ae0b248a852f9831611242a151518a861cf2232c0d508c9312e4048eb496bf20844408b5e988b11042064c278ca645da58ec86b10d221047618eaa88f7137438e409588f62c745938c4b012a064c4788c272702143c0c986d90da60c34283871708820d64205801f162304c4a144095963a2c9c62592fb012912162278b4e812b2d34588847b163a312c04a8c4516ee2da428e83f9244a12145b9915116dd31165a283f928822d4c5a7864724422054407888710422d0c25f8b5f8dde14846224b1188f62c745938c4b012a4bec5888b5e96bb14849c54b11a5f22c440c2940527012c4693e8b5516222d945ac91e508de1bc417f939916b9454632386fb236a4dbc8a8871690bb209442e544187f248945a9543f889e3012a1ec44f18dd50e6a14942780ae06aaa01c4710a363caa9c0d3810d8a3c6c00e803307aa16ca8a8c05d0b020f541d8824d0bd930f6369871698230dac8a8836696631bb463d4095963a025437c8b31091f18449114095973e2c746088b31280650949c0847b18962e645ad8b6b17362c6417f86f1012a2e1c2878c270a324c9c44088830f721fec61e8b970df61c5c38a8359097a282c08f848f062a0f14a134c3d8af2121442483f72871025623783f9012a2e5c37d87170e2a0d6425e8a0b023e122c3ff87f9108a3b0c4068c3ca87311ac28354038c8e1834a0294029897184458e4c11963a11ec0c28193166250945cc8b6b16b62e7c5c38b1907f211bc17f90dd012a20445cb87fd0c061bec38b871506b212f46258a0a976b03142a44b1d88f63044a1e8193287249644788c270a322c745ce8b7517622d8c5dc8bb51646113c9938887104a154425f8b82a64f194c3788728963b11ec6088193287223c4613851924b250f45a38b4109962c745a793270dd61c2c43488731d8620949aa8551089e2d92993cb11264e2c9258ecb1d175e2d7c2278f2291e30dfc4785439a8722ceaa1ec50f1a2950ee220840aa8733044287847b1a2a2cc459584cb16522ce4596844f0dd2438c4118558984f064c2878c270a0950de43888390b8d47c608f91f0a86b08249f643cb8e821f441e55427842a16ca9aec5810b650256237809504fe4d72872c6470b6d2ea62758ba909e130468729435284e2d1c5a88b45099611bc59f8b0f0dd6438c4088b4d164e0fe46088ecca86b11ec5a08b4716a22d14a1a8b5327460fe45a6543588de132c5888b6516be0bfc37593a30a3a438c385888310d61ca430c88609e473c8c3855431869250c2872d0e516a150ce08f8a3ea85306ac07580a4a1cb2c9ca1392590316063ca14818521ca2d1aa18d16f1e5249640c7818b285f0de419e81dd029943965a28b5309964392a16c44f0ca61a72a15c01d00660f52872c6e521c950a68b78f290e0248e2a13c47b1681505e33a8542a81b014413b5403a7023c6c2d851878dbe16048c350e5a1ca479623791e4a7fb183c11385b6a7cf132c2678a34a35746ac38453818dae161c3624be79f563d145f353398b86496a67bc0c719ed0086047802127954b0e9f39339270231c2525d3e726724fdc52592c319954f9e63393e719354fee2908f34a7cf130463b4bf18dca1bac3738bf0a7af49641bc818b267b053419e53138b0e087c2da455590421552932c44126b547f637c837f26fe3cfc2248543018e4f9a88ecfb90a364472750c40d189b110422182de982313ac5d4c18518992a862bc86510c41282622085488b4f4ed479d447b8a2a2ea423d85a708ee4c340c9853d26b6141a2d3c47b07a20f3c28a8ba91a2a1b7c50486f90e46169c2d1929726261b6c24b933d061a33bc78193d71dee499416f4a09968e2a8423d83cf081e14545d48d1509c64ec460891fd024a053c50493f71d414f2e1b3836901223bfa750ca13098e2e0a504d3b109c6117c5044c4d8a324c3a504cb4f189a2c5c5bc8a0916b204f49908e30989b2d3459f83f9089e3a82608c4e308be217c9e5835d189a30442278e82a7f3023c0488368a4cb033c932868aa3fb0dfc28a849d0da24dfc39c84491ded2a865d481dd10be2cec0ee91fd15414fde26884c514614fc605e80c703ed4f5e77f8035279f063c36253b1a6f2063c9d853b3946a132463b53b1a6f24ecc9cdc18b029947f618283109e672e447dc8b829dff0c2c186803499df023c04681aa86230e3c380831106c911ee28a8ba908f611dc461930d032614f4283840b00661b1436993b1164d2ef637586e917791cfe79980c303ed11ee39f851908f63bfc2ab8cef267a3bdc28a84a1025604940658441088a3c0c8fe83c299df2ea423d8c3f0e7e4e6c0e6837f0a8603140fb447b88f629ce28a8a7291e30da41b380910da64ec223dc73f175211ec9cd837f16763acc550473f975223c428a8d1519de126c25e93cf0df24dfc39f530fa61e4dfa9e7c51519de29ce539849a99df2ea447885151a2a1b449bf8cef279e12f439fcb37165e2ca459c873f165933be5d486d126fe2cec5d4847b19de1b449bf88f127972a8426284d114493cee0d580eb03ed1cfe227873e99df14545d486d126fe11ec0938c3f094612f459d8aa19776) (ReplayFast.packedGroup 6 0x28445ab81dd0ae62f9c1888b3c96af15cc1078a1118222d5c5c28471164a4e545b14b5786fe2dc45c58365140e2c5413f8ed510d6210431283f916ad30462b98be727622cf25f3cb2d08e230ac586493388de13b64358869101e3b0c49984ec97171ba45c54b8da2de3ca45c64bb98a3a1b9495b4b8b97163c5a5c6c34927ad2d7e3fd8b5e97170614873487d8dca21f2404c2ad01ce3d92107ca1110122e541078b17098a2de25b4c34928312c5e3729011256d083e4048b951422083c2628c74841f20245ca8b931422083c4048b951e2e0dfc5b8818b06ca4bec1478b8d0a2a1b842b98b17185611ac8ee86ff171626941e2819b094120261078a11170220245dc8b6922de4964794818b24721c0c5c68be7202230445c54b69971a2f9c2b98b69162e2de42368c2a9823196c2fb8ec49773284440481931e360d9c1b58b67162651741b7846b17722dfc7d593c311052ee6287827f06de064c92c8573175a30ac2cd85f30bf62ddc5904bad90d621a44208ec321be3d4c1fb85190a09083e1078a1117022eb43728bb9172a40445c68b79098a1c2c435886910823b0c7558f5317160dbc381824506ce0d1c7f9939a97732eb45dc8b2e97cf13142658cc0977328440c9836706de2ee45b3c4c509962d9a5dcc6e50eae2cb25d8d21510d12e76262915c841f2e745d68725165e064c1b58c1119ee083a5d6c809173b2e545974a11973a139c5068b81167628445b8916f24b23ca40c2818b24721c0c5dc851d175a20547994bad910e2ec488d8bac94232e745068f6b142214741b3836f17ce220c5d88b23170615cc23888489ed72cec5ce8a0d1ed628460c28b8309ce11c45084f6b9e2e2ee25cec9a7141a2e445cac19306ce1b8423b930d28ba1ccc8ed4b63898a5012595cfb51da920264d38b1316562d8c5ca8b9d24b2062c0c2916f1e520de42658b81172611bc9e09239170a04dc3718808973b2ecc2658573172611bc5924b9596262d8c5958bb316265174235819324b2269c2658573164b30ac5924b779e520bd41ce827496c72c4c5bb4b2b96262cf24d3d033141a2e745068b2b16262cec5dc8bb10ae6269c36c8305164651745c8846f109220449f583f916c5269e5068bb117722e545c8846f0a3a3dac0c291e51022204c40a87fd108a221c8f88eab14262eb44248b2306f20d2c38189a690930bfc37888489ed749641b38b2306de0bfc37891e31e892e56506819306ce0dbc5dc915f17052c6e58986d928b918867b58620962702545898b95214a2c4c04a915b11e206140c991d923fa132c5c48b1b0dd6439c5be51fd96e2456a5f1c6e90dd62f8a8ecc09516262db28adcb1328d142965899033941a02545d24fb79f6e114a7ecc66f245a1ac484386ae9d9f1f3c3b24b759d9e1c32594c2a923b12c4e5898b7b16522dc45898b75183a13042368b19185615cc5cc4c1d941a2e725bacb6b16272ca45b888f103262c4c5ba84cb183a2dfc2b98b7908de2c54615c6eb2741307626588f10326061437490e7171a11b4374857327422c5a5bacb1316522dc44788193030a28345c1846d142328442b98bb094233ccc5088b2296272ca45b888f1032606145894b7186fe1c049d8834b134d2c4e5b38b710ae62da458984711f7228465088810965728345ba4b2997fa30ac5958b3b099630748198b28983b132c5968b3716721ba42fd8c1d06263f62615c19326f22cac59d84cb16532cb459b8b0d16521ba4236857318552cee5068b3aa0670e3c380937927d21ce40c594169fb31c1c767cecf23f13076265870b10d61fec8b2848b08de3072303c6fb0c0d3cde0f080d8986f0f1c62f4bf3878e315a588d033105128365888a0d012a2e52429d20d10a52c465068b1117312d6e902848c934f0c144d3930696232c445068bf323fa2e7c5c38b7b284a15cc294847116b62c641fc8a1121492fce5068bfc970300bc9e74b73a676516c2a14b6581263f6258fc51528e1284617f86f71091283e3099222941b2c9ca2b8095141e2e9c50885410cba0774a128b6516fa2c6c5f98a0c94230254593942528c6515ca2e86d10db211dc23f81dd03261b1400e836706de0daca3781310e3230dc25e93150a322dca507cb27284a515c04a8b110a8251b458f8a1103ba1474a128b65141d2846a128b1f03ba5094508851d1e6e2c543788b809e6f14743778b8094231b74326832f14212e061ab82f50c260e8c38e836f097a2dce8ad872c96cb45fc0a7802f061a1b1258fcbb30ae62e145b28b2508e20fe417f86f71e6e3ad2507cb7f163e2fcc5074a118a3a5094508865306ae30e43438e9094232e045908a111e6a2dca61cc357187151ce7ca91f8a8e3485c3689460a8df0e741b3546d96222d12a35c4bf27c92c4659394570326143ca2e86d908ee1b140ee8b10a2eb45d43105469812a2ffaa33c6ef28c933c628e852119e151968ad8728a8c71bbc3788be2a02314748085461824e135c24e4a4f8a3a14845275361a6c2517e2b98620a3b7476c362420f8a1e064c1078504a8bb143c0c991210a0e33dc504545b9e7e112499d48098a363ee440484b6a8b311042a15231a462187a81dc06f2075515e59388f1032647f28f4c515032647a2a2ac35b12b5514e0c985a6a8a3146c2a9544fa7561672a26c2c9051d2c4600e802f1621512e0298130a413))))) (q (q (q (ReplayFast.packedGroup 6 0x1ba42648706a8e31bfc3428738a8df1be4a36c4d90e3151a607c8fa6a8c71ce416482fd06d204540cc545d89aa3472883c675220d515e1d194498586471aa22c389070e0362a12cdf11ac6055c7114f458a3a3d129b5c09d26d5505e06180c50d19501606980d50d194ff632393f78dbe2e329f5c341049a0d1a9b7c1470685476e36886d30231422e171866d0d6900860478091018e03248458020804f191c30786df004e0894175936f0b62160c8ed53d78b024f3e381824522114f0e2c283cf0b5d4ece2db85b10b0a0f529d8c64707a24ff29d1c6d70d9e0d029d0c181205e09e28edcb8d23b54e6e0638548a733130464145e18bc21b6a9cac46f09194e3621b8460a7071c0c2f640278c8e1b7c1978026a1133bfc84440278dbe191c5c680950b06183c8a0863d224e0b2433585af0b62089c5c680950c7a0f541d880271e3a4e0c2728ccb271a35ac07c86b6a71b097c17b82611fd6062c0e081bd25863f1e7118e791d1237c46b18fc71c7d4e0e1ea8027005a073a9afc07f04f54d460f08d6a99df1454677812727e1422628a8eb9211200d2681c587044216c2665c05b02612a8e5518ccb1a052eb601a818f27951bce3798baca66f19b431c532197ee13045fc52f98cce18e2975c08f01220daa8afc09322bd4b560e68366a57f1b4488452159e0217aa906c5490a0947f615e82c30c7147760609398a3b735ac76386b0a3b3070c0a651758386043c0a5515f876600d23e5c6630f9a1f2a8aec7270aa5456e17782a49d3310b474c511b877e102285cc34321720cfa597c6d90dae2cba310c0c10c41439e1678690a14b143c23f8191214a50ec28350a58a1e2ecc281840b03223c0a0c6c18d0a0542266618125031e04640b685a6a0672f0c5e484cb17a535ae35b8d6b0d6140463818cfb0db53ec69fb93b29ed70d0c799c1130db52d9e5b38b46970f4b045c34cfb860e33ea795c05720053b1e06180c50d2135ae21e846099f70c2401a4cf788761182679d3e7145e13446334ccf8dca3b1a666c6e5257d332e2908cf294a34e0c52849d58a3633324e2c9d5138a146c4d94cc5933e12fc4d94cc38a2a3ae401a81250939330636c833e983b301c52ccbf709962ff2528ccc30a52333a527ca4f14b214a45284a5ba66e512252bca5b0a36295a60ad2eb03960cf2608c6fd03b52fb6289905297cf0314a224bb98a2a060424e41db86120cfa0e7c1db039d2ece2878500975b1b9c67d4ba7a64231525d2c47109e12e8e9af9286973319145cc8b9f8dbe49ba5ccc2890b06191431e863908864d442044b9586f642225c9c18b06d12e463228b8d8a261c8a5c5c09d05da0a825bdcb8b18e528965bd84c116f6133c5124b8b9906130c5204b83a2424c545c0c47d08152df63298f2696f730542648a2296f331c451f84c319012dde04a8b7183ca2c9a5b2cbf9177604f45104b638dca1ba467e4b578326141a59dc0c301820e62597c3c31dfd2c961d883f09647116c22e91ae963715cc30f4b1988862d9258bc27b208609d2589c6ef1719294e09e8e2294270b041cc4a0d8ca646a42cd4a0b878e31824d3c019026233ba461c5352241201e3778a110e511d5e3f287f28cbb1bbc29484711f621ca2310c0c50a9518761c9818b06cd1866237847119950bf61c8938d06c9083e28a849c812b083c04a8c93012a083c5d1809511861d5c36982fd0db2188410789a70c3a282c28a8619097a1314268849d024e294a30ccb89174e2df4372865d0e1611c44358869101e21044308ec30c323ad230ec20f012a1d5c36c88c3134e18843698a0b174e19744038b8905fa2db45be846d0dca1c2c9d1886b10d221044308ec30c33187430c91748eaf02543ab88c3172a18841078a0d098a2df2506cb8916fa1ba45c5851b08e22d5c5d34757841e02543ab86211626201c5d3865d17121b943858b6d16fa11b42764757812a083c31088071626064c1b3836f174e1b943ab8b7c9187083ca344807a77e1cfe2628cc48c4302541078a0d1749083e5a38b4d100e083c18286d30db218844d38a0b0e7e0c442b98bb9170a11c4592473f96f22e4c2628b168c4318844038573041e0c14597831117cd18861078b1b0db2064ca2e91210a7a143c2838621024e0c1429f88c3100e0bf45968b0d1406131409e873f06de21d2403c573041e0c1417e86d9141a2cec4d38b2317062e4437b851b08e221844038f2b03ba284a505c37f11e24dfc97c8738934f064c478945c8c431454991420f841e2e645bb8573041e269c5b18b951702282c8b7925916e209fc794818b24721b8c3818b7b170e2e7c5cb85290cb618843944a0b8ae62dec5c38b1908e230ac26481dd14152dde1078c1c9657162c96a49a7841e2e644d38a0d2585269e5bb89a7041e2eb45b586e50e162e1c5958b7a975b2c4c1078b9e96ef2c4c5b1945d08d6269c107819324b20dac13f836706de3c6c287857318562fbc5d6859b0be617ec5bb8bec971b201476184710a5212dc39681371ad52dfe0c9836696c7083c5fe4b2b88de2c5629484ec9423202c25b4a078bf64d7c9aa420f9422083c188c4c51685083e1078a110622281c28e86e516fe11c45ab4a078622083c5088b3717662e2c5bf4311841e28441888b2703ba2c9c28e8b81171a2d8c2388a0716562c525b1c6e516af13b43854311841e) (ReplayFast.packedGroup 6 0x5c4ab84af1132246c2638ec110d621cc3fd882524be2424370850d0a3e1c8a257c34924c1081600b84ad26fe017e00b820511f9005e256801700be253c25784b106aa2482258c01700be1c1427144af897a255c95088691d8603440668549095e12c44bb44af897a12bc4ab80cd00da008c2e092391239170695088691d8601b40358fab06de0cf448144af81a203342a484af11fa255c95088691d8624f4258c06d0a4222b47d544af80da01ac93842038b1227420fcc6ef0e9e3eaa02fc97312ae523c2ab401781a203342a484ad12ae01ac034801700be060c0fc8203095e22a4a498556895f131ca1242038e3226ba0fcc06b00d2060c0fc88a109a250920fcc06b00d2060c262942529263a2202fc01701a203342a4895700de01b4035897700be1b942578f4910d23b0c0fc85211f56357474e8e5b1c6a377c44482b709624d4c07f81b502ae04fc101906283f3017c4bb84af1e9221ac3fd801701a203342a4862b138a44e44c481f91142047c245846b0b8118ae037806d00d601a474e8e5b1c6a35b47098ccd10fa4d4c21983e701fe06d40ab87dd1e0e0502257c4af00bd07e649581dd1189017e4ab897700be14842ab897280bf017c4ab8017135e155c4e29139131213341ad88a680bf25dc00b80d1019a1524035805f135e155c4e2913913120d6c450811f1bba033405f806d114207dc08f839d069a37e495c8de480bf255c037806d00d6017c29086ef0aae357474e8e5b1c6a377c448803b0962055c07f81f9133644e44e085531042207c4078ec304063ad47dc8fab075641847dd41f989621bbc29085531042207c3fd8ec304063c7c7d583a720c2430200bc0d1019a152401180170c5626cc46a81f91156223409688d913d2155c98689c491b326cc06880cd0a92255c9508873261a20944e285529157255c2638175115507e646a862b136612b44ab88d9098a131c4f488ab242e049c0fc48d98c5626cc06880cd0a92236448348d58c5626cc08d84ad12ae008c00b8cc5133e04cc098916510021fec439882111aa23642a948d5936603440668549019e4a844f4855722960d4c4e283992242228e0c993e08c570344066854912ae008c00b862b0262228c2908557132205d474448a38046005c315813112ae046c06880cd0a9212b44c488d51146242ca46914b1255242e26586e50e1621ac2e087fb27a5228e4ab80d1019a15242ab934b114624aa46ac957138a26842ab846f269626bc24586e50ff21fec76188210e5a4574943462b8c56253a456d4951ca918ae31589c5115a034406685490aae255c05f806b120e235445484c71c6a04f47e6891a91ab155c09388d4920f01bc0358e251d1212ac73d48ad92ae131437792b68c5703440668549120e242c2ab84770a1a140c25689570c56066c46a462b8dde01bc036806b098a3a7472d8e3509622ec4036847700d6243c44988ad060a18ac1a3490f8046005c890812c921711dc2e0490788ee0344066854912ae14842e048dd8da61b440c990e922412366037806b1cf212cc71144ad895a2482467c50f28a522fe21981fd1f2d228e1aa8e8891271454882488d824e2362444c06d00d6396c18c8e348e8318cc205462b86de21f2256c6e3292212bc3858873104a12b42a989568a3f2374324890712d2245a257c957098a253a256c957292212b428f894f0dfe146c28c84af13761bfc3689121119d12be3718701098a1c2c43584af0966146c31585190e82255436891211112143445f48898d8e1b4493f47418ff6131436891651126228c3a0888d22422222451c6d1121e4484456474182421b8c17f815500de01a402f835529123584117807910c21d642bd87409127041407f848a8c5718ac26284d1114118ae380862b118a22b409e88928c571c0428c89990c56242c28d890e8c571464371870b10d6266442086c7114622844d08f5713120dfc4a585150e461cf413f862b0c9e26a4769897a9147146c09e88a293331b44890451f8a3e271428c86d10b81147e4ab8521138a1464368912111b112b6256851e8b834484462451fa91e255a256c94f0e021bfc28c895729221b8c262851b0a3e12b448a89bb05fe4a8443a88690f7e0c7c2e0846d292e26622e0c2b7100a12e4101874b075a42aa256c9572922131437184ad0e1621a43df8805097238b417f831f0b8230aa716c701120512b64ab851b2922131428c870500de01ac2568e2d12aa525c26f83551c3d525e36386d10a1a49fe280872324fe2cca9a9c5c326a52ec643e831917624a82a4ac06b063238924e2c957138a148428e89a0a92722ac29088a0a923255c4b985570df2523e4a7852112ed52364f48521135d522e10a9328a91301bc0368e4d096639528eac6d70d9e0d0a85fc03d23aa42fa0b0c0e502c146368c68076a90f517c10a827f053d52163349126a907192417786b0a903028c152547fa7061b5c1a3547d85a20e8a880c9d105124bf24e8c645220126464c8899b097e27428b1c6ed22c5460615791809d33146474c52f98c824be25abc50f16ad518628a9460a69f192c9a7404381be010a681c64b1a05453e286914ea47f041c91f546d8dfa0d4ca36527980ca49e27c1c0631f054c2e37d930a9f2f170c7cb9254a8f72e3404a42ed85da0b7406c54798df21cdc167933aa8ef1bfc3058714a8eb)) (q (ReplayFast.packedGroup 6 0x1522249c6410926156c82944938c82124c84b86af0cce193c35b85190aae150490b8b5e96631bbc5984b5f897a155c32091e316be1bb439488810ff651946338c77187a3c7aa32c6ed28c92d7e6358b5f18b60f1c64f51e385d60bd459e4c3d97e6324a249c4930ab6478a249cc3d23c6124c26e4c3d8c821abc33586b70aae136426b854907a64bc4930825f18792d7e64a8c7b195e31ac2368b5f09114f6e8a083d2a3c7190482945578c824a5c84a866923c60b7c35785190ac2155a010c8e727b60082a5fc24504f5479e00c802b045652f48f3506f81260244837448b88da1304245402192de00842f985fb0bf2257c4b28581250a239a900d1fb01224bac9fc809506fe1b5c8599200a97b00640159230a977039c3d454b9811a02447b3523185d608aa906c3f9246213aa063c0cb018e024c047920ca96f0bac35850838c8a420aa5ac6d30dae179a9edc2eb23cf023404891e69d3b421431d402192ea17cc9ed802128aa269e06480c70122023ca56839906d10086a5a85f327b6031c05e802d003207dc86989a700424a5c2b1933a934f144c06480c700520e6437c8e9d134d52d62f993db018e02f40f753db8122023c9ed9222a5e71b4c97954b3817a006404054b19aea16546c054af8a92142c28354ad860a4baa900c0cb0192024c0489200a95700b400c83d6a737032c9cd54a9848a17b436b833ea94f21947facff5265552963249052a417482c7a854a3806a065c9e554a18c9644c2a4fc58300620a2418689d120e20dac221819708115276048809320e137ce32583d11be5526e14492c7054603b40515499878e3d42a4bc0f12085525611685c6a92713fc77b549183fa08daa47c82b0b3952360c99258a913312404a5487851245ba7b8cf710b2d51f60728f8ea8e70824446545b882a494a99bc6c90e3e4cdaa2bccd709a22922a29c4cb099e297a571c11f15c551260a5802f04914f8633b86b09a97352c36e8c809a971b743708d4b099e28c496181df1565352e3708c6494af12ac2548d4a949f293c52b8a60a7a71c0c1a3538fa8e6454a9b2c6450b1218e28f1c6410cd21abc8f186b0a35715e432885f923554d4e0e081bb261d4d2e1bf945b2676515c79f531986ae43b2985c09d05494be61688898a5af1b8419752d5867e0d0c0e48f6b02994b3e1c290eca5770dfc1d152b9a26e4d1a95bc64f25ed415e00e9056a50b0894940c64b0b6149fe07881f0a4eb4c2c16f5271889251223f7c6470fdd49860e392d4a4731bfc33c85e8a43717ec57b52178dc24a028f1c2df210e3cfa8ecc51d250d3c96374851b1e4928463778a110e59457623686ef1f56148425f8a10a2af142c2898198a29701548014b1188de15cc1e3859707f22c42882c05b093543a623891f2a1831914144836906ca1b5c08a92bb0c7942fe224868ca167162497c50b18212043428150ab8a2a1282831c5f50caa1bb479347a38cce1e8a830c091059251a2828c2b7047133063688cc09f4b16fc15b8fa4a07f10cc98c4fd381ba01da7e6c6870d16112439d4fcb88720fca7ddc60f25e13e5e1a4824504e93e26a22873a9ecb184c8ab4ed381f215b274ec4d30e291a36167868c9cdb00bc0964e5b8a2242ca716c1030311386e220924a9bf30edc1eb42d39f960b4a6efc0c101aa118a6eec43726b5356e00d8d5a9ac3017401a83cf1291357604480871b351ea60ff87a89ab700c41eb4cc59afe35c46bb90b11af12ec604482a91ec92bae15482d693d319145f649c58b02180c2d849c1837a3cea4ddc10f23b126ce07881f6907b16f492b87a5107a17f24d7d0db07c626a600689a180263da246ac64711a905863218160933f16049b2499b80c6019418f49999eba09ca4c8c649053d26261aa94188cb3142c29a85028a4b1964292872892f71fec8f649778dce40fa4b9c0e312af483c03b4955859a1a224a7c75325411156211845492930174115493d8ce217a2495c4930e45247636a85030a0e0f04a1d491ba3c61cb248bc50f20a522b632a88ac921f1a7442b85969217194c6168b1b08261a72484c5890bd1241e0dc842706e9240e575866b0c6d202621381b9101123f641c8884918b4d64462869e91b30b9c96348d585ea183c35848c586de51f2458c1b906e22272456d329114e20ac1b78855243522ae2fc8fb291530da40dd9468914f4d647ca9328914330e41ab861124fa3adc13a489d81ce109c7b248998ae620bc42294870b3122469c7861e911b01748af488980d64f2c087803490fb20ac3fd859d062612323e0c28b050a02523c4c1bb011e03e47c4474f80c23f4a315c7f70f6d170620992ce8a3f024416280d8896f10ac1d583e0895f10dc97780a3003e0154963840a895b06dc828447581ea158467b42058c664cc20b0c5830c71034633486b0819b143496b405f929e005c256820500be155c77785190e76033405f928480bf017c17f82050dee005c256895701a20334036806b00d212bc4b9888b113a3b0409e886b10d221cc6ad8e1b10ea1ee43fd88050f120dbc92f873b129214642a19139096e49d408d847508e638c418a8161217d12c672983191cd912be26284c71151081602f801709c6227409e84ad0aae146439d836f12ae146c37b82ff063a1f043fd925f129225549bf930d1161017e02f82050a32155c06680d10a86) (q (ReplayFast.packedGroup 6 0xf403b90d50eb21d6c6c287a701ee1e646bd91850436185c9ad94b09e6704447994f739ee601daa7cc39b206953de0a58d70a9eb0aa414054f389663dba7c6c1b7036635c46b98f8d074b0e946a854f18fae535c7658eb71b0616e41f354af839a1cd431994af0a9553be6be824d1ae953b683e8d74a9d7004400981410f0208d2a74c7dd0fbe3c1c7b68141001e08d20b8c1711b110ace04482b31f35539e0b58d7ca9cb02bc05b84250846109c2148d831b0a362c6c78093229249c441f8d7a82e305c46be54c58fc6360a8e8c3bd1dad462e0b68fc293673fec8c545239afa0cac6b84475a05e36040bf8563038226cca628d8301e211d46c390431aea148c8e854c5a0e630e42715449821e053298dc3371aed47461388d8c8b8307f415580e70892110c6c58d850116109403385c10fbe3e647b68f9b046606dc0d983171ae23e346b945c187561704824c3e30b7e36321d2c0671af6039c01e80770eb23df41d28d77055607f4a6882331b1e0c5c22484431b1636148e881b7036653146b843a59af6039c01e80770ec61fdc3ac87d708420e942dc94cb1b1e11242218d8b1b0a022c25b84b3094e35c46c4816d289226ec19b8d731afe06c482443a58842039c7f08d850886363c34c83a508b1496e07891a11aa2445601e94dc9f2300f486a4f6f82a635c276dcef926351f4e1d08d7c8b830eac21584b707c617046c785c304ba35da2e0c5c11db635c40de87d29db703c425584b31b12362c0bf902f0ac6406477b84dd0a2a44ca3e9c0f102d205344dd81511f22006c6b9831705860b3c16482cd1db635ec6bf8d791aee361c07382011edd170606a84491b16129c2598d891ae205fc0a6801b1de5148e1d384250042539ca7085951af6039c34d925b0b7e35dc166852307c21f4c2218d8508aa44542e047d381e201a480580d91ae2070498d45238b2a01241d387d90fa617046c287e10ec61f7c41d94dd1aa2539ca7084431af61a6c29185fca9bb039403b45238b76363c2df8d77059a01b43f087631f320084212806701ce43342918d5101e203640d681bf1f3650861568d7ea4b750841f1417d82fa35f2773c02101e201a4212806729ca003400983ab1b0a539ca6e844324b616fc6bb82cd01b206b40e081bf1b1635fc2a78ee729c5496e0788069084a0f9c25584a71ae2362c0de816913763e449388ef91ae60b346bd8d7f036235dc073925aa9cb5394a73cd8f0f5e538aa72c0f1084a53741f183e10b7e12ac2538d771ae2362c16681bd02d211247c854dd804203c403484250fbe3e647b687f529ca53846bd94dd29bd53967cc87f5084a11246c5854f29be538e6bd94e184d635f2a6fc0e70d361162a6ec54f1b16070406c82a705920b346bc8d77040216fc11a54db8592110c31992ed0816103401984f925320a3a291c5b9010e35cc0458d85011235e469187af0b7e363c6bb84430c664bb42068f2909f24a621d6c32b1af90e9621988511fc20f9c1d68d850a460e946c55421a84217f2a6cc1490681535e1928d7c8cbf0d7c39280c5058e0a4496e82fb0c2e19fc349865f1b1d4a7e044929ea15f534485754d58b8610cc7cc8fa307c6534e0099254a9a3039c15c903ea99f1a5c86193e38112021c966cd7925930d8c6b950c3855601947b14661887e01bc34b85bd0556464c6bc879b0f4a1f34330861727c542be6a8907d84ca35f27edcf011b053dde000800b215d20fe2dc81c1088a01bc2f185d11aee36341558021107e3ffc06c8d8701e235443f1884b8116108c3b7483f8bc635dc15585b9059219cc6bc808904023da47768d8708461f8e7808d848f6f35c48d28f76874b10943f1884b1f320f8c1d28013074e1edc6c047e38882024c03681ad055e1a6407384250cc2199430b87250fc60f8c7cc87f508b21534a1d92cd006235cc0d881af1afe35c4165833701b24b240f3814a8fc70e94a1d47b7855e1a642128e1b287613fc30b8d73036206bc6bf8d710f6e35dc2e1866120fa08d23dbc3370cc741946be43ad875636141d38d810022001c00682af0d32039c21280670ef202ec7ed87f70f9a1e4c22c854d075a198c39287b71b16386c96684e7031235ca3dbc0e70d321164157854f1b1240bc3a78d50875b0eac1d383ad0026039c2128067083e1fa441f8b290c491ebe8c085bb055e1a6407384250f661ebc3db8f990fc61fdc8c183e72186199422c83a50756148430b8d852876362aa65cd7b055e039c81f8d77299653361268d7ca99735ec157869901ce35d401e8956a993096c6be54c7886648cc6c75065835a4192a62d17f1ae5530e92a8d8284e309c46be45cf8b860e9c21983e88b93173c2e449f585ee1adc07a827c93e727cc4fa84cb13fd530626784d119a951964f6811f14dd0636287818ca3c711c49064dfda35a37f2704d1e31c12105c6c351e38832104c6c25049855a1d3a7e7c0e5209211526a5c1bd0299352629c90a28267016c099445588261152698c0e508b23f3c03a4a579a62352452b8d4a9213199c484455d86d607141b2455b93f2047c56e44938dba155c24986410aba156a318c6d70c620daa61ec215258d031e2a380c701b12d7e32091fd0cda1ac22adc43b23ba1522249c6dd0c821c8c35784930e2a1b4c33585570ab6142c930854a8ab7190424987150da61abc335855724c2) (ReplayFast.packedGroup 6 0x354413790489edf1cdc773c6cf0c6d1f360dc9065064e35fa015c5bd057208d43d287f70f9a3b9a012c02f001e3dbc2dc8025047e35da012d01f00560094007902b0112022c6bc8d85057a10fc856c0f701b140ae15c84291efe07ec7b4501f805600940db81b51b1635fc22291ca8f030ae425985c30f013f7e0318065263635c27d3c24b1ae93e3e21482bb1f353d8e1618fa694fb193c1ee94ff0bd521be0b68f9e8f1b09bc53e476f9af207360448f62838b3db491d400f838a361c00784231b0a1e347ed400f838a361c7bf886f039a35dc0d6800f037606fc6a88d731afe021c15b876e9eff0394195486f8b721e346c180d507e51e36a7181c51b0e10940e68d77001e06ec0e081bf1aa235cc6c58d7f01ca12cc43741c5838a0caa138cd850b7245220e4c2711aa107160e281c886470ee496841c5a9c607146c680d501820c8c85b90bb203e363a191c1cd1aee0c647bf87831eda07346bb8319038a36340d685ef01d2038c6ba82631af507160e68d77037a06ec0df8d711ae635fc18c81c51efe42b478380050ebe01e20e2c1c501c635ec06a80c1216e42ec6c7856b205507167ef81cd1aee06b40e28d830b7e26bc15b81c9837e35fa0e2c1cd1aee3f7c0d68d231e02361404581c5216e42ec6c781bf1afe07246b890f900620c8c6be41c9856e0c647c085b9238507167808d850382362c7ef80d5038a3e3c7d241c5811607346bb81ad0eb21d743c691cf1afe07240e28d711ae6463c9234fdf8382362c2188d83085a1f8a0e6c1ad039a01a40dd81c1037e35446b98d8b1afe42dc0438d8f1afa094c1268d7b1aea038c156803d29623f7a8ccc7210d6d3f7e6c38fdf1b0610c43a74fdf8bc63f2a0e6d07d039a3316071832b80d235420e6cd7d04b207346bf82ad1aa20b4c7ef41cda5361dec19581ad039207140e68d71231e360c93b81411b1e33148cc41cd835a07240e281cd1ae2463c9598d8aa5371d647ef92f4a05f0abc8174fdfa0fa038c03d432ba99a35d4195907c9eff06f40dd8d711efe35ca195c0491aa200f418b80e31afa0cac6b88fdf253553eea6b8d7ea963109c3a743e587ca360285bd0b7217706f48d250b7a98a53ec6c68061037a06ec0e081bf1ae235cc6c58d7f24ee35f46bb94b104da42ec15d8727010e06b406a877910de1f342598665216e360aa7dc1ad01aa030493b8d77057216f40de8d71234a06ec0e081bf1ae6362c6bf80870e4e0c6411c8f810f4a03943e68d870cca15ac3498466a9c706f46b854c5886610bca6254e189660f9aa58c0d501821a4c1368d7b0d3240746c35277837e49da97ac0491aa149de0249277010e4a6e0dd8d72a4ef35446bf82bb035a35f4129824d038235ec6ba8d8b01c600f421a874ea177038c6bd507da07a35ea83ad4c91b1940f61298d7ca05f1a5c16b4fa5a0ba3602330c06f004203648c982a705960b046bc8d771af6080481e82350f4a1f3483a861b0cc23612773c2b90842111421c843f0cca362c6c38d8501ca212c29384589db703943a74cc5841a35e41038d750056009466285e329f63b6c6c14cc58066493c6c1883d896612ac3cfcd8b1b121e662248735202d1dd62f1924e88eb07240a943778b7e4bd216ac4ab03023622135c34f1af9099607b900a846f095c6bd417d84aa09746bd87af1b1901a6007804984b235f2007c2711b1a03c46bb883d009236240bf902f001e360c85d8ef3208635e400f80371aea52c41008798801f01246c484751b1640bc6c0883d1aee09c46c6802101e201a42df83a708620f8c3ef8f991eda1fd43cd8d790592003c6b881bd201651a42218d871b0a53846bd80e70d361152007cd7704e236342df80491b1240bc6c083a708ea362c21883e30fbe3db43cd8d790fba3c1c41e800f063235f46bf826504d606fc6ba92771af5003e11b800f0959012641e8d7704e2363401080f100d21dd46c080491b0e10f4a718d83074e05f46bc9227059235fc7ff900b1b1635c421883191f4905f66bb82711b1a538c6c185bf107a01246c387751b020084078806905aa034c1678d7f02fa0ddc6b8815113760c5c3cf8d7286ef0c647f887a50fc212ac1f242d59aee0804158827f087a51a47ff900b05a901263ba883d1aee09c46c6802101e201a47738d83088e42ec6bc82b10402012406c900b03820b560df81bb1ae2362c6bf8d73198a12a418c878106ee185c2dc87250d21012641e8d7704e236341618d7b01ce1a6c83e8201056236046ba94b10092086e16a929b0435538e6bb883d217635e410082711b1a1dd4078817d208602046ba94b1003e00dc3ccd24f0b721e6c3ce8799043520f641e877582fa01443ba483d84e236346bb8d8f29c641f441e54e384e2363434b94e2907b35d4a58883ca9ff09b46be52a787ea0ec46c050bb888e03c40348091244e0b246bf80d920160adc0e081bb1ae2362c18c918f21761e0c7b692a729d942ee85d8d891de6007c87c527785920244078806920c2361c2e080d8a07b00842df85bd1b0640f46c7423b836a018c18c92771f363e847d1800f047549de004800b24ed3c4634c80e7054e0b2c1638d771af21e6c78882d4a48b0a9c15f82c11aee35fc10083190f0308ec3c09244a6e71a649b954fd9ae20cdc6bf54fba9f603c46a854fb83fe08542f18d830ba636342dc80db018a)))) (q (q (ReplayFast.packedGroup 6 0x3c166bf91931af129f60248d71004600a4007908701f635fc7f683191aed1ec63498699209e363a3cac03f1f9e48f46c2477586c635e2398c0b11d6e35e4044874e8ccb00c41f8466180620fc483b84451b1601246b88421036e10e46c38f7f01fa02c421f8d8501163e8403187790fee1ddc40d8f6d088e363c2dc86611b1a175c11c8d768cc31a5422c85210cc90fbe1f780768bb3432c1f7c00504650ac67bb8f80836340f46bb416b8f223e8c1008065863208ca024c0310562363c1f78ff51afa05ac02482b11b1e0b346bb8065059235e47f88317001e0542032c0490562363c1668d7700ca043c6b982c91af208041618d7b198a06c406b8087016203f4018879d1f463e143c78f9b0506062421586170cc10fbe02482b11b1e0b346bb82c91af208041618d7b198a0b3c6bf80d7021e35cc08981110162348c2dc85d91b06407c3ca8234856301241588d7b057a0afc6bc8d770e621e741f785b90f350fbe398879d00920ac46bd82bf1aee0af46bc82012986012406b83ee8e63043c6b98049056235ec15e8d79057e35dc10081b101ae02c407e80311f0a1e3c14181890c2e186c330c4e708223612158c6611b060ac46bb804901ae00c412183f48cc30ac46bb80691aa201840878d7300920b2c6bf82c51af2331407e84331ef518c666285c3250653b21d6c03f254d0ac601883ad198a06c4032810f1ae6021c0588f9b0092035c01883ed29aa360a0d8c04901ae030c0878d73022604440588031004600a405580b7036606c46c58d7f1df201a41658d8f1aa235dc158903f1b050ac60078d230cc23c146c64049806229f402483ed1b0501261588d8f0052008c0078a7d01b201246bb80b101b618be034903f1aa10ac608781130222348c83282b10c621b6a158c62f14fa1cc43478693001e043c08887751afe419485b8d850052008c06c80db1ae602c407e833906d60e647988d7b05ae1ec43c7932b05611cc6691810f0222044c83290b71b0a16e42ec87311b0542de319836aa0cb18bc53e87751afe044c08880311a46439c2dc85d91b061cc42058d849e1313d439147318052008c0078a7d01b2036c0248d77016210ac03487431aa118be0148023001e29f406c80db0eea35fc0248d7700ca043c6b980870226044405880fd0062348c39887350db6362c0d9862f1b0a10b4784462f8c5e102a784c0bb0f264caa53ecf09009235dc0878d7302263dfc7c88d871b1e10e421d84371b06362c2848d850b8613a40348d5101c635ec53e8c889e131dd46bf8f091afa0c9c8324f09884201246bb8065021e35cc04380b101761ddc7cd87931eda3e647848d8f216e10fc6c185c329a610841f150b7821e35cc04380b1084201246bb806501761e4c7848d8f1f363e6407e8d852656362c2228d830b86412e1d583e29e1303f422484431e11407e0d880b101fa00c4100929f0f360624215879d09ce36147c284110c2e0a0a7fad24f1b053e460118029001e036c7bf80d9087a361a4d0c9a107d11dd6087836f02220d9a1d6c4290866361c76b8d8280930eb402445e5807a1d3a2eec43302fa3544a6582570e9216ec6c64049822604440178d23049201246c184018bba179436d40499a46044c088802f0492176c6c785b9021e35cc05883dd080201246a88f910eea06cc6c58441087636146c3878d29953e4621980fd1efe361c21b843b1b0a362c1d58ff507c51dd669185db009235446c784330b72021c3a444019a46044c088802f0492176c6c780230052003c06c84011aa205f407a8d86880300a4011800f01b2036c6918113022200bc12485db1b1e10cc2dc810f1ae6021c05884010e911d7e1288d74880300a4011800f01b206cc6c591a10283471ca6540b1805e348c15380b1203e363c7c88249028235c408881130bb5050601482a70046003c200901f1b1e00bc0588f91049219ec06c86790b721dd46c180b9016a03f43af9049028204f41f38d7d0fc209343b1902ba4b635d20a0c00f256a40ac0a05049801e12b40a2902b9b1612ac2a485631b111d7e1538401203e363c01780b11f2209242e985b90eea360c05c80ad0062006c3c28f070fc21d7c1f1800707560e9c03b8d851b02354431483d7049e4a427c8c0b1207a35ec15694fa8f1b360c124824b0b721e346ba8f911aa11dd60588775203e363a3bac0310ee9407e80f80b0880302c42008d8f203f0abc83e4f099b161f669958d848bc33c240a2440181620a9c07e802f0802111c22484431b06362c6c285e104920c5c3ec8d71096612b4784cf09096d1f6601780b1054e17841248309021e0cdc1b345e18802111c6c184431b0a0eac2248d8b016202e407e80310036008c0148d230b720f8c3ec878f1dfe4cac2ed81171ae5100601482a70046003c06c80b10062006c0178d231dfe10042ed82490d161a4417b838f284235ea2edc5db0bc1100601880290046006c77f80b1054e03f4017800f022611fc08b8d71082235cc6c284010b72178c6c18367294e412c6c5440184924de434840b1804600a46bb82b7055635fc6bd80b123950ac66c580b38e6a52bc23f854a816335dc15c8d8f088636142238d83075611246c58023056235e41558d7b056e35fc05c80b3016203f4018801b00523bfc1b18d7309d24cac3c887971f321f9c200861725ba35d40fe8747007a) (ReplayFast.packedGroup 6 0x1de43f094e084b30dd46bb800d059601246b881b70cbe360c25980b31ae602c407e82591f4202243ba42598cbe360c6628f910e9235ec1598d8e801b0dd46bb865f1b06008c014800f04b2003406d8f7f198a361c6bd8f63057e363c3a482b38b76095c6c6400d9afe198432f8d8301fa01246b88259095a1e143f0877f06ea35dc0db84b3016635cc08a8063016200bc7d082b3001a35e41f482c50b7214c41248d8f06821c0439389b48cc3096432f8d8301fa01246b884ad0f0a1f841ba8d77036e12cc05882531af60f84662800d1f4109661ba8d77009235c40db865f1b0612cc0588317207a35ec6be8cc504b209346a88d75007a01dc3b187310e9e1f842dc928c86eb19846c783751af602cc6b9865f1b0601246b880fd031e19941608d7f06323f5c3e384ac8ccb0dd46bd80f70cbe360c3308d8f0b8601246b881b7096602cc6b980b10046003c3328f7f0e92361c18c87891afe35f46c2839b10ca07bc0aa94e88ccb197c6c186611b1e170c0248d71036e12cc058816a8cc30dd46bd80491ae206dc32f8d83096602cc6b980b101fa003c1618f910a621f6c7d08155063235fc1cf80f7031e07ba298c0b31ae600c4298437586ea0caa318c5c302d50dd666280491ae206dc32f8d83096602cc6b980b1006205ac2e185bf1b1e36341ba85318112022c6bc8d85088618cc0cb841086eb01246b880b1036e35f432f8d83096603f43ed8fa102aa469418b83190e2635fc1ce835c82d7436c4d483e88167197c6c180491ae2018c0588087035e19846bb86651af602cc66285b902d6362c25984310ef21f844d0416b86ea35fc01486651af6008c6628531016618c46c78661009206148ed865f1b0600c400d873502d610ac2128d851b0e531c2f686a5040a1e020b5c6311b1e0dd46bf8735005219946bd816b0046003c662853101b201246b881af010e018c05880fd0ee21e3c0c484e70c410dd63328d7b0cc235dc0248d7106320dd2332c6311b1e008c014800f05863e4485685318c62363c0248d71035e021c32f8d8300c602c4210844308921de46c28d8b0fc214c2059c6311b1e01246b881af010e197c6c18063016235ec662879d0ef21f840598443089236146c58531875612cc1f040b3830a00c400d802300521e0432f8d83009235c400781850c62363c6bd816b0cca19846bb83191afe02cc6c584b30052008c06c8cc5035e02c404380630f3a1de440e87710f1e03f401887d90e4a14c427384e91b0a18cc20847d99d8e18cc3ec40b38052008c06c80310036493477f80b306d51e760248d710cc235dc33283191afe35ec0b586311b1e061432f8d830062006c0118029001e1084218842b01b2362c6c2924d0c661e0677f836a8ccb35ec0b5865f1b06008c014800f103635ec1ba8d7f198a18c46c780491ae206bc043865f1b0602c407e883d1f410dd60b58cc506ea197c6c180230052003c40d416b998a18c46c786611aee01246b881af0cbe360c05880fd0062003c06b82cf059235fc6bc816b0cca0624218842b09ce362c6c284110d02152a318c6611aee01246b881af0cbe360c05885c3086618c43c08d7b198a3b5c18c901f1afd1e0631880d70cbe360c3308d770b8601246b881af01fa003c15e82c11af235fc100924506321e0425588671dae362c6c4879d1efe1e3c6c38ea3031118c632f8d830cc235dc2e180491ae203f40118029001e18c406d8f7f01b2361c21d84371b16529c6c246318cbe360c21986611aee170c0248d71035e021c03180b10eee1de47b687e11dae3fd46bd863124aa3544009800507d204f47b04ff5809235c43308d771afa197c6c18433035e02c404380630eee3db42e1825f24ae35d276bc65f1b0610cc0248d71035e02c404386611aee170c7c047498cbe360c0248d7101fa008c014800f01b63dfc06c8d87087610dc6c590cf1b09198632f8d83009235c407e8023005200bc00786610e92036c7bf8cc51b0e35ec15f8fed1ec6400412484371b1e362c18b82571b0a36342dd90ce8e933b5c0248d71035e021c32f8d8301623fd46c78d7d04b609646c68d510b761d227fac087009235c40d780b100c606143308ed701763c1c32f8d8301fa00bc00782cd04920c5c1848fa1095a04642558d8b08fe362422485630a853b5e32f8d83004600a40078433084a363c6c382cd28d11986330907486eb01246b88087035e02c403183748ccb01246b88087035e03f405880630ee21e3c8464661830a197c6c18049004600a400785f30cc20b34332881b884210948d080d88ccb012432f81850be619841668f910b7201246b881af010e197c6c180b11afa09643a48d508cc3476ca5a85e70daa046232fc0491ae2018c0588d230cca3fd432f8d770bc6175c6c78d8d0cc235cc04381af10361ddc3da903d205e35ea40dc6650cbe35dc12180230052003c06d8f7f01b210e46c34661822a045c200465f809235c4018865f036e41a46c5465f806200a40248d710cc20c646bf80b10cca16e47fa901f062e003c6be8ed71af60e6c42d8d871efe0e64031929f1af20d8c6b980871ed21ddc0fe881b1aea197c1f64ed79dae111c83b4ed7816233147fa86650b724a7c6bc80491ae2198418c8d7f1dae430c04392c89daf363c01886991dae361a80fc2c1058e35ec6bc8cc5253d3fd6018842107d9)) (q (ReplayFast.packedGroup 6 0x1ec7fb84b71b0a4bb431985b91bba0f920a2c00f00da174c28f82510d1635e46ba8617230902ce1d892d0815f53fc6c640ad801a003c2538171029901c60108cc51af63dfc6c3800f00e2045442d8d831ae2065c0c881451ae200846628d7b1efe361c0078071022a216c6c180af015602b40598d8b200201b46bb85bf29d653a41f140b3828a35c40108cc51af63dfc6c3800f00e2045442d8d83015e02ec05994e100da16fc6bb40bb8fba1f84783876301764ad20cbc1451ae200846628d7b1efe361c0078071022a216c6c180db032e426c6c584b31461065e66287d31af505166628d7b1efe361c0078155234a1f4c7cf41159aa204540a0d4e7022f0034007814c822b33146bd8f7f1b0e003c6b88d7d074204540aa8f9f234904566628d7b057e35dc1608d7f06320b0c6c785bd057a35e43cd8f7d0eb21e8478380ab027e02ee00180788167003c06d8f7f1b0e00846628d7b1ec6363c42d80d91b0610dc8c183ab1b0902c63d380b3016235e2059c42f046e022c66280b31d6e0cdc7ef8d71104e06bc96440b38fae16e42eb904b1b0502c630d8237230a1d7a024c00f00da1d843da802101b23fb41668d7b1b1e3314817402381f63d8a006c0310cbe360c0598d73001a1084218842b028a362a006c1150282363c298800d1b16096408b80bb1aee197c6c180491ae2018c0588023005201a49388d511af61dcc0cb87df0fc23db43b185d9027201ea0cbc65f1b0605046c7800d1b16045c22480b31ae600c425b81458cc236120a0c115001a362c32f8d83017635dc12c80b10c5d045608b80bb1aee197c6c180491ae202c408a81450282363c2e1823b1afe0b041638d7b1af23c443cd8d870f4a1f848e985cf1b0a3b646c0414581ae045c05d8d77001a362c32f8d83009235c407e80ab1efe33146c38d7b14fa0b0c15e81451b1e35e43c185c30389050608b80bb1aee01246b880b101fa0b3c1648d7f1af206d418c8ff8822b045c05d8d77001a362c0598d73009235c405880fd09fe361404581150282363c1678d7f036a3f9a0a0c115016635cc0068d8b09fe36142738117017635dc32f8d83009235c405885c304763fbc6bf861b058e35e208ac0d7022e00346c580491ae203f40558f7f198a361c6bd8a7d05860af40a28d8f1af21df43f28114822f02ec6bb800d1b16197c6c180491ae2003c2558d89022e3dfc66282591b0e35ec06b856114fa0b0c15e85431b1e35e42e1923b251e045208bc65f1b0601246b884ab1b1202ec6bb800d1b1602cc6b980230052045c0da8d7f00d2158c3cc8d511b1e05047ff8d8729a235ec8e3839f17ce064616a8d7c8283158c06180d7202e3bdc1c381912665045e05d8d770cbe360c0cb8d7f022e0b0416382cf1af635e46c7808904024ce208bc1170a6205046c74117809235c405d8d77022e04f40cb8d7f0cbe360c03180b11f361d7413480bb1aee02cc6b980b1253e1dd2134c5bf00f607260e48d8c822f065c6bf865f1b0601246b884ab1b1200346c581170f32363a0cbc65f1b0601246b880bb1aee018c0588319022e363c2988f9b0eba3e8c0cb85bf1b1a03a41f7817d1ae9065e05880bb1f0235da0bec2691aa1045e08b80bb1aee197c6c180b10b863e040a0c65f1b0602ec6bb85c30c9e00346c580b31ae600c40118029001e022404589631af2361422084ff0822036431086352751045e05d8d77001a362c0598d730cbe360c018800f01ae045c044808b1af2361416484ff0822363c2a586350b864ea44b14117817635dc0248d7100c602c47cd8fa3022e363c1648ff11af1045e32f8d830162170c11c4115816635cc32f8d8309ce13fc43b8d84817702ec1628d79011202c415f8d7b198a01246b88063059635fc0da87790fce0b346c780d7001a362c0598d730cbe360c08a84ab1b12158c3988ef71b0a139c43b411580d2354405d82bf1af633140248d71059635fc0da82c51af2022406b80c3001a362c0598d73016203f400787db02aa469480c85630322150a05dc00d1b1602cc6b98117022a01246b880b101fa008c014802f001e348c12c80bb0282363c2ed85310892092406c83171f4206d46bf8735032e18820a0c2b302fa354432f8d83207a532a05dc2b3001a362c12c80b31ae6197c6c180491ae202c42558d89028204ec05d8d8f0ac61cc46c2808b0bb902ee0248d71028204ec09e800d1b1609640598d73022e045432f8d8300c602c407e8023005200bc0078d230bb614c42248249104e02ec06c87591e0e412439a870127d640aa0a0c141065505f632f817d1b05050632f8d83009235c42558d89056600346c58259016635cc05880fd005e19941ba81b51afe158c3988d850f320504062826b032e1502135c00d1b16158c0598d73022e0454017800f1a461ccc36d85cd04924bdc13581f68b9b363c32f8d83056600346c58259005e17346c694d70f5e1e346bd41418cbe360c0248d71095636243cc8d8f004600a40a047318882524a332c00d1b1602cc6b9803101163614220866189fe10221bac0631f061de47e483170fc2001c12485b910a10ace0068d8b004600a47ff8d8684b3008c014800f01b63dfc06c843b1b0d00361ba8d77001a331483e400d816635cc0068259062e00bc1ba8d77059609241b18d79011216e40248d71036e197c6c180630162) (q (ReplayFast.packedGroup 6 0x109466287430b7e36342dc94d11b1e0f74056800d040201246bf82cf00e202bc6b8909d011e35cc0d98d8b0e6a462c87382690c2e1eac14140af801a003c69181af036e35cc6c5904f0d421c8c0cf84f7033101c60128d770402022421280691aa2004c1558cc500c2003400788271f361dcc3ac8fa300f608cc0aa813d02e101260128d770402022421280691aa2004c1558cc500c200340078049104e3e6c3ac8fa300f608cc0aa831902e101260348d51002600946bb82ab198a003400781b51ae201241198f7d0eb201ec0aa814c809306d46b883170cc5009600982d100d2354401282cd1b1e01c46c3804900f3532c6c14049a992009400982c51af20a9c66280691aa2363403c82431aea45240244079807a07fc7f2807680e300941628d79059a363c0098cc500d23544a648d8d0d2e53346ba8f9d15d6185c30d87b31b0a1d746ee90cd1b010126103801300d2354401282c51af20b346c780d7019201b40068d850c3601248668d8100ba00d41d883b71b0618fc2dd824319510096036800f004a361c7c58d8500f201c46c14079804a361c036800f0872036401680211b1a175c8204071804a361c036800f00e2362c21d851f01b235e401081451b1e186c01081451b1e363421d801300d235440c8875e80e310ac04580251b0e01b40098cc500d235440388d8d028a363c15780790e9e00f43af407980d23544006800f05aa06e40db8d7f1ae202c40a5875902aa01ea038c01300d23544007802101b210f46c785bb055e21fc015c02b1af90096036801305a201a46a8800f2992363401080d9004a0cac6c187af1b1e0dd422484430492362c6c2831705aa148c25985e1096e000c3f0876329b900960348d511b1a004c662800d001e01c46c185e3088a10fc6c78d8b1b0a091411f8153004a0aca038c5b900d23544009869b198a1ebc6c784431b0a3f843ef87b505b100ae3e68025836e35c2009cd7b002602ba011c44d1c123f3c1d494dd0ca21d643e783fe802706c40098021001e16f42df8d8f1b060b0c81d401380d23544011806b00da01bc6b880711aee360c012802b122a0c646bf8d7d04be35d40fe803d00ee1d643eb8f7d002608d46c780b929f253846c5402b804601a46a8806d1aee01ac0388317005635d412f8d7c804b01a46a8802300de01b46bb806b00e217cc9798025062e1c0c1a1825f1aea00aea48803d1ee500966be8023004a01bc03685f30bd601a46a88d8300d635c4067800d001e53e41cd8d8b073210c4a7094f3036e1c943ee80bb10320554297854d00bd00960348d5100da35dc0378d8300d601c46b8800f1afe0adc11b81b50e8617bc21281551afa361c1d08f9e8047008c6c7802100d2354400780251aee0ae40158feb01b235e408a82c10f3635fc7be875900f6055408b8d71036a0c64a6282b0804b07240118d8f004201a46a8800d001e3fb40128d83056a361c21b8d850756460c3f08763048a092c6ba803d04b201e403882bf82aa052a15acf7f04b23e9a012c421057e0084006800f10b6111421f83eb1b0e362c6c282b5006e3c0c1238024856b022c0348d51057e0084007885b1b0e1a547bf80611a4653747e787610ec61d746c0883b0fee17fc2fe84590e0a164c2a6854f07a6362424884e3080205b46b881b70e9e3e3c15a8d7f06be35e20e4c1c9036109660348d51007a1084006800f21aa01dc6c2875908821f5c6c583e729c2148ca7941c98046363c01080691aa2003c15c802b1fd603646bc81150f363df43ac81c91b0610cc3a141c980d235441d6807680570ae401080691aa2003c06b842103921d0c6c1885b088a10fc6c38d8b1b0a1a54425802b036606e41008d730eea35fa0e4c0691aa205040384023804201a46a8800f00460b0c6c380d91efe108422384430892360c6c28d8b1fc2022c3ef8f991eda435401e8d75049635dc8e7879b039235fc6bc867f06c60d7c96e41c980d2354400791cf06ee35fc18b839f073105f61d883b91b0211546c240ad9b0635dc0568d75074a363ca6887af039102b615580671efe1084006800f215e363c22184491b0a362c04583ab015a26bc3bb88271f3616fc7b687591f3236341f094f3062e0fbc0be40ad801a003c0db8d7100d202b46a884b70fbe1f847b6876300f60fbc0aa8258874b0b4406b800f0b820e921bac2d11b1e11246c581fb00ce3dfc2108207041a35d46bc8b2901ae003c16a8f8c865735ec34d8cc5088e10fc6c78d850656081c1068d75233e35e2195c43f1b0a11146c584471b1e3314006824905aa0acc97a42d5836e06e4a7e42b380c2022c157842126e61d3c8d6803707623c0a135c00d001e12ac6b8833702a5004e7be87d724aa004c8c1426985563314006800f0eba3e8c03d85d902aa469412cc317029508ee6c685d11b1d08de6b881b50f6d071676e8d80832f160c2da4191807a0abc662903f00ee35dc3ac806d0f4e003c1579185207e35e428f8d76828b36340578d7b028a35f20b8c14d1ae105160e28d8901f23314352843d02e2065c6bc87590f4e06446bb82cd0289071607c86a5087a40720cbc0691aa2003400784bd00f605540a691a4832300347be879b1fe216e418b902d1ae20c646bf82cf0d16185c822417180d2354407c86a5087a003c04882c920c2402c0378d711b064aac6c491a50956) (ReplayFast.packedGroup 6 0x146bb93e3004635ec0a08d71001e036c0348d5100c23d8401b8003007e00f47c18d811aea0c5c032400580d235440028d7503fa003c06d800100161d647be8233001a1e9c0118d7b29ea35e411a81411ae24f8c1b19279035e35ca006c0051aea07f400587591efa08cc000800f01b601a46a8806101764f8c413400b800a35d40348d51007a01c2002c00f017e01a46a8800d001646840158759019e360400287a51f463db43f080250112022c6bc94731b0900960348d51001e05046b891a1019e360406d80611f36490c0588d8b20d6360c82a94dc800b003c0a08d71001646840158759000a1fc407b8d7b000235f406d8235046616e405d813d04ce00946c68d83299e1a6c0be924f1b1d00160348d51000a5372015c00100d235440a08d710016003c06d80611efa4f8c41380bb035e3fc4966400b8002002c1ce8d7c8017008c6bd8001028235c400780691aa24f8c00581af036e35cc6c591a100261d647be802b1b0653446c79035062e3fc43ba402b801e05046b891a1036e362c0d78d730002031405f80bd00d23544006802b1b021e5434d869904761ec2015c05d076200d40fd82350b721512009c00f01b601a403d8d508017003c06d80691aa20184413875900f500060078013001e036c0348d5100c205046b88d7f036a00047cd8fa3104e1d640058d7706321762005c02b028235c46bf81b500d23544030800f01b600044138759009236040058037007a35d4032c207001e030c05f80bd00d2354400682490b7200d48af83b11b0a21fc6c1400b828235c46bf81b500d23544030800f01b60004413875900e500066bf81411ae2003c05f800d0112022c0058d791b0a00046ba8209111a360402487591efa0194a668d768093003c0348d51019e4682000c1411ae235fc00780011aee0c640748f7d0eb2496a000c00f234201a46a8800101b635f412d8d8d0d36255a015cd7f005635dc024806b1b0200340448d79041a022c6c2800f017e22346ba80871ae600240008317028235c40da80db018a01a46a8806f234a01cc3ac877b20ba360c2568d8b0ac61cc2039c0691aa201c600780db00ed01be09f8f7500e501ae0078013001e468400780db1afa01ac3b087b504b6363434d82d680d701a40678d50809305046b881b5001e036c0348d5100c2209c3ac806b0092033c6c0406ba342003a024c1411ae206d40348d51001e036c05f80bd001a348c6be8321065a01242f28d748093081c4d9402b862e05046b88d7f036a003c06d80c500d235448d080f71af600ac6c0905d1b0602bc000800b2142432a015c03f019e1d3c3ac800b1efa08ca012c00f01b601a46a8806102d601c46c3877300025372011c0f7001d004e07b8d7a801f01246c18115001e11140158d8a801f01246c18013004a35dc08a800f1ae206d46bf81af1ae6023c03781b71b163be46c780b71b0e1a641558cc5241e045a007c0b71b0e01ac0248d8300de004c0128d77055601a46a8800d001e054c18b81170eb23df47f88233047235e400285b9012245242a280d91b0a360416480231b1d045e05b8d870092360c0348d51019e3e9208ac06b0092360c00980251aee0aac0348d51198a04546c0803f0e9e3ddc0458270822b01246c183b10092360c1f680b71b0e01ac0248d83002600946bb8cc5088e10fc6c78d850d32022c86140cf807e537205bc06b0092360c0378013004a35dc15580691aa23314030800f087202dc0a2802101b20b246bc8089019e3e6c94f875d0b7243340e240cf816e01246c1806f0872003c0a2802101b20b3c06740b78092360c08b80b71b0a363c0248d830872003c0378115019e464c6bc861b004a35dc100801305560d143cd4115816e361404580491b0610e4035806f002600946bb82ab198a003c09d929f022a3c1209dc0491b06045e2dc8fca822b01ac00980251aee0aac0348d51198a0184006800f1ed23e04002831706323d8415f8d70819f35fc21c800f0372362c8398eed0aca1f142a440b780923f6a035c0491b0601ac6c7842f0fc501ae05b806b1b1502de00980251aee0aac66280691aa2050405b82371afe01246c1806f001e109c21a842d1b0e363c6c282cf1f1502de21080491b0601bc00794c51b1e02dc6c58427085a361c6c28f8b229219cc80e40b7a98a363c035c0b70092360c0098cc5107e470a024c00d001e012405b806b29ce053205dc317001a003c0aa813929ed01260248d8700d235440098cc5004a35dc15580710e8502c60aa800d001e04ec0b840ad82da0532038c5c30b7e05146c7406b8092361c00980251aee0aac0348d51198a003c6b88d7d00d616e40388d8f087a1d0c43f84311b0a362c2b280ad016240dc6bf40b1863241443d08f7d1e0e1d6491a8003219502b60248d870aca12ac70287311b1213d40c081ab203101c60348d51002600946bb82ab198a40fa035cd71002600946bb82ab00d23544662806100d6363c2e184330c62258c7b48f81104e001409e92ac80d701246c38013004a35dc0348d51028a10f42df896310f646546c5404987ba004c0128d77055601a46a88cc5001e534405684251b1e1d0c2dc85bf1b1a01246bc8091059203640358d7100e2222c057c061104e3e6c3a787730eb23e8c002807b027a08ca038c1b5015e35fa024c0251aee01a46a880130556)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcc439c477b8dd61b945f4477995463422091c123025200d2231c50d08c5115607c845488671bb421944218bea10823bbc613296d1dd632394148ee71bbca1144af81de12ba3b7c6411205197e017865e8c7f1b5431f46318c621f12317c0d30c5d14be288852e82f3184c98240fb82f23e4a006c0fb00191dae0de886e815b06f4056476183ca480239ac735217d1d7e1a492ce8e93162491c474385de2642399c0391fa5081622182048bff1c142ff46f38c92456a360c50d221d1aa632190968d4719043d14697810a3572332c0ef21ad198e1c894628cc30c247b5465f8036429231fc47d257d18d60938bb88c6349cc7ec462f870e4bea310c51527a1186e07190d48bff1b9437943ff87fe2de22fec53f28391636183858c87770ec41dd84a087cf10e41f345ef98ea32442908c848bcb03ac86b45e381d64a922f0c12d025e016c8a745dd859218cc87b45db8256049459543e98ae217dc26083e88bb30f1c26592b88baf4dec38645d38c9e4c722e7c521113515f632492d689fb1b64368937f09fa3c5a1e5c5710afa0f2a2e6c34905a910b6a41842d0301170637c8a0e8ac319bc97b454b9f6a4a822a2c53d214514e637d9291049a498a1f4c3e91e3d14c61ad946e8a5f134c24e41078a22134c297946d029a041c0898d1c8a5f48dc83d849c8a471354449451fa3521c2227fc34713760d9a27ac245278112b60b583d688c7453c6ee910e88ab10f4009443f8992294a218c3c727ca0fa69d585968287192c17393de80eb0eb475b83648023037401c80750eb21dec3eb808500c206dc21892b509663d84008814304620fa2219c5790cb6171a217c42f01b214fc7c4442f8a7a4262216c43d283203e4009442b8c1e4a12210c571271623f495144118c7a18dc164868e8803214c34e40b18caa02c21ffc3ff0992133c63243ff945e130451843ef94b6511c63343e78ad63f421f2c0f703ed084e14682128263016c24b8f1d02610f8e0c986c487c3184493e43c18c8e16c21dbc273075b0b2c12443a589a61c721d0c37f05ab0b549bf41978c86065a1ccc44f167d0dde2b786b923fe18e21bac4c525410d161e38c62865b17ec65d432b986e31ba16cc6a30e450b5e37f85390d061cda16ac3a324e21ce2162cd931c510afe1de83ec856b182c86942b38ca6517a158c66925ed0a8e37f873a84e310dc204426b885a466a134c05900aa06aa12dd00721ce0d92084c1090331096602993fe84ab110c92542438c82191417d423b9546346211cc5fb1d9108de0bc932e846b191414482a28467113c34e42078782103a100c82b0f721b042cc41cd8c1a190487f805d212d07263248223277507163348738838711e49e741b18c821e8c8598ee124b9064617193e08313199c10141818c920bbc35b417d8cda41fa0b8c3c70b2d05ae018801f0259051608f8ae080db024c03682cd280103a6a299456819f024c22091c4817304ec06780b9022e045205cc0e90171050628d8cfc8277066c09d40b9817249f4271413b821204ea09fcd0119e2341a067c0cf021204ec0cd80ce827706ec0cc40cf819e045e19e82550745033e05c927d019e138c074c1bb03ca0cf40cc80e9061245bc1a083a3058a1b1c2b3872305ce4aba067c0cf03ca27ba067c0cf022e127c05c927d062e04ec3de8a4f028206ec09f41418842110c21b92c3113e35b471a8e951d5e384c75280ff036a0aec0728f82827f0cf4036916f0a3e0bcc1d1413b838e516208bc117019e347476c924b1c3603542b68f1d22ad045e05c927d07ee28cc51f8a3522d228c208ad425022a376c0ae8d58822b056c0ac8d5281d308348b740cf8da21b641a040b9819e02e419e40cf8386043c05c933c817f0bbc1d140bba4fa507c05cc257074502de3248462816317d42b8890e815f19048938df90c6d01ee23b86e52272128425e83c5241501e6182806480e7192c2da407188e22c52037c4c127c901ae3229365053e193c90c4065a24201945ab40698ae630aa032d2611411012632282890c7900ae36b86cf067d00963258225133d008e21381b9104d004e16791c8800f109c070841509d206243cb87930fce1dac1fe80070131003e2748cbe801b0b0c35482fa801746fc8e092db196d0016343868f088618f2001ca4b1be10006000800f01ee35ec1568d7f055235e41578d8f055635dc05c81411ae2000c6c180050eb253c413584b30f3d001600780f71af600041558d7724b653ba001c001055a35fc1548d79055e363c1558d7729ae3b2a000c00f017e0004a7291a0800300146bb8001028235c400780db00d23544030800302aa35f4192824d073a468407b8d75167635ec005800d1b160d74009825b05be360c6c6925b09661a6c3ac94f10edd004e0068001000a35dc001800b001e01a46a880f71af635f4192839d167646840aa80db00c20d7412d82df1b1a3b2c34d876e801b00040028d770006002c007814100d2354407b8d7b1afa0c941ce91a1234a055406d80610ac640d40f98d8f0d3207346bc835f2996233c8188d82801701a46a881411ae235f4192800f073a03dc8d081af036e35cc6c58361206a002c03c8d8e8017003c0a08d71036e362c0d78d731a4641cc86884008007000c00987590f4e05046b881af1ae600040028d77004635ec1b18d7929de07fca7a40038002) (ReplayFast.packedGroup 6 0xffa6ded0c503320c347964db783da0362518c3e9146207945608abf0d762aba518c3e910b6329463c8c870dd23d5c0f58a3690b714d451843e987d22fda266c0ed014d0fa626683e910b513361f48c1d180e2ffc2668bf517fa24942cb85f30bee300431886410c922cee04a8a6890b72cec2664017802e216a3eec0170fb921de00b887690a7005c429447f802e11fa1d0c017074120fe00b883e8f2f005c3cb4123802e048a6d0c0172695176e00b85da88ab005c22a442f802e10ba16ac01705a910b600b842c9b2b005c7fe40cf802e033a595c017165505f600b817c9b27005c7c549b3802e26ca446c0171119004e00b80129b1f005c79b4d8d802e40426c5c0172945362600b9110818f005c06342e1802e0b826b0c0171ac1361e00b906085db005c1764d85802e51126c1c01728d11e2600b87889b03005c88348a9802e22a25d6c0171759073e00b81ce965f005c5974d7f802e42225cac0171729330e00b8cc29647005c5914cfb802e33ea6bec0171dfd35ee00b93ca8c43005c3104d79802e489a6bbc017238d2e0e00b91ae85e3005c1784a79802e43620e9c01703a527a600b8ffe905f005c77c4823802e40323ffc0171e61176600b8efa81b3005c06c4035802e00d2275c0171d710fa626683e90dba13ac54b43e9899a2ffc6038bf5078e2fe435c83e90ff2300440686ff0cde48b4571851917f643a453c8c028a63098c35944eb8a264b2c8a68b76899b2fdc2758bfd180a2ffc41183d308be2fd42669455268217cc2ec44cd97fa2fd422783c71442133426e8e9689d72ffc4118a97180a13ac2988a2089d72fd41e38bf923da1ffc417890f18020b5c27589e9164d13ae5fa8c0309d62fec29a8b829aeb0f1c5fa4d7383264de26b8c3c7145935769bc8d5993760d024a7c59113a1152e28d854a9047356441184db2586348c4a78d5c9a47117c1e98cb718c2282c6918c9a90474b0c6528c79192631646518d71104650a26b8c6e90982438a6accd5917fe2fe455584c10dd22a646808d1e9adb32046aecc7f0d76314a6accbf917fe35644a7cbf5180e253c9f24d5983be0ffa59dc61316752e0629a8659170214126a9c3c7155d1ae635c8bf490af215c1194d518e02173261ec5fb08d11aee2fd8c3c8d7301bc5fc46278d7e05c22ecc3c7226e208442a8969270208ca187c30f10c1165e1e385d90d721aec31385969a47113c74b4d1fa5ce4d1a68dc4cf187934661b790ec8b9b005c1c285cc9a131d4497c869e9a0f2f442fd8bd29a0330142fd8c068eef19243bb4a798b121a8c7708a7899fb005c32086690d5e034484a8f6f0c6e421c36781c4998b005c3809249210e1cda588d43d18cd13ae1fc83c708de2c442f99297097a4b043ff87f9108a203458d938109d52c461e383f916224e048a24cbf802e1bfc91582d70e760b3c0e94c3da5ce4e4a61bd03926d12fa637f929497730a2497e8048974302a490e8055032d228e4518b5696f31b645ab4b3ba52e4cd44ad4a0b98e2282c6524b158df214342698aea8b23005c2c84aeb802e14d48fb883f15c519e633c820295c714d439b4a7d878e2fda52dc7310c6d294e1c886810e711ec604e87de8f4b1ec43d24a339fa21aca068c64101a128c69bf86c70da20dfc151873d12964c3c28594db0a01217642e823294131844a2a4a01802e4bfc890828708fd27fe33c922a924306ec0cd81ee91c73ccc0a648ad9092220a3ecc5f51159005e490801705ce238a15cc2b90fb122d61d383c890eb1d4402fc89d0d39005e45a8921002e0d5402f401792424aec00b4139827206e443a49afa29a02524d4c6450c7122d649081e5116926862869132932325dc0f7451f8bf2147a4bcc64b25ad147e37386510a3d25de3258bec896312c4711448ba5421d4c24544d589aa440a4abc5fb0dd6147a48ac571286d15ee288856c879715ec1e5490f8ae217d42cb490389923d2247ec05b284d233e32291252255227e23b8ebe87430dfc9fc83a0819b14f406648938cf249d2251c5150945187e30f869c91170e3c0e2487f882a026a43dcba11a364f1468f4877811e4d5a437c86f1b86039c6de486f81be038472f4867a5863a2a1f6c3b1018a0fb2007c00f1c392196042808b1b4113ee27d84412235003e7328e631cd6399c7348e3d0826003a3bdc6e90ef5216e75c84a090a71b6c23fc47f08fa00d234cce8d0d323982162cd93058a365420c8e2e90a310a434c8458909715e4328920c907f1cec22a856c907b184486947a98dce1944201883b12ee147c43887a90ea2039c34e483b8dce46aa40ec0490886274240dc2d1187920669638235032e03b486b47e793a21e7402447e388ba1aca3efc2891ecd1d0622187408fbb02444bc47db810e3f8a3ecc0dd207d119606084648faf147428d8c828c3f104c30f47d386fe0d923e6c33707591f1e00586151d151ede29a922a8f6b05144fe47b381120aa47cd47b19f62326c2638a3e8f5f02240428db68f4f0f1c9f981708f4b3ec464047a38da61b5c2f445f1857e17c23d0c6ed0a3a1cb23cfc6090c611e7622184088f3708941758665a1ca1dd433282a48f3328045724797843a088c01a47959e3a04ca3c9cae313fd1e3e2c1878d8c224a123c1cd5b09411dfe307877e8f0348cc280477f844a439223ac11108e91df636b86d30bd2)) (q (ReplayFast.packedGroup 6 0x325ca148c5c86570794451413980be1454451832d0d7a03341f488710ea2240443587b90dca079409c92e1174614649868a5a82730b9ca5c92c7042a088c10e91b9277a13ac7d7405f819a0fa443586bd00be31bc7028c6f065644da02fc8a303ca017c0ee8a4a80bf228c19686bd019a0fa4438875103ca2404483867b10d621c43a881e503ba017c6368c67285a314202fc841226e1aec0c38a2d128a250450382b3141a0bfc09c82a900bd19ee841867a920f033430a82e7120e4b843438eb11d260d542724907a58e08547d48c6b0d76316a480cbd11202241468493971d922e8c3d4c69d055a039c48346bd865a228c5a48ab919461af40f28c9306ea31e233dc6450512080c5c5867a8d7b21a435e8ec31942194c0f28c930ee631e235ec95f0c8a0a245c586bd193e19f6101867b8cf619f45ca8b9301b11af64348ec32716146497f81e5141e321a1a2c1e519250cb645180cd194e0cb465c8bd507d221ac41587a9195e21a44078b5305fe1bac561834518e6145435e821505ce4b1c65a8573185a1d2c1e2846b03ca29ca35eccb916a61af48dc91f902360f1465a84a10db211dc48f8c908f532d4c99482150f520b9c9638cb4868b2d4c1a2821505ce4b1c65a8c63078e30b2491cf411905247e1018645051244ac33d867d210a06141fb8ba519050d161a291b891472a5c5ff8d0111462ffc6e08bbb0dd63014491891f164e37e41b9837100be35d4601405f9f6621c43a88653140e017c4ab4d758c8a4b5a451cbff1b822eec6ba8d01114538162608c7e9147064c3758fb310d621046028b271bf20dbc451836907ee09fc14490df180537e67d988691d863b249ac91530c9e30041018c029aeb34047d9886b17f62fdc2378d7510f937060668c089a13193c32a8653179a080c5e74d078cce44b261fd41315612d96203863694b717bc28e852918ed07e609e81f8941f147464949af8ca634222a5cd0717950cb60668ca7065a32e21f4c7091f664f320ccc67b0cfa0362066c0cd03321be45078b64833303341f48b650a9630fc0cc89af158107163348641038a1f2436986cf14b60d9a61fc54b019a0fa43c1c57d1581152e5b280cd07d2152c0cc8c3d14d50666370851110b64534478935303ca042675f819902121e0a2a5c0cd07d230fc1f480cd0c92396c2be8ab70a962aca61fcf3d0afa2ad261ec57d135f1b8428a89ae8a9713142a54b65952e0fa4066857d164d03365b280cd11731be41ab83a0819b30fc5b280cd187a2b0445c8abe9b7f0d548764cef8e020d2c16a48b98bf622e41bf8a6b19de2aec37f835505a930f661e80cd157d348e7e68738987b033461f934d15822d94535837f19de2aec37f82a328e21ce428c844911722b046a8935301b207b44c48c3c99df3ea410a87a905ce4b1c55e4c3f819a2ae25b2c0cd152d262656089ef09a22ada492c2db05d20362425c0c3059a020413b461d818a03540f740cd87d2033430e8ddb06fe14540f281e103a2212c0cd930f1e2e0da436987dd0e71212e24e86d11a451876066837f27f2262430e42ed83160bb237bc1e103a23bdc3ee819306d1187606681e503ba138a251c4a30c3a10542098dbe8c3b39c420c8dc08947370c74084171ce50c3e29d873a858b138c25140cd861e212c22f8c0517fa2fd4a1f8b2707d22fe430e8bbb0dee2ffc96b8645180615cc17f80cd09ae518461f929708d60f142f98f70819b0fa430e8bf517fa2fe467792d7144203345b284c720520b14718461d860a0e3c30e8b7f16e50b161f4849717fe1be428a86e116ca40a47108e2b0e2638cc2fa85951802385c2ed824d053617b478082c4819b2ff451084c70a2a03344928bfb030a44726edd20723d124960d58f3b052e4f62425cc05061e0fa45938b1517f614545fa84d3124a20fc28c8bf908e24b5c3228c03109651dc600430f964e0fa418781df024e2ff442f8bff180e34045fc8bf5019a50fc7928bfa819b14540c991e9019a233c991430f964e0fa45ff8c05180e2884680830f17fa2fd42688b758e1a230e439882528510c3e28a86e10e46230c5fc864517f61ba42648ec108e2300c4358573061e2dd2461c477118520fe37c883f05bd36862fd8a3d09a23262188c311168d27064dd89c098cb32542628c7a8ea745d44e041c38daa070a2f8c6d50db217c21f4c3e906fe4fe43a9898986ae36823a9c75307d226246b68ab093131d4c1f4898903ba2ac24c4c75318ca31c46348c6f0bf628bc27083ff28ea21cc412898918ce31bc1f48c5108be113c4b48ea70a323b949bf49898ea60fa40f28ab08ea70fa43a9837f13120fa49a983e90ea6376c6b681f101d603e46fc818114d537e61f4837f0ea650646b682670de629aa6edc3e90ea635b41bf93f903da07646c087390e7a1b1c2af929914d535b60f28a3185ea0dfc9fc81e11462074446e8d810e7128c61bf93f903c207446c08d2322a21cf4367843b0ede52223a9ca3125861d4a691c37f27224dfa61ecabf156e2a0c3758c3c91eb13f459985008ea71d4c47a8a3107d20dfc9fc84db1a462ae46b6835505aa1bfc0058597155d23d61f481dd0ea50b8617982e08ea728c42728d230ea623d46b6cc990d76315a47acddb0b2e35b447a8a2c9bb717ec63f88f514791d4e5188c9318f228dc92f875306e928c61f48a3103d6) (q (ReplayFast.packedGroup 6 0x5a496f8a0f9576077460046c3823e133c3614145825217cc0a28583250a24f45a749b38be61a3635485830e06091493183b1279d051649e8b63025217cc3468a0f028a133c7ab89b318862c04a468d04828b24f450786870d1a33b4675938519920c7c2648cdb199e33341b78519183605541a481e5025e05146f54a0f8d1a0cd60aa893d02521b7c2f987030b02091498e9263088e0cd2346c68d127a28f40f58c048d1b24f434686870e0a3aec65c8a3d09b632c49c3834f1d191a3649e812902d31b7c01085f30e061604122931d24c6505ca02844701b21a341618169066b0c1419a41698be609141a7833d02d252fa503c3051d5526ce373870b10d23b0c43588410ff6047c93d86c3078a08542db85b30c961b5c5db8eab175d255e18289b2928b089c10f8034928313ac4a046c38e1621ac3fd87b90d860c5219ac703280a1a3447193d2848f160438180210be64d741e883cf048d0c8619083350305152e2c083d10a952506091945c927b1c1409480270c8e17cc3cd81290e0a009c53480210be60bd446a8b6908aa0f6a48fc28f057a4d0a248c4910db5241ea1d8014920347747a7439b95aa0a8210bc36f0736085c66748bf804217cc2db85b107a23622447c0210be610b242fc2f507b5091e88482470a950c3e3808397061d1a6634c8cc70992292234cc4cf09822952094c1290d322ffa094c699025217dc600482f872e14fc39d443b88761aba405c2eb258d201652e84cb148d1a6634c879f86f22da23bed23f067906560ca8c968e7f00842f994830e3f19cc35ec1d901b118fe0608bb48b170134250454b8dc213ac6c6433fa26a22020b7c33f02de0d1a29bc73f19a912ee1c5838d01b112e638f86b6896b145436a85db09390f761828d5906cd0e06882849c868703dc22e91991da50c1e372851d1e45052639086b0826f0174a0641298d320c1c1a1813717f2052426484bd264204a451041498d320d0c1838c09026e09142f98149096a0f7425c864f0c3a0e0225ccf4910d220147618bf90dca1c0c2f98ccf22f20dbc5fd84b90a1614042818f01137651fa25ac2450a32333432785eb088a0e021eecf4910d22fe438185f307ba1e8c2f485eb16261b547808bb317f50f7634c80210ce219cc0e941498d320d0c5fc8307181204dc12285f3069e12d45fd850b0c7e05242f583811e02111428041498ce205241a785f30e06091448480210a1618fc1ee85370d7a20ba1eec0150a010e0e9cc8c7282530d3c12287030d0600842f981288703091438187a30bd217ac36482be868717cc1a482f51f2e52fca4b83490be60bd4a5f8f97009e091438180210d0605240ea807f16560e0449e80d8860f091438185f30cde48b42f485eb0b1641a209bc2450be60c1c7d88c0917fa2fe47a48869100a3b0c3728b9d0ee614841b7864f0f4617ac1ee93d3026e12ea183c705060e17cc122834f10be30245fc8bf7096a070c5fd8079152d0c1e12287030d3200842f983830efa0d2417a842d1f2e52fc027822b005e0c1c19f854b06851df612287030d3200842f9877d07064f9c3cf8f4910d61fec5fe8a2124be2fe23cfca2b111e308a1c1c2450e061a6401085f3069e1a0c0a4879f07060e0417a94bf00fe01f406c8b2b12791e7e12287030d3200842f9880b0efb19bc916879f0efa17ac222871f057d202e1a782450be62ff45fc880b181105261a782450e0600842f98ff329520cf43d18447029219cc06c86bd9b2a01fca5f46998e0a1af400544b588e21c0c34c85290dae12d2094c1c328ba440c0948b2b279e0ec49c146bd87d21af42fd8c0490f71ef422492f6901711b429084c50e0612d436b802b06860dbc09b915c896b1b9438193830bd20f7432784b510164a1a35ec6bd0e0a002a3a5c50b15d51af61f48bfe8d3314a4238833f06860dbc09b8a1089731c0c23586d50db24e0c1a383dd026e12e2341c30926dd19ee0f28bfe89ff0c1427f45e38d0a1a0c06c454b87060532239c38519dd0fa61bc834922f50dce1568022865b00846a8432ba7060ef49e7431f8a421314666405f80be1af42fd8b4f00be152c35e88a3065a17ec1958abf0bf60dcc637800b0cf6077443d85730bf6326417f86e5147a368476a8c2b10d621a44158ec30f7e20142358c9918fe29cc09e85210ee611cc1e284bb063e22fc8d943738bf6002c75e8abf0cf621ec2b98c2b08da31fa195c8a300be1af42fd81e5157d017e02f8b4f019a0cb41f48873104a017c35e88a306e629ac0f28b470656178c18885508bc7146428e930d16890dce53581e516ce2d0435d8b3e86570e645a341ff8d323a0a09cce831622314202fc05f157e04e419686bd019a0fa443887511202017c4348ec310d621044158abd0dca194c5038c2d23f20acc8a98b1b272e1a7421381ff06e6039c2098941165104e635e80cd065a0fa4438875106560cb435e80cd07d2017c09c8aba86570a24101806b0c9e4e5c76482d106de1f7c1b480550bc504e6438875110d620ac32a932910364e5a02fc0cd065a0fa4438875110d21af437288a31202017c09c81e5065632c42b98c2d078a0bfc3a5846b14e50cae33d8cab1f52085446c4139914604e419581dd1f6104e6451832d0d7a03341f481390cf60cac4398825120e21c43a8886b108220ac32991f905662834a5d869c920f) (ReplayFast.packedGroup 6 0x17cc55d85f705d609e455c416982d20a92187c2eb044a4c2c6b543098c92520c6b68ec71ad50bee324879a84f308943324247861e2d2a10bcabb0bf22afa0bdc6cf06610146028817b0056145437080170e0a4a648a3805e82f700ac01285f3002e0144015870500be192472d8a97290606043388fd0828f025453541298a6a0d8439d4123838e36f207dc0ef15a901460288025005501a60f28a6a80a3033400b870500be014438292c307fe07ac9904051805601446538c7917fe00842f994830302193c339831f192607646c1405180a22fdc028801717762fe40348c0280a3005c01586490ef600842f994830302223c32786730e1621ac420812301f631cc0288c6c81f703ec6418cb500d311b40344123802e2f5407dcf4910e6209443588410c9200842f99483030210b432786710ce6113410b88a901f209fc2ac873f28be325a028c21728be09fc454402b96ee29aa00bc0210be604a436f80170e0200ac02885830c861aa49e183d119f61b6c90184ea80a300ac09486df00a2192c8aa81290056014400b85f3044a192c2db83d12786340c3af81230e0a00842718cc3152d0146192801701f6051c09187011a461ce412082c900a20db207dc02b025205ec10f8021044e13ac36f85f301f505ee0a381290056048c00b85f3048e0c9413c4147825200ac09180170e0a00842f98647276205ec9e1920309c60cb46618a68824704a401580170e021c140108123044a089c10f84eb028e0f3c29185cd14d1051e1138701128a33ec0a341238056005c38081290dbe008409183d1079e33ec17d85a30db613ac11e838f1fe50bee0158129002e0d3c2f985b105f622fa0a3c147068d044e36f85a5092100ae00b870102521b7c01085f30056160c32192f10d52480c19a83090db6044c1a3c38f27d50cd636f8956861f17e45a74051937649aa015c017071e014400b87010056152c094817b061e1ce469182c9060a0db44dd93ea86631b5429a878115c50c961c78016861f04a400b805102f600ac2a585f3071e09e6380873b0e72348c16182411096006c09b8fc3066901460948017065a0144129c225164d014600b838f00a105a604f93b280a301442a580170e02348c39c82c9185d014600b8129004217cc32383eb0cea01441cb8d811b2a0f6c07a832480a3005c09485f30e021cec872802b1e3a3f0c00b81290c8e17cc1e080510dae0fac0b4870100420d1c12983db02df47746c140518e021cec1f580210be627d49d181cb1b0100ae094801700a2089c38086df005601f618290a88057152c03e8129002e05ec0288227071e0d3c38080210be61cec69182790a6a41cc622824102de00ac66083c319f505ee1878701004217cc0b48d4902f60362028c129002e161c2a5805084f31c04691873904820b0c13d407d802e04a403e822508e62c9a03ec54b0252005c2c680518e020144198834f004217cc341827900fa3622198c70104820e3c69142fb828e0e3c9d14051869e1c0436f80210be64a142d985cd00a209e413a807f05f60b0c1ca873880a31c041208d2306623fec028458d8b0e191c1f586750be60d3c38086990b1a1a341cb8c150e751a662c3864707d619d42f9834f0e021634417868d8cea00842f98d811b2a4d7a2c6c24b1fa20f6a2c3c64707d619d40b4834f0e0200842f983c113ea1b5c06c839729b1152e00b8129263a1a14012854b21ee30ba2a5c017025217cc380841b848a106c9ae44d582c241c433f840888e70084239441b8b02498c1d8910887d700842f986af198a1ac2192c27d064a09da19ac5b30dae1c041a382411a4505ee6ca845d07b501461a783d500a209e413e82411dd105a61ca8677249105161e7854a81f746249eb401781f60cd42fc8145025217cc00b83cf27ae31ec2ff8caf120621a47618abb02d2160c9428b4a82d332bc65492e322a645e41b7817a802f03ec19a85f9025217cc354801702d231ec65792e30992333c666836f0a5205ee9368c8882d304a42f986a902d1005e09483350bf2051449e801681f726cc19a4017957617cc35486df00421c0c2c08245263a070c9e782471e4216bc9319417280a1634018801f07d61c8406c8017058605ec07d94be866b24f409485f3066a160c9428b4e866b0cd40a2893d09aa32c463f8cb90cb613244818ccd10d614642948841191a1b041fb841a89ab24f4346814502522c045d58c430c96089492c818f117d0cd649e8a3d127a1a343438145025200841a78335196231fc65c865b09aa0f441e78b25063e39fc64c85bf1cb208f44a044d5927a0cd465c8cb10cb631fc0a281290042048c113821f09d60c7c26a8c98866b1a3449e8145025200842f9858707a20f3c5d58c431602340c19a4587927a1a340a285870251148e2918a728b0f048c1128baa824700842f985b30b6e1b542c285870e42048c250468d828a04a436f85f30b02070c8c493ce82d324f40b4433586f22eb20a2c1290be605142fc8a11066a160c9789285042a1a342ff86c316dd1a3609485f30d1a0cd65088155028a17e419a85ff0d321c2c4348ec3145633946748cc70ca6454c8bc836f19a249b456e4a2b82aa1a642ff870b10d23b0c7ab85ff25c632bc644872b06de49b455d4335866a28460a289b38bf204a42f98a110b064a144d98b4a942317e449e81290e0a)))) (q (q (ReplayFast.packedGroup 6 0x27ce32091e0848f27cc26882469707133497786b2970317cc354802a90bb2174a144481890216d239bc4430e6d0f0e1e1803496d313541d9907080f709241d6807a8a7f0074124418d8a7e063252ec68d00a608d2240cffb0901280e2048e1b14b9161e501836689bf137c2c34b65817a35aa5b1c17d0c710f0e23f83c296b3092c12886b0965718ec048859116ca00d22e3c5710b8d1d26133824d0e912ca69608b5894c3034c147855c949b32cc63083f9191d2916a5d869e82e30f1c9d681708b2f2914526859714c12c6e8a490470c6d141e82182610a0d2c4e5588d53157128be5178d71146d141e22e86b688fb181497844078326143c23e84070a0d2c4606b93c68b8b15c42e291610b311de6636865b0ef12bae06180c50d1d0f0e20383c28a6314c43574aa98a06142439093f527ba102a3bcc77919d12a9e0288c069547184c38e4a5d8cfe1cf252dc3a304960cf23d0c5410f41291e1288e8a9457510c28147a184763a223bcc7a119ae3d14668423b954608ec3bc851b19fd28a65f88708928f024c04684a3128d289e5f98c668c572f443158bc08a9738542a58d6e944b16149274411a4961042511ce091bfa37ea50fccb718c2113c64d4a11947a28b42278a34941b49641bc8a0393760cf2315c44f1791115e315845691471e943e347a791461e9a500cb950745255e2a0895682b7394c0ad8e1893eb19149b449df9db61d3c06e8dc2936726cc2de85bf1cfd26ce72685bb1cb12666002863892af17bc744463b8c7218ec0498590928b18241db494183da3602216d1fb085900460088e88863317bc7378e25063239522eac5d5057d24f606180d303e10a4614894348bdf296c2f787d71939240e01d80390001228e97188a2876f0edc1d14401849a44220a0c653080104fe0a0813e917f142c5c048a98c06484a451d387197121f622f8e82827f33d468b8529027d05066788141027d1e9e9b38cb48c4f17d42b887a680f70b3439c40519776014403d8b3680a301ec0288aa68be3189c43e405180f6307c02885f118651dfe2608d1e80a301ec0288c470dd600ac262870710e62094a148c0e80a301ec0288c1f03be01ec60786eb00f600ac61984c50e0e21ac3fd857d1832165c78f8c3b078a1dfa444cc0b25823032432c64b173d20e6323860f03924eca35cc1290db501ee03d8a968ca3143468a407b80f617c60ef805080f72ff403d8a59005619445fb8bf90dd61c1c43587fb08da3c7c1e286eb0e0e21cc41285f1236a0bfc9498c008ca300ac375807b14b21c1c4358bff0ff61ae45fb407b9d662ff40158705107201ec013865080f7014441c86eb00561c1c435880f0a2a049c5fc8bff17ea3024290807b21d22fea41cc5150056033468a86518dd61c1c43988250be33014a148bf480a3300c5dd85f1140601442648b430be32a5c5108051144a0144268870506ba1bac0158865044a00942f8870910e220e43288c0090cb1b845fe92cb00bd212e52f844f14851e865ee8bdf17c21e845ed48098ca628347ad935510121a72339c2ad113916962d28af88ccb13843a545f186ba10fe175864910950146015843f0e1a21ac02886728b470334639443f97760144382802b09c210fc1ae8e8b0c12181402f443f97f201445de802b0e0e21a438284e106ba10fc5118a2708da168a21fd025087d168e2bc941a80a32eec59385a30a2a17c4028802b0e0e21c441c86e10e0a300c6008bf914420d7432886490cc9194602f8c05044a1942332c705171a138c332843e90a30854425c29f054a3adc4cc45a394d2212c2d181f290971c141ae805f0be201445538aa9044a00ac383887110723004328c5791076194428f827f0b8e0b4414e822d133120be3258e5a88ab47dc22a42fb8c1e0bea402cd971401165e26585968f37039c42841298da604a23c0c50f225d197e018865e8ea70334653473f810e219223ac33308e902ee1a680ba8e1701848c646c3a7f222a2331c0d30cc514e63018538800f06cc0034699a7f2362a346c64529351a0e9fc88888ce73064514897b183d199681487528be31b842f88a970e0a0d7401586091d16138c9658b768be317c40128b268be31c1445145cd8da217c22d2c02b15a2347c56f45a38c92396a02fc70500bd16362ae8c348b0f292c74541298db204a432c455989c63a2a2a5c1571c6d14de38284bd1f6234741ff452387260e445c144b987264984151449183ae0362239c37f1a45115629a8cbe889b277c87989da872f0e5c2fc921a87d71bfc3a543c186fe0a8a1cdc04b23610e5e58085f715f50e561fb912886db0aac4b941c9813e072210ec01d043a52021a3c0150a090cd69a98f8686634efc29b40518dce0142196c11f143d0c3e23791f281d303a42fb830e864b338c2658d0e861f5304402430985ea0b2e13e827b0d120b2c1d1427997de132c5f04247899e2b620a4c1490746115435b40518dd21bac5f2402b802e1c14015827900be01444bc830880a309e402882468613014413c82168057014400b87050be600ac13c805f044a085c0b482e7061217e4602430980a230020b4c64b02d109e601582790612192402885f30a2634540668b8d05d61b3425c86b108b6096a184c5f306121924187430980a217cc1758309180217dc5ff417b8a1605ea18fc39b053d09e6015864900a2) (ReplayFast.packedGroup 6 0x7f6202801483971ffc500419797e21c1c435882b0ff6065c4a1913716dd065e5c492c116d904660fe8341006b0e140cb8119006a10bc0fe8701071e30bc3e08d22832f0e140cb857d107106a678787dc832f046421781cb167504661c2803503fa065c2c186430e021b7c1828d7304263c742404035885e0e1401a81190a2a528404a4119870a0cbc01ac1cb085e0e141a78705004e11f459d93f110ca192c52584e503fa1b7c1828723065216d42db93130daa161413682a5013e06840d48035175a0464193895684db1a1c13687a71d190ca60e58385085e1c14013847d1676192c36f8723069e21943438a4b09ca117c0fe84d5180a1b3c940832904da255a194c305054a07fc0d0832906cd0d3e0e5842f14b2072c382842f070a11f459d886503fa136c1a7895689ab1c1421781cb173a1c34438875103fa0c141c280271676192c36f90a9013e0a941688c050f4e1a7a23ec385173210bc38292c3173a17fc3838197078a190c1c280270dbe49bc4c4442f8a9211f426a842f03f915261c28513294207f423e81cb173a17fc3848305167a21a4761886b10822cdc7558b3489ab4ff41c244898a6610143604213a93a065c1e783d119f6160c5cc8213176d11f632193f7070910be380830508370e3c924940b1a450e160e58a96864332742628c82851b0d241bc90ec83970a341738321039650c40fe43418e06181420d433b860a0de48b78f290b0d0c8614682e714d50b562a48e9b08921aca146c1fd06f23eb20e5c643133e07f42c18321032e0f3c1e8949d19f60a3425e81cb1986084e11e821283970b540fe85830642065c1e783d1293a33ec1468fb10c560d2c0e586431f76104406290d726d229aa146c47d067607f42c18321032e0f3ca4e83d119f60b5497886431f760d240e58411085e035c12b899906f20a3434193c083970e1438092f70f7a13541a08f0f03961f72217c33b064210bc96386431f76160c0cb841101ae2664a4e828d176d10be2c18197173a3eec16a86430676104406283c521ae4da42ff870710e6209424483f7224e193c21785ef174912262ff870710d6203c3f58a7b109a2b1a217c5ef1d890cee564832185aa1c1496181971e3a07f41a48643133e3eec2c1949d25e20c846a88b9b0822035419d8257285d0cee963819703fa52741908d511f762e6c16a83c5173a262438643218c86160c4cf82d5293a4bc40fe8b9d06760c848fe82f304ae1224380842e8913190c2c191fd293a0de49e085ff04ca1c1c2028869224e3b0c3278ab715861dcc559433b8a2e2fca190c1971e3a50ac321899f1f7607f419089f50ebe2caa190c1971e3a07f4978832104ba0de486393c086431c1416a86df03fa190c0cb8583133e136c3ca8349078a52745ce827304820c8492c89bb022a27b2190c1830642079c19d842f0db617fc235870710d61fec2448a6e8c570de48b7828d0d310b563218be50c861b7c0cb81fd1e3a1c8c92c81d922ad09e61c2870105a907f60fe827912f218ac0fe8b8f012918ae0fe8279065f190c96b427983fa09e4444827903fa02545c3827983fa2e641978b0d04f207f41978b610e0a3eec5908643173a1b7c1bf872320661c3443887510c56067c327931084f30cbc0cb83c516c22eac3828fbb16422e7413c8fb32066262213cc27917de2f644a0870c865f07f419788331113014432586df0e46192c0d39368906707f45cc832f971e07f404a8b8f03fa52740cb8833065e2eac5b4888907a20f3c1468d7e9113065c5d58b9d0dd61c144198b8f1f761c2443587fb078a2ff459c8c1d12822222197c8330c862e3c0fe86df0e0a009c5d5832f173a1bac3828709032e0f1460e89889067527432181fd0dbe20cc391837f03c207440cf8b93262120ce5d58b9d0dd61c140fe8833171e1c240cb83c50b065274321899f0822035c4cc828d176e2d9c4c4c86b0ff62ca45018988976f14541e883cf198600d424b818f28712eae0fe8b9b8c862e7a5c3cb8703f92e3e0fe8b61170f07940284b618c864fdc0fe4b558c864fda594cb9b16c22e3c2428307176d280e4a08b2916a926265c38b6a928321c43a8886b0fd62eaa419c583032e190c36f802724de19a431b8211140510ce7d988330865132e2659428905f0dfc0e247b583b2250210dc1ed02f907f65ed8b9d0b261c14535864b26d2050c01282e700963adc139827706aa183c417812f1312117c52584e5051230343da8d551c1e37946f48de101ca00f40fe82ab043530363828a4b181d26265ed8a6b0c964da40a1802505ce012c75b82730c961b7c39185e503b207b41ce807321924cb2417cbdb14d6192c9b4804b05ce00940a18eb704ee183c55f8bdb14d6192c9b4804b05ce00940a18eb7105e09cc1aa8b9d0e0a30344c48c0f84fe2adc5ba8ad110762b3a606cbdb14d60a240a14c0b93da133c537484d909a2ada5f9c643226118ae315869c94070dfc5014be58dbe4552530c1d503ce2982564c643242d2b1e5648ac71d6a2b2a5eec5c30ab52cae02b80a315d62caa5edc051032e29a45dec68d00ae08d25dac6df160d2ece0eb81e902f92ebe0c181bd02a52eae426823307ee193c8934ba59972318c4b48c9c9707029c7638b82973b17cc978802a90a736244294a61a93a2e4a398c73116651b163628a611d7d2e4e340867f01b1)) (q (ReplayFast.packedGroup 6 0x21c445e8a6d15a60804a478751064e274433c8047158a193c56b811d04722e8c8bb869d0e8a06e41b8842701ce1dc212cc259007e0a9654286eb006e0854768857315a10966035821d807e00dc10a8fa9159d01be82b8948807f0ca403785fb0bee37040158037043a00fc1cb86ff0e920e8210ecb0300d62c2a037c329006e08540378051155a3ea4552867914d101be194806f006e085410e82590dd63ea418387091da221c42b9875116122bfc57a86ff06fe1f1439c84cb1609096601b8215152a2a2c7d48a8f14ce1bfc1bf86790f8a1ce45488a930c9e215c8fc421d806e085410e86eb05ca0c9210ec21515121ba410e91bb152108761938a6680df00dc10a821d00de1bac3848ed110d615cc1528ade843b00dc10a825915021bac10e425980de1bac7d483850e1221ac152825915b90e1657283c7236d01be54383c70b3a20c4400806f15110ca63728037042a0c1c01583259da215cc55e4307806e08547d48a6b1576062402f42e58dc214448a6805e806f00dc54b429f8a52478a13bc3c70919091e380888a84670334631421d95361dfc54e40e98dc211dc0bd86b880ff0acc9dc942c807f17cc172802a806f12b4007c1191572003c03f80370bee005c015811900be00fc0358a3909a2325201bcac3006e03a408c83e900bd00de535803706aa046438280e90c2a08ca01bc07f048e13444f880e914d601fc12384d1006e27f44fc847d043a27ea123c00f156d08ce173827d04ea0e8c025829d06f23ada10ec6530ae63ecc4d2886b10e221043a8861e81d301fc535800f097a03a41aa8fb081d31bcc025874305ea02fc216838504e63efc304820d0f9a060a03fc07f005617ec2fb827700d62aea03fc00f00fe03a455b8b0b16ea2b5a074c07f006e2b5c53f847d0f3e1d0c79e8b09152a09fc57785730dd60fe4878407f806e003c2cd887110d21d447618ab700fe03a410e8ad3117a22ec404847d15a1087655f88c30b3503a62cd8873104a29eca148a6c80ff0bd40078ab70b3621a4761803714d619241838f3d156901ae32086091a0d00de08c803706aa01fc03585f3005629d4173864527dd01ae03f806b001e0464074842f064903a603f806b001e046453a8acd15fa0b9c963859b234e0ca203fc06b00fe003c61f800f00d608741738ab7046603a4585423382321b942cd887110d21d44761823315a622f445d92c710121692119c873104a21ac152942915c1087653d8a6f0d7629b203fc02b0bf609da01fc35505ea17cc015803f0c8235aa035c79f006e0d5417a81e714d61924379842d043a012c4a24037806e005c2a44037823201fc01b802b04ee17ec1cd40378e0a003c03f8119006e091c173870d10e21d440358afd159a4b1c194406b8e0a003c03f8119048e1c344348ec310e21d4455b8037053e01ac074cad70d762b92035c2e70e0a003c123806b117a22ec963880915a101ae3828247285a1aec119865500d501fe00781190a9217cc0158641225a199c5f880e900fe29bc96c94651ea915260078ab70e0a091c08c870d10d61fec2a489f715b62c4c9b645498e0a003c123811915622c4c2eb44afa716129c951400f801e0a34535443f85ea18247cb439b91b229d214fcae113fa346c569427791b229ea12cc37f17d101fe173936907360a7a01fc07f05e609f201bcc0b14de29d496c85d6801f046402f800f0be60bd4257400f801e182453591fb0302520c22e845b0e3d003e17a803f023229ac8fd87430de607ac75b843f1eba09dc00787b523f6192462487e308b636142b2873c801f07ac38282590d4a003c25e81d903da1f742bd83fe801f096435282c90c9e2fc40f58f5d23f6192417a86930e0e15741b7854903b207b42f287dd14f205f458c80a31cb615b4223801b006e4324816800f055a25cc5898d688abb21c43248ec915fa22641448b088a9319240ec81ed0146406c00d86cd256109660f5864905ea1c1462487e308b60964051801b003e0fd42b585490c92396c1ff45499d6e396c2b2902d1dbe353c6978d3917ba295a256c1190199126e24e8381095a126a01fc2f5007e17cc257c0210056190481386b108ba116c33686bc807f142c53586491e7a07ac391812f0d9614dc01f8609030215ac6a6403f94d607ac79e850b0c921c8c36387050cca00fa136c59304d90e2622486f686db1bbc2e740799ae601e201fca6b0e863adc17a86f3009609cc1aa86490d26046479e8b07025e0f4c1c487991a4234a46968d27007e0db21c4ca6b0c922c1c365850b0e861bcc1c4864f05922e8c0ec85190a02110c53c438994d6192458386cb05ea1bcc62484af0a16159428042f98a1613842b642e599fa0344334864105ca0be43578d9307121ce43e486d310463c5a26ac2892182252a265c64f0465120632292c7046a4dac046809f05da2e5440e86d70b22063c895447d85121a345de8a5d0036007c4d087e70dae4f54895406b95be2b8456e828900d510be7d98873104a2bc45668afb09962b6a1c2c0bf1e1a03ac6bc42a590560a92193c6e1064d0d3e87a898085db0a245dc83692202110c17641998c8a0a244e8855d03322662183d1d9280e0c1a1a0c64f22010cbe329861e86532bc457d942d15f10c9e3229154854b0f1c2f8426d878e168a109c19326c649bc28c86cd22464a7207ac0f51ad5) (q (ReplayFast.packedGroup 6 0x9ec7a5800d1dcd082630986dd0412024448f8641204e422c298825f0cd62e3461e81cf08f50c96104822a843b0dfc10e84d485b710bc9c542a1a21a1d2a136c64905de0a843a180fb18910976144864505b60b9c4cc86d70b19090625f852128cd08f60158708842704943ab92d2835f17448e140df81be1eca092c423082621e2086c1bf03824cea084c0cd0ea609b463140ffa4821022071c0c3211d01e61dd83f0807b00f410980791f621c1401e803503e6138c6a084ad09c6090203cc03d0426038c01e803501fe1e940f987a11a8212b403c40ff81c61bf438c40e3806a00f427186fd09ba03fc0718125060a42e2071c515095e270407140ff806a07ca071d1d5189d00f606681090e0a138c7d880171d1609746b182511c8600f412b8e6101c600d40d780ff047a01dc3ad8767201e3714a25810d048301e44ab423d9bb6255a07fce611be208f407f84f4847b44e44ab41af8e0a138c7d880171d16094401b40ff8a1e03fa084c109281200d4603410982120c9412283370dfa1c5c12283370dfa510401a8245066e097454b81af047a04ac2758079006a091419b8a970a2a1b7488b85c2835f1bf4a208515138212342a083e1067504260848245066e3bbc4ad824109b9042612283370dfa1c5c12283370dfa0424a2040ff9be2270427a8e2301fe06bc0c98e3e866f138c4514241864a042612286150dfa090411e8035066e1b5436c847908ee13ac0848515025602542d383dd06c62f9c34791a2866f091430a86fd04ba08f401a8c4f0212025403c858f07ba150419d8d7f066e04ac1f0c5ef1ac90cee2a0845f1422293c742410994d200d61a48a0d0bca091408483e106920cec27083ff025e35440f2852b002e00d426f452b869207941f0948d0f410cee122810907c20d2429580170676138c3d285d68a5704242f88511294214aa2f8c3e10692138c3d2879f143e21f22f2c10907c20d242f884e107fe37c42ff8109048a0d242f2403584a200d22ffc3e107fe13841a487931aa20794a4684f48be30d2408485f106771444a50833a8be309141f0834909c61e9489c8d510f42179600b85d7948e00d227ac5411d12293c08f8a5119a6275466f44ad8da212b207fce231ac60c5c08a8df1232203fc8ef44d188924012084c3790bae0d240ec81090e06091427a81db029904262eb81d902120d240f280bb1f5a0bd43e383ff0a22496444f849a821302ec27085d703b214441a481e51f5a0b8492c810909a1175e05d84e30f4a0de41a483e928321f1a2e7c0171d91170e2a086870f4e17bc748458b810248bc2c545b58af20a7a2d2c51d15cd168e36a8df309d505ae0b592508b3b44ec7a191ee8b37113c62c45978dfa4c0a050c0a1099a4df413e433b8dbe1c8c321833a8a5720f429545878b0626622bbc60527ad15d6290855c8acb0f1419f455d8aa245649c545498c061c5a244c64102fa1aba1ddc16b07750e3618282eb0c921f7c87e912b051202741c6848916c50e2e18290fd06e244ac1c5848903320ba43d845278bea21648e644898b1e063c2c88797013e08d215bc5f522ce19544539163105220ac15b8ec310aa4e2c34e869f0a4e2272084c489021102ee1828379017514a643d85430f791496608933c89a30de4876833a8997134c7a644af8dfa1b74256c6d50db24b52246c47700f10f2622f83d309b60f2219fc33f0ee511f618290fc862b1c0c122831488370c141b8841a88a31484210442f9f2a243a1e4ca0b2586287c74b42138e02084a1cdcc5b078e31aa1cbc45f143e002c30a8ea8870b135c7a64371860a0e3c87e432980b208aa0c1d39d0276060a192c701060a0e3c6ae43158c122422183c63b0c7a110c00942ed8122023415042e58d9a2e32152c0d301aa1a4212cc835110212ba109c38f260d07467de8732832f065c01580210be6008c12c821329060a940e8817c84b3084c0cb802b0bee01ac5a54239819e1cda05fc0bf04ce06046c39482843b0bb43ef4197832e084e2c9805e832f008c0cb821d1461065e0cb8023043a30f20cbc21d004607740cb87051496084c2cb82590dd60bfc38388690f7e08e41b7892284731924177941903c20b946b54213843a008c0cb864905de4d4401181970c92084c10e81dd04721824183836f28320b9617282670d9a30da183cfb310d23b0c372870514963b243bc8d1f18ba196c62d42e58c9250641b38267033a4da2152c64905122e2a11cc023032e079411c425997b2346c5f04239804607743828a4b09ca1924177848105121f7c5c58d6b04ce350481c4197832e008c04a821d83ca008a0cbc06b0046077432087050b262d4c7d9886b0ff607945258213032e28bc5138b4123e22d1210dcdb10b863732100c28925324cdc366858c81cf0a1406c40478c9e080a011c593004500fe0ec821a804700fc54c803f004617ec100402381ce00fc01b821504b22a143758fa9159e1c24768886b0aea15dca478a6d15a62b2c1528037042a1bac384886b0f720bfc45e8315008e21a476188710ea21d544cd8645040619e4144864f15ae0ddc5d1869d0a4a149c1b8845100463de43e8811d0791039e01f8a9901ce17ec01f820195a617dc01585f3167e520c3338c5a81cf00fc54c803f054a096401f821d150a1bac17f8037042a1d544cd85891da21c242ba857710d6) (ReplayFast.packedGroup 6 0x4ed2179c56d0a262b0215cc56d0a261c8435b86131581010601c80411aad0a2e2908fdd0ee509ae1d4841704d63b3c04c424b81aa11849658dde8477125c66542058dce245420140b9803a39b2001c4e50005003e18292eb001e07ac01a400f801e0c1497581dd0069003e1a48379074602ec56080b906920c149758d5107d21e7ca438017040a49848b682e1088a1334007824b04c2098c72b8d671d2639f415c8dc6840b005c1a48e8f04c600da05cc0b9069249641bc80bb0a3208ec1258263141a0cf49ce86c1040a05b400b8866847700dc102c0bb158102e68b7830525d635443cf82050c5a0d24145925906f2185c1d181bb0f120bcc17080cf080a08ec9ce8a5b017108ee1a483790746496418b81dd033e283439182571a8e350c69f8d3b1a8a1a5418d40b986f20d2492c83a3060a4bac0dd82e1080a45bc14582f3019e35441f4879f0176003c9ce93c10172095c0f592f104760e5a18dc2bb086a3f5c39387ca862b21443ec42c7957e0c5465b831b058e017a18dcabf0dbe0c6c19b8b8c86372afc19d831b157e089404a433b97322d3a18dc315023232da18ac31b147a0ebc64c833b062a32e460280bb17a20bfc0fc810486370c5465c83af19320cec18d8ca3157e04147d588810ff6317ca358c6f163e30121d7cabf03ca301219dc33b169d0e961b793188703184438e431b980a0c6c51e81dd157d0d765cc881886370c6c05d8c0486370d7418d8bd1062a32e41ae8c9918de4fec082435d86ba31bc0828381107a2f421c0c4c3023e04f44bd878702bd0d761ae861107490d761ab8c0486770dbc98c8c04866f192c5a7432f8b02180c37d840086372afc96b89790c86025218ac6f9019a18449118c0485bb0d3413c42c7819a32e437280170e122d3c435886910823b0c1638cab05ba281c65842dd92de0e2a163c3e9180905168de8cac820b2fe418a810518f205141bf831b1686528418e82dd25760b1c64086f91e7e4cec1ac8d230abe0e2449e42c7820a0b1c63c42dd98fa31fc5fc8315028a31ec16882dd1a46147c37c8c80863b2e6426a431b820a31e4307831517f2254c18d948303024d4c07c8d808637041463c831517f20646323837f05ea23543ba92030322034414786c2862b2acc5fc8315020a31e4013822f16850c565a183151566041463c8977020a31e4559886518ea320c63f8c7718a64c7c5cc8c7c862b041463c8c81058f2d0c140c225023109760288c31107508be1ab822e84633d94309817f061104165a1825d18fa2fe41638c7d178a06c4640835726320dbc082422f8c2610b2082c2ff028a31ec2c980cd1906196c598857112a2253439593611c02220444188610f860ebc18e831b020a08bc11882810f563e643a384b7043217143ec888f18fd0b1e0a28593019a320c5988c7b060a0b1c64085f7163a1c22163c1450b2603346418b3118f615c4a0486fd06a231fc2fa82c71102221441588410ea226bc18a8f50858f0c1432d91531d560dbc4219307106e525212ecbf90b260334641814518f6254c1638c8106ae0cbc63f87d9042a2d0ca43825d258d0cbe1ab86dd0c820bd430982d982921c8a163c197290e2d0a0a2c2d9065e0334641814518fe31e4163864f1902017c2fd82450e063b241b78305262e13fa0a2c32f019a320c63c82c70c9e199c63e82d919021b9401581b11d921c241b7886b1082444ca2f407d8e061b7c0a2807c858f0b1c2c489d116850c962c486a31e024e22163c2d919020c941638c79065f00945a142c798fa164c2b980cd058e320a192c2d9190200ac63e8215023231e4066857319062d0c3728fb310d621c461688410ea20c541928609135e31fa192cc7d190200ac08c8c790ae6033464188410ea20c540d882450e0617a42f587a30d9247444d786af18fd0c563248c7f065e314a16ccc3917f10b1e015934884d300ac6134209894e12cc71b41cf8126191c0e793a70412103c20480c501aa1222104c647041213e489842098c8e09a42d8820904d3191c9d386d50b0650ec55442098c8e4e9c4b5805d1af5073e32381cf0b061aa421b924b0ca24f6a0e7d3f51bba30a20e1c0eb15a904ae25c9404815f02bc0d88703015e06c437081cf041209a40e190ab025646243708d8c8387182405781c3036109a605781b1048a18240e785e90c1202bc0d88245039e4e0c28a86e10b26408c16c8136841302bc0d882450c12073c2f4866f0b26479c21f89a6839f1b5c97586d50a2a176c25083c5096a12f42b792888363065c02840af862a19042c4906f0c1218c405781970d46199c3708705171a06c478085e7296a1b4453980651c3618d42f78e8e83630d742ac40af8c1212f433386a3216606c4057862083631454095838122721b440d840af841a485202cc1cd0c1e073c1b182c716e202540e680af01220c9400d804f00b209a40df8515041227a407c905f04ce2c9c0ee879f029613745258fc684131904298817d03c22c9a0e7c1cd04ce506459341cd96e2025432081cf0cd607320e7cb2705ea3f4481341cda25a2c9a057c2090c1a191c36e947b05164b5c2c191410d520734057866b171a024430681cf067508265b8820884e31904358420984125024309832500aa0164027801f012a0a2c61e878104e21a8c3448337067711ec1ab8b26866f190430981dd06b6))))) (q (q (q (ReplayFast.packedGroup 6 0x25e03080df1caa04ec71c81b3000a030406180c514f236ac04280f11abe00e407b8e4701f2394406f8e55084e277c15682a91c920d7c722406189ce03e472880df1caa001406d80eb1b56021407880f71abe391c0308039017a153c729810f035e38640e88e2d1c7206dc04b8e4906e61d920e8c3370f2106de1b08004835f0444056410f81be395400281b3036e06e471c8e191c920ccc8bf40bd81e203ac6d580df1caa02f405a8265072e39340878e4e817b036c07c8e5101be395421380eb1b5603c46af80f71c8e07ec0d78e4b000a14b40e88e1908ea392415680bc83f70cdc40b41d181be395406284b3068506be20c8fb720cd04961d98e4e81bf001436b86d3018234dc0788d5f01be392c092815511c638640ad81570ac63f546f14125818a030c0608a791b5603c44318d5e81bf030406180c514f236ac0788d5f01f2394404dc419013502f66af8039010a036c3a74005800a0eba059c7630fee04941ca400581e2357c43180f11abe0014729815502b605746f180c120d9001607880eb1b56357c04d80eb1abe36ac19b80b301d636ac07c8e51082a393c20c8e4b24ca02f406280c31aee391c3fa8005089e405c4f982c6800b03ac6d580f91ca2106472580b3082a393c93284fb01be393421280db018634dca6f84590f36395c3498e5924660cec2e486290db61cbc00240df87aa02cc07c8e511a6e031406f8e5705a21a6c83982bf058e177c35a40df8baa41ca059c0f91ca2031406080c31a6e395421380b301e229e407b8d5f1b56391c06f8e4d03a207ec0d783f30b9a172a0fdc0f91ca2036c72b87330d36465a0e8c0b301be393406080c3018a03e47288a79067a36aa06fc0c10186031407c8e511caa29e46d580f11abe00e407b8e4703f6393c0e8844f01be3964157897283a3030406180c514f236ac0788d5f0137074404d41fb81f2394406080c3018a29e46d580f11abe109c1d5841510fe1da43b28f990f9e12dc28d83fc816739540598e4d01d636ac078810f072e393a087c0f11abe00e419180f91ca2109c92980df81ee391c0788d5f010a019c07c8e51084e036c06280c108320cec7258e4507660aa4205861701be1eac7c287ad0eba1dc49219091036638640aa94491c71037e1548067050646140fd8e41111a0cdc06f81b3036e38e40878e18867710643a083b31c950c8e72c83d5010a019c07c8e51084e036c157879b0fea1fc43ae88270fb603c40db8e391abe38648488155137503ce6af91151c8102ce72a83bb0166393c1dc80f31b5603b419d40f39caa0eec0598e4f07720c8c6af80f30677391c15782a906763962191c0b31c9e03e4728842707aa0c8c3fa83378eba1cca059c0f91ca2109c05987f30fca0cdc1eac0f71c8d0cde07c8e51055a0aa47248e45066e0fb47254337a5a613a419b40b381f2394406d8453082a104c6d58e4b01da391c15780b2877709941d7c0eb1b550c8e07c8e510f36537c72c83231cad099607c8e511caa109c06d80c5010a099470c8063036e209c3f88453067b106419e426581f2394472a842701b6031406180bd01e209946af8e47007201dc929876308321fdc725879b0167537c72c80b31cad0ea60ae8de2872f357c01c80f91ca2109ca2d43959e02393a1a1d05d1c990cf682e8e4a86771d04722433786c638e218fc2151f750c6e3438e9285db064c46742b9802e4a72130c193060a2e641b5865f123a0a1c429822911fa01ca104c10d03ed04d637e81350c1a50420f4d40f1561075e8fe831e838709fc1ca417d86fe0bbc0c09483087a2e5487380ef0fbd0506322828922022ee48608b3308862bac771831e8083191487e82890dae266201fd153110a1d449b0938f148a0502016c56d0a260ae401b81c3063600b40be8001007e37fc7078419155d00fe02086a70ada144c15c803703ae006401f8a9680331c84048801901260bb482641d782fa0104353802d063615b428982b9006e070c28587210af6304c5118c51098204120bec2090ada144c15c80370af604bc974884f02c607ac0eb81e900521244009817d059a0cf40284209805a0c6c2b68513057200dc0e1857b08862abc511884f09450106016831b0ada144c15c803703861c84130850b0af615347e083430d6e010419d8397075203640be844700560cdc7568e9f025e058c1048104875300a401092e91c290e5e2b685130af6075c097825f1be10cee2219233081225ac019801f246101062b682b90e0a142c2bd80410126110c19d840c80830ae4382857b072e0104010833b00550e5e2b68721005a0ae42238397236a28942d743978ada1c8435b83431f82144c01b94bd01b2076454b40418ada1c8435b802d0a260ae401b87050af6010435494bd067501062bd856d0a26142c15c8721006e09840e1831b005a1adc349854d00824ba409d810b25b901060008e03144638347088d570082381c62a8c5d07f64b14698402d863615b428982b9006e070c39082610e0a142c2bd86930a9a1e541e9805d04aa0f5400085ab005a0ec419b833b0056381c7068e111aae010421284151a62133c628433b97660ffa19bc0011c26383c6aa8e0b1d32240ca2d431b8af615b42898ab10a26503c0f58a9685e7097c38e426184c24dd215cc56d0a260ae435382c301ee0bd417981790e2a18740f786d310ee) (ReplayFast.packedGroup 6 0x1f6410a803f258e3362026c689059a2d62025c15507dd01160e980438a6a2b8c167873a807710e401d905f171a028a01dc0b7200500e621292b509661e143f09080805f118428883d2805312fc082401b809a05cc096400788920362002c01b0072006c72992c31ca600a4725801b000a3bbc01d83ef008639440828007005e393438d9072800f150427380071abe51f43ac87cf25a6393c220901480773954729923f1c3212a408240298076006c72983ef0052393408284ab02c63862021c1791dd500ee00d803982ee1372014c01b00b6416200dc007003628d40938ab6803700ec72680390762006c72880291ca6153c8348e5480733c2c6af801b1ca200a4729803b1c9a392c8a78039000e02cca3e403b8052394c08284ab247e3862017c4ab005e059470c40398a9e3c6472a402f894e12ac72a8fc51c3100a624b8e4b092a006c7288177000e001451684e3142210646d58053294a029200dc0050036417c2308cf71c9a10f472a86c1005204142f784b305be38640b384e2805339547268e53094e041200dc0052719001e00d8d5f012e00140aa80071ca215ac01491dd03e100a60038e510ad6006c0aa8d37005e066c0d28e390262392c94580291b56006c6af803901ba001c72880051dd6119c72a843700c100be0038e510ad6006c6af8de302ae38643b58fd10036357c6f181571c3206f40aa80cb0131006e0038e5102aa0014804801b046e15ac821802f00760b14272403b8ad6117c26e8f4b0da242aa017c56b03e207cc2328f5909c5006e72980071ca20554002932f0102378c00d81591a963862014c02f0052068c6f181a7000e39440028d372042357c0ae803b1ca60f9c726846108be10dc21e86ab0d5a393c72c8e571c8e16ec30d402f8052068c6f180071ca205542b58e5302ba3d746af4029800e39440aa80052042357c01481f10ad6394c0ad815d0086378a014d0211abe06f40228e18800f001c02780290096357a014c02f009e001c0aa8005005207c42b38e53216a0ea2017c04f000e0554014804b1abe01dc0aa8005009e00a40f78057015602d469b800700961c8c14d82991c8e0b4c0794029805239340de8e19038200bc72a405780ae013c003815503b2012c6af806700ef3d7c0548de30036055c0a68e1880cf34dc003804f0096357c07280291c9a10940338723052e0a6403b4057809e00a47268067000e055400281f103e606b40dd81c1037e38e472a8e49010e015c84986731c8d015e0028155009e07c40de8e19000e357c022c1570089013e0038155000a068c6f1804f1abe055c70c81bd00ae07dc0de808d02aa026601a815080ef391c5d88e4480af001c0d18de3009e357c0ae8e5301ca067471c81a7005239342128067000a34dc2b18e550e4606cc03b8e4b00ae3fa48b980a501e6391c14b875d0f66391203bc007033a38e40d18de3009e357c0ae8e530ac639540d9854d02ae38640de803b005204040438e4d074e039421280770e9e494c3858763054e104c4b087f714f2393c22c84430cae3962027d021000d00a600381551eba001c01480459f7e378a021c05303463c4a014cd5f0052392c0aa815702ba386472981bd035e02b401889bb1c7234dc0a884ad1e0241e41f881051c9e11148c38e550a1203342748c910a42084a014c00702aa34dc1d88fbf1bc6055c0ae8e191ca606f40d7906b02a226ec2568f01164a4b9472a8e390a12393c2e584e91cae005c38b8c8e800f010c725800701aa41740148e19000e070472a8e4d005f12cc08240078052386404c80431c96013c0148e191b5605540028d37245e357c0ab8de300b600bc02283e51242158c71c8e550206001c72783b31af5011600281550086392c0148e19245e357c0ab8de3092e01140f2812e808b013c0148e191a6e00140aa80431c9648bc6af81571bc600bc72481b500c636ac07081f1033645c471c8103008a395421380071ef6393c722862d05260252022c0e1010a00148358e4d084a3dec72282bd0fba033c72c8e4f05761d348ce402f85820e7c0f783e5124208ec5c6802f0216090c022836a8133394c0ad81591abe3c2c6f1404585264fb2014c04f0086392c0aa80051a6e06f491f8151029a26ec6f18111017a357c0ae8e530052011427084e30a22026419c83668133076c1cf81ab03dd01160de814d0062006c0a8870f0a4a198485e859f020e0f62014c04f017a357c04d8dab02aa06f40a6802902a2001472b8017008a393c04c89b30bd649a465640bd82aa06f40a6802902a226ec91f8005006a3bf2022c4150089026e6d58155137638e40de814d01fa010c725906b1e0239540038e4e81330b0c221900a809f010c7258155000a48bc02740979ca6056c0ae923f1bc5013e0218e4b04f609cc2d5805d1abe36ac0228415024a0f5a022c03929ba1d6c3b380e10131010e6d580430136357a021cdab012e007c027804d1c82378c0218e570b2a106402280bd0faa047c1e640bd8ed2419a021c419008a03840aa826f1c8e010c3b4876d0faa1fdc7788e5925a2393421292c5116a114c72984830a9a137204bc155000a0202030c26b1c9d001600287690182030c0628a791b5603c46af806101f23944833887f1c96492c7274005812e378c06080c3018a29e46d580f11abe00143ae909102ae057470c81af1ca5)) (q (ReplayFast.packedGroup 6 0x311204bc193012d054600b8708807f00fc51d815702a200f20abca05144200fc51d8157016a28fa0abca21029a08bc163414d829a28fc01f8a3b02ae00f405a8a2082af00fc51d8151940a2e644f7414d9442053405d8a14829b28840a688b91481053618b8a21007e28ec1ab8c391472281432280f305ce0c5401e403f9442053401f80f3140900fe0a68617019a00f45208a05144230e4117931914721e9c163836f0dda17d401f414d947e185c5108a05029a00f414681b0829b28fc1408a04829320bc04a41318d961732095c44103f904a6307885e824f1b64362412583ca0e22074c46f240a4e5202dcb99007901163018647236a01141e7805a80fb044401e8073107a049403e80e916a101f6182812b25d6009c08c8281044e087c2d58f1b07c601f40c28129020901ce01e8111024a20f40938073025729ac1468a9680e701cc01e40e9851a301a039c30525d6183c30287a70dbe04145bb8225050201cc09586cf01d104ae65d8cb3195a31842da8c8e824f049441e83050dbe049c9b885b3250a087c78d8185020a04c409583e302531a1c3d38149002e04a474941499976197464741318e060914195412ba50a29aa093c83d0256049c08c926716a104ae3cf8027152d049e2c081250d9e20f411285a10d0e1e9c093812986922c9a093ce93184a005c6034125801e20f460382530231044601e8111058e2a0c0558127004e04940218094824b1e3c0e64111807a04945e0811117a9049e308812597a604641128b0e82232c3c5418b9910ca25dc5e78bc7263e2f22087c0171f6500f65a4803d17fe043c1178ca4821f00f45ff864912be1d4c0878ca100563ecc435880f15724b5c63481110d9a04944348ec30ea63d4c499836f16fe321a088c03d0c924b5c634926f0222321c1878c5882232e340888c92821f0bbc96387df021e1b3436b804913a2193c33680fb030217cc1338d191d9103ee07d80ef0496364a087c2ef0fbe0a240c490fd22560dbc0be85f31d92193c0ce826c807b2ffc0148bcb007a02ec652403d807a31a40148bcb0ea6033437280170e12049c643846f060a043c2f784ec824f00a45e58bff291a2ae201ec02917961d4c16381050dde00f465280170e1221cc4128127021e324a093c7530a4213144b48c58807b00a45e58bff12be0e14265834d007900a60148bff157204961a2811182221d4a014cab9005219ec649402997fe0c5c02f8ca5058e166c092802918d22c7c51b84c7020904963a986f1058e226c2a8836f103e2d2476193270e520d0465041118a420412087cbff03ca2ae2021c2fb044a15f4021410b8b060124a4f888c820f183ca418181087a3f42081c57923e904063cf819681fb1b9c98440f786fe0c72079c2e70286089445040e98a1e0982072c6f90835037e4ad831a81871b74391861305ea0d5c0a440b183c207042f140ad87ea2c942c2937080db243c415885510523b0c32a935901624e2c458869e808b22a419792908087183417d82eb02d1004e29a801313fe216c0568043008a216c555404588aa004a021c01305ae47dc37f86dd07d6011409482bf0f6e1a1408680d914f214d415180f713fe4c04389817b117e17b41b1824d053a29aa00dc21b1bb1004e8fb85350a16037c00981e30336196428286d1008608e4022401381be142c29a90b1003647dc2fe80e90da2140432c80c30bc215b476981750f120e4439e8013172601b423192e904e5030e285853501be03948588177025e08ec06180cd02322b02074c0df0e9605dc074812e81cb142c29a91f7107e2c5426c812e81bf14d49f480de81c31e4c01189f681bf037c066401381ee14d4285873b0e7a1b4416185010886004a06fc0ab10b614d428580df0542141428086d10e76010c5718363032641c4028868b0c3a136456040df90b614d406f82df15c61cf4368865906c6058402880e103be2b02070c53501be1cf457186d10cb203841c8878881c314d406f873d10b62b8c368865906c6058407280e126b62682072c1930c39038629a80df05be0be206fc0ab0886037c34586291769004e8fb853510ee004c809865881bf14d4a3c868110b62a9a06ec6530515036e5c9894e818b312ca0140c388ee140c4d08c41184103063338324817b219417d40b7878e15c42fa890f086220ac12c40b5801e065a059cb9509760142026d0d3009902b69f480508157191c36f8edf0c8e1fbc0169130814b03240658690805b159c2af802c81471c8c366836481370a3c9f6933e813319240c9850f25324de446e86cd05d615149b18b7f0a4640d407c86b2812f2de41b5408d8dde11b45ad40778c8e1b7c30782f505b1019e329803e80c308941ae4033850a0dec1b4401f8066007c115405b8df64aa44e285490a72017482c404f80b62dac60b822f05ce0d5c61c80610c22335495d804e80c3016c60b8c3906ae2dac117895b0e2e013c367878d19a9016e66e805b00c233540cb8c1680c333741408b6a80b7305c66e8b6b290e1e7c66c8017062e263c4c98cdb00b6337c7d982690ca621c45d185cf0ea21ea202dc99525ee21ec3808ad9060a0bf4239812b1b1d015e307819080a7143c176404f99ae337c4c7899319b619542fa8b6b009e33740cb85cf273e22ac8bb8205037221c41558874809f335c2fa86550dda4c641ab82e706de) (q (ReplayFast.packedGroup 6 0x1e7c07c81f10ec230f403b84dd07a6004400eca4b1cea282c002c19700790006a0c837d06f6055405581e503da00140008b2308b615ac2b486d90d9a072c24d86ab004100160f6879f05ea181c0028f4b0c260c243698b171de6007403a400182aa000417a86b503da50641be837b0f3e2c5c01694b30102072c00e8671049100b617a86b5085a07b4055941906fa1e7c184827d0ce201bc4a381ca800305543cf806303da0794055854d28320df417a86930c1200b439086490d42029c000807901723e4c19483b680f302ac0aa8079204a024c08a8563002a112c0e594ab128d024e91780810b16268400e8126800321bc09780e107a6379c6f78df7000237b48c084290832115a016c0ab1cb61acc09780e1005a34ac797406383ca02ac17a86410126396c309812f01c234ac0318edf0235024e007806b0c820bd481382710612141c22e866d010214fc13a4003825e038400140918122024c06480cb1d39047601e802318c102de0a28cba80e718e43ce863c804304bc01088971be9018e6958722800f07040034029972a0d9a008c357000b001455182c6800b00440028073078a02dc38e85f31dde195403e890f105220ac76188551189004638e8611000a01cc00880b70caa1c742f982d1078a1a4c34f88551056243c014401180e61c7430880b7000a19541e287190dc60e8c1b7872b110220ac487803c800b04740318eef1e9a04840028105007e327409e84c71c4640a46f8400582423bbc0028105193a2b0c25f8b1f18e5001609c8121023a01cc0ee81e703aa055438d871d1e9a1b743088d5b175e054c0998499000a1c7412b82511e9a1c6c3089057076d0016592869309621c8c1cf82731fd2117c0028e791ac6388c0ff8dc5209e004209cc0631e1637c2090c121023a018c7778f4d03d637c48148a411c4604f4082412183d61c64368838103ca3bbc5bd8511093504767778f4d17a901ce7778f4d023a2f540828f4d1dde04740398121179207945414121816e3d342909063089e2f0208ec0b702421c743088719023a1b8c17f803d020a15c4228852116ba22044438861104a12942a941218e321b4408e854d0da63bbc7a6810502422b0a08ec7190da61b447a683811dde041408e8ab70243077403290250271047608280b700c61c742f987190da207948818ab1007a15c42368171155d02de38e86110e363bbc6578eef0e361c6436986cf0dc61c742f980b71eca048438d8f4d023a43b41b78bcd020a2aec17f81dd03f200fa090c9cb1a162e5c68990ed06de2bcc03381e106f60664688411d8e362d2a05bc7190da2079405b851103d60474a50849a823b079438d8a76823700b435940b78e3a18440f280630e3602dc4188801023a046c574846d04ee2b3a08ec1e50e362b7205bc1e50e362b740f280630e3a17cc38d811b03ca2ba42368a77159e0f1ca4c80b715fe085452e8bbd1bd9046e38d8af6816f0f1ca27827680c7018c38d8eef024202dc0ee8b02816f048408d80630e36053438e8613023a048405b80630e3a17cc38c86e30e3607745808af3159e113c29084bf16fa3c9c1b68aff0c9e0dbc8808a76829b077456e41218236018c38d8121197a047c52141218236018c38d855b03ca02dc38e8eef0242053c5248a6514c6297c42584bf0a4205320a7c11f19d2339c027844f0a42131c0a6ce8323ae3a22090c60d07de0f4c51c811f19c20e6c73a411b8e3a184c38c86d102361274390849f227214bc10780630d9e1c6c7778b0315e62b3c5768b01263e2bfc208881d14ed02de031871902361b4438d80b7198e083c57440b78e36018c08f8ae903ba2952031c105023a1c743088f6500c602dc38c811b0da23bbc7a6812103ba2ac408d8f651e9a3bbc38d87190da202dc031871d0c22047409081dd2272127c2a08b251ab62ebc77a814d0bde255c2558e24829b39e473d84a91c3d04860909139093e356c0a781398a8200fc2f792108243117c1f78138823b1c6408d86d103ca347408e4063823e018c7778ac303ba2902031c06303ca120c08ec1eb03d1018e08280631eca0b1a031c0b70e321b8c08e8121023e018c0ee814c80c70bfc55b865508da12fc2908b5d067e15d44038881089e018c43088b7079502de0bc8aa31e9a05d40b98a93151205ec38e80b70c222a3205bc0b7150905ce0ba81731e9a2a1a0bac1731e9a2f0c0f28aa303ba05ec0bc8f4d023e285c0ba8a1882f705cc38d8f4d17be047c54781dd143505ce08d87190da21c6c7a6820f151e1c64368811b1e9a44e4297849f041e120c55181790dc61c745e483c51dde046c54985f302f62f5c0b982db022105ee32a844f0b4a3c9a0bcceef1e9a2a54777871902363d34368820f03ba0cb45f04175823e3d340ba81dd143905d632a824082e7148428d8be122722faa0b2c5f5058d045e08b816503d6059408b816983be2a5a08bc11702d20cc408c822516cd05a60b4811714b105a60d88117051a2d9a08bc105098a059408b805103ba2ada08bc165097a3acc0b481dd06f2496489c834b273a045c0c141699d660de40b28eb3069600aca5682790efa0fa41168c65032a10cc19041678e024de41c78c2f27d2071c0d4873882cb00fc264810482c7099c354415d8c92184c686415b8dda17d403341598b0626a42c38aeb03ad055ea5280150a1e) (ReplayFast.packedGroup 6 0x7c4358021108243cc00788d0804321ac010802310d6008436f880f0072003c311805d139a2c1c018405d801e1fac1a74051a1d6260201cc083001e35444f1402390820024044883b2216174c4b140219082003c4ec802122164adc4ee401f91be007c45940218012022c04490ef021d007e011801f127200240458089007221ac43488411d86014449f9129126e11f41b785cf26b20082028c03910d621044078023003e24e40048083010e022c1828371185e35cc49b825d050e24bc879896321ba24d449485a3230d00e60048023002e1c24374892c8047237c0048051004624d45cc88b28047002447f86eb00a2007c49c80870116008c2fd870910d6203c029892f09e211c4496401f8012021c04588b3007215340558935124e237c2be805d1252007c990896c80bb0024392803900ba014445985130401017601c88b30a26020c02e864111be445c17286c905d61dbc3ef90fd013a12ea02ec039015624d42a688b30012021c045893721e6237c42188470afa21b440a8929021e437400f4039801200e402e831f126a000c46f88b301060e3202ec93700ba21ac407884121e6019449a4039801200e449b802b008e24d402e886b101e019600480511166020c043808b012a0c1478a8929023243741108229125e11fc04c806480bb002401581170e19011e8fc914321e500e649888b3001200e449a800311be0c14123805321fa24fc497836f0a3a0ae201cc8b31732237a018c087011626f427989aa805b4de427b93e8801300b400488b28043011c4b14009805a24ec01680810012237a00ac9e70a4226b2004c05d010a022c00480891b721cfc1b1818b004200545b98540802b0024045808500ba374c0448db905121cfc1b1933b0062529400a4031801201740cf873e802b008409f80a1012624c2004c0c502aa008402e8009010e021477080a7051231142bf8207177e103c206801500620efc06a8c4f02a601e46cf8da51b3a368c01c8d9080f300847508078814f0314010805d0d2e062c06480c701723a84622801500f324c40538078818f0d840638c4d16210326042808906a636d2063c6dd081a03fc3ef86fd0df2284a062c02100ba1b7406280c70df2313475080ff051202e41b08696818f0314010805d0dba03240df80c70d2e0d845f3840d01fe1f7c37e8a12818f0a2406340c980ba008406280b9018f2f9c20640b981061f7c14491010d2e110c05c40c580ba0214010808b011236e439f836303162dcc5f3805d010a022c39f80891b720d8c6e4818b05120084062819f29490316042808b011236e499885471bae374c39380a08173062c4924075a1ba265a02ec0830dba01d402e80b9013a027c28785fd24de201414b853d06d20e4406c40b98106027c04e80b90dba021c04580891d4238ec14b9038817344ac144830d06d20e4c06d405d80ea0174324857d122e24fc0628927017224d2062c57d0c92027c043808b011218345cc81571c760a549d940b9810e022c04280b9136e013c86e83c7227902e649780870116021488c88130fda107c1e3892880bb017405c80a193ae02844c340b980ea017449c809d013e24c404180932256191414486d7061a0c1c1b440938116024c4be92251301017649882c700a6249c49b805d127d029e050809312710286043808b010a279c4e389b521d643ec7dc409381160214875805d0fd220344ae40798116260c4c38981244a064c4be4075834201d2016c02d00f2020401680790126004426c84bd0dba10745838895023e3d1c4644093805a01e400884d31181020620e8bec80f3235c0f2802c80ef2e4436690fc805b00b44ac80771362256401680770116021c4e18079133a43744078821097e514203cc02d12b201dc20e92d711ad01de03b8079007e020420e80930116031405d89048127262c96b88c68103022c04390dd10221ff48f8803e80f3268c03b88a500f22634464841d25ad01e600884bd023e47b4401878b0176244409e815e80ef077445b4075883a414a016c02d0dba107493788b680df107490b401b92c6021c0428089003601bc6cc8da91b5a536c2dd8db28037258c0318087010a02246d38dbb29b6006a037c0850b7a16fc6e786330f5d018e04580851b9636ba016c06313c2235c28789d3005a021c0458095032600cc0f0806f13ca4a641a386cd1a6a498422080c680df27ac02e898480c7235c0418407032623e4144848122561a5c02a8d7c8053064c2878083010e022c04280890e464d8c3668d331a6a349422080290e8203b407786b280bb022c0428089223e43aa016c02d00ba0dfc27e88d711ba4484092873880bb107437c86dd010649bc16e9217115e230402e889506b20e8202ec6f926fe146479a88c6805b274c46580218dba1074937401f925e24fc0098930803b191ca3d805902c1000e01181b100061b8428a9117032e2c9a001c19717ea06c40cb859314fa269402f8b2703123002000c2f502aa1e7c95d941906fa00040108129000610b481386b5012a07c493f80a11d8e09ec13e8c39047e252400f89070059000e0aa80010c26138c304861302aa0004010812928320df43cf82f5003a07c4786927f000603ac03190571ab60edc0a5805d025a0452031c61302d6453c204802d8946047200ec613004204a43cf8c3d07a60072010d41906fa)))) (q (q (ReplayFast.packedGroup 6 0x124c00e82a522590076006860d008602ac2498b3a801b191c306920300720b8ca0480450492016417a804301561b7c00690ff0b6e4e84a3d81f2801b00e417a94090c8e183412f895b003a1c5c17b80ab0dbe00349bb926f266500760df8a12801b00e430680430c8e097c38b86cf26e2256c02c920305c65024022824905ee0bd40558593001a33e412a804d03e607d40b681bf06320442006c0ab0dbe003400e890080b30bcc89f404d8156016483880948073183405586470d6e03d401c860d0c8e1adc358843d213e46d405640398c8e1834032804d06ae010c05580390d522cea032c539115100e6037860d0c8e02ac026835b0e2200e47dd806509b900e6323860d009a0d6c01c404d84f6013413e403980de183432386b70d6210f402180ab01c61a4401c84dc80df01bc055801100862cea037c60d0e2a1b3c5af92970c8e1ac479c806f0d6e02ac0b740278c1e009c942406d820a148465d402785f61b5c01392eb0b0a183c68181c91759009e0368023015601cc58882fb187a04d401340738b0201b436b825b0c1e192ca5b406d8c1e192c05e842b0dae1b3c975806d00e61cec1c9852305e20f6c077934480e702ac930854280df5274052401f94c2007a000c357000100b601680e480db19d421d90a280cb0f4432393c30156044c12f8b651af900e603580390c8e485c055806500d601b405588d502de04a2036c08f11e101ae2c19371293a19a4a4285831f7616ac068806b025636540df81ce80d74dc476c87ee80cb034c06b83870cee4542031c3050dbe1c0c30282450aee0ef4931405780ae005c386811702a21ba400783711659015e00b870d1f660e0c00b8fb302a21ba45c2870d022e0c9c190405180a24af2002c005056d01460028744805b02ac68a802d02cd011e26b8010807302ac59d4029968a00a414080cd192100a66488029191d006e1bf801b0cf20502014c6f9019a123c5fd4021804200a493e921321da0b9c7ae8039075a0834127829c807303c458b4029802205fc010d27d24260b9c165401f8e7a190c784912680370dfc10e82891296440404e8369038e2e4a00ac00500d90026144867c800b002400a801b00a200ac0028021276e244a002c00900a200ac0028039002a007c0cb8047021e00a44f14051803e002405a801b0079001600f801b00a20014004405180a20082014c561005100860048015021e005c01c801b003e00844ee4051842a007c0048015007210fc01440398072002400a801f0036276c0cb810f13ce020c6a8401b8072006c004828111ed006e00d801f0012183c09488d50502014402b802b002e2e040358ed91dba3cac4b1895500c5015e00f812900120a0402888d50c1e022c0428089229636ec2ee8dd480a3046400440398012005401c81510d26017c004801500721c242fc8963004a239201cc0090dd21bac48680090dce258c1f4801e8037002400f8039032e006c00a805113b6246436f86eb00ae2c1c4e783751359015e02b800880a3002400a805101fa258a028c0090072006c02f8039002a002436f805100262c1c3bd80578c8608f2028c06f0012046410f8083044e11fc2c08605004a1c1420e92c309b6022c042914116ae02a46e84039802a007c00480170e121b9c1f489628053100c4b1401b80361e7c00f401b803e00a432386df24de002404280890c1e0a040949203003600e404d92ef1b7500e600a8009003e0bd403580d11451006e46a812900120a0430786470dbe00ac5ce8b810b0601ac4aa8b1b1e56258c00d806280530024002801e80430ac42b081172452258a00ac01f10d62104010801500720144420802921e600240cb948d016a2342014c0090106021c0458085011223342878193083a1c8c692936300521b3469a8d330882101c5bf932501660a549b5405190d6203c0048087011601443cf819700ea26e2028c86b101e210400480510202021c04489b913b225fc76686bf23d5014632092d7001e00240cb88cc807300244ed80b508990056435880f0012005416382810072160c004870500621b7c3238723010e02140448ba100a2084402b807309f2366a02bc0510c662352028c0090e0a00c45d081190b06191c351863712c6255430786a9208e018a01cc05700121c140188647015600e40288119052243dc06b82c914650146004802b0c8e022c04280891cba36e43008b828073084448340318156052401340158dbe021c04592590f3e23dc32588d3171a064c0c589cf137e14a400a84ee804702ac083402190d6007c0048021032e008c018803900ca03dc40787eb0116021403b89bd0026014203bc087011613c423889aa80cb188c04189d906fe087414484d506d20684051403990d6008c0188009032e21a476187eb0116021401c891313b227743758289119a01941b78077139243ac4bf40658e564d64327936512c5014602889cc80bb0a240ac403980120a0401140318012065c420808b011244a43128aa122161afc4b1864f21c2277432586df101e021c04584f1138e49bc46d402390d6008c420910b0c9e02245508963011644a487088fa804700240cb88f30c461b7c01188ed11d2022c043886b101e437447587eb21ea455447740238dbe21ac3f588e921ea2c1c477402190d6210400f802121e6203c011800f291a07944ae89cc8047) (ReplayFast.packedGroup 6 0xf465a8013187232a2009cc5d12ce0b1c0018011097a059432a8015030e31b442e84d3192d002e0018c391696001c5878013007a001c005816500060b1c0668011097a2d4c4708b3f002a0f1c5a084d3168e04142428574802700143218b4c801f30e40014005800e002c16380031872185c00285f306ae256c9718687004219342c98111001e45ac0a3400f820a001c01f90251c4d00160038005058e002e0018c3906ae0004118803e800b001434986170006004425e8c390016033401e87a70ae608cc42e8c9d09a604142188c728017000c1ab8c39091e184437c87a701bd001634986170006194c002803d18720d5c30880de801319740824005800e00140018c39179a1bc403383a5169500162c986930c2e000c002836f26321932003c0bb0005001637680668007001400480030c821914321805f001e2c9a001c0050016000c02b88691d8621ac415801b000e1c940098009000a269c1448b99007a000c23e801d06de08d41bb8215002e1662001c0130012006c5cc80030009007604e809f08fa0c1425d912b103a063c2c8400b803600140058009016a001200dc005000e1b940098009164e02d401e803116aa0b1c5a3801b168a147400e83991e4500760098009164e001405a803d16aa0c4200dc01300122c9c00280b5173e00f2003c0130012001c5938b991b81001e0098009000a001c05a805b16a5004e0028009152e29ac14480b5028600f2004c01b00262af4002801b002600240d8805710d620ac01591f9042a00da00dc005001206c42c980cd1b820a345a940138012004c00281b100ae21a4761886b10820c14755801b164e0fa45a5401b800a00240d8805710d23b0c435884100260c1475586e5105600ac7a888710ea20a345fa8c01121629f405782c68027001400481b100ae300ca468305191601c40824009800a00240a3800b850200f2004c03d001201a45934009850200166038ac103ca001404a8cb30036033465d8c9b00260b1c630931f191e002c98683c8800b006c0668cbb007a004c16381e5193625d44b88b51051212043228b8b042a00240028cac8037006c6598b9916a1006e0f28c9b00260b1c30b80950c96318450f801d003e323c526801b263e487c4078cbb195a0dfc15185190aa9007e0f28617012a004c163800b0a1e23d497f9315038632ea00ec1e50c2e025464d8013058e211c4228815110a006c005948d0a1e23d45e98cbb00da4c9a00dc1e51936318430b8013058e323c526931f19764b5c30c8ba88027004c3cf8c068027007c5e9801b019a32ec3788013191e0bfc603801d18e22b040ee9433141603a200fcb51003600f42b9857119660624656401d8f062d4200dcb510c1e340c013835d02161aa2009cb51180e192400593631581002e00586d91582064c5ab803303c2033a005c10512ea1464930800b002614cc65d801d0dde0dbc1bc872d17a6220c17f87c31e82006a005c01f24c22b040c9850f1e2e44ac0058a2a803f301c324926112ea008c1778f3d019a0b5450583d30a662c1c69e839d003b0d940f680e6801732ec65982c70ca6146408286ef0e52220c235800b0b2600946568579109201f2005ccbb19660b1c3298519020a1bbc39488811082220c36c86d50da211ac01e800b0ae60acc424827f17a60d94122873509a204c2005ccbb0dde00f41638971195a02dc005938b0ae210844408883110a0f7c4158861106e21243a8932906020c0c2e3869f04320aac0284003800600f200dc1eb147d001e0668281003e0dfc9fc937f0e72007400d809514a60784003401b819a046400e801f06fe1ce49bf83a127f21b7c00d81231e2e23c4105830d0c861c8c28b8d6102c5007600f837f003a4dfc9fc801b03ca14ec3318db6803f01a40668039293a010c03586d31e2e1cc4893867f003e006c9ce86ff0da21c141aa935324fe04ec27185370232099c01f82170a95007e95d801f0669010e06680390c861b7c39186d3033e3c5a01cc0cd0232006c36987d30c5e43da00eca9f0e75006e009837f003600e404a801d12961cf416490f7006d007600d80390026025408b8045003a0dfc9fc8d51032e2f8c021403980360dfc9fc8d51032e007401c801d06fe013200fd353003d011600e837f00560114026d3f91aa2065c00d84fd14ea06340f08b92808b0dfc9fc8d51032e007400d80398e72237453a401b86fe4fe400980390056071400d403986fe4fe46a88197002600746df93c917c600e439c873d11ba010a01cc37f27f200e4334801a80730dfc9a98dbf27f2354427e801d0026011401c9121129624f47868a790d1602fc3794039832e4f245f18519024a00e2022c01d06fe36fc9fc8d51032e004c9e48be3078202c4021c519007311a4578401f86aa0b8495d401d803a004c38284db003e00e41aa811904c64aea00fc03900861b7c1bf801e80870a0402186df06fe1c8c47884f712961cf49d2944c808700e41aa86430056045c08c85a91d1500e636f803924de004c3218865012900e608c8225003a00e40218a6f091629c2021c01d0502519201cc01319e5007608c850d0dbe007482d914e803b1c1400e81190a1a1b7c39185ad134205dc8a7401d8026138a006c0430c1a02ac00685570b822cea006c00d0c1a02ac323801d273618fc74d85d8803b0114006860d0c8e)) (q (ReplayFast.packedGroup 5 0x315c62885790a3a11bc456938a8043000c00884bd001600242dc87a70d0e0b1c00b80211916325c28e917d0ab9008622f82c7000600846428ba706ae3a1a010c579263e040c027884308de212200fcc0317f62ff498f8bf4803b001448b80028037002400c82c7002e001400186dd179e2f045f68bc9263e49bc5e34019800616e4005800100121b740ae8777259610f47638460802f002c60480170016002465a8579000a000c36e926f005202ec96b8bed17aa31cc6318c9d0dea0bfc23783f90fae429a00bc00b15850026004800b181200240058003002212f400b803d0ae2001436e8ac324de4b5c0148c73021211bc96087f90176506c5ea401780c20002004c001000600241d28009002e0b1c9ac888110561954000800b0b72001400d805d0031006e5cc8481291600f2004c017058e1954000800926b2220454b882b1732006601e93291036149a004c017058e1954000800b0b720dbc00280910512010487e910117720da416186d7061a0c2c8a48185258e1f7c4468055078600245fd4017802e000c0068001001608bc0ae82eb0eee5024111866b0cda001400186dd0e460a243ef858d003203bc01d80fb005e2cba00bc80b00010056237891a8003000c5938011001600145a988e70002011c26c810516822d1c00b803d0186005200bc003002212f4002800d091e184416386cf0caa15942d74001964e000c1ab803f0002005401e86110006001436e8a6b171a4b5c23d4015858e2c9c0058b5300060d5c00884bd000a29ac3ec92d706262cfc3138b408017000c066883d0006033400580150c22000c06680050dba4a5c495934e802b004c593400b80262c9c00180cd0016004c00180cd0df216e400281550c2208949a79203276601ec09b82e9021a264410440139172000a003cbf5089e2ff2002c0050e42001c01e94a1164d002e3089455007d001e0028b27000a19146018593000a37040018721294a0b1c002800717fa2fd4a1f800b0be6059460086fb0e2a12f406e8104801700145fa80030e425294163800717fa4c7c5fd943f0ca615cc03f889104fe2a5c1fb8096800f164c0028dc10c8a001460180030e42529416386530016001c3228593019a00141a882b50b2e1a1c1e98a7d1ced002e0028bf4800f00145fa80030b260014003800b097a134c0828dc10ae60014377801305fe2fdc53e92088017002c00281688017164c0028dc1007e001c2b980050016004c53e82ff000a2fdc08f808d0209004e0028bba8017000c39094a5058e164c00386530ae6041414f8005152e376c5fd40078c8a300c002c7210006001c002800b294a19143258bcf019a) (q (ReplayFast.packedGroup 4 0x2ec54b4015802a004c841838b000d005600980070006182c001927d164d004e009803f0002283a009c011019a0004657800d191231ac64a804b023e1672008c00d000e00040018011192a31ac6448013007e012c8f887fb10422d2c016913b195d004e00383170b26000c504807c8023018c003400d8002001400186dd001a30e49378aba801b00046008009800e0ad400140078006001c61c8a9700122fdc28a800520a6000a004cbbb17fa00246048007001a00f459382ff0de200443dd8012802300544088843003a2fec008922123ca0dbc1fb818506d22ee413f8c0323d62fd2009c6f1164e005441687fd1092004c24393bc802b15bc2b98c0300a6080c0248bfb0c9e0fdc9d7401386264594082400d8906002460480070006180c2c08b270006003416380051732007c1da914116ad004628e8014800f0014009801125ae001a008c0010006004426e81dd1575004e0008c00801300040098c010006033400988930b021e3459d4007957600060038009157a006400b8001000608bc98c80f3058e0dbc0ad803c8033001c54b400ba812000a003c00300325024001800517da117c00585b90012006434387a700060d447438019000600145f682c70176001a00cc003000a2fb400d800900320b1c00b801d003e4b5c0108c5d18aa) (ReplayFast.packedGroup 2 0xc0048001000a30e455d4005800e000c0028bec8013001c002800317da2a5a003c0010012001c0018c010016011c4b28034801700440058dc1001e004a005c013000630e400a800b058e003400f400b8016001a00ac013000603040038003002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34646 : (runProg 6 (evenMask 217) (s34646,get4 s34646 0) p34646).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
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
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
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
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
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
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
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
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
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
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h36 h64 h80 h84 h90 h93 h100 h102 h107 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s34646 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3713,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z823 1),(R Z4750 u14 14),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1897,(R (R (R Z5593 u32 32) u36 36) u100 100),Z1897,Z1897⟩,⟨Z2693,Z7149,Z2693,Z2693⟩⟩,⟨⟨(R Z189 u100 100),Z3882,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R Z4953 u14 14) u32 32),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R Z2131 u107 107),(R (R (R Z5678 u36 36) u100 100) u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z2866,(R Z7754 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4321 u36 36) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5048 u14 14),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R Z2342 u125 125),Z5820,(R Z2342 u125 125),(R Z2342 u125 125)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u80 Z591 80),(R Z4539 u102 102),(R u80 Z591 80),(R u80 Z591 80)⟩,⟨Z1584,(R (R Z5282 u22 22) u107 107),Z1584,Z1584⟩,⟨(R u121 Z2535 121),Z6893,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3759,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z897,(R (R (R Z4826 u32 32) u36 36) u100 100),Z897,Z897⟩,⟨Z1977,(R (R Z5623 u32 32) u107 107),Z1977,Z1977⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7252 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z294,(R Z4014 u107 107),Z294,Z294⟩,⟨(R Z1126 u94 94),(R (R Z4984 u14 14) u32 32),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2187,(R (R Z5694 u36 36) u100 100),Z2187,Z2187⟩,⟨Z2905,Z7833,Z2905,Z2905⟩⟩,⟨⟨(R u26 Z460 26),(R (R (R Z4422 u32 32) u36 36) u100 100),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1369,(R Z5219 u22 22),Z1369,Z1369⟩,⟨Z2407,Z5958,Z2407,Z2407⟩,(R u126 Z3207 126)⟩,⟨⟨Z687,(R Z4590 u107 107),Z687,Z687⟩,⟨(R u80 Z1649 80),(R Z5298 u22 22),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2590,Z6926,Z2590,Z2590⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3803,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z948 84),(R (R Z4848 u36 36) u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u71 Z2018 71),(R Z5643 u32 32),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2800 126),(R Z7491 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4083 u14 14),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5000 u14 14) u36 36) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2245,(R Z5753 u107 107),Z2245,Z2245⟩,(R u57 Z2946 57)⟩,⟨⟨Z515,(R (R (R Z4469 u36 36) u100 100) u102 102),Z515,Z515⟩,⟨Z1390,(R (R (R Z5248 u22 22) u36 36) u100 100),Z1390,Z1390⟩,⟨(R Z2448 u107 107),(R Z6554 u28 28),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3317⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4642,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u65 Z1704 65),(R (R (R Z5443 u36 36) u100 100) u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2629,(R Z6995 u28 28),Z2629,Z2629⟩,Z3574⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3835,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1008 84),Z4888,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R (R Z5661 u36 36) u100 100) u102 102),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2848,(R Z7693 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4205 u22 22) u36 36) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1213 84),(R Z5018 u14 14),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2292 u100 100) u107 107),Z5774,(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R Z4494 u36 36) u100 100),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R u93 Z1485 93),(R (R Z5265 u22 22) u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2485,(R Z6841 u28 28),Z2485,Z2485⟩,Z3357⟩,⟨⟨(R u80 Z798 80),Z4715,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R Z1787 u36 36),Z5472,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2657,Z7091,Z2657,Z2657⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3719,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z843 65),(R Z4776 u22 22),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1919 u102 102),(R (R (R Z5597 u32 32) u36 36) u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u84 Z2699 84),Z7158,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3899 u14 14),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u93 Z1058 93),(R (R Z4957 u14 14) u107 107),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5682 u36 36) u100 100),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z2873,(R Z7763 u28 28),Z2873,Z2873⟩⟩,⟨⟨(R u65 Z418 65),Z4330,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),(R Z5053 u14 14),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2347 u125 125),Z5837,(R Z2347 u125 125),(R Z2347 u125 125)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R Z625 u29 29),(R Z4554 u107 107),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1589,(R Z5286 u22 22),Z1589,Z1589⟩,⟨(R u121 Z2544 121),Z6897,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3775,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z909,(R Z4834 u32 32),Z909,Z909⟩,⟨(R u7 Z1987 7),(R Z5628 u32 32),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2748,Z7266,Z2748,Z2748⟩⟩,⟨⟨(R Z298 u102 102),Z4042,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1132 7),(R (R Z4988 u14 14) u32 32),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2196,(R (R Z5698 u36 36) u100 100),Z2196,Z2196⟩,⟨Z2914,Z7846,Z2914,Z2914⟩⟩,⟨⟨Z481,(R Z4431 u32 32),Z481,Z481⟩,⟨Z1374,(R (R (R Z5236 u22 22) u32 32) u102 102),Z1374,Z1374⟩,⟨Z2413,Z6126,Z2413,Z2413⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z696,(R Z4606 u107 107),Z696,Z696⟩,⟨(R u1 Z1666 1),(R Z5303 u22 22),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2599,Z6959,Z2599,Z2599⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3818,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z969,Z4863,Z969,Z969⟩,⟨(R u71 Z2023 71),(R Z5648 u32 32),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z2813 126),(R Z7588 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4091 u14 14),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1171 71),(R (R Z5004 u14 14) u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2252,(R Z5758 u107 107),Z2252,Z2252⟩,(R u121 Z2951 121)⟩,⟨⟨Z525,(R (R Z4474 u36 36) u100 100),Z525,Z525⟩,⟨(R u84 Z1425 84),(R (R (R Z5252 u22 22) u36 36) u100 100),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2452 u107 107),Z6638,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3322⟩,⟨⟨(R u71 Z748 71),Z4651,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1734 u36 36),(R (R Z5447 u36 36) u100 100),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2640,Z7003,Z2640,Z2640⟩,Z3611⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3858,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1012 84),(R (R (R Z4924 u14 14) u22 22) u32 32),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R Z5666 u36 36) u100 100),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2853,Z7723,Z2853,Z2853⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4211 u22 22) u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1220 84),(R (R Z5024 u14 14) u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2310,Z5782,Z2310,Z2310⟩,(R u57 Z3021 57)⟩,⟨⟨(R u80 Z577 80),(R (R Z4499 u36 36) u100 100),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5269 u22 22),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u80 Z2495 80),Z6859,(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3375⟩,⟨⟨(R u80 Z802 80),Z4730,(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1791,(R Z5480 u107 107),Z1791,Z1791⟩,⟨Z2661,Z7124,Z2661,Z2661⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3737,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),(R Z4781 u22 22),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1923,(R (R Z5606 u32 32) u102 102),Z1923,Z1923⟩,⟨(R u84 Z2707 84),Z7165,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3967,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1103,(R Z4962 u14 14),Z1103,Z1103⟩,⟨Z2164,(R (R Z5686 u36 36) u100 100),Z2164,Z2164⟩,⟨Z2877,(R Z7767 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z427 65),Z4339,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u30 (R u26 Z1294 26) 30),(R (R Z5211 u22 22) u102 102),(R u30 (R u26 Z1294 26) 30),(R u30 (R u26 Z1294 26) 30)⟩,⟨(R u126 Z2386 126),Z5843,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3107⟩,⟨⟨Z632,Z4562,Z632,Z632⟩,⟨(R u93 Z1594 93),(R Z5290 u22 22),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u121 Z2551 121),Z6901,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3782,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,(R (R (R Z4840 u36 36) u100 100) u107 107),Z935,Z935⟩,⟨(R u7 Z1995 7),(R Z5633 u32 32),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2758,Z7283,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4070 u14 14) u32 32),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z4992 u14 14) u36 36) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2204,(R (R Z5702 u36 36) u100 100),Z2204,Z2204⟩,⟨(R Z2926 u128 128),Z7851,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4443 u32 32),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1378,(R (R Z5240 u22 22) u32 32),Z1378,Z1378⟩,⟨Z2427,Z6206,Z2427,Z2427⟩,Z3255⟩,⟨⟨(R u7 Z719 7),(R Z4615 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1689 65),(R Z5308 u22 22),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2608,Z6969,Z2608,Z2608⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3825,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1000 84),(R Z4869 u107 107),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2050,(R (R (R Z5653 u36 36) u100 100) u102 102),Z2050,Z2050⟩,⟨Z2826,(R Z7592 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z329 71),(R Z4107 u14 14),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1182,(R (R Z5008 u14 14) u102 102),Z1182,Z1182⟩,⟨Z2261,Z5763,Z2261,Z2261⟩,(R u121 Z2956 121)⟩,⟨⟨(R Z544 u107 107),(R (R (R Z4479 u36 36) u100 100) u107 107),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u84 Z1429 84),(R (R (R Z5256 u22 22) u36 36) u100 100),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6713,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3335⟩,⟨⟨(R u80 Z787 80),Z4666,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1758,(R (R Z5451 u36 36) u100 100),Z1758,Z1758⟩,⟨Z2645,Z7023,Z2645,Z2645⟩,Z3632⟩⟩,⟨⟨⟨Z141,Z3862,Z141,Z141⟩,⟨(R u84 Z1016 84),(R (R (R Z4928 u14 14) u22 22) u107 107),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u57 Z2095 57),(R (R Z5670 u36 36) u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2857,(R Z7742 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4228 u22 22),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1224,(R Z5036 u14 14),Z1224,Z1224⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5793 u107 107),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,(R u57 Z3031 57)⟩,⟨⟨Z582,(R (R Z4505 u36 36) u100 100),Z582,Z582⟩,⟨Z1571,(R Z5273 u22 22),Z1571,Z1571⟩,⟨(R u57 Z2509 57),Z6884,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3384⟩,⟨⟨(R u80 Z806 80),(R (R Z4740 u14 14) u102 102),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5502,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2665,(R Z7133 u28 28),Z2665,Z2665⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3754,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u26 Z884 26),Z4806,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1937,(R Z5613 u32 32),Z1937,Z1937⟩,⟨Z2731,(R Z7217 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R Z269 u14 14),Z3990,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1118,(R (R (R Z4980 u14 14) u32 32) u102 102),Z1118,Z1118⟩,⟨Z2180,(R (R Z5690 u36 36) u100 100),Z2180,Z2180⟩,⟨Z2888,Z7818,Z2888,Z2888⟩⟩,⟨⟨Z436,Z4359,Z436,Z436⟩,⟨Z1358,(R Z5215 u22 22),Z1358,Z1358⟩,⟨Z2401,Z5852,Z2401,Z2401⟩,(R Z3120 u128 128)⟩,⟨⟨Z647,Z4570,Z647,Z647⟩,⟨Z1604,(R Z5294 u22 22),Z1604,Z1604⟩,⟨(R (R Z2582 u54 54) u58 58),Z6919,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3789,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z942 u20 20),(R (R Z4844 u36 36) u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u71 Z2010 71),(R Z5638 u32 32),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2767 u125 125),(R Z7322 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4076 u14 14) u36 36) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z4996 u14 14) u36 36) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2213,(R (R Z5706 u36 36) u100 100),Z2213,Z2213⟩,(R u57 Z2939 57)⟩,⟨⟨Z499,(R Z4459 u32 32),Z499,Z499⟩,⟨Z1386,(R (R Z5244 u22 22) u32 32),Z1386,Z1386⟩,⟨Z2435,Z6434,Z2435,Z2435⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u7 Z725 7),Z4627,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1698 65),(R Z5312 u22 22),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,Z6976,Z2613,Z2613⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3829,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1004 84),Z4876,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z2055 u36 36),(R (R (R Z5657 u36 36) u100 100) u102 102),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2833,(R Z7596 u28 28),Z2833,Z2833⟩⟩,⟨⟨(R u71 Z333 71),(R Z4118 u14 14),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1208 u20 20) u22 22) u32 32),(R Z5014 u14 14),(R (R (R Z1208 u20 20) u22 22) u32 32),(R (R (R Z1208 u20 20) u22 22) u32 32)⟩,⟨Z2287,Z5770,Z2287,Z2287⟩,(R u121 Z2963 121)⟩,⟨⟨Z550,(R (R Z4487 u36 36) u100 100),Z550,Z550⟩,⟨Z1439,(R (R Z5260 u22 22) u102 102),Z1439,Z1439⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z6754 u28 28),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3351⟩,⟨⟨(R u80 Z794 80),Z4679,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R Z1762 u100 100),(R Z5463 u102 102),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2651,Z7036,Z2651,Z2651⟩,Z3644⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3868,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z1020 84),(R (R Z4933 u14 14) u22 22),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u121 Z2117 121),(R (R (R Z5674 u36 36) u100 100) u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2862,(R Z7750 u28 28),Z2862,Z2862⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4247 u22 22),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1228,(R Z5043 u14 14),Z1228,Z1228⟩,⟨Z2330,(R Z5805 u107 107),Z2330,Z2330⟩,(R u121 Z3045 121)⟩,⟨⟨Z587,(R (R Z4511 u36 36) u100 100),Z587,Z587⟩,⟨(R u93 Z1580 93),(R (R Z5277 u22 22) u107 107),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u57 Z2518 57),Z6889,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3390⟩,⟨⟨(R u80 Z810 80),(R Z4746 u14 14),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1879,(R (R (R (R Z5589 u32 32) u36 36) u100 100) u107 107),Z1879,Z1879⟩,⟨Z2671,Z7141,Z2671,Z2671⟩,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3715,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z825 1),(R (R Z4771 u22 22) u32 32),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1908,(R (R (R Z5594 u32 32) u36 36) u100 100),Z1908,Z1908⟩,⟨Z2694,Z7150,Z2694,Z2694⟩⟩,⟨⟨Z194,Z3883,Z194,Z194⟩,⟨(R Z1049 u29 29),(R (R (R Z4954 u14 14) u36 36) u100 100),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2136,(R (R (R Z5679 u36 36) u100 100) u107 107),Z2136,Z2136⟩,⟨Z2868,(R Z7759 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4322 u36 36) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5050 u14 14),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R Z2344 u125 125),Z5821,(R Z2344 u125 125),(R Z2344 u125 125)⟩,(R u121 Z3059 121)⟩,⟨⟨Z596,(R Z4543 u102 102),Z596,Z596⟩,⟨Z1585,(R (R Z5283 u22 22) u107 107),Z1585,Z1585⟩,⟨(R u121 Z2538 121),Z6894,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3760,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z902 84),(R Z4828 u32 32),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u7 Z1981 7),(R (R Z5624 u32 32) u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7253 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R Z295 u102 102),Z4018,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1127 u94 94),(R (R Z4985 u14 14) u32 32),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2188,(R (R Z5695 u36 36) u100 100),Z2188,Z2188⟩,⟨Z2908,Z7834,Z2908,Z2908⟩⟩,⟨⟨Z470,(R (R (R Z4423 u32 32) u36 36) u100 100),Z470,Z470⟩,⟨Z1370,(R Z5220 u22 22),Z1370,Z1370⟩,⟨Z2408,Z6030,Z2408,Z2408⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u80 Z689 80),(R Z4591 u107 107),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5299 u22 22),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2592,Z6927,Z2592,Z2592⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3805,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z950 84),(R Z4854 u102 102),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u71 Z2019 71),(R Z5644 u32 32),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2803 126),(R Z7527 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4084 u14 14),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5001 u14 14) u36 36) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2246,(R Z5754 u107 107),Z2246,Z2246⟩,(R u57 Z2947 57)⟩,⟨⟨Z518,(R (R (R Z4470 u36 36) u100 100) u102 102),Z518,Z518⟩,⟨Z1391,(R (R (R (R Z5249 u22 22) u36 36) u100 100) u107 107),Z1391,Z1391⟩,⟨(R Z2449 u107 107),(R Z6558 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3318⟩,⟨⟨(R u71 Z742 71),Z4643,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1706,(R (R Z5444 u36 36) u100 100),Z1706,Z1706⟩,⟨Z2632,(R Z6996 u28 28),Z2632,Z2632⟩,Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3837,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1009 84),Z4895,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R (R Z5662 u36 36) u100 100) u102 102),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2849,Z7708,Z2849,Z2849⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4206 u22 22) u36 36) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1215 84),(R Z5019 u14 14),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2293 u100 100) u107 107),Z5778,(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,Z3018⟩,⟨⟨(R u80 Z573 80),(R (R Z4495 u36 36) u100 100),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u93 Z1487 93),(R (R Z5266 u22 22) u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u80 Z2487 80),(R Z6844 u28 28),(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3359⟩,⟨⟨(R u80 Z799 80),Z4719,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R Z1788 u36 36),(R Z5475 u107 107),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2658,(R Z7097 u28 28),Z2658,Z2658⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3722,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),(R Z4777 u22 22),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1920 u102 102),(R (R Z5598 u32 32) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u84 Z2701 84),Z7159,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z3927 u36 36) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u93 Z1064 93),(R Z4959 u14 14),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5683 u36 36) u100 100),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2874,(R Z7764 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u65 Z421 65),(R Z4334 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5055 u14 14),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u126 Z2377 126),Z5838,(R u126 Z2377 126),(R u126 Z2377 126)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u93 Z628 93),(R Z4555 u107 107),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u93 Z1590 93),(R Z5287 u22 22),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u121 Z2547 121),Z6898,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3776,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z915 u90 90),(R Z4837 u32 32),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1990 7),(R Z5630 u32 32),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2749,Z7267,Z2749,Z2749⟩⟩,⟨⟨(R u7 Z304 7),Z4046,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),(R (R Z4989 u14 14) u32 32),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2198,(R (R Z5699 u36 36) u100 100),Z2198,Z2198⟩,⟨Z2916,Z7847,Z2916,Z2916⟩⟩,⟨⟨Z484,(R (R Z4434 u32 32) u107 107),Z484,Z484⟩,⟨Z1375,(R (R Z5237 u22 22) u32 32),Z1375,Z1375⟩,⟨Z2417,(R Z6130 u28 28),Z2417,Z2417⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R Z703 u94 94),(R Z4607 u107 107),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1672 1),(R Z5304 u22 22),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2602,(R Z6961 u28 28),Z2602,Z2602⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3821,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z997 84),Z4866,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2024,(R Z5649 u32 32),Z2024,Z2024⟩,⟨(R u126 Z2816 126),(R Z7589 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4095 u14 14),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1172 71),(R (R Z5005 u14 14) u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2254,(R Z5759 u107 107),Z2254,Z2254⟩,(R u121 Z2952 121)⟩,⟨⟨Z540,(R (R Z4475 u36 36) u100 100),Z540,Z540⟩,⟨Z1426,(R (R (R Z5253 u22 22) u36 36) u100 100),Z1426,Z1426⟩,⟨(R Z2453 u107 107),Z6642,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3323⟩,⟨⟨(R u71 Z749 71),Z4656,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1735 u36 36),(R (R Z5448 u36 36) u100 100),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2642,Z7016,Z2642,Z2642⟩,Z3612⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3859,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1013 84),(R (R (R (R Z4925 u14 14) u22 22) u36 36) u100 100),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2083,(R (R Z5667 u36 36) u100 100),Z2083,Z2083⟩,⟨Z2854,Z7727,Z2854,Z2854⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4215 u22 22),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u84 Z1221 84),(R (R Z5025 u14 14) u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5783,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u80 Z578 80),(R (R Z4502 u36 36) u100 100),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5270 u22 22),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u80 Z2498 80),Z6866,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3376⟩,⟨⟨(R u80 Z803 80),Z4731,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1803,Z5487,Z1803,Z1803⟩,⟨Z2662,(R Z7128 u28 28),Z2662,Z2662⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3738,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z859,(R Z4782 u22 22),Z859,Z859⟩,⟨Z1925,(R (R Z5607 u32 32) u102 102),Z1925,Z1925⟩,⟨(R u84 Z2710 84),Z7167,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3974 u14 14),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1106,(R Z4963 u14 14),Z1106,Z1106⟩,⟨Z2173,(R (R Z5687 u36 36) u100 100),Z2173,Z2173⟩,⟨Z2878,(R Z7768 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z428 65),Z4347,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R Z5212 u22 22),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨(R u126 Z2390 126),Z5844,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3117⟩,⟨⟨(R u93 Z635 93),Z4563,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1595 93),(R Z5291 u22 22),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2560,Z6909,Z2560,Z2560⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3784,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z938 u20 20),(R (R Z4841 u36 36) u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1996 7),(R Z5634 u32 32),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2761,Z7285,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4071 u14 14) u32 32),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1143 7),(R (R (R (R Z4993 u14 14) u36 36) u100 100) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2207,(R (R Z5703 u36 36) u100 100),Z2207,Z2207⟩,(R Z2928 u128 128)⟩,⟨⟨(R Z491 u90 90),(R Z4445 u32 32),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1379,(R (R Z5241 u22 22) u32 32),Z1379,Z1379⟩,⟨Z2429,Z6246,Z2429,Z2429⟩,Z3256⟩,⟨⟨(R u7 Z720 7),(R Z4618 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1692 65),(R Z5309 u22 22),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2610,Z6970,Z2610,Z2610⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3826,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1001 84),(R Z4870 u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z2052 u36 36),(R (R (R (R Z5654 u36 36) u100 100) u102 102) u107 107),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2827,(R Z7593 u28 28),Z2827,Z2827⟩⟩,⟨⟨(R u71 Z330 71),(R Z4111 u14 14),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1203 u20 20) u22 22) u32 32),(R (R Z5009 u14 14) u102 102),(R (R (R Z1203 u20 20) u22 22) u32 32),(R (R (R Z1203 u20 20) u22 22) u32 32)⟩,⟨Z2280,Z5767,Z2280,Z2280⟩,(R u121 Z2957 121)⟩,⟨⟨(R Z545 u107 107),(R (R (R Z4480 u36 36) u100 100) u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1430,(R (R (R Z5257 u22 22) u36 36) u100 100),Z1430,Z1430⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z6738 u28 28),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3337⟩,⟨⟨(R u80 Z788 80),Z4667,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5452 u36 36) u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2646,Z7024,Z2646,Z2646⟩,Z3633⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3863,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1017 84),(R (R Z4929 u14 14) u22 22),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u57 Z2097 57),(R (R Z5671 u36 36) u100 100),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2858,(R Z7743 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z366 71),(R Z4231 u22 22),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1225 84),(R Z5037 u14 14),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2321 u61 61),(R Z5794 u107 107),(R Z2321 u61 61),(R Z2321 u61 61)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u80 Z583 80),(R (R Z4506 u36 36) u100 100),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1572,(R Z5274 u22 22),Z1572,Z1572⟩,⟨(R u57 Z2512 57),Z6885,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3385⟩,⟨⟨(R u80 Z807 80),(R Z4741 u14 14),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5505,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2666,(R Z7134 u28 28),Z2666,Z2666⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z887 u20 20) u22 22),Z4808,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5614 u32 32),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2735,Z7223,Z2735,Z2735⟩⟩,⟨⟨(R Z270 u22 22),(R Z3998 u32 32),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1121,(R (R Z4981 u14 14) u32 32),Z1121,Z1121⟩,⟨Z2183,(R (R Z5691 u36 36) u100 100),Z2183,Z2183⟩,⟨Z2897,Z7820,Z2897,Z2897⟩⟩,⟨⟨Z440,Z4362,Z440,Z440⟩,⟨(R Z1363 u28 28),(R Z5216 u22 22),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2402,Z5858,Z2402,Z2402⟩,Z3121⟩,⟨⟨(R u80 Z679 80),Z4582,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1637,(R Z5295 u22 22),Z1637,Z1637⟩,⟨(R (R Z2585 u54 54) u58 58),Z6920,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3799,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z943,(R (R Z4845 u36 36) u100 100),Z943,Z943⟩,⟨(R u71 Z2012 71),(R Z5639 u32 32),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2769 u125 125),Z7337,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4077 u14 14) u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z4997 u14 14) u36 36) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2214,(R (R Z5707 u36 36) u100 100),Z2214,Z2214⟩,(R u57 Z2940 57)⟩,⟨⟨Z500,(R Z4463 u32 32),Z500,Z500⟩,⟨Z1387,(R (R Z5245 u22 22) u32 32),Z1387,Z1387⟩,⟨Z2437,(R Z6534 u28 28),Z2437,Z2437⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4630,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1700 65),(R (R (R Z5431 u32 32) u36 36) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2619,Z6980,Z2619,Z2619⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1005 84),Z4882,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2064,(R (R (R Z5658 u36 36) u100 100) u102 102),Z2064,Z2064⟩,⟨Z2836,Z7627,Z2836,Z2836⟩⟩,⟨⟨Z334,(R Z4119 u14 14),Z334,Z334⟩,⟨(R u84 Z1209 84),(R Z5015 u14 14),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2289 u100 100) u107 107),Z5771,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z555,(R (R Z4490 u36 36) u100 100),Z555,Z555⟩,⟨(R u84 Z1440 84),(R (R Z5261 u22 22) u102 102),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2481,Z6760,Z2481,Z2481⟩,Z3352⟩,⟨⟨(R u80 Z795 80),Z4683,(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R (R Z1764 u100 100) u102 102),Z5465,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨Z2652,(R Z7043 u28 28),Z2652,Z2652⟩,Z3645⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3875,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z1021 84),(R (R Z4934 u14 14) u22 22),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u121 Z2119 121),(R (R (R Z5675 u36 36) u100 100) u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2863,(R Z7751 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z370 71),(R Z4251 u22 22),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1232,(R Z5044 u14 14),Z1232,Z1232⟩,⟨Z2332,(R Z5810 u107 107),Z2332,Z2332⟩,(R u121 Z3046 121)⟩,⟨⟨Z588,(R (R Z4518 u102 102) u107 107),Z588,Z588⟩,⟨(R u93 Z1581 93),(R (R Z5278 u22 22) u107 107),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u57 Z2521 57),Z6890,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3422⟩,⟨⟨Z811,(R Z4747 u14 14),Z811,Z811⟩,⟨Z1885,(R (R (R Z5590 u32 32) u36 36) u100 100),Z1885,Z1885⟩,⟨Z2677,Z7146,Z2677,Z2677⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3716,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z827 1),(R (R (R Z4772 u22 22) u36 36) u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1911,(R (R (R Z5595 u32 32) u36 36) u100 100),Z1911,Z1911⟩,⟨(R u84 Z2696 84),Z7155,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3884,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u93 Z1051 93),(R (R Z4955 u14 14) u102 102),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2140,(R (R Z5680 u36 36) u100 100),Z2140,Z2140⟩,⟨Z2869,(R Z7760 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4323 u36 36) u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5051 u14 14),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2345 u125 125),Z5829,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3071⟩,⟨⟨Z599,(R Z4547 u102 102),Z599,Z599⟩,⟨Z1586,(R (R Z5284 u22 22) u107 107),Z1586,Z1586⟩,⟨(R u121 Z2541 121),Z6895,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3762,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z903 84),(R (R Z4829 u32 32) u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u7 Z1984 7),(R Z5626 u32 32),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7254 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R Z296 u102 102),Z4019,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1128 u94 94),(R (R Z4986 u14 14) u32 32),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2191,(R (R Z5696 u36 36) u100 100),Z2191,Z2191⟩,⟨Z2910,Z7843,Z2910,Z2910⟩⟩,⟨⟨Z473,(R (R (R Z4424 u32 32) u36 36) u100 100),Z473,Z473⟩,⟨Z1372,(R Z5221 u22 22),Z1372,Z1372⟩,⟨Z2409,Z6038,Z2409,Z2409⟩,Z3211⟩,⟨⟨(R u80 Z691 80),(R Z4594 u107 107),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1659,(R Z5301 u22 22),Z1659,Z1659⟩,⟨Z2596,Z6929,Z2596,Z2596⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3806,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z952 84),(R Z4858 u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u71 Z2021 71),(R Z5645 u32 32),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2807 126),(R Z7568 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4086 u14 14) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),(R (R Z5002 u14 14) u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2248,(R Z5755 u107 107),Z2248,Z2248⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z519,(R (R (R Z4471 u36 36) u100 100) u102 102),Z519,Z519⟩,⟨Z1392,(R (R (R Z5250 u22 22) u36 36) u100 100),Z1392,Z1392⟩,⟨(R Z2450 u107 107),(R Z6562 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3319⟩,⟨⟨(R u71 Z745 71),Z4646,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1712,(R (R (R Z5445 u36 36) u100 100) u107 107),Z1712,Z1712⟩,⟨Z2634,(R Z6997 u28 28),Z2634,Z2634⟩,Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3840,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1010 84),Z4897,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z2080 u102 102),(R (R (R Z5663 u36 36) u100 100) u107 107),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2850,Z7714,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4207 u22 22) u36 36) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1217,(R Z5020 u14 14),Z1217,Z1217⟩,⟨(R Z2294 u100 100),Z5779,(R Z2294 u100 100),(R Z2294 u100 100)⟩,(R u57 Z3019 57)⟩,⟨⟨Z574,(R (R Z4496 u36 36) u100 100),Z574,Z574⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R Z5267 u22 22) u102 102),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u80 Z2489 80),(R Z6845 u28 28),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3372⟩,⟨⟨(R u80 Z800 80),Z4723,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R Z1789 u36 36),(R Z5476 u107 107),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2659,Z7103,Z2659,Z2659⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3733,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z849 65),(R Z4778 u22 22),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1921 u102 102),(R (R Z5600 u32 32) u102 102),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2703,Z7161,Z2703,Z2703⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3943,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u93 Z1067 93),(R Z4960 u14 14),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5684 u36 36) u100 100),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2875,(R Z7765 u28 28),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z422 65),(R Z4335 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5209 u22 22) u32 32),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u126 Z2380 126),Z5841,(R u126 Z2380 126),(R u126 Z2380 126)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨Z629,Z4559,Z629,Z629⟩,⟨(R u93 Z1591 93),(R Z5288 u22 22),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u121 Z2548 121),Z6899,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3778,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,(R (R (R Z4838 u36 36) u100 100) u102 102),Z917,Z917⟩,⟨(R u7 Z1992 7),(R Z5631 u32 32),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2755,Z7274,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z305 7),(R Z4062 u14 14),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1137 7),(R (R Z4990 u14 14) u32 32),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2200,(R (R Z5700 u36 36) u100 100),Z2200,Z2200⟩,⟨Z2920,Z7849,Z2920,Z2920⟩⟩,⟨⟨(R Z487 u90 90),(R (R Z4435 u32 32) u107 107),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1376,(R (R (R Z5238 u22 22) u32 32) u107 107),Z1376,Z1376⟩,⟨Z2423,Z6138,Z2423,Z2423⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z705,(R Z4611 u107 107),Z705,Z705⟩,⟨(R u1 Z1675 1),(R Z5305 u22 22),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2605,Z6964,Z2605,Z2605⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z998 84),Z4867,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2030,(R Z5650 u32 32),Z2030,Z2030⟩,⟨(R Z2821 u102 102),(R Z7590 u28 28),(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4099 u14 14),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1174 71),(R (R Z5006 u14 14) u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2255,(R Z5760 u107 107),Z2255,Z2255⟩,(R u121 Z2953 121)⟩,⟨⟨(R Z541 u107 107),(R (R (R Z4477 u36 36) u100 100) u107 107),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1427,(R (R (R Z5254 u22 22) u36 36) u100 100),Z1427,Z1427⟩,⟨Z2454,Z6694,Z2454,Z2454⟩,Z3326⟩,⟨⟨(R u71 Z751 71),Z4659,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1738 u36 36),(R (R Z5449 u36 36) u100 100),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2643,Z7020,Z2643,Z2643⟩,Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3860,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1014 84),(R (R (R Z4926 u14 14) u22 22) u102 102),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u57 Z2086 57),(R (R Z5668 u36 36) u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2855,(R Z7737 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z363 71),(R Z4223 u22 22),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1222,(R Z5031 u14 14),Z1222,Z1222⟩,⟨(R (R Z2318 u46 46) u61 61),Z5787,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u80 Z579 80),(R (R Z4503 u36 36) u100 100),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5271 u22 22),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2501 u128 128),Z6878,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3380⟩,⟨⟨(R u80 Z804 80),(R (R Z4734 u14 14) u22 22),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5491,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2663,(R Z7129 u28 28),Z2663,Z2663⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z864,(R (R Z4801 u36 36) u100 100),Z864,Z864⟩,⟨Z1928,(R (R Z5608 u32 32) u107 107),Z1928,Z1928⟩,⟨(R Z2713 u100 100),Z7168,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨Z247,(R Z3975 u14 14),Z247,Z247⟩,⟨Z1108,(R Z4965 u14 14),Z1108,Z1108⟩,⟨Z2175,(R (R Z5688 u36 36) u100 100),Z2175,Z2175⟩,⟨Z2884,Z7791,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z430 65),Z4350,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5213 u22 22) u107 107),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u126 Z2393 126),Z5848,(R u126 Z2393 126),(R u126 Z2393 126)⟩,(R Z3118 u128 128)⟩,⟨⟨(R u93 Z641 93),Z4564,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1597,(R Z5292 u22 22),Z1597,Z1597⟩,⟨Z2576,Z6911,Z2576,Z2576⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3786,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z940 u20 20),(R (R Z4842 u36 36) u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1997 7),(R Z5636 u32 32),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2764,Z7287,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4074 u14 14) u36 36) u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z4994 u14 14) u36 36) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2210,(R (R Z5704 u36 36) u100 100),Z2210,Z2210⟩,(R Z2929 u128 128)⟩,⟨⟨(R Z492 u90 90),(R Z4447 u32 32),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1381,(R (R Z5242 u22 22) u32 32),Z1381,Z1381⟩,⟨Z2430,Z6270,Z2430,Z2430⟩,Z3257⟩,⟨⟨(R u7 Z722 7),(R Z4619 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1694 65),(R Z5310 u22 22),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2611,(R Z6972 u28 28),Z2611,Z2611⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3827,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1002 84),(R Z4871 u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z2053 u36 36),(R (R (R Z5655 u36 36) u100 100) u102 102),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2830,(R Z7594 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z331 71),(R Z4114 u14 14),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1205 u20 20) u22 22),(R (R Z5010 u14 14) u102 102),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2281,Z5768,Z2281,Z2281⟩,(R u121 Z2961 121)⟩,⟨⟨Z546,(R (R Z4482 u36 36) u100 100),Z546,Z546⟩,⟨(R u84 Z1437 84),(R (R Z5258 u22 22) u102 102),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6744,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3339⟩,⟨⟨(R u80 Z790 80),Z4670,(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5453 u36 36) u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2647,Z7025,Z2647,Z2647⟩,Z3635⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3864,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z1018 84),(R (R Z4931 u14 14) u22 22),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u57 Z2099 57),(R (R (R Z5672 u36 36) u100 100) u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2859,(R Z7744 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R u71 Z367 71),(R Z4239 u22 22),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1226 84),(R Z5038 u14 14),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2323,(R Z5799 u107 107),Z2323,Z2323⟩,(R u57 Z3033 57)⟩,⟨⟨(R u80 Z584 80),(R (R Z4508 u36 36) u100 100),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R (R Z1574 u29 29) u32 32),(R Z5275 u22 22),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨(R u57 Z2515 57),Z6887,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3386⟩,⟨⟨(R u80 Z808 80),(R Z4744 u14 14),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R Z1817 u107 107),(R (R (R (R Z5587 u32 32) u36 36) u100 100) u102 102),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2667,(R Z7135 u28 28),Z2667,Z2667⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3757,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z891 84),Z4810,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5617 u32 32) u107 107),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2738,Z7244,Z2738,Z2738⟩⟩,⟨⟨Z287,(R (R Z4002 u36 36) u100 100),Z287,Z287⟩,⟨(R Z1123 u94 94),(R (R (R Z4982 u14 14) u32 32) u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2185,(R (R Z5692 u36 36) u100 100),Z2185,Z2185⟩,⟨(R (R Z2899 u54 54) u64 64),Z7827,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u26 Z450 26),Z4366,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R Z1364 u28 28),(R Z5217 u22 22),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2404,Z5868,Z2404,Z2404⟩,(R Z3123 u128 128)⟩,⟨⟨(R u80 Z680 80),Z4583,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u80 Z1638 80),(R Z5296 u22 22),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6924,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3800,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z945 84),(R (R Z4846 u36 36) u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u71 Z2013 71),(R Z5641 u32 32),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2770 u125 125),Z7349,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4079 u14 14) u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z4998 u14 14) u36 36) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2242,(R Z5712 u102 102),Z2242,Z2242⟩,(R u57 Z2941 57)⟩,⟨⟨Z503,(R Z4466 u32 32),Z503,Z503⟩,⟨Z1388,(R (R Z5246 u22 22) u32 32),Z1388,Z1388⟩,⟨Z2441,(R Z6538 u28 28),Z2441,Z2441⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4635,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1701 65),(R (R Z5434 u32 32) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2620,(R Z6982 u28 28),Z2620,Z2620⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3831,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1006 84),Z4883,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2076,(R (R (R Z5659 u36 36) u100 100) u102 102),Z2076,Z2076⟩,⟨Z2840,Z7676,Z2840,Z2840⟩⟩,⟨⟨(R u7 Z335 7),(R Z4194 u22 22),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1210,(R Z5016 u14 14),Z1210,Z1210⟩,⟨(R (R Z2290 u100 100) u107 107),Z5772,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z561,(R (R Z4491 u36 36) u100 100),Z561,Z561⟩,⟨(R Z1443 u90 90),(R (R Z5263 u22 22) u102 102),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2482,Z6761,Z2482,Z2482⟩,Z3353⟩,⟨⟨(R u80 Z796 80),Z4691,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1765,Z5466,Z1765,Z1765⟩,⟨Z2655,Z7049,Z2655,Z2655⟩,Z3647⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3880,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1022 84),(R (R Z4935 u14 14) u22 22),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u121 Z2126 121),(R (R (R Z5676 u36 36) u100 100) u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2864,(R Z7752 u28 28),Z2864,Z2864⟩⟩,⟨⟨Z387,(R Z4318 u32 32),Z387,Z387⟩,⟨Z1235,(R Z5046 u14 14),Z1235,Z1235⟩,⟨Z2334,(R Z5815 u107 107),Z2334,Z2334⟩,(R u121 Z3048 121)⟩,⟨⟨(R u80 Z589 80),(R Z4523 u102 102),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R u93 Z1582 93),(R (R Z5279 u22 22) u107 107),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u57 Z2522 57),(R Z6891 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3424⟩,⟨⟨(R u1 Z814 1),(R Z4748 u14 14),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1893,(R (R (R Z5591 u32 32) u36 36) u100 100),Z1893,Z1893⟩,⟨(R (R Z2689 u20 20) u36 36),Z7147,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3718,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z840 65),(R (R Z4775 u22 22) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1914,(R (R (R Z5596 u32 32) u36 36) u100 100),Z1914,Z1914⟩,⟨Z2697,Z7156,Z2697,Z2697⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3885,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u93 Z1054 93),(R Z4956 u14 14),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2145,(R (R Z5681 u36 36) u100 100),Z2145,Z2145⟩,⟨Z2872,(R Z7762 u28 28),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z415 65),(R Z4326 u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),(R Z5052 u14 14),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2346 u125 125),Z5836,(R Z2346 u125 125),(R Z2346 u125 125)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z4551 u102 102),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1588,(R Z5285 u22 22),Z1588,Z1588⟩,⟨(R u121 Z2542 121),Z6896,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3763,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z906 84),(R Z4833 u32 32),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u7 Z1986 7),(R Z5627 u32 32),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2745 u61 61),(R Z7256 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R Z297 u102 102),Z4022,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1129,(R (R Z4987 u14 14) u32 32),Z1129,Z1129⟩,⟨Z2194,(R (R Z5697 u36 36) u100 100),Z2194,Z2194⟩,⟨Z2911,Z7844,Z2911,Z2911⟩⟩,⟨⟨Z479,(R (R Z4427 u32 32) u102 102),Z479,Z479⟩,⟨Z1373,(R (R (R (R Z5235 u22 22) u32 32) u36 36) u100 100),Z1373,Z1373⟩,⟨Z2411,Z6118,Z2411,Z2411⟩,Z3231⟩,⟨⟨(R u80 Z693 80),(R Z4595 u107 107),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u1 Z1663 1),(R Z5302 u22 22),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2598,Z6930,Z2598,Z2598⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3808,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z958,Z4862,Z958,Z958⟩,⟨(R u71 Z2022 71),(R Z5647 u32 32),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z2809 126),(R Z7578 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4087 u14 14) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5003 u14 14) u102 102) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2249,(R Z5756 u107 107),Z2249,Z2249⟩,(R u121 Z2949 121)⟩,⟨⟨Z522,(R (R (R Z4472 u36 36) u100 100) u102 102),Z522,Z522⟩,⟨Z1393,(R (R (R Z5251 u22 22) u36 36) u100 100),Z1393,Z1393⟩,⟨Z2451,(R Z6566 u28 28),Z2451,Z2451⟩,Z3321⟩,⟨⟨(R u71 Z746 71),Z4647,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1729,(R (R Z5446 u36 36) u100 100),Z1729,Z1729⟩,⟨Z2635,(R Z6999 u28 28),Z2635,Z2635⟩,Z3609⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3854,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1011 84),(R (R Z4922 u14 14) u22 22),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z2081 u100 100),(R (R Z5665 u36 36) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2852,Z7719,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4208 u22 22) u36 36) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1219 84),(R (R Z5021 u14 14) u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2295,Z5780,Z2295,Z2295⟩,(R u57 Z3020 57)⟩,⟨⟨Z576,(R (R Z4497 u36 36) u100 100),Z576,Z576⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R Z5268 u22 22) u107 107),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u80 Z2493 80),(R Z6846 u28 28),(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3373⟩,⟨⟨(R u80 Z801 80),Z4727,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R Z1790 u36 36),(R Z5479 u107 107),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2660,(R Z7118 u28 28),Z2660,Z2660⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3735,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R Z4780 u22 22),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1922 u102 102),(R (R Z5604 u32 32) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u84 Z2705 84),Z7163,(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3947,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1072,(R Z4961 u14 14),Z1072,Z1072⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5685 u36 36) u100 100),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z2876,(R Z7766 u28 28),Z2876,Z2876⟩⟩,⟨⟨(R u65 Z424 65),Z4338,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u30 (R u26 Z1293 26) 30),(R (R (R Z5210 u22 22) u36 36) u100 100),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨(R u126 Z2384 126),Z5842,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3105⟩,⟨⟨(R u93 Z631 93),Z4561,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u93 Z1592 93),(R Z5289 u22 22),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u121 Z2550 121),Z6900,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3780,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z932,(R (R Z4839 u36 36) u100 100),Z932,Z932⟩,⟨(R u7 Z1993 7),(R Z5632 u32 32),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2757,Z7278,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z306 7),(R Z4063 u14 14),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),(R (R (R (R Z4991 u14 14) u36 36) u100 100) u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2202,(R (R Z5701 u36 36) u100 100),Z2202,Z2202⟩,⟨(R Z2925 u128 128),Z7850,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R Z489 u90 90),(R Z4439 u32 32),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1377,(R (R Z5239 u22 22) u32 32),Z1377,Z1377⟩,⟨Z2426,Z6154,Z2426,Z2426⟩,Z3254⟩,⟨⟨(R u7 Z716 7),(R Z4614 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1677 1),(R Z5307 u22 22),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2607,Z6965,Z2607,Z2607⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3824,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z999 84),(R Z4868 u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2044,(R Z5652 u32 32),Z2044,Z2044⟩,⟨Z2825,(R Z7591 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z328 71),(R Z4102 u14 14),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1175 71),(R (R Z5007 u14 14) u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2258,Z5761,Z2258,Z2258⟩,(R u121 Z2955 121)⟩,⟨⟨(R Z543 u107 107),(R (R (R Z4478 u36 36) u100 100) u107 107),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u84 Z1428 84),(R (R (R Z5255 u22 22) u36 36) u100 100),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2459,Z6698,Z2459,Z2459⟩,Z3333⟩,⟨⟨(R u80 Z785 80),Z4663,(R u80 Z785 80),(R u80 Z785 80)⟩,⟨Z1746,(R (R Z5450 u36 36) u100 100),Z1746,Z1746⟩,⟨Z2644,Z7021,Z2644,Z2644⟩,Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3861,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1015 84),(R (R Z4927 u14 14) u22 22),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u57 Z2089 57),(R (R Z5669 u36 36) u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2856,(R Z7738 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R u71 Z364 71),(R Z4227 u22 22),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1223,(R Z5035 u14 14),Z1223,Z1223⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5790 u107 107),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,(R u57 Z3030 57)⟩,⟨⟨Z580,(R (R Z4504 u36 36) u100 100),Z580,Z580⟩,⟨Z1553,(R Z5272 u22 22),Z1553,Z1553⟩,⟨Z2507,Z6879,Z2507,Z2507⟩,Z3382⟩,⟨⟨(R u80 Z805 80),(R (R (R Z4739 u14 14) u36 36) u100 100),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R Z1814 u100 100),Z5493,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2664,(R Z7132 u28 28),Z2664,Z2664⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3753,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u26 Z873 26),(R Z4804 u107 107),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1931,(R Z5610 u32 32),Z1931,Z1931⟩,⟨Z2719,Z7210,Z2719,Z2719⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R Z3976 u14 14),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1112,(R (R (R (R Z4979 u14 14) u32 32) u36 36) u100 100),Z1112,Z1112⟩,⟨Z2177,(R (R Z5689 u36 36) u100 100),Z2177,Z2177⟩,⟨Z2885,Z7808,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z431 65),Z4358,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1341,(R Z5214 u22 22),Z1341,Z1341⟩,⟨(R Z2396 u102 102),Z5851,(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R Z3119 u128 128)⟩,⟨⟨(R u93 Z644 93),Z4567,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1598,(R Z5293 u22 22),Z1598,Z1598⟩,⟨(R (R Z2581 u54 54) u58 58),Z6912,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3449⟩⟩,⟨⟨⟨Z35,Z3787,Z35,Z35⟩,⟨(R Z941 u20 20),(R (R Z4843 u36 36) u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u71 Z2007 71),(R Z5637 u32 32),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2766 u125 125),Z7288,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4075 u14 14) u36 36) u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z4995 u14 14) u36 36) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2212,(R (R Z5705 u36 36) u100 100),Z2212,Z2212⟩,(R Z2930 u128 128)⟩,⟨⟨Z493,(R Z4455 u32 32),Z493,Z493⟩,⟨Z1384,(R (R Z5243 u22 22) u32 32),Z1384,Z1384⟩,⟨Z2431,(R Z6410 u28 28),Z2431,Z2431⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u7 Z723 7),Z4623,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),(R Z5311 u22 22),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2612,Z6975,Z2612,Z2612⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3828,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1003 84),(R Z4875 u107 107),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z2054,(R (R (R Z5656 u36 36) u100 100) u102 102),Z2054,Z2054⟩,⟨Z2832,(R Z7595 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z332 71),(R Z4115 u14 14),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z5011 u14 14) u102 102),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2284,Z5769,Z2284,Z2284⟩,(R u121 Z2962 121)⟩,⟨⟨Z548,(R (R Z4486 u36 36) u100 100),Z548,Z548⟩,⟨(R u84 Z1438 84),(R (R (R Z5259 u22 22) u102 102) u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2479 u16 16) u64 64),Z6746,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3341⟩,⟨⟨(R u80 Z791 80),Z4671,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5455 u102 102) u107 107),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2649,Z7026,Z2649,Z2649⟩,Z3642⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3866,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1019 84),(R (R Z4932 u14 14) u22 22),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u121 Z2115 121),(R (R (R Z5673 u36 36) u100 100) u107 107),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2860,(R Z7747 u28 28),Z2860,Z2860⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4243 u22 22),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u84 Z1227 84),(R Z5042 u14 14),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2325,(R Z5800 u107 107),Z2325,Z2325⟩,(R u57 Z3034 57)⟩,⟨⟨(R u80 Z585 80),(R (R Z4510 u36 36) u100 100),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R Z1579 u29 29),(R Z5276 u22 22),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u57 Z2516 57),Z6888,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3388⟩,⟨⟨(R u80 Z809 80),(R Z4745 u14 14),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1871,(R (R (R Z5588 u32 32) u36 36) u100 100),Z1871,Z1871⟩,⟨Z2668,(R Z7136 u28 28),Z2668,Z2668⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z894 84),Z4812,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5621 u32 32) u107 107),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7250 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z290,(R (R Z4003 u36 36) u100 100),Z290,Z290⟩,⟨(R Z1124 u94 94),(R (R Z4983 u14 14) u32 32),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2186,(R (R Z5693 u36 36) u100 100),Z2186,Z2186⟩,⟨(R (R Z2900 u54 54) u64 64),Z7828,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u26 Z456 26),(R (R (R Z4421 u32 32) u36 36) u100 100),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R Z1365 u28 28),(R Z5218 u22 22),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2406,Z5869,Z2406,Z2406⟩,(R u126 Z3204 126)⟩,⟨⟨(R u80 Z682 80),Z4586,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u80 Z1640 80),(R Z5297 u22 22),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2589,Z6925,Z2589,Z2589⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3801,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z947 84),(R (R Z4847 u36 36) u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u71 Z2016 71),(R Z5642 u32 32),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2771 u125 125),(R Z7358 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4082 u14 14),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z4999 u14 14) u36 36) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2243,(R (R Z5717 u102 102) u107 107),Z2243,Z2243⟩,(R u57 Z2945 57)⟩,⟨⟨Z514,(R Z4467 u32 32),Z514,Z514⟩,⟨Z1389,(R (R (R (R Z5247 u22 22) u36 36) u100 100) u102 102),Z1389,Z1389⟩,⟨Z2443,(R Z6550 u28 28),Z2443,Z2443⟩,(R Z3263 u125 125)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4639,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u65 Z1703 65),(R Z5441 u32 32),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2623,(R Z6993 u28 28),Z2623,Z2623⟩,Z3572⟩⟩,⟨⟨⟨Z88,Z3833,Z88,Z88⟩,⟨(R u84 Z1007 84),Z4884,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z2077 u100 100) u102 102),(R (R (R Z5660 u36 36) u100 100) u102 102),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2847,(R Z7692 u28 28),Z2847,Z2847⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4203 u22 22) u32 32),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1212,(R Z5017 u14 14),Z1212,Z1212⟩,⟨(R Z2291 u107 107),Z5773,(R Z2291 u107 107),(R Z2291 u107 107)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R Z4492 u36 36) u100 100),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u93 Z1484 93),(R (R Z5264 u22 22) u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u80 Z2484 80),(R Z6808 u28 28),(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3355⟩,⟨⟨(R u80 Z797 80),Z4711,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1779,Z5468,Z1779,Z1779⟩,⟨Z2656,Z7050,Z2656,Z2656⟩,Z3649⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3881,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1023,(R (R Z4936 u14 14) u22 22),Z1023,Z1023⟩,⟨(R u121 Z2128 121),(R (R (R Z5677 u36 36) u100 100) u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2865,(R Z7753 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R u1 Z389 1),(R Z4319 u32 32),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5047 u14 14),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2336,(R Z5816 u107 107),Z2336,Z2336⟩,(R u121 Z3055 121)⟩,⟨⟨(R u80 Z590 80),(R Z4531 u102 102),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R u93 Z1583 93),(R (R Z5281 u22 22) u107 107),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u57 Z2525 57),Z6892,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3425⟩,⟨⟨(R u1 Z817 1),(R Z4749 u14 14),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1894,(R (R (R Z5592 u32 32) u36 36) u100 100),Z1894,Z1894⟩,⟨(R (R Z2691 u20 20) u36 36),Z7148,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z3712⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34646 ok34646)
