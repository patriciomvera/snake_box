import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s37542 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3482023) (lf 130856380121156) (lf 90117)) (node (lf 15235063971) (lf 128655343976554) (lf 15235063971) (lf 15235063971)) (node (lf 129206509478091) (lf 8412670172889455689804) (lf 129206509478091) (lf 129206509478091)) (node (lf 130857655943338) (lf 118759604977676) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1206973497100812292) (lf 117659824472075) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 15637815433) (lf 1144026467081896012) (lf 15637815433) (lf 15637815433)) (node (lf 131955422773452) (lf 1026940568519573594) (lf 131955422773452) (lf 131955422773452)) (node (lf 8523800663) (lf 972867689532129302) (lf 8523800663) (lf 8523800663))) (node (node (lf 1543675923) (lf 1144034160575987723) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 1026932877306921036) (lf 1466419) (lf 1466419)) (node (lf 119311374647448) (lf 7453178234893030866952) (lf 119311374647448) (lf 119311374647448)) (node (lf 3178761) (lf 1071957877122252832) (lf 3178761) (lf 3178761))) (node (node (lf 120407194837147) (lf 7822338305145354944536) (lf 120407194837147) (lf 120407194837147)) (node (lf 11732696719070564040734) (lf 8633995060882726027318) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15504007331) (lf 936823494653018120) (lf 15504007331) (lf 15504007331)) (node (lf 3211591) (lf 936845484885573680) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597575) (lf 3416479) (lf 127557846040656) (lf 1597575)) (node (lf 125905692565667) (lf 126454307012704) (lf 125905692565667) (lf 125905692565667)) (node (lf 42336231399437) (lf 1144026463994642508) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203907735787) (lf 936831191234035732) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 253969) (lf 954863185621057590) (lf 253969) (lf 253969)) (node (lf 129205167038635) (lf 1144031964640034902) (lf 129205167038635) (lf 129205167038635)) (node (lf 14295916691) (lf 1144046255204073568) (lf 14295916691) (lf 14295916691)) (node (lf 2039929) (lf 891795194289618966) (lf 2039929) (lf 2039929))) (node (node (lf 47830433718291) (lf 1117024658043895920) (lf 47830433718291) (lf 47830433718291)) (node (lf 12349513906) (lf 117659824554070) (lf 12349513906) (lf 12349513906)) (node (lf 120410684874907) (lf 7010501413119470108680) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326223) (lf 127557845647392) (lf 3326223) (lf 3326223))) (node (node (lf 10537353356) (lf 8486529178191163850776) (lf 10537353356) (lf 10537353356)) (node (lf 401441) (lf 8486529194683838267446) (lf 401441) (lf 401441)) (node (lf 61029808136231) (lf 8781587002582412951560) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457357) (lf 14497022020) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630683653) (lf 819738704125280280) (lf 4630683653) (lf 4630683653)) (node (lf 10846928735012479320070) (lf 125356406571108) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6376005711) (lf 8634058127770183745620) (lf 6376005711) (lf 6376005711)) (node (lf 62129856716849) (lf 1071947978161569812) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1433739) (lf 136351925231736) (lf 1433739) (lf 1433739)) (node (lf 96768634421388) (lf 1144039661221429348) (lf 96768634421388) (lf 96768634421388)) (node (lf 1761367) (lf 6124949611188743929864) (lf 1761367) (lf 1761367)) (node (lf 1720444884563640414) (lf 1044928582373425178) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 7896026202252887867526) (lf 954857689203769368) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015642742935) (lf 128654940913760) (lf 105015642742935) (lf 105015642742935)) (node (lf 105784551419033653416149022) (lf 828755799051681800) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293467) (lf 891813892429758502) (lf 3293467) (lf 3293467))) (node (node (lf 14966595743) (lf 125355869569124) (lf 14966595743) (lf 14966595743)) (node (lf 5704884293) (lf 1080976073238118476) (lf 5704884293) (lf 5704884293)) (node (lf 135805726941351) (lf 891789696731086860) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490139) (lf 15571026104) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1677860873) (lf 12483526663) (lf 1677860873) (lf 1677860873)) (node (lf 11208532105) (lf 112162669690956) (lf 11208532105) (lf 11208532105)) (node (lf 16040714439) (lf 9372026969911710318676) (lf 16040714439) (lf 16040714439)) (node (lf 811091) (lf 909835981346619412) (lf 811091) (lf 811091))) (node (node (lf 5435957257) (lf 1144030862041055243) (lf 5435957257) (lf 5435957257)) (node (lf 11745452199) (lf 1144014372990861366) (lf 11745452199) (lf 11745452199)) (node (lf 135804250415255) (lf 936823494652624904) (lf 135804250415255) (lf 135804250415255)) (node (lf 2089201) (lf 972867690203217952) (lf 2089201) (lf 2089201))) (node (node (lf 119309428007063) (lf 1026919681288339480) (lf 119309428007063) (lf 119309428007063)) (node (lf 16711622837) (lf 1117024661063794800) (lf 16711622837) (lf 16711622837)) (node (lf 53332689952801) (lf 891813890416492552) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162411) (lf 127557845696550) (lf 3162411) (lf 3162411))) (node (node (lf 725166411895472272) (lf 131953476206704) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1035945575865442438) (lf 1117012566838542426) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16712016101) (lf 6272640659568023879692) (lf 16712016101) (lf 16712016101)) (node (lf 3359079) (lf 1044946176975650878) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 286731) (lf 3424627) (lf 972891882009526342) (lf 286731)) (node (lf 12013887651) (lf 1144026466008154188) (lf 12013887651) (lf 12013887651)) (node (lf 120410416439491) (lf 9150539935839179931724) (lf 120410416439491) (lf 120410416439491)) (node (lf 62129856929895) (lf 7453340366678639755276) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 95117487743109) (lf 125356406268004) (lf 95117487743109) (lf 95117487743109)) (node (lf 1044931881714614408) (lf 1026937274816561236) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 131955422773392) (lf 8855464095949909688410) (lf 131955422773392) (lf 131955422773392)) (node (lf 7986667575) (lf 972874286601994262) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570224147) (lf 128649974775819) (lf 5570224147) (lf 5570224147)) (node (lf 12282405043) (lf 1117004869854494796) (lf 12282405043) (lf 12282405043)) (node (lf 136354006204568) (lf 6051252706886319079432) (lf 136354006204568) (lf 136354006204568)) (node (lf 3293449) (lf 936836688792551456) (lf 3293449) (lf 3293449))) (node (node (lf 102815008776339) (lf 8486457120597125791768) (lf 102815008776339) (lf 102815008776339)) (node (lf 140200551866543) (lf 8634031089679745056822) (lf 140200551866543) (lf 140200551866543)) (node (lf 1876069) (lf 1071931485487398920) (lf 1876069) (lf 1876069)) (node (lf 3342663) (lf 972886382974910512) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335443) (lf 3441023) (lf 127558248759390) (lf 1335443)) (node (lf 15369347237) (lf 1053967667600113764) (lf 15369347237) (lf 15369347237)) (node (lf 1495239061920104460) (lf 9150611993433217990732) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 140203773485287) (lf 891797393312530452) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 385035) (lf 1026920777309929483) (lf 385035) (lf 385035)) (node (lf 6862972516324592599178) (lf 1053962171115716698) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698569923) (lf 9371981942711529554020) (lf 14698569923) (lf 14698569923)) (node (lf 3080313) (lf 7674737329858134196246) (lf 3080313) (lf 3080313))) (node (node (lf 84023517438318590189256710) (lf 98966516727832) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 30239992635415) (lf 1080981570393604182) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410617757850) (lf 1044925282630533128) (lf 120410617757850) (lf 120410617757850)) (node (lf 3277077) (lf 891813892295540772) (lf 3277077) (lf 3277077))) (node (node (lf 2214846487) (lf 9371972893730832941080) (lf 2214846487) (lf 2214846487)) (node (lf 5033730115) (lf 8634112154473037873206) (lf 5033730115) (lf 5033730115)) (node (lf 131407277777123) (lf 1044957168468213768) (lf 131407277777123) (lf 131407277777123)) (node (lf 3375445) (lf 909835988728627270) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11074117765) (lf 981868290710913048) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 136351522848888) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731147) (lf 8634103163766457532500) (lf 7449731147) (lf 7449731147)) (node (lf 202317723467824) (lf 12348588052) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1695879) (lf 1053954470104891403) (lf 1695879) (lf 1695879)) (node (lf 4228259887) (lf 1144050656337707128) (lf 4228259887) (lf 4228259887)) (node (lf 65427317907479) (lf 7453115184498247565320) (lf 65427317907479) (lf 65427317907479)) (node (lf 17114783983) (lf 118759605092378) (lf 17114783983) (lf 17114783983))) (node (node (lf 18143619768341) (lf 1035922482496585752) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653869361651925158) (lf 1035953270701211748) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140202699612375) (lf 7674611221371986198536) (lf 140202699612375) (lf 140202699612375)) (node (lf 3244321) (lf 999900283486847014) (lf 3244321) (lf 3244321))) (node (node (lf 12819095703) (lf 136350985846904) (lf 12819095703) (lf 12819095703)) (node (lf 55531042021381) (lf 116560715579476) (lf 55531042021381) (lf 55531042021381)) (node (lf 9076870068535266394278) (lf 999876089398591500) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342687) (lf 130857454469230) (lf 3342687) (lf 3342687)))) (node (node (node (lf 10268844169) (lf 12081004551) (lf 10268844169) (lf 10268844169)) (node (lf 15637815463) (lf 12483657824) (lf 15637815463) (lf 15637815463)) (node (lf 6510223439) (lf 8855419057754612645974) (lf 6510223439) (lf 6510223439)) (node (lf 2023635) (lf 127556636950548) (lf 2023635) (lf 2023635))) (node (node (lf 9731940489) (lf 1026938372113596502) (lf 9731940489) (lf 9731940489)) (node (lf 16040452263) (lf 119859251150938) (lf 16040452263) (lf 16040452263)) (node (lf 135804116066455) (lf 1071931485487005704) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195139) (lf 972868789714862112) (lf 3195139) (lf 3195139))) (node (node (lf 828750302635278472) (lf 1116991673835913240) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 105015911276715) (lf 954865387798429750) (lf 105015911276715) (lf 105015911276715)) (node (lf 193520556703776) (lf 999900281473581064) (lf 193520556703776) (lf 193520556703776)) (node (lf 3178801) (lf 1044939578563608618) (lf 3178801) (lf 3178801))) (node (node (lf 88521156264080) (lf 954863187030343734) (lf 88521156264080) (lf 88521156264080)) (node (lf 5436399625) (lf 136351925076064) (lf 5436399625) (lf 5436399625)) (node (lf 61030076604459) (lf 828755799320117260) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391851) (lf 8781587032269226901566) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548899) (lf 3408249) (lf 127557845958726) (lf 548899)) (node (lf 160531180961796) (lf 1144030864054665300) (lf 160531180961796) (lf 160531180961796)) (node (lf 8043708269824413548682) (lf 8634040108973627719756) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826572574767) (lf 7674755338759085572108) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 112711552868493) (lf 128654940913671) (lf 112711552868493) (lf 112711552868493)) (node (lf 1400875) (lf 1117009267364134996) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 9372063002007264231514) (lf 6107603027) (lf 6107603027)) (node (lf 16712130743) (lf 891813891356016662) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161207443) (lf 1035953267949748324) (lf 14161207443) (lf 14161207443)) (node (lf 12550856883) (lf 116560312926292) (lf 12550856883) (lf 12550856883)) (node (lf 1558297154224275530) (lf 720650711733633032) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260685) (lf 7674737335355692335136) (lf 3260685) (lf 3260685))) (node (node (lf 8043492070650799079562) (lf 8043744270026546003992) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1144019321196298414) (lf 8412679167994082541622) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1603336999258325028) (lf 8191246156226359771144) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3162443) (lf 891817192172601406) (lf 3162443) (lf 3162443)))) (node (node (node (lf 872488965) (lf 100064618266635) (lf 872488965) (lf 872488965)) (node (lf 99517413499013) (lf 1144040759659315302) (lf 99517413499013) (lf 99517413499013)) (node (lf 13960323274) (lf 9372062994310682837068) (lf 13960323274) (lf 13960323274)) (node (lf 140203773485231) (lf 118757993480212) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 647215) (lf 1080963973643681803) (lf 647215) (lf 647215)) (node (lf 8633913991695749628042) (lf 125355869110368) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 46734814781461) (lf 9150639029324633423974) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775456473) (lf 972891878788300822) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 100615582834835) (lf 1026906487148806168) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015777091763) (lf 1026940573888315482) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332690034767) (lf 747672309497905160) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277079) (lf 7674701308757696561188) (lf 3277079) (lf 3277079))) (node (node (lf 4228112411) (lf 12081004700) (lf 4228112411) (lf 4228112411)) (node (lf 15235342531) (lf 9371999931821271629878) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777095) (lf 720652908340871180) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490133) (lf 127556637884486) (lf 3490133) (lf 3490133)))) (node (node (node (lf 188423) (lf 1035911486239457304) (lf 188423) (lf 188423)) (node (lf 12282355879) (lf 954863188104085558) (lf 12282355879) (lf 12282355879)) (node (lf 14027448523) (lf 8634112170965712289876) (lf 14027448523) (lf 14027448523)) (node (lf 16175194321) (lf 122058139484180) (lf 16175194321) (lf 16175194321))) (node (node (lf 7600842271574581133446) (lf 981901273039798283) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449468971) (lf 963870387895713846) (lf 7449468971) (lf 7449468971)) (node (lf 12618104422856248573974) (lf 8781280757807751200776) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17114718399) (lf 127553684144154) (lf 17114718399) (lf 17114718399))) (node (node (lf 1261025489527685140) (lf 1144008873553674264) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 9076653868811560468630) (lf 1144039661758300260) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140202699579599) (lf 792708305771692040) (lf 140202699579599) (lf 140202699579599)) (node (lf 3227941) (lf 7674701309857208188966) (lf 3227941) (lf 3227941))) (node (node (lf 1318945) (lf 112162266906700) (lf 1318945) (lf 1318945)) (node (lf 6912925767) (lf 1144030866067931220) (lf 6912925767) (lf 6912925767)) (node (lf 9076870067985174806694) (lf 6272586616372495335436) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473761) (lf 118760007041086) (lf 3473761) (lf 3473761)))) (node (node (node (lf 221195) (lf 125355869397092) (lf 221195) (lf 221195)) (node (lf 12416589989) (lf 131953878990960) (lf 12416589989) (lf 12416589989)) (node (lf 7583965261) (lf 1117010363385905238) (lf 7583965261) (lf 7583965261)) (node (lf 1728691) (lf 1071971067906097172) (lf 1728691) (lf 1728691))) (node (node (lf 10805715081) (lf 1080981565829988363) (lf 10805715081) (lf 10805715081)) (node (lf 1369155862660497424) (lf 128655344173162) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 9076770979996205891734) (lf 7305586267904576503816) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3318163) (lf 972874287273082912) (lf 3318163) (lf 3318163))) (node (node (lf 7969822190145161576584) (lf 8855256894083166552088) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 104466155454634) (lf 1026922981836488758) (lf 104466155454634) (lf 104466155454634)) (node (lf 6778806339) (lf 7305766411889671651336) (lf 6778806339) (lf 6778806339)) (node (lf 3309875) (lf 1044946175633473578) (lf 3309875) (lf 3309875))) (node (node (lf 3422855203) (lf 1035927980323160118) (lf 3422855203) (lf 3422855203)) (node (lf 180325276221448) (lf 1080989267377651812) (lf 180325276221448) (lf 180325276221448)) (node (lf 1630361895557480490) (lf 972870987395973132) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3260783) (lf 1044957172092092478) (lf 3260783) (lf 3260783))))) (node (node (node (node (lf 1335429) (lf 3506553) (lf 1071984267951456326) (lf 1335429)) (node (lf 11611185315) (lf 1080981568782991446) (lf 11611185315) (lf 11611185315)) (node (lf 8634058124478159274122) (lf 1026932871938179148) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110621361578709332567834670) (lf 127557845483532) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 112711552966797) (lf 136351522422795) (lf 112711552966797) (lf 112711552966797)) (node (lf 102816082665643) (lf 1035945573582946390) (lf 102816082665643) (lf 102816082665643)) (node (lf 6107586579) (lf 1080990361923141728) (lf 6107586579) (lf 6107586579)) (node (lf 16577781975) (lf 127555698081814) (lf 16577781975) (lf 16577781975))) (node (node (lf 1243006692703223812) (lf 1144039659006836836) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12550824083) (lf 1080980470881976404) (lf 12550824083) (lf 12550824083)) (node (lf 12765570287405265141786) (lf 972865489569316872) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211535) (lf 972891879459389472) (lf 3211535) (lf 3211535))) (node (node (lf 88521223397517) (lf 981868288093667352) (lf 88521223397517) (lf 88521223397517)) (node (lf 9371806279240076607646) (lf 9150548930943806783542) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 127558718603428) (lf 1044946173351772168) (lf 127558718603428) (lf 127558718603428)) (node (lf 3293515) (lf 1071961177267748926) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1409392645) (lf 126452897726475) (lf 1409392645) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 116560313548884) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13960323212) (lf 8634040113371674230868) (lf 13960323212) (lf 13960323212)) (node (lf 9372026984762365821102) (lf 936838887815544852) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1302673) (lf 125356808634379) (lf 1302673) (lf 1302673)) (node (lf 792728653582860428) (lf 136350985551968) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14497259730) (lf 9150666053121420951658) (lf 14497259730) (lf 14497259730)) (node (lf 136904835801273) (lf 6272613645666841002010) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 118209782145171) (lf 1144000077460652056) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091735) (lf 1117012566435889242) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825498701911) (lf 972868788104249352) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162395) (lf 828759099599880230) (lf 3162395) (lf 3162395))) (node (node (lf 6375858207) (lf 116559776546900) (lf 6375858207) (lf 6375858207)) (node (lf 5704818755) (lf 963882482926272588) (lf 5704818755) (lf 5704818755)) (node (lf 131407143526599) (lf 792710503452540940) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359067) (lf 118761215950928) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1237127) (lf 12080873479) (lf 1237127) (lf 1237127)) (node (lf 127005875364007) (lf 1026920782142144566) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893198023) (lf 8855491114249139077204) (lf 13893198023) (lf 13893198023)) (node (lf 16174948529) (lf 936853181466918932) (lf 16174948529) (lf 16174948529))) (node (node (lf 3288473613) (lf 1053958870366240852) (lf 3288473613) (lf 3288473613)) (node (lf 11879702699) (lf 1035927981933772854) (lf 11879702699) (lf 11879702699)) (node (lf 122610110881991) (lf 792708304429285384) (lf 122610110881991) (lf 122610110881991)) (node (lf 140204310257855) (lf 1044949473094664218) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 88520954929289) (lf 954862087250280472) (lf 88520954929289) (lf 88520954929289)) (node (lf 12416639129) (lf 1144040761269928038) (lf 12416639129) (lf 12416639129)) (node (lf 1144036915530088606) (lf 972874285662470152) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3227943) (lf 7674737338654227218470) (lf 3227943) (lf 3227943))) (node (node (lf 6509830161) (lf 12080873568) (lf 6509830161) (lf 6509830161)) (node (lf 127008023044291) (lf 1080981570796257366) (lf 127008023044291) (lf 127008023044291)) (node (lf 136905372803303) (lf 7674539165976971395084) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391845) (lf 7674737351848366751806) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1269899) (lf 12483723275) (lf 1269899) (lf 1269899)) (node (lf 15637880997) (lf 981896880496263244) (lf 15637880997) (lf 15637880997)) (node (lf 62128917192721) (lf 8855491115348650704982) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121147495) (lf 828750302432985110) (lf 8121147495) (lf 8121147495))) (node (node (lf 14027071633) (lf 1026940568519524363) (lf 14027071633) (lf 14027071633)) (node (lf 11879686289) (lf 954875283268862028) (lf 11879686289) (lf 11879686289)) (node (lf 119311441764505) (lf 1044917586049024008) (lf 119311441764505) (lf 119311441764505)) (node (lf 3482023) (lf 936849888300892192) (lf 3482023) (lf 3482023))) (node (node (lf 10404368998033136959498) (lf 1026922979823222808) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 855786745484361882) (lf 1116994974384062518) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15369789635) (lf 1044939576281907208) (lf 15369789635) (lf 15369789635)) (node (lf 3244351) (lf 936849889374634032) (lf 3244351) (lf 3244351))) (node (node (lf 6644097059) (lf 116560716070996) (lf 6644097059) (lf 6644097059)) (node (lf 99740291179273090748661770) (lf 1117019163908309094) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411765419) (lf 101164465553420) (lf 131407411765419) (lf 131407411765419)) (node (lf 3375473) (lf 127556905418820) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 155653) (lf 3506545) (lf 127558247759940) (lf 155653)) (node (lf 11476983971) (lf 136351925371000) (lf 11476983971) (lf 11476983971)) (node (lf 120410282221763) (lf 8486457149184428113996) (lf 120410282221763) (lf 120410282221763)) (node (lf 129207784521898) (lf 127555697999884) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 9887797105876965343236) (lf 119858847760395) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 15637880969) (lf 963886880033259604) (lf 15637880969) (lf 15637880969)) (node (lf 114912791199888) (lf 1035947767908532314) (lf 114912791199888) (lf 114912791199888)) (node (lf 8523800631) (lf 1044925283570057238) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812111379) (lf 125353386082400) (lf 1812111379) (lf 1812111379)) (node (lf 3691405347) (lf 1035940076561678412) (lf 3691405347) (lf 3691405347)) (node (lf 1117012018962530456) (lf 7674539163777948139528) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3211529) (lf 7674701306558673305632) (lf 3211529) (lf 3211529))) (node (node (lf 102814874558611) (lf 918817893310365720) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911309487) (lf 7896161326730020814902) (lf 105015911309487) (lf 105015911309487)) (node (lf 15772442819) (lf 118756383162376) (lf 15772442819) (lf 15772442819)) (node (lf 3227975) (lf 118759067516976) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1204363) (lf 3359103) (lf 1071975472529522768) (lf 1204363)) (node (lf 125906229436579) (lf 128653330301024) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535388872717) (lf 8486529206778466173004) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192090831) (lf 118757322309652) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 385041) (lf 963870384875814966) (lf 385041) (lf 385041)) (node (lf 102816082649251) (lf 119858310938714) (lf 102816082649251) (lf 102816082649251)) (node (lf 14698602707) (lf 1144050653250650208) (lf 14698602707) (lf 14698602707)) (node (lf 25233924214) (lf 936831191234412566) (lf 25233924214) (lf 25233924214))) (node (node (lf 30238650343447) (lf 1144046255808168048) (lf 30238650343447) (lf 30238650343447)) (node (lf 12148162724) (lf 1026938374865059926) (lf 12148162724) (lf 12148162724)) (node (lf 122060489244874) (lf 7453223270889304653832) (lf 122060489244874) (lf 122060489244874)) (node (lf 3178773) (lf 828753601907441700) (lf 3178773) (lf 3178773))) (node (node (lf 10738704524) (lf 8634103130781108699160) (lf 10738704524) (lf 10738704524)) (node (lf 175926021586976) (lf 8634103147273783115830) (lf 175926021586976) (lf 175926021586976)) (node (lf 13208400242012121219142) (lf 999917873659625480) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490125) (lf 122058139484228) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630814725) (lf 918817895927611416) (lf 4630814725) (lf 4630814725)) (node (lf 10847144907794593103878) (lf 126455918198886) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449747535) (lf 1026937269984690260) (lf 7449747535) (lf 7449747535)) (node (lf 202317723713616) (lf 891809487940616212) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1695883) (lf 139650460008459) (lf 1695883) (lf 1695883)) (node (lf 1433647) (lf 1117021361992040554) (lf 1433647) (lf 1433647)) (node (lf 52232641470487) (lf 6493884492663606050824) (lf 52232641470487) (lf 52232641470487)) (node (lf 1720444884563640382) (lf 101165405077530) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 7896026205551489900678) (lf 963864888458526744) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135802505322647) (lf 131953475846240) (lf 135802505322647) (lf 135802505322647)) (node (lf 105785658228184424395685918) (lf 765686708007419912) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3326235) (lf 909828290939273254) (lf 3326235) (lf 3326235))) (node (node (lf 10671579287) (lf 126455381196902) (lf 10671579287) (lf 10671579287)) (node (lf 6778626117) (lf 1117004870257147980) (lf 6778626117) (lf 6778626117)) (node (lf 131407143297191) (lf 909804095509004300) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162463) (lf 130856380727406) (lf 3162463) (lf 3162463)))) (node (node (node (lf 9739988966106397196292) (lf 12483526667) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637733541) (lf 116560716202068) (lf 15637733541) (lf 15637733541)) (node (lf 16040845519) (lf 9372062998708729348180) (lf 16040845519) (lf 16040845519)) (node (lf 679987) (lf 936857579513495572) (lf 679987) (lf 679987))) (node (node (lf 3288604689) (lf 117656804655190) (lf 3288604689) (lf 3288604689)) (node (lf 12819226795) (lf 112162669756492) (lf 12819226795) (lf 12819226795)) (node (lf 122609976631495) (lf 118756382769160) (lf 122609976631495) (lf 122609976631495)) (node (lf 2040049) (lf 1044925284241145888) (lf 2040049) (lf 2040049))) (node (node (lf 101715631349897) (lf 1035926880543096856) (lf 101715631349897) (lf 101715631349897)) (node (lf 136901614280857) (lf 1144046258828066928) (lf 136901614280857) (lf 136901614280857)) (node (lf 193520556818512) (lf 909828288926007304) (lf 193520556818512) (lf 193520556818512)) (node (lf 3195179) (lf 1044957170481479718) (lf 3195179) (lf 3195179))) (node (node (lf 88521290514584) (lf 136351522717816) (lf 88521290514584) (lf 88521290514584)) (node (lf 8486466157489704943750) (lf 125356808634464) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712081641) (lf 828753600296828940) (lf 16712081641) (lf 16712081641)) (node (lf 3424615) (lf 972891881472655422) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 548875) (lf 3506547) (lf 1044949476047454278) (lf 548875)) (node (lf 15235113123) (lf 1026937273742819412) (lf 15235113123) (lf 15235113123)) (node (lf 129206509461699) (lf 9371900864724097204300) (lf 129206509461699) (lf 129206509461699)) (node (lf 69826572574827) (lf 7453376395475658784780) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 112709673787525) (lf 125356405981195) (lf 112709673787525) (lf 112709673787525)) (node (lf 1044936279761125512) (lf 1035944474071318612) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 131955422757008) (lf 9371981937213971415130) (lf 131955422757008) (lf 131955422757008)) (node (lf 17114800375) (lf 1044931880639922198) (lf 17114800375) (lf 17114800375))) (node (node (lf 3422773267) (lf 131948912312331) (lf 3422773267) (lf 3422773267)) (node (lf 12550840499) (lf 1144026467618766924) (lf 12550840499) (lf 12550840499)) (node (lf 1794139) (lf 6125039683181291503624) (lf 1794139) (lf 1794139)) (node (lf 3178765) (lf 118757993775136) (lf 3178765) (lf 3178765))) (node (node (lf 120409073901723) (lf 8634031073187070640152) (lf 120409073901723) (lf 120409073901723)) (node (lf 140200551866527) (lf 8855392018564662329398) (lf 140200551866527) (lf 140200551866527)) (node (lf 195719848542276) (lf 7453376393276635529224) (lf 195719848542276) (lf 195719848542276)) (node (lf 3408201) (lf 1044943977012838448) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1597587) (lf 3473791) (lf 1071978771601277022) (lf 1597587)) (node (lf 12148056197) (lf 1080989265364385892) (lf 12148056197) (lf 12148056197)) (node (lf 1495237412451287052) (lf 9371972922318135263308) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407411994831) (lf 101165807435796) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 385031) (lf 1035927978913873974) (lf 385031) (lf 385031)) (node (lf 8633859947400709554314) (lf 1080983768879988826) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14698569875) (lf 8855491123045232099428) (lf 14698569875) (lf 14698569875)) (node (lf 16712130793) (lf 972886381230080022) (lf 16712130793) (lf 16712130793))) (node (node (lf 84023517546404981246148614) (lf 819740904289386520) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638307581975) (lf 1117010367412633686) (lf 34638307581975) (lf 34638307581975)) (node (lf 999919527894007962) (lf 6494001586253917896712) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162391) (lf 936849888569327652) (lf 3162391) (lf 3162391))) (node (node (lf 4228128799) (lf 8855473066865280729112) (lf 4228128799) (lf 4228128799)) (node (lf 5033746499) (lf 8855473083357955145782) (lf 5033746499) (lf 5033746499)) (node (lf 128108608643271) (lf 1071984263790706696) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391829) (lf 936857586492899398) (lf 3391829) (lf 3391829)))) (node (node (node (lf 90169349832837) (lf 83571944194072) (lf 90169349832837) (lf 90169349832837)) (node (lf 11745419427) (lf 139650057732222) (lf 11745419427) (lf 11745419427)) (node (lf 6375989319) (lf 8855464092651374805076) (lf 6375989319) (lf 6375989319)) (node (lf 16175194345) (lf 108863999754260) (lf 16175194345) (lf 16175194345))) (node (node (lf 1433759) (lf 1080976068271767563) (lf 1433759) (lf 1433759)) (node (lf 7449485359) (lf 102266796671030) (lf 7449485359) (lf 7449485359)) (node (lf 12618104422856248672326) (lf 972854494452875272) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17114783967) (lf 999900282681540634) (lf 17114783967) (lf 17114783967))) (node (node (lf 13745439023113) (lf 1053936881006100504) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925142) (lf 1053967669210726500) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245099679) (lf 972870987127537672) (lf 122610245099679) (lf 122610245099679)) (node (lf 3277089) (lf 127555698212902) (lf 3277089) (lf 3277089))) (node (node (lf 14966579351) (lf 139649520730238) (lf 14966579351) (lf 14966579351)) (node (lf 1630279) (lf 1026937275756085332) (lf 1630279) (lf 1630279)) (node (lf 8781695141208057757862) (lf 127552744226828) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375457) (lf 891817184522174526) (lf 3375457) (lf 3375457)))) (node (node (node (lf 684626317392527492) (lf 12081004555) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12416508041) (lf 125356809224292) (lf 12416508041) (lf 12416508041)) (node (lf 7583965263) (lf 9150566962934502342742) (lf 7583965263) (lf 7583965263)) (node (lf 2023603) (lf 1071965570347876372) (lf 2023603) (lf 2023603))) (node (node (lf 10805715085) (lf 1035945571099918422) (lf 10805715085) (lf 10805715085)) (node (lf 16040583343) (lf 12483723360) (lf 16040583343) (lf 16040583343)) (node (lf 9076798002144061571270) (lf 6124994647185017716744) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227907) (lf 828759099197227040) (lf 3227907) (lf 3227907))) (node (node (lf 972865490711134344) (lf 1144013271600185368) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 105015911276699) (lf 963872587053187126) (lf 105015911276699) (lf 105015911276699)) (node (lf 1859683) (lf 127555697967112) (lf 1859683) (lf 1859683)) (node (lf 3211569) (lf 118758664863786) (lf 3211569) (lf 3211569))) (node (node (lf 1335331) (lf 963870386285101110) (lf 1335331) (lf 1335331)) (node (lf 5436383241) (lf 139650460008544) (lf 5436383241) (lf 5436383241)) (node (lf 1630363545429098570) (lf 7010528436916257636364) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3441003) (lf 999917877283504190) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 1071975471858434118) (lf 77978150488493595035746308)) (node (lf 1315106069256880132) (lf 117658213941334) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8634004080183119200394) (lf 8855401037858544992332) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826438324327) (lf 8191264172823892541452) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 95118293049477) (lf 128654940913675) (lf 95118293049477) (lf 95118293049477)) (node (lf 1342097980609806346) (lf 1144030865128407124) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 5704933443) (lf 1035953265466703968) (lf 5704933443) (lf 5704933443)) (node (lf 17114783975) (lf 936849887629803542) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013756563) (lf 1053967664244621323) (lf 12013756563) (lf 12013756563)) (node (lf 12282388643) (lf 1026937275353432148) (lf 12282388643) (lf 12282388643)) (node (lf 1558297154224275482) (lf 7305631303900850290696) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293453) (lf 972886381901168672) (lf 3293453) (lf 3293453))) (node (node (lf 8043618172539944263818) (lf 963853889584152600) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1144019321196298398) (lf 8486466144289054965814) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 195719848296484) (lf 1044943974328483848) (lf 195719848296484) (lf 195719848296484)) (node (lf 3195211) (lf 118760007991358) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1409359877) (lf 112159246352395) (lf 1409359877) (lf 1409359877)) (node (lf 125906229502117) (lf 100067639132214) (lf 125906229502117) (lf 125906229502117)) (node (lf 114362968260748) (lf 8043744303011894837332) (lf 114362968260748) (lf 114362968260748)) (node (lf 9372026984762366017742) (lf 127554086502420) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 81605370723245044590002182) (lf 112162668904459) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292645) (lf 126455380754528) (lf 97318390292645) (lf 97318390292645)) (node (lf 186922681647172) (lf 9150666050922397696102) (lf 186922681647172) (lf 186922681647172)) (node (lf 16712016089) (lf 8191291199919214952470) (lf 16712016089) (lf 16712016089))) (node (node (lf 118207768879251) (lf 1035913686403563544) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107957927) (lf 1035947773143072858) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825498701915) (lf 7305658325498614562824) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293463) (lf 972891879727824932) (lf 3293463) (lf 3293463))) (node (node (lf 6375596059) (lf 100067102130230) (lf 6375596059) (lf 6375596059)) (node (lf 14161633475) (lf 9150666024534118629430) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777063) (lf 738667307118788620) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359063) (lf 1071965575314260038) (lf 3359063) (lf 3359063)))) (node (node (node (lf 319495) (lf 1080947482513244184) (lf 319495) (lf 319495)) (node (lf 15503581351) (lf 963870387358842934) (lf 15503581351) (lf 15503581351)) (node (lf 14027448519) (lf 8855473099850629562452) (lf 14027448519) (lf 14027448519)) (node (lf 132507191877809) (lf 15570763796) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1187857) (lf 116557293027412) (lf 1187857) (lf 1187857)) (node (lf 4228243495) (lf 981884786405228598) (lf 4228243495) (lf 4228243495)) (node (lf 122610110882003) (lf 675614712372822024) (lf 122610110882003) (lf 122610110882003)) (node (lf 17114587327) (lf 7674755346455666966554) (lf 17114587327) (lf 17114587327))) (node (node (lf 1261021641035644936) (lf 819754098428919832) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12416639157) (lf 1053968768722354278) (lf 12416639157) (lf 12416639157)) (node (lf 140202699579551) (lf 7305703361494888349704) (lf 140202699579551) (lf 140202699579551)) (node (lf 3309861) (lf 936839987327434790) (lf 3309861) (lf 3309861))) (node (node (lf 6509830175) (lf 116560313417812) (lf 6509830175) (lf 6509830175)) (node (lf 98531217821735768159698950) (lf 117660227207254) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132506789404901) (lf 693631312992616460) (lf 132506789404901) (lf 132506789404901)) (node (lf 3490145) (lf 999903577189679166) (lf 3490145) (lf 3490145)))) (node (node (node (lf 352267) (lf 126455380754443) (lf 352267) (lf 352267)) (node (lf 11879620745) (lf 136351925502072) (lf 11879620745) (lf 11879620745)) (node (lf 62128917192781) (lf 8634103164865969160278) (lf 62128917192781) (lf 62128917192781)) (node (lf 135255098540210) (lf 15571025940) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 11879456905) (lf 1144031962157006934) (lf 11879456905) (lf 11879456905)) (node (lf 11879702701) (lf 131953879056496) (lf 11879702701) (lf 11879702701)) (node (lf 9076798002144061472918) (lf 7674521149379438624776) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326211) (lf 855785095008075808) (lf 3326211) (lf 3326211))) (node (node (lf 972878685320454280) (lf 954865385785163800) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 104466155454618) (lf 1035930181091246134) (lf 104466155454618) (lf 104466155454618)) (node (lf 7181492323) (lf 7453340364479616499720) (lf 7181492323) (lf 7181492323)) (node (lf 3359031) (lf 127557845729322) (lf 3359031) (lf 3359031))) (node (node (lf 6644080675) (lf 1053942378832674870) (lf 6644080675) (lf 6644080675)) (node (lf 1663051) (lf 1117018064396681316) (lf 1663051) (lf 1663051)) (node (lf 13355938164155175485482) (lf 8191120057635816423436) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3285391) (lf 1071984267414585406) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597573) (lf 3539321) (lf 1044949476315889738) (lf 1597573)) (node (lf 12148056227) (lf 1144031963566293078) (lf 12148056227) (lf 12148056227)) (node (lf 1679437) (lf 1053954470105055308) (lf 1679437) (lf 1679437)) (node (lf 110621361578709332299202606) (lf 8781650055176219508748) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 6346382602072256233604) (lf 136351522578552) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 129204361732267) (lf 1053959972092461142) (lf 129204361732267) (lf 129204361732267)) (node (lf 14430150867) (lf 1144040757645852768) (lf 14430150867) (lf 14430150867)) (node (lf 16577781943) (lf 1071957876451164182) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182981044251920580612) (lf 1080990363466727526) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 6863008549520194945170) (lf 1117009267901005908) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122610245066955) (lf 1044923083607244808) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244303) (lf 8191291205416773091360) (lf 3244303) (lf 3244303))) (node (node (lf 87971467575436) (lf 9371927857734559154200) (lf 87971467575436) (lf 87971467575436)) (node (lf 516145) (lf 9371909859828724056118) (lf 516145) (lf 516145)) (node (lf 15369781412) (lf 972891877848776712) (lf 15369781412) (lf 15369781412)) (node (lf 3342667) (lf 108863999754308) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483134469) (lf 131950455947275) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 117659825176662) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 8855401042256591503444) (lf 1695823) (lf 1695823)) (node (lf 9372026984762097385646) (lf 101166210138132) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1433745) (lf 126456320278539) (lf 1433745) (lf 1433745)) (node (lf 96768634470564) (lf 1035953270164340836) (lf 96768634470564) (lf 96768634470564)) (node (lf 14497259730) (lf 9372063010803357253738) (lf 14497259730) (lf 14497259730)) (node (lf 1121531562716496056) (lf 828753601236353050) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 118209782210711) (lf 98967590469656) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107859607) (lf 1144034164200161370) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825498701903) (lf 8191102041038283653128) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195163) (lf 972874287675736102) (lf 3195163) (lf 3195163))) (node (node (lf 10805829787) (lf 117659288174678) (lf 10805829787) (lf 10805829787)) (node (lf 6778560579) (lf 112162669068364) (lf 6778560579) (lf 6778560579)) (node (lf 131407143526567) (lf 101164465160204) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391835) (lf 999913478834339920) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1368199) (lf 12080873607) (lf 1368199) (lf 1368199)) (node (lf 8486322024707295297670) (lf 1053942379906416694) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966972619) (lf 9150639019429028773972) (lf 14966972619) (lf 14966972619)) (node (lf 1085498367650955440) (lf 108856349327380) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5435957261) (lf 1080980467862077524) (lf 5435957261) (lf 5435957261)) (node (lf 11879702695) (lf 1053942380443287606) (lf 11879702695) (lf 11879702695)) (node (lf 135804653084887) (lf 101164196724744) (lf 135804653084887) (lf 135804653084887)) (node (lf 140203773386943) (lf 999917874867585050) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 101715631349911) (lf 963869286505037848) (lf 101715631349911) (lf 101715631349911)) (node (lf 16711622839) (lf 1080992565509881962) (lf 16711622839) (lf 16711622839)) (node (lf 1144036915530023070) (lf 1044931879700398088) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3260711) (lf 1044943976341749798) (lf 3260711) (lf 3260711))) (node (node (lf 10625756950164884619280) (lf 125356406440036) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 963883583311200390) (lf 1117010367815286870) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175145191) (lf 8781343810401557757964) (lf 16175145191) (lf 16175145191)) (node (lf 3424613) (lf 972886383914434622) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1400971) (lf 112162266251275) (lf 1400971) (lf 1400971)) (node (lf 15637717129) (lf 112161729544268) (lf 15637717129) (lf 15637717129)) (node (lf 101553901350691461298487312) (lf 9150666042126304673878) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8121147479) (lf 7305631311597431685142) (lf 8121147479) (lf 8121147479))) (node (node (lf 14027202705) (lf 1053962166686400523) (lf 14027202705) (lf 14027202705)) (node (lf 16174686381) (lf 963882482523619404) (lf 16174686381) (lf 16174686381)) (node (lf 136903762043033) (lf 828747002958528520) (lf 136903762043033) (lf 136903762043033)) (node (lf 3514795) (lf 118759605141536) (lf 3514795) (lf 3514795))) (node (node (lf 10404368998033136959498) (lf 1053944577587494936) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1564735) (lf 1144016572148334646) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 8781505937789120135176) (lf 15369789603) (lf 15369789603)) (node (lf 3350935) (lf 118759605272624) (lf 3350935) (lf 3350935))) (node (node (lf 11208532131) (lf 117660227698774) (lf 11208532131) (lf 11208532131)) (node (lf 99740291233317385788735498) (lf 1144040761672581222) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 129207851638955) (lf 891813890684928012) (lf 129207851638955) (lf 129207851638955)) (node (lf 3408241) (lf 118761215098948) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 286725) (lf 3359091) (lf 130857453862980) (lf 286725)) (node (lf 12013854883) (lf 139650460254334) (lf 12013854883) (lf 12013854883)) (node (lf 129206375243971) (lf 8634031101774372962380) (lf 129206375243971) (lf 129206375243971)) (node (lf 1071985919098699946) (lf 1071957875780075532) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 9887797105876965343236) (lf 119858848161882) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 828759099600830600) (lf 981901278542774356) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1080978823360118928) (lf 1080983764853325914) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 7986798679) (lf 828753600967917590) (lf 7986798679) (lf 7986798679))) (node (node (lf 3422724115) (lf 125351037239307) (lf 3422724115) (lf 3422724115)) (node (lf 3691405331) (lf 1053954475071193164) (lf 3691405331) (lf 3691405331)) (node (lf 1117012018962530456) (lf 972862191034384392) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3227913) (lf 972881983854592032) (lf 3227913) (lf 3227913))) (node (node (lf 120407060603027) (lf 8855355973274968883224) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911309471) (lf 8412670160794827784246) (lf 105015911309471) (lf 105015911309471)) (node (lf 15772442787) (lf 999873890375729160) (lf 15772442787) (lf 15772442787)) (node (lf 3260743) (lf 127555160539184) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335435) (lf 3383707) (lf 1044957173300052048) (lf 1335435)) (node (lf 12148121765) (lf 139648446742624) (lf 12148121765) (lf 12148121765)) (node (lf 1495239061920104516) (lf 8634103159368411021388) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132507192090799) (lf 999881586956746772) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 647185) (lf 100064618610742) (lf 647185) (lf 647185)) (node (lf 129205167055019) (lf 1026940573351444570) (lf 129205167055019) (lf 129205167055019)) (node (lf 14430134467) (lf 8634112179761805312100) (lf 14430134467) (lf 14430134467)) (node (lf 25233924214) (lf 127553415708694) (lf 25233924214) (lf 25233924214))) (node (node (lf 47832447000599) (lf 1144046255204073483) (lf 47832447000599) (lf 47832447000599)) (node (lf 12349513892) (lf 1035945574119817302) (lf 12349513892) (lf 12349513892)) (node (lf 122060489244826) (lf 7674584199774221926408) (lf 122060489244826) (lf 122060489244826)) (node (lf 3195157) (lf 972874287541518372) (lf 3195157) (lf 3195157))) (node (node (lf 1302559) (lf 8855464059666025971736) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 8855464076158700388406) (lf 1597507) (lf 1597507)) (node (lf 13208400242012121219110) (lf 127557845450760) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3178833) (lf 15570763844) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9463472261) (lf 954846692946640920) (lf 9463472261) (lf 9463472261)) (node (lf 10847144912192639614982) (lf 128654941454442) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5302214727) (lf 1053958868151566420) (lf 5302214727) (lf 5302214727)) (node (lf 202317723713584) (lf 936845484885409812) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1302663) (lf 981896874993221643) (lf 1302663) (lf 1302663)) (node (lf 3288719403) (lf 1144042959756312682) (lf 3288719403) (lf 3288719403)) (node (lf 47834326425623) (lf 828739306377019400) (lf 47834326425623) (lf 47834326425623)) (node (lf 1720444884563509310) (lf 891813891624452122) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 7896026205551422750854) (lf 981879286968041496) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135801968320663) (lf 136351522422880) (lf 135801968320663) (lf 135801968320663)) (node (lf 105785658223678075989245982) (lf 7305676339897124077576) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3178785) (lf 936849888703545382) (lf 3178785) (lf 3178785))) (node (node (lf 12819095707) (lf 128654404452458) (lf 12819095707) (lf 12819095707)) (node (lf 6778691653) (lf 1144026468021420108) (lf 6778691653) (lf 6778691653)) (node (lf 135805189808295) (lf 936825693675880460) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277151) (lf 127558248497246) (lf 3277151) (lf 3277151)))) (node (node (node (lf 9731907717) (lf 128653330300939) (lf 9731907717) (lf 9731907717)) (node (lf 12416589991) (lf 117660227829846) (lf 12416589991) (lf 12416589991)) (node (lf 8781650092566125297862) (lf 8412697199984778100822) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1666396739890462770) (lf 118760543928340) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5436088337) (lf 117654187327499) (lf 5436088337) (lf 5436088337)) (node (lf 16040452267) (lf 116560716267604) (lf 16040452267) (lf 16040452267)) (node (lf 122609976533143) (lf 999873890375335944) (lf 122609976533143) (lf 122609976533143)) (node (lf 17047683312) (lf 828753601639006240) (lf 17047683312) (lf 17047683312))) (node (node (lf 119307817394313) (lf 1053941279052611608) (lf 119307817394313) (lf 119307817394313)) (node (lf 16711622809) (lf 1144050656874578040) (lf 16711622809) (lf 16711622809)) (node (lf 193520556818464) (lf 936849886690279432) (lf 193520556818464) (lf 193520556818464)) (node (lf 3244331) (lf 118759605223466) (lf 3244331) (lf 3244331))) (node (node (lf 88521290514576) (lf 139650057601150) (lf 88521290514576) (lf 88521290514576)) (node (lf 5436399685) (lf 126456320278624) (lf 5436399685) (lf 5436399685)) (node (lf 1117024664621465828) (lf 7453232280287582666764) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3457383) (lf 8191291221909447508030) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 286739) (lf 3252619) (lf 8781587036667273412678) (lf 286739)) (node (lf 8338730055520019054755) (lf 1035944472997576788) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129207314800843) (lf 963882476886474828) (lf 129207314800843) (lf 129207314800843)) (node (lf 69826572574823) (lf 8191246158425383026700) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 95118293082253) (lf 125356406300772) (lf 95118293082253) (lf 95118293082253)) (node (lf 1044936280432230536) (lf 1053958872580833364) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1728595) (lf 8855491117547673960538) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 855785094336987158) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403111059) (lf 136348502524000) (lf 10403111059) (lf 10403111059)) (node (lf 12148170915) (lf 963886880570130516) (lf 12148170915) (lf 12148170915)) (node (lf 52232909905995) (lf 828750301493461000) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195149) (lf 127554086797344) (lf 3195149) (lf 3195149))) (node (node (lf 120409073868947) (lf 8855392002071987912728) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200551833775) (lf 9371900852629469298742) (lf 140200551833775) (lf 140200551833775)) (node (lf 195719848542244) (lf 7674737322161552801800) (lf 195719848542244) (lf 195719848542244)) (node (lf 3457353) (lf 127557845778480) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1597603) (lf 3506559) (lf 1597603) (lf 1597603)) (node (lf 15369412773) (lf 1144039660147687524) (lf 15369412773) (lf 15369412773)) (node (lf 1495239061920055308) (lf 9150666036628746534988) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 131407411994799) (lf 891800691847462932) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 385055) (lf 1053942375476805643) (lf 385055) (lf 385055)) (node (lf 8633913991695816810634) (lf 1117012565899018330) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8043744303020015894674) (lf 9371999957110039068772) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130777) (lf 8191246163922941165590) (lf 16712130777) (lf 16712130777))) (node (node (lf 84023517546408279848181766) (lf 102265051611160) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11437512784544503578662) (lf 1144031965176905814) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1826911) (lf 828753600028393480) (lf 1826911) (lf 1826911)) (node (lf 3211543) (lf 118759605174308) (lf 3211543) (lf 3211543))) (node (node (lf 6375612447) (lf 9150666008041444212760) (lf 6375612447) (lf 6375612447)) (node (lf 13624729795) (lf 9371981917422762115126) (lf 13624729795) (lf 13624729795)) (node (lf 128108608643239) (lf 675616911396077580) (lf 128108608643239) (lf 128108608643239)) (node (lf 3424597) (lf 118760544862278) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1105927) (lf 1026904286984699928) (lf 1105927) (lf 1105927)) (node (lf 12282290339) (lf 102266796605494) (lf 12282290339) (lf 12282290339)) (node (lf 7449731143) (lf 9150611997831264501844) (lf 7449731143) (lf 7449731143)) (node (lf 132507192074449) (lf 114361557975060) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1695903) (lf 1144026463994478603) (lf 1695903) (lf 1695903)) (node (lf 3154468903) (lf 918834391621926966) (lf 3154468903) (lf 3154468903)) (node (lf 12618104422856248672278) (lf 8190984947447971807240) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17114783935) (lf 7674701303260138422298) (lf 17114783935) (lf 17114783935))) (node (node (lf 18143619768329) (lf 1080958478770372632) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076626847213796245654) (lf 1080989266974998628) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 140202699612367) (lf 828759097586614280) (lf 140202699612367) (lf 140202699612367)) (node (lf 3178789) (lf 1071957877524906022) (lf 3178789) (lf 3178789))) (node (node (lf 14966841503) (lf 100067639001142) (lf 14966841503) (lf 14966841503)) (node (lf 5839118407) (lf 1053958873520357460) (lf 5839118407) (lf 5839118407)) (node (lf 9076843046387410583718) (lf 1071933684510261260) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3408225) (lf 909831583300091966) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1138699) (lf 12483657735) (lf 1138699) (lf 1138699)) (node (lf 15637880999) (lf 126456320852070) (lf 15637880999) (lf 15637880999)) (node (lf 62128917192783) (lf 1035945568885276758) (lf 62128917192783) (lf 62128917192783)) (node (lf 1859795) (lf 118761215098900) (lf 1859795) (lf 1859795))) (node (node (lf 11879456909) (lf 1053959967663112203) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 125356809289828) (lf 1450033) (lf 1450033)) (node (lf 8191327264458147414166) (lf 828744803935240200) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3260675) (lf 7010555469509138186272) (lf 3260675) (lf 3260675))) (node (node (lf 972878685320454294) (lf 837769596450029592) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 105015911211163) (lf 981886985562701878) (lf 105015911211163) (lf 105015911211163)) (node (lf 6913040483) (lf 1071957875511640072) (lf 6913040483) (lf 6913040483)) (node (lf 3244337) (lf 972886382572257322) (lf 3244337) (lf 3244337))) (node (node (lf 2617548835) (lf 100066027896886) (lf 2617548835) (lf 2617548835)) (node (lf 180325276237892) (lf 1035953271103864932) (lf 180325276237892) (lf 180325276237892)) (node (lf 1630363545429098538) (lf 7305676342096147333132) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3457387) (lf 127557845893182) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 1044957172628963398) (lf 1138821)) (node (lf 1315106069256880132) (lf 1026938373254447190) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8634058124478226456714) (lf 981896875395989580) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 61030076833839) (lf 1044946173620207628) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 112710479093893) (lf 131953476034672) (lf 112710479093893) (lf 112710479093893)) (node (lf 10994736874783047434250) (lf 981902378054402134) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5704933395) (lf 1053967664244621408) (lf 5704933395) (lf 5704933395)) (node (lf 17114783959) (lf 118759605059606) (lf 17114783959) (lf 17114783959))) (node (node (lf 14161240211) (lf 1080989262411497483) (lf 14161240211) (lf 14161240211)) (node (lf 12282388627) (lf 1035944474608189524) (lf 12282388627) (lf 12282388627)) (node (lf 1558297154224209946) (lf 7453205256490795139080) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326221) (lf 8191246169420499304480) (lf 3326221) (lf 3326221))) (node (node (lf 8043618171440365453450) (lf 8855401009271242670104) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1144019321196232862) (lf 8634040096878999814198) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15571132642) (lf 8781541966586139164680) (lf 15571132642) (lf 15571132642)) (node (lf 3244363) (lf 999903583229689918) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483101701) (lf 117656804573195) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565637) (lf 12483723436) (lf 125905692565637) (lf 125905692565637)) (node (lf 114362968260748) (lf 8412679184486756958292) (lf 114362968260748) (lf 114362968260748)) (node (lf 9372026984762366017710) (lf 101166075904020) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1187979) (lf 117660227125259) (lf 1187979) (lf 1187979)) (node (lf 97318390292621) (lf 128654404042848) (lf 97318390292621) (lf 97318390292621)) (node (lf 186922681647124) (lf 9372026979807314968678) (lf 186922681647124) (lf 186922681647124)) (node (lf 16712016057) (lf 999917874599149590) (lf 16712016057) (lf 16712016057))) (node (node (lf 100615985504407) (lf 1053928084913078296) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107957911) (lf 1053962171652587610) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332690034719) (lf 7453232278088559411208) (lf 53332690034719) (lf 53332690034719)) (node (lf 3326231) (lf 127557845680164) (lf 3326231) (lf 3326231))) (node (node (lf 4228112407) (lf 12483657884) (lf 4228112407) (lf 4228112407)) (node (lf 15235375299) (lf 9372062982216054931510) (lf 15235375299) (lf 15235375299)) (node (lf 135805324288199) (lf 747674506507747340) (lf 135805324288199) (lf 135805324288199)) (node (lf 3424599) (lf 936859785516154954) (lf 3424599) (lf 3424599)))) (node (node (node (lf 581639) (lf 1116976279532273688) (lf 581639) (lf 581639)) (node (lf 15503646887) (lf 981884785868357686) (lf 15503646887) (lf 15503646887)) (node (lf 14966989007) (lf 9150621005030519259220) (lf 14966989007) (lf 14966989007)) (node (lf 16175145169) (lf 130854232637460) (lf 16175145169) (lf 16175145169))) (node (node (lf 1140957193) (lf 1026937269984591883) (lf 1140957193) (lf 1140957193)) (node (lf 7449468967) (lf 100067638509622) (lf 7449468967) (lf 7449468967)) (node (lf 119311441748167) (lf 720650709317615624) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204310388959) (lf 972891879056736282) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1261025489527685128) (lf 102266662223896) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 101717107974297) (lf 1080990366486626406) (lf 101717107974297) (lf 101717107974297)) (node (lf 1144036915530088654) (lf 7453277314084833198088) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3162407) (lf 118758396428326) (lf 3162407) (lf 3162407))) (node (node (lf 53328528744465) (lf 117659825045590) (lf 53328528744465) (lf 53328528744465)) (node (lf 118211393151171) (lf 1026938375267713110) (lf 118211393151171) (lf 118211393151171)) (node (lf 136904835916005) (lf 7305604284502109274124) (lf 136904835916005) (lf 136904835916005)) (node (lf 3514795) (lf 127556100063294) (lf 3514795) (lf 3514795)))) (node (node (node (lf 614411) (lf 128654404042763) (lf 614411) (lf 614411)) (node (lf 15637815461) (lf 139650460385406) (lf 15637815461) (lf 15637815461)) (node (lf 7584096337) (lf 8634112172065223917654) (lf 7584096337) (lf 7584096337)) (node (lf 2023543) (lf 828747003898052630) (lf 2023543) (lf 2023543))) (node (node (lf 14026940553) (lf 1144031961552699403) (lf 14026940553) (lf 14026940553)) (node (lf 132503030849709) (lf 136351925567608) (lf 132503030849709) (lf 132503030849709)) (node (lf 9076798001593970114710) (lf 972859992011096072) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3350935) (lf 101165807730720) (lf 3350935) (lf 3350935))) (node (node (lf 1269787) (lf 963872585039921176) (lf 1269787) (lf 1269787)) (node (lf 104466155389082) (lf 1053944579600760886) (lf 104466155389082) (lf 104466155389082)) (node (lf 15504023779) (lf 7674701293364533772296) (lf 15504023779) (lf 15504023779)) (node (lf 3424567) (lf 101166881472560) (lf 3424567) (lf 3424567))) (node (node (lf 2886000675) (lf 1080963976596946998) (lf 2886000675) (lf 2886000675)) (node (lf 58829979623499) (lf 1144039662160953444) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411962059) (lf 8781415867995595816972) (lf 131407411962059) (lf 131407411962059)) (node (lf 3309935) (lf 118760543928388) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 127557845991498) (lf 1204359)) (node (lf 15369281699) (lf 1035947771532460122) (lf 15369281699) (lf 15369281699)) (node (lf 44535388921925) (lf 1080976068271931468) (lf 44535388921925) (lf 44535388921925)) (node (lf 110621361574202983892762670) (lf 101165136265236) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 7526974222789667537028) (lf 139650057355275) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 102815948431523) (lf 1080981569856733270) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698586323) (lf 1080992560946430048) (lf 14698586323) (lf 14698586323)) (node (lf 16577650871) (lf 7674701301061115166742) (lf 16577650871) (lf 16577650871))) (node (node (lf 1243039678052057092) (lf 1144040758250029158) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 101716973740197) (lf 1144030865665278036) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610245066907) (lf 6493992579054663139336) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260687) (lf 1044949473497317408) (lf 3260687) (lf 3260687))) (node (node (lf 10738704538) (lf 1080947480969609240) (lf 10738704538) (lf 10738704538)) (node (lf 516129) (lf 1035927976699232310) (lf 516129) (lf 516129)) (node (lf 15571132580) (lf 8191291192222633558024) (lf 15571132580) (lf 15571132580)) (node (lf 3375437) (lf 111063023042628) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4630618117) (lf 98966248153112) (lf 4630618117) (lf 4630618117)) (node (lf 30239724199971) (lf 119858848432218) (lf 30239724199971) (lf 30239724199971)) (node (lf 5436465227) (lf 9150548947436481200212) (lf 5436465227) (lf 5436465227)) (node (lf 9372022478413690945710) (lf 891803990382395412) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1695889) (lf 128655343566859) (lf 1695889) (lf 1695889)) (node (lf 96768634470540) (lf 1080989266438127716) (lf 96768634470540) (lf 96768634470540)) (node (lf 1745106) (lf 9372063014101892137072) (lf 1745106) (lf 1745106)) (node (lf 2089087) (lf 7674611231267590848538) (lf 2089087) (lf 2089087))) (node (node (lf 6715326495144419672198) (lf 102266125352984) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015642841239) (lf 125356405981280) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825498701855) (lf 1044926382142177288) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244315) (lf 855785095410728998) (lf 3244315) (lf 3244315))) (node (node (lf 10805829783) (lf 119858311430234) (lf 10805829783) (lf 10805829783)) (node (lf 55530505150531) (lf 1026932877709574220) (lf 55530505150531) (lf 55530505150531)) (node (lf 127008828350631) (lf 855760899175251980) (lf 127008828350631) (lf 127008828350631)) (node (lf 3440987) (lf 127557308973136) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1630343) (lf 12080873483) (lf 1630343) (lf 1630343)) (node (lf 11879637157) (lf 1116992774689718326) (lf 11879637157) (lf 11879637157)) (node (lf 16040714443) (lf 9371999948313946046548) (lf 16040714443) (lf 16040714443)) (node (lf 974947) (lf 114354578554900) (lf 974947) (lf 974947))) (node (node (lf 2214731785) (lf 1080980466318344203) (lf 2214731785) (lf 2214731785)) (node (lf 12819243183) (lf 1080963978207559734) (lf 12819243183) (lf 12819243183)) (node (lf 122610110881943) (lf 74771354255368) (lf 122610110881943) (lf 122610110881943)) (node (lf 1148553160883421374) (lf 127557845598234) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 119307817394327) (lf 981883685014552600) (lf 119307817394327) (lf 119307817394327)) (node (lf 136901614297241) (lf 1117021362528911466) (lf 136901614297241) (lf 136901614297241)) (node (lf 1144036915261587614) (lf 855785093397463048) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3309863) (lf 972891879862042662) (lf 3309863) (lf 3309863))) (node (node (lf 88521357631641) (lf 126455918067814) (lf 88521357631641) (lf 88521357631641)) (node (lf 1035941177349128326) (lf 1144031965579558998) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16712016103) (lf 7305631306099873546252) (lf 16712016103) (lf 16712016103)) (node (lf 3457381) (lf 1044943977952362558) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1663115) (lf 116560312827915) (lf 1663115) (lf 1663115)) (node (lf 12416589961) (lf 1080976072298594380) (lf 12416589961) (lf 12416589961)) (node (lf 132505178595533) (lf 9372026971011221946454) (lf 132505178595533) (lf 132505178595533)) (node (lf 8121147447) (lf 972865490508840982) (lf 8121147447) (lf 8121147447))) (node (node (lf 7674638256168252833928) (lf 1080983766396960858) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132503030833297) (lf 981896881033134156) (lf 132503030833297) (lf 132503030833297)) (node (lf 136903762026649) (lf 693629113969360904) (lf 136903762026649) (lf 136903762026649)) (node (lf 3547567) (lf 999900283084193824) (lf 3547567) (lf 3547567))) (node (node (lf 87421711769747) (lf 1116994972370796568) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228309039) (lf 8412634131997808754742) (lf 4228309039) (lf 4228309039)) (node (lf 15772475619) (lf 891787497708224520) (lf 15772475619) (lf 15772475619)) (node (lf 3522881) (lf 127555698294832) (lf 3522881) (lf 3522881))) (node (node (lf 11476967587) (lf 12483526752) (lf 11476967587) (lf 11476967587)) (node (lf 113813212455107) (lf 1117021362931564650) (lf 113813212455107) (lf 113813212455107)) (node (lf 130857656139978) (lf 909828289194442764) (lf 130857656139978) (lf 130857656139978)) (node (lf 3441009) (lf 127557308121156) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 155659) (lf 3391859) (lf 1044946177512521798) (lf 155659)) (node (lf 15235080355) (lf 1053954473460580428) (lf 15235080355) (lf 15235080355)) (node (lf 129207314784459) (lf 8855392030659290234956) (lf 129207314784459) (lf 129207314784459)) (node (lf 1957999) (lf 855760899578249228) (lf 1957999) (lf 1957999))) (node (node (lf 1207006482449645572) (lf 12080734304) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1044936280432230564) (lf 116559776055380) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1080978823360118928) (lf 1117012562409160794) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 7986798647) (lf 972868789043773462) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812127763) (lf 126452897726560) (lf 1812127763) (lf 1812127763)) (node (lf 1378131176212152338) (lf 1080976072835465292) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 136354006220952) (lf 1044919785072312328) (lf 136354006220952) (lf 136354006220952)) (node (lf 3260681) (lf 891800691847757856) (lf 3260681) (lf 3260681))) (node (node (lf 120409073885339) (lf 8412670144302153367576) (lf 120409073885339) (lf 120409073885339)) (node (lf 140200551866551) (lf 8486457137089800208438) (lf 140200551866551) (lf 140200551866551)) (node (lf 8634112179769926238370) (lf 127552476184584) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3293511) (lf 7674737344151785357360) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597579) (lf 3408255) (lf 8781650092559614853200) (lf 1597579)) (node (lf 11611185285) (lf 1035953269090599012) (lf 11611185285) (lf 11611185285)) (node (lf 12248998395249496195084) (lf 8855464088253328293964) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 132507192058031) (lf 127553415331860) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 253963) (lf 100062001020939) (lf 253963) (lf 253963)) (node (lf 129205167022243) (lf 1035947772606201946) (lf 129205167022243) (lf 129205167022243)) (node (lf 14430134419) (lf 8855473108646722584676) (lf 14430134419) (lf 14430134419)) (node (lf 25233924214) (lf 7453376400973216923670) (lf 25233924214) (lf 25233924214))) (node (node (lf 84022336846697872777953286) (lf 94568470216728) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1499191) (lf 1053959972629332054) (lf 1499191) (lf 1499191)) (node (lf 122060489179290) (lf 972867688592605192) (lf 122060489179290) (lf 122060489179290)) (node (lf 3227925) (lf 101166076166180) (lf 3227925) (lf 3227925))) (node (node (lf 2214846491) (lf 9150611964845915668504) (lf 2214846491) (lf 2214846491)) (node (lf 4765294659) (lf 9371972910223507357750) (lf 4765294659) (lf 4765294659)) (node (lf 13208400238163494748198) (lf 1071975467697684488) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3342673) (lf 130854232637508) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074084997) (lf 963853892201398296) (lf 11074084997) (lf 11074084997)) (node (lf 10847144912193109417990) (lf 131953476337776) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6375989323) (lf 8486529211176512684116) (lf 6375989323) (lf 6375989323)) (node (lf 1657386792661942320) (lf 104465953177620) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1433735) (lf 112156629106699) (lf 1433735) (lf 1433735)) (node (lf 3288719399) (lf 1144046258291196016) (lf 3288719399) (lf 3288719399)) (node (lf 52232641372183) (lf 630578719186059272) (lf 52232641372183) (lf 52232641372183)) (node (lf 1720444884026638398) (lf 936849887898239002) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1253401) (lf 1026915283241828376) (lf 1253401) (lf 1253401)) (node (lf 7010591510958326464662) (lf 139650057355360) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245099727) (lf 7453250292487068925960) (lf 122610245099727) (lf 122610245099727)) (node (lf 3211553) (lf 118759605190694) (lf 3211553) (lf 3211553))) (node (node (lf 14966579355) (lf 131952939335792) (lf 14966579355) (lf 14966579355)) (node (lf 55531042086981) (lf 963886880972783700) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266394310) (lf 118756651204620) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3318163) (lf 1071978769453793374) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10268778629) (lf 131951865233419) (lf 10268778629) (lf 10268778629)) (node (lf 11879637129) (lf 119859251085402) (lf 11879637129) (lf 11879637129)) (node (lf 1712209) (lf 8486484176279750525014) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 999907975236206612) (lf 2023651) (lf 2023651))) (node (node (lf 5436219409) (lf 1026938369496236043) (lf 5436219409) (lf 5436219409)) (node (lf 12819226791) (lf 117660227895382) (lf 12819226791) (lf 12819226791)) (node (lf 135804653068439) (lf 127552475791368) (lf 135804653068439) (lf 135804653068439)) (node (lf 3162371) (lf 7305658338692754096160) (lf 3162371) (lf 3162371))) (node (node (lf 119309428072601) (lf 1080962876816883736) (lf 119309428072601) (lf 119309428072601)) (node (lf 1116994424628740248) (lf 918836590779400246) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1585320401457250336) (lf 118759604944904) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3309867) (lf 127555698245674) (lf 3309867) (lf 3309867))) (node (node (lf 88521290481808) (lf 102266796474422) (lf 88521290481808) (lf 88521290481808)) (node (lf 4765294601) (lf 128655343566944) (lf 4765294601) (lf 4765294601)) (node (lf 1925227) (lf 8191102043237306908684) (lf 1925227) (lf 1925227)) (node (lf 3359083) (lf 1044949475510583358) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 548883) (lf 3375481) (lf 999917877820375110) (lf 548883)) (node (lf 1351717) (lf 1080980469271363668) (lf 1351717) (lf 1351717)) (node (lf 129207314768067) (lf 8412679180088710447180) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826572574799) (lf 1044943974596919308) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 112710479126669) (lf 126455917625355) (lf 112710479126669) (lf 112710479126669)) (node (lf 1044936280432214152) (lf 1080980470345105492) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 5839167571) (lf 9372026973210245202010) (lf 5839167571) (lf 5839167571)) (node (lf 16712130775) (lf 101165136642070) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013723795) (lf 139646433230859) (lf 12013723795) (lf 12013723795)) (node (lf 12148170899) (lf 981901279079645268) (lf 12148170899) (lf 12148170899)) (node (lf 52232909840411) (lf 7010483398720960593928) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244301) (lf 7453376406470775062560) (lf 3244301) (lf 3244301))) (node (node (lf 6862900449933387776138) (lf 9150539907251877609496) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 860289795624386718) (lf 963870382258569270) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1603336999258325028) (lf 972886380290555912) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3490121) (lf 104465953226814) (lf 3490121) (lf 3490121)))) (node (node (node (lf 7158066364012550996100) (lf 83571943604235) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369281669) (lf 1053968767111741542) (lf 15369281669) (lf 15369281669)) (node (lf 114912724082829) (lf 9372026965513663807564) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773485263) (lf 936836688792256532) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 647199) (lf 1080963975187660854) (lf 647199) (lf 647199)) (node (lf 8633913990596238000266) (lf 1144034163663290458) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1744981) (lf 9372026978707803340900) (lf 1744981) (lf 1744981)) (node (lf 16712130745) (lf 1044943975268007958) (lf 16712130745) (lf 16712130745))) (node (node (lf 84023517546408279781031942) (lf 954848893110747160) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437512784544503578646) (lf 119858847809626) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690034775) (lf 7010510420318724866056) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227927) (lf 1071957877390688292) (lf 3227927) (lf 3227927))) (node (node (lf 2080595991) (lf 9372026936926361485336) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 8855491097756464660534) (lf 14161600707) (lf 14161600707)) (node (lf 135805726957799) (lf 693631310173995020) (lf 135805726957799) (lf 135805726957799)) (node (lf 3473749) (lf 999907981276201030) (lf 3473749) (lf 3473749)))) (node (node (node (lf 73735) (lf 1026904287253135384) (lf 73735) (lf 73735)) (node (lf 15503515811) (lf 918834391085056054) (lf 15503515811) (lf 15503515811)) (node (lf 7449862223) (lf 9371972926716181774420) (lf 7449862223) (lf 7449862223)) (node (lf 132507192074417) (lf 14497021972) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1695919) (lf 963886874261880843) (lf 1695919) (lf 1695919)) (node (lf 4228243499) (lf 954863188640956470) (lf 4228243499) (lf 4228243499)) (node (lf 12618104419007622332438) (lf 1044912088490803208) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17114718431) (lf 1044939577489866778) (lf 17114718431) (lf 17114718431))) (node (node (lf 18143619751945) (lf 1116987275789402136) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653869361651826838) (lf 1117018063994028132) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140202699612319) (lf 7010555456314998652936) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195173) (lf 855775193229410342) (lf 3195173) (lf 3195173))) (node (node (lf 8191210140627843104918) (lf 12483723420) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 6912860231) (lf 1117009268303659092) (lf 6912860231) (lf 6912860231)) (node (lf 9076870068535266164902) (lf 7453160222693544607756) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440993) (lf 936853181466968126) (lf 3440993) (lf 3440993)))) (node (node (node (lf 106507) (lf 116559775956999) (lf 106507) (lf 106507)) (node (lf 15637733513) (lf 128655344107626) (lf 15637733513) (lf 15637733513)) (node (lf 6510223437) (lf 1080981565830070358) (lf 6510223437) (lf 6510223437)) (node (lf 1859763) (lf 999913472794427412) (lf 1859763) (lf 1859763))) (node (node (lf 14026940557) (lf 1080981567373705302) (lf 14026940557) (lf 14026940557)) (node (lf 7583703087) (lf 126456320917606) (lf 7583703087) (lf 7583703087)) (node (lf 9076798002144061571222) (lf 675614715459846152) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293443) (lf 7305703374689027883040) (lf 3293443) (lf 3293443))) (node (node (lf 972878684850667656) (lf 819738701508034584) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 102816351084699) (lf 102266795982902) (lf 102816351084699) (lf 102816351084699)) (node (lf 7181475939) (lf 855758700554993672) (lf 7181475939) (lf 7181475939)) (node (lf 3309873) (lf 8191264189316566958122) (lf 3309873) (lf 3309873))) (node (node (lf 2885984291) (lf 1026920781068402742) (lf 2885984291) (lf 2885984291)) (node (lf 180324605132808) (lf 1053967669613379684) (lf 180324605132808) (lf 180324605132808)) (node (lf 1630363545428901930) (lf 7453250294686092181516) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3506539) (lf 1071975471321563198) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1204357) (lf 3473785) (lf 8781650087062056714310) (lf 1204357)) (node (lf 160535408844804) (lf 1035945572509204566) (lf 160535408844804) (lf 160535408844804)) (node (lf 8634058123378647646346) (lf 8855419052257054507084) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 69826438324303) (lf 8781559983183671934988) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 112711552835717) (lf 131953475846155) (lf 112711552835717) (lf 112711552835717)) (node (lf 10994736874783047434250) (lf 1026938374328189014) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6107619411) (lf 1053968763756265568) (lf 6107619411) (lf 6107619411)) (node (lf 17114783927) (lf 999900282413105174) (lf 17114783927) (lf 17114783927))) (node (node (lf 945853788618670227) (lf 1144039658134208523) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12550824099) (lf 1053958873117704276) (lf 12550824099) (lf 12550824099)) (node (lf 1558295504352788506) (lf 7674566185375712411656) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162383) (lf 1044943975939096608) (lf 3162383) (lf 3162383))) (node (node (lf 8043618172539877081226) (lf 9371909843336049639448) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1144019320927797406) (lf 8855401025763917086774) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 127558718603428) (lf 972888579313844232) (lf 127558718603428) (lf 127558718603428)) (node (lf 3260747) (lf 127556101013566) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4630585349) (lf 9060483083) (lf 4630585349) (lf 4630585349)) (node (lf 125906229436549) (lf 112162267037772) (lf 125906229436549) (lf 125906229436549)) (node (lf 13758972044) (lf 8486466160781729382484) (lf 13758972044) (lf 13758972044)) (node (lf 8855513644349823500462) (lf 891802890870751252) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1187975) (lf 119859250413579) (lf 1187975) (lf 1187975)) (node (lf 95119232770189) (lf 131952938975328) (lf 95119232770189) (lf 95119232770189)) (node (lf 186922681532436) (lf 9372063008604333998182) (lf 186922681532436) (lf 186922681532436)) (node (lf 16711884985) (lf 127557845565462) (lf 16711884985) (lf 16711884985))) (node (node (lf 118209782161559) (lf 1080949682677350424) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015777091751) (lf 1080983769416859738) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690001999) (lf 7674593206973476683784) (lf 53332690001999) (lf 53332690001999)) (node (lf 3490073) (lf 828755801064947750) (lf 3490073) (lf 3490073))) (node (node (lf 6375596055) (lf 112161730035788) (lf 6375596055) (lf 6375596055)) (node (lf 1017928978064261315) (lf 954875283671515212) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 128108608413863) (lf 765688905285664780) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490135) (lf 118760813297738) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1122439) (lf 1143997877296545816) (lf 1122439) (lf 1122439)) (node (lf 127005875298467) (lf 100067101638710) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040730831) (lf 9371981933915436531796) (lf 16040730831) (lf 16040730831)) (node (lf 132506789224625) (lf 891817184522125332) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2214731789) (lf 1035944471856726100) (lf 2214731789) (lf 2214731789)) (node (lf 7449600047) (lf 1026920782679015478) (lf 7449600047) (lf 7449600047)) (node (lf 119311441748119) (lf 747672307484491784) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204310388927) (lf 8191291202118238208026) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1261025489527668744) (lf 918833290231250968) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 136901614297269) (lf 1117019163505655910) (lf 136901614297269) (lf 136901614297269)) (node (lf 1004422578034032798) (lf 7674638242969750470664) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3211559) (lf 127554489450534) (lf 3211559) (lf 3211559))) (node (node (lf 6509830169) (lf 119858848301146) (lf 6509830169) (lf 6509830169)) (node (lf 127007486173379) (lf 1053959973031985238) (lf 127007486173379) (lf 127007486173379)) (node (lf 15638257893) (lf 7453178237092054122508) (lf 15638257893) (lf 15638257893)) (node (lf 3375461) (lf 1071961172301348926) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1155211) (lf 100067638861878) (lf 1155211) (lf 1155211)) (node (lf 12416491657) (lf 963882481986748492) (lf 12416491657) (lf 12416491657)) (node (lf 6510223377) (lf 9371981935014948159574) (lf 6510223377) (lf 6510223377)) (node (lf 8523817079) (lf 7305604289999667413014) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879587985) (lf 119853210615819) (lf 11879587985) (lf 11879587985)) (node (lf 16174686383) (lf 139650460450942) (lf 16174686383) (lf 16174686383)) (node (lf 136903762043093) (lf 8191029983444245594120) (lf 136903762043093) (lf 136903762043093)) (node (lf 3449251) (lf 891813892027105312) (lf 3449251) (lf 3449251))) (node (node (lf 1270031589404983306) (lf 981886983549435928) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 102816283967642) (lf 1080966177365033014) (lf 102816283967642) (lf 102816283967642)) (node (lf 15772459235) (lf 972881982243979272) (lf 15772459235) (lf 15772459235)) (node (lf 3522871) (lf 891813893100847152) (lf 3522871) (lf 3522871))) (node (node (lf 3422871587) (lf 112162669559884) (lf 3422871587) (lf 3422871587)) (node (lf 99739700883462732043010058) (lf 1053968769125007462) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411962027) (lf 828759097855049740) (lf 131407411962027) (lf 131407411962027)) (node (lf 3342703) (lf 127556636950596) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 999917878491463760) (lf 1335431)) (node (lf 99517413499043) (lf 125354795368544) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535388921869) (lf 1117004865827766348) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192090855) (lf 891795194289242132) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 7527046280383705464964) (lf 918834384642424843) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 129204227498147) (lf 1117010366875762774) (lf 129204227498147) (lf 129204227498147)) (node (lf 14295916739) (lf 1117024657037197408) (lf 14295916739) (lf 14295916739)) (node (lf 9372063017957162926262) (lf 1044939577221431318) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1237015) (lf 1080992560946429963) (lf 1237015) (lf 1237015)) (node (lf 101167217918116) (lf 981902378591273046) (lf 101167217918116) (lf 101167217918116)) (node (lf 122610245001371) (lf 828752500516749320) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293455) (lf 999917875270238240) (lf 3293455) (lf 3293455))) (node (node (lf 87971467575436) (lf 1143997876692320280) (lf 87971467575436) (lf 87971467575436)) (node (lf 4228259873) (lf 1053942375477149750) (lf 4228259873) (lf 4228259873)) (node (lf 1892455) (lf 1044949471886704648) (lf 1892455) (lf 1892455)) (node (lf 3391821) (lf 114361557975108) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2483200005) (lf 98966248185880) (lf 2483200005) (lf 2483200005)) (node (lf 56628540203047) (lf 12081004640) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436465223) (lf 9371909876321398472788) (lf 5436465223) (lf 5436465223)) (node (lf 1974385) (lf 936839987327189012) (lf 1974385) (lf 1974385))) (node (node (lf 1302667) (lf 131953878499339) (lf 1302667) (lf 1302667)) (node (lf 95119165653132) (lf 1117018063457157220) (lf 95119165653132) (lf 95119165653132)) (node (lf 1769685) (lf 630578715964833800) (lf 1769685) (lf 1769685)) (node (lf 69826438225983) (lf 8191120065332397817882) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 7895918115861830975622) (lf 918828892184739864) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 100617327796375) (lf 126455917625440) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825364451415) (lf 8781397851398063046664) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277083) (lf 101166210383910) (lf 3277083) (lf 3277083))) (node (node (lf 12819112095) (lf 11544002656) (lf 12819112095) (lf 12819112095)) (node (lf 55531042021443) (lf 1053954475473846348) (lf 55531042021443) (lf 55531042021443)) (node (lf 135805726941383) (lf 76970377510924) (lf 135805726941383) (lf 135805726941383)) (node (lf 3473755) (lf 122060287705182) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1122313) (lf 12080873611) (lf 1122313) (lf 1122313)) (node (lf 12416508069) (lf 1144014372453990454) (lf 12416508069) (lf 12416508069)) (node (lf 14966972615) (lf 9150666041026793046100) (lf 14966972615) (lf 14966972615)) (node (lf 974931) (lf 15569813524) (lf 974931) (lf 974931))) (node (node (lf 3288473609) (lf 1144030862041055239) (lf 3288473609) (lf 3288473609)) (node (lf 16040468655) (lf 1116992775226589238) (lf 16040468655) (lf 16040468655)) (node (lf 119311441649815) (lf 891787497707831304) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089209) (lf 7305649331493499338784) (lf 2089209) (lf 2089209))) (node (node (lf 119307280507017) (lf 98966247833624) (lf 119307280507017) (lf 119307280507017)) (node (lf 12416622745) (lf 1144042960293183594) (lf 12416622745) (lf 12416622745)) (node (lf 9371950412022486253726) (lf 101164197117960) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3326247) (lf 999917875672891430) (lf 3326247) (lf 3326247))) (node (node (lf 88521223381137) (lf 128654941323370) (lf 88521223381137) (lf 88521223381137)) (node (lf 1035945575395639430) (lf 1026940574290968666) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175145189) (lf 7453205258689818394636) (lf 16175145189) (lf 16175145189)) (node (lf 3506533) (lf 8781541996272953114686) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1155085) (lf 117659824472071) (lf 1155085) (lf 1155085)) (node (lf 15637881009) (lf 1117004869317623884) (lf 15637881009) (lf 15637881009)) (node (lf 132505178579089) (lf 9372062999808240975958) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523800679) (lf 1044923084546768918) (lf 8523800679) (lf 8523800679))) (node (node (lf 1204243) (lf 1080983764853276683) (lf 1204243) (lf 1204243)) (node (lf 1080961229026328720) (lf 112162266415180) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 136354006221012) (lf 7305604282303086018568) (lf 136354006221012) (lf 136354006221012)) (node (lf 3383707) (lf 127555698163744) (lf 3383707) (lf 3383707))) (node (node (lf 102815008792731) (lf 1144016570135068696) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341879) (lf 8486421108292781178934) (lf 8523341879) (lf 8523341879)) (node (lf 15504007363) (lf 909801896486141960) (lf 15504007363) (lf 15504007363)) (node (lf 3547567) (lf 1071957878195994672) (lf 3547567) (lf 3547567))) (node (node (lf 12013838499) (lf 125356809093220) (lf 12013838499) (lf 12013838499)) (node (lf 120410416455883) (lf 1144050657277231224) (lf 120410416455883) (lf 120410416455883)) (node (lf 130857656139946) (lf 936849886958714892) (lf 130857656139946) (lf 130857656139946)) (node (lf 3457393) (lf 15571025988) (lf 3457393) (lf 3457393)))))))
set_option maxRecDepth 524288 in
private def p37542 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ec15842a980f60aa2155c07b05550ab603d82aca09301ec82442af80f60aba1eec05d07b904f602c813c828701640a1414580b2051204ec0770139026e03b809a828301640a0413f80b204fa81bc079206d064603c8190831f01e40c7419580f206521efc05d07bd0f8602e83e087b701741ed506b875a41aa818c05b206145e6175911aa2ef01640de815b027945d62c1802ea21b037c8865173828e43360228057219945c600e802b07b945be326848887c701741f1516d81f212223bcc72f0ef145ae2ad855d22d3128c2945167836a43728b2c53915291e6e3bd879a8e73207439c475d80de036401d80808ddf004c377875ca2c704040a48126a2c301e40e39158a2bf06f4068515d8262045a3b1c763052d1c76172863c8487014c121406b80ae01aa059c71d0165456e07d845301a1456607d915788aa03428aac37f13cd1ca63f98728a2a701cc88851518e761e028a7c3590691453602d85b707c144ee1d5913aa1d343a405950cf859a433a8a5c0fb228d45263c08793903e1e4a8a3c07b05b2034220ac07d0829451617e80d0a1d702cc8758128883301f420c514380b60b6c068513f836201c489f51418656437289fc10706564442042c03101091c8639080b287031afc1c0513d809e0534094513b8bd20fea38bc717016543468688242900f20844038664a273013c01a8062a26f053406e82c721b944d62b088e4a1ef013c3ff50dd809e43dc3e3875d0482003400290dca1ef013c384873321ed43a68748246a2671cbc39e50df802602cc86f86e88ecf1f1c3b35131819e1222897c0590396137409f512d83fa0af23c4c77b0f11441688280b28e331c6405950e1816643840bb512b8e0a1c3a894c4970a5e144a893c1c5224b0b741ca429380e60a4a38ac7a70ef61c5237ac6f50f4d1bbe3e386ee8df71bec3d8512389161592890c8270f7720843dd4813902a204a38fc71f0165447e3db87d510591eae41087aaa23b1a0429c86c49047209441190be8e4b1c9440f8702a237115c068511988c6156a880c0e92201445e02c81c9067204f23b1c0b321be1d8a3b0c81d0ec144560fa85a104911d664068758a2271d24382c80d0e094436029910ca223014405990eb025d443e07c81e6a1e71d8c87982f0a21b00cc031470d903e1c323b4c76905e143f681d87d6852b01cc02981f521fa0a543ab910b903e1d8a874d0e90eb1442602990fca20f02cc04191058e2e2074385510381b20bc2880c077008a026a87fc7890deb02cc37a87208e371c6c0594783901a1e0a87ec1f5048543ee1d584c707a543e6083876ea1ef018c0018126a1eb1c34879c81f0ed543c603e90ef88a20342876d0eb01651dbe3b780b28e5f203439750eb8e5e43a6406871a8edf1c7483a81268de31bc43b7472b903a1caa86cc051006a03740a687ff80c602cc3ff87008e7f1fcc39f4755a1b21d52873c1af024d439640e87548e77207c39d417982f2438e05990e18e76437e40f8718832701e40c947318e621fcc3ad50dd824e018c86dc72b21b3207438050d7903e1c92834c07d20d14356378875ca1a7209c3f4c8210fd143463ae80b30de21c7a0cbc079032d433e0fa8240832f04340cb476981661da43ffc81d0e2d1be637c87fea19b03a403550cb88ce10c281fc079032d0e4e33b903e87230e4c0658390a19303341ca477788ea421237ec6fd0eed081e10282070ce5431e3d886a70df71bec40c46ff8dfe208a862c1370699430e0478438a18319e435150bf8cee1b1237fc6ff101e1a9a85ec68507a2132a85dc309064142e60e68395216f033c2ae50b58cee1a9a859c49b09ee12ea858c6830d891dce4128772a15f0c2c1b1c363064142b62b187ab10421f32855c1d1033942a624b8512a14f126c27c84baa14b0d7c851c30b0641403630683d1201942861e89012a13f04941974809901219923d6c8150f59427608986728e6f1bec39b509b8f521ee641287b88eeb1ee4412880e8def1bdc3ba832ea13319943de88151011425e26587a90f6720943d9509586e60dd418b82aa8b0f00a40158586a127082c17282aaa1231a2409284cca11f0b8c154508d85c20aaa845c407086142263608643210f208c41287f8a10b1a8c2b1848b902620543e74481890202f424550838d060dfc1965081891e12ca0ffc1ff03fa0dda83fc37306ee01ec0fe82e30555138e27284e3022d414e1d69052a0fb01f422c83ad083141ee1788755103a1da283cc05d07ba1a641ed50778f0a41d63f98730a0e70f74838c5ab0b6a19ca837c30b063d41b606180c9005d08060ff82010ce513b634c84ed00ba11641ee506b80ba11641ed506988b61062833c6b902ce14223e1c05701f21f0a832c46301a1418e22a90618382155a82fc68d0d75417621e847a8acf14cc2b3505b81e2015c3e1c16500d507a640e87c283c707a405c81e2a0b31154244505781ee0bfa82ac2df0c75414e03e8459082113ce279866909d91566116859c8aab15640668554a0a3114c244504f80ae03d4035504d88a60f6a825c237044600ba824c2030551411e352858d208b20443ecc8210fb1410e1fa8516a08304540ce503f8d4a1b0c81ec80f2077209441150398cf61a9a81bc115032140d633e86a6a067127c250802ea063080c170825aa05f14bc816c4970a21307e2388475183d) (ReplayFast.packedGroup 6 0x18a95ac67102ce19ac0ad84ef256a13c495e8327037e4b0495b831706320da40df92c1222a017422f866f00ee47c41c485ff25714af619392bca583044c1b5903f0a920e4295fc101020e36ba95ec6d307214aee089903ea57345ac02e845f075a104c017809503c94ade0d081e4a56b19c40b3866b02b613bc0df832701761b4c1cb50eb80a243aa959c1af02ee44cc09452b18c820bc2957c57f255b1a6c33952ab817a02ec36d8638a553024415e52a7a1ea0bc2952c4df2547070c0868144a543136494fc45f07c149d622c92749c4b388c71284d91c3d43b60d490ed02594a760e2836d05c60e3a94dc36d211d4a662f6929786f60a441b852958f8220b43df87e70c1617ac32e86c0a5270c441b852918132068a356c3650d561ab47e0528fa0761b02946c56d0b194a2e24784b4a51314e488e92878aca4a163e9882ca5070d841905281844a0c7a93fc35f064149f62518524a4f7182c361527985c60e5a93bc4630c7549d61d683dca47b48f42155273885e1202938c0ef013d49be2998564a4db127425d526b86160dda934c7ab0fb2162c933c661096549961e3842aa4c714fc28c5261893a12f292fc233064549761858322a4b7026491352598132495e0c381a0a4ab04dc929c69d09e9494634e834aa49f48f4921524d8fce17c2925c66d0b29492610e802ea48f1a7409b834aa48b0a841bb52438c1617ba920c5770bf948fe2038522a47b1f843ce523b8f5614e491cc7cd0ac548de0c38524a46b122c35352338a661452918c8190d4d22ee1718394911f204435348739176223c185832310e60894447522f844a0c8a916c1d70ad148ae2bd8579005d48a62338562a44f068c21c81d1244b119c2b45223893a148a910c07500e617ba8a2c2f52289487e116831ea43b0a842ff521b8aee165a90cc2a106e1485e3d087bea42b0a84909c30b06e14846172920f83fa0aaa906c07500de4812905c07500e647f2904c6a3240f204c3f5520588e610a2901d12924031ef48ffc8130d4d47f62b785f0a3f7124428b51f98d2a1b728fbc0530f0e1e0c86a91f58e36002412151f380ea112438b51f180ee03ac06847818e1a1e028f7c1c101f2455a83bc051098e200483b812ea3db00e402880d701021fdc8f5c72b0e1547a62be85fca3cf011404e51e58a8e478e2518522a3c3070c086818ea3bf02f405d915b23bb15f431c42018ce6080401785790471476e0da832b024d476609e814509ba05ca0c9c18f0326045429150f383de43ca10ac7270ea21bac10a811ca3af06f40f351d5837e079a8e9c099033d47463298488a2eb16148ba51cf8b7216fc33951cd8b3e0f828e5c3b1075e19ca8e4c073059e43823b1c073059e1d8a8e3c45307b9471624d84b8a3871f6c3de8510a38314bc0ed51bf82c244ba3aac1ed22721d5412051bd86120c7a8ddc45f07c546e62208716a36f01640e480d0a36b072c09e51b38aee16528afc05922bd46c606a803100c546be0678482a35b142c0bd51ab836205da8d4c395234f0e5c1888376a34b0b740e69158a347073483251a181e601aa8cfc63b0c7246762be8602a337188c0685179839201648bc51998b3e0f728cbc13f00560f6a3a3c1db01061c343a3518b88c6462a8cac343067a19ca832c2eb20c9464e2bb8602842b0efc10a51918afa17328c7c6550911444e88981daa31b117c1ed518b8db6456a8c4c4230105461e193838ea30b04a483a86eca30319548c0518388a6120a8c0c0eb091145fe294855ea2fb1c048865163898e04ba8adc2eb0c7544fe094913da26605ea394c7290dd944ee023806aa26f1d4410850f3858a43cc14b51158db60bac1cb51078052043c1908238a1f71c1403150e9a1b6018a86cc1b30e2d434617586d1072d41ce3e98562904b03e4241434f89be0f821a3c3470cd60d3a410c06f220d207e02990d0903b014c874481580ba41ca406c1a921b113b627684ee901701d489d480985a644fa402c0552229200622390fa8fef06a48b147f580ba456a3f9c1a922791fb60d49136810b01bc0424295859a0a52031c04f00c505de03881768483014c120408780de021a0bdc07102f50206037808087f301d41fc43d380aa0f4a122c053048909260298248848f014c123412f80a204ba094c051025104ae028812a825b0144096412780a2049a1fbc07507ed020e03780828fc711cc212429780e60a5a1fdc07507f51f6e40a88088fab20543f147b5902a1ed23cfc8150fb51e46410879e8dd720343754751901a1d42393c80d0e4d1c5e40e87168dcf2074373477f903a1e423bec77f0ef91f4e3ea87d28f831f543e047b78faa1eda3d8c7d50f611e8e3ea87a28f1f1f543c747e790021fb23f2c8010fc91e8640087a08f1b20043c647dd90021f72379c8250de51f8641287e68f9320943f0477b8ef61fda3e3c77b0f911e9e3bd87a6860f1f1c18347c58f8e1fd23a9c7c70ea51dc63f987c48e971fcc3a546e9903e1ba23a7c81f0e9d199640586648de7201433243078ee20c1a009c6f300251bb637680128dd71bac00946e98dd2004a373c6e70025433e02990cea1cf041c02890e6a29b114c8a6509380f6424a846c07b2119423e03d908ea09b0174826505181ea41428bdc0f920b1104603e8410813f01dc04f441380fa104a20bc07d082d096e02d825a8563)) (q (ReplayFast.packedGroup 6 0x360c28484ff20ce051c26084db1a2233740d4810102521cb439987930f8a20c4285913f19fa147c6bf93b587560fda418c05700b233bc0d4805b1a620324062801d0ab61af49e68cfd207e4ed44188d6f222a362416a85a10c354f36038880925fa35bc16a86db1b114f2e0d792fca65b016c02b8d39009a369c42082d5265920c6026832b05a620c487653c986561dba9d7c3e9275d4f1e7ca93c5829215929d7c05700b235a4234847708ea1a1c47993af1242214c3548169103207443e98564a75f23cc02d80571a5a4ebc9e248f3818a02dc0a381e711e54f1602b805919da336c08080c5016e4f0c26084f9106a079c0d48d0ca787032406293bd8dc2157241ad0eb106a13e441753af85aa0b1c6b6864f1a993d8e9478d608d0f3d8c3598687275e031405b814703ce4ef49dd93bf02924f0602b8ce6a77f016402b8cf8a77b017402c83e91d5e053478b53bb80ae346a9d7c687202a3d8c06480c50dbe1b8c2ae84fb1f294b262b6858a99bb017466e83e907d6396a66ec05d00ae337c1f28cdc91e7016402b88f2a51f0fa41f58f9aa02b017402b901507d236a27b1c6871ec6403e02e80571b460fa48074f95909611d44294e2ba2721c0411f87169c3b1a441ab93ae9083017402b8da70b42363a343c8411c3a1a1c36f80c9018a017402c855d1c56156a7afc05d00b2126c2784e1d819203143478e1c90831a1c02d8f5f00b23ad48ee8f95018e031405b928f03ce3c7c0a6835b10820cac9648feaa51f0d947ca51dd80ae368a7cac6871f7e3d8e06480c500ba016436f855d0ab61a3c715c4a309e13876345855c91e723ac4798cdb00b2015c48ec14919d923ce02c88eb00ae3432475c8eb029a053c70e48eb9c56052c73c48ab84921cc409748a3816e03248c746878d0e1adc0a380c9018a02dc37181e70912228a41ecd691d2e052c72846878d6620f41b2868691434a3c3e5468789f613f436f93bb11e61a1c45088aa8d0f1b7c47993bb018a032427d855d018e4ef41cb8f95123a1a1c1e888ea923b0dfc48e48f38192031c02e805b0d1a17342e786e323b923ae06280c90aba016c47988e311d6158c3e5903b0d8216847b153bd80ba3eba42bd0730d8920f636f883d2776210442586df10ae0dfc8589073a0e620b29ddc0c7018a016c02c83470d220d341888394907b0d8441e53b9830e0672713c14d029e389a9dbc14d029e3882392c11b0e4a018a9dac05b00b20e1c1888350a767017402c80571d2235840a68ef6a75f016c02c83090699228e02c80571d2635940a68ef886fb0df419648a1914a228c9d788a0a7634d8491c53af891e42f42b187b30f954eb606480b722dd4eae2fc85fb0b8d4ea6163881ea74f19b4338820ca74b0ac49d1c31106e54e860e1939f89be057c09f539d83da4e6e16a8242a73341b41ee539788c20f72302c57d0c094e5606680bd02ba079a9c9c62b0afa171a9c8c0bd01761b6c31e538f81ee07929c6c2cb01b21c6a6a4c50f02f5340e03980711a920db4681438183720b5c1c0538b835e041c097538981d6066404d5387894a4e161da8672a7070b341245381836a04ba9bfc3ff23c944fe0d78107029244fa14ac5a10bd20a529bec45d0bea0ed4209537b8fce1efa9bcc059027e008c068537790221f642c5537589364dce34e8672a6e30f149b7c56f0b154db609b869d26d50d561aa90baa6d7128c291927509e94da61e1858aa6cf06fc95c53638a664d8c330865f26cb17ac86986c0a6c714cc94a9354a6c30f1493444b18cc212c42c8535f8ff619229aec407086d4d6e3d187dea6b3100421a5357861e0c8a9aac5330a214d4e30485730bd54d4604c82bca33b01f403d919ca69f0bb4322534d9f4e35b41f38fb2a69734b479f83e71e814d2679b8f430bd23d329a3c79f0ff94d1603b807b04660afa9a1c22506494d062388642a67f01f403c8526a67b40ec361533b80fa01dc21b46658cca4ce63d884b2a66f0fd481753358d2a155a999c6070d854cc603b807b05794cbe224932d8c361f1438f532b8ade1632994c3f50a214c9e24884b4a64b01f403c9320a13f1a2484f532387ea17c2990c49d0a514c7e03b807b057d4c762d48672a637089415f46fd8cfa1bf237bc6f710511bf619786a70dfa206a98cc81920694c5e2448434a62b14cc289531380fa01e48b4531180ee01e40cf530f80ee01e40d047db8fb620a2986d0db024d0826104820b0ce54c2e18b93098ce6082c1bb5307a05e14bc982c7bb0f9a1592981c073058a1c7a980c4630db618ea8a4c44507560f4c8a483faa5ff014c0f686e6a5fb041c87552fba4fa106297cc075088e1c5a97bc2d303721c6a97ac1ed04214bce07682b5013d4bc633f86c2a5df03dc976c1bf01a14bae0e080d0a5d33e841f58fb8a5cf11841f052e585b20acc971c1fd0551208e411880ea5c3124428952df8b264b7682286a4a5b7128c91b52d98ade164296bd2b901a201e41bb52d584f20c8a969c64525a31be440b52cfa242144a966c0f901d63712720c2c705963902965c50f07ed4b2636f8396a587170c12d52b5864e4ad40df81e701760e3c18592c2a58f1cfc3888082a58b06bc0838176a5870c9c05d839725831b7c1b340858e061c3406a8084a57b4af487d870ea57b03540188080a57301ec17180d0a567041c95952b781be) (q (ReplayFast.packedGroup 6 0x3e02e800f0b9e337473145cf912a003c2e78467019202dc24485df0bb6240c4838687121a19e43518817101e1e343d983ed078a234c25e848d093642f4471400f801e0f9c72f800f07d2228c73783e91c9a39b448d827f11fa3912669d0db0fe5003e343805719ce225402b8cd319be336c0fc81470982015c02d8cd700ba01649d6800f19d233542d08167120e1a642e8866d09e1337e02b8d8b19c5334e02b8cd30d0e141c67141f999ba33820fbc1f903ee1bca66cc6a30de6203a669c05719b6334c66a816719c5334e02b805903a205ac02b8ce50192031441ac6871069225606480c500ae055c44a868719b633946718d8b02ce335441a814700ae33842608ce7001f016402b8cd30352032405b848900b6335c02e8cdf009a195c9d68cd919d23904071844d0b4236541e9800b001e43aa6cac7850f0641d438d80070251362e2848d859076141a692c2791a4935162ba859699ff19b433384f08f1f1e3c40c4cf78f261d5a675c2d32281248e34c8f5e92430f9c7ff4895912a24841f38e5e924322542e7c05d1cd1172e2e786670b9522560ab80c9016e017444a8e630912017432a8e6291b710bc6e04895912a055c45188db123709e471c48db91b639b473788fd80b638fc16380df03da016471080c511de38bc9db81a90fda44e48a083270e02396487291150486168473848ef818a02dc9e648db84fe391244ac157019202dc72684890caa394a42ac8a310a73e941f38fb08e73106c02e805b00b201341f380371e823a4477b82d501ba06a403187010e0647cc3868fa9085e020c6fd47259f5611a61f38f9e82af01740ab84691c9611a402e815700ae35847d680591d2211bc23b84750d0e03140a5803302021c9438087030e121cac38690d70de21ce46fd885510a605a49c781991d8a046c0d784af0252130427f485382ae015c02e84691ac23eb434388530a0d215602e805b1e823ddc16382f08e73015c02e8d610066020a392c05700ba358401980591d22052c031446982ae11a423784770192031402e805906fa225442a81470e72387c75680330aae1c94285800f020639dc28f88fd1d4d1ce644a847708de055c1be885511b6059c0a384690192031402e88ef1cce39a42ab850b0e72003c00181071c52147c73088fd87ee43ec3ca473980ba38b439c913904f238da39cc50b0352016c02e8e3d018a0134380872b0e72476c093817b1cae0c9c71491150a3e39ac73082d523e523be080872586fa2254343847702ae215446d84ff095e051c019872491b70fac02e8ff490ab22541be83eb02ae1a1c06480c500ba0164283900f1d5639942ab814b24da215442388450d521bec8404895912a051c1be8157018a02dc02c88db03ce22ba46dc14f029a3892457c05d00b239ec0a58e2c912b13041be83eb02ae11dc02e805910a63fd466e8ea102ce00cc0808f0721d21fca429c3eb02ae1a1c02e883b0a123fd241dc49b097920c633b86c089b7101c2fe437d88ea055c02b805d1b22136c23484770d0e03240628d8f06fa051c0b38cdf1a2620c4260883589fe49842ab483180ae017402c8cf10352040402d8d330192031c06290eb05aa0b341698d951a8a35c436d855b072a142c1b6913f19fd136e02b805d0192031403a80711076362c67f851f27a10df602e815700ae031405b837d03ce344a1bec05d02ae015c6c9805702ae017402c8cf103521a1c6c785070982142402d8d3308d211dc1be8cdf0202052441a82d5058e36543278d5286fb01740ab805700b233c47ca814919bd05e604c843882af11a423b84750d0e0fa41f2817912421aa4408880f10321eac81d87730fa6055c46d9081096e12cc2b2865f0cc61254249849103a223f426d883102920df4429483191de20ec02d805900ae013467b8ceb0a92248c36286c103560b4c2d090ff07a50df60a3883b035243ac09487350f120f4c1ac88af047e0df226dc05900ae359c0b4850882af136c1f4805702ae4ebc6b3415788ea05e40ab835f1129055e23a817907ca0fa47ca815700b2015c67741578d0e248435488190fa61cdc9e281d702ad13e60f693a889b71a1c23a817912421aa440c87d310221eac1f4846908ee015c80a8d6b277e339c0808831278e015c02d83e91a7a4efc6d2883b0192031402e814709f2059c477855d27760f440d4891b09b61a4c2e782d31b0920c602b83e91b4a0f94234846f08ea1a1c28484ff11b6051c26084b31062124447e417987d211a423786870192031402b8179202a35ac6d293c309824f3c284814710624f46370855aa79f0fa402b8da519ce40549e184c1277e032406280b709f21b840f3855b277605244184d858db635e2418c3e900ae369467393bf202a031405b8831279a4eea418c1a90a16040489f81291a0e1cb428f8793276a366226dc6bd00ae016c69e804d0ede1c84195877b1af2186c36d8daa82f30f941f480c9018a015c37081790aba36120bcc3e907ca1b8441884db02f14f360b381e69b13448c35444db87ca0fa4234846f08ee11d42338687018a02dc02b8d831abe361426d851f09f210c40f3884303ae34420bcc47708d20fa41f286e10c9620c4285805b00b2015c6988cef1b1233f416a804d00e2041c0d78178a5fb01c40d782cb25f920c606480c500ae156c6c244db80ae0f9402c83e919de) (ReplayFast.packedGroup 6 0x3fea1bec00f0202004c02c80570e4a0df468c816b0352210421f83cf079a11146cd8851108e04a46cb89230e5a21143868d83078201044218837085e332a420c72500ae003c02c837d02d620bc68c83b90026212c4208da49097015c02c816b1a32366c0ab884a908306a402d80571a72040406480c5016e09fc6ac82c701c643ac26084c723ba12249d6855d0c7e1af4996437d8772004c4208cd51a4e003c080872500ae366c21f80c9018e031405b804d03ca23cc6be8d771aa60df4193838f114a02cc875873f0982131c8ee92c520c2061c68248a5818a015c00783b902021c94009884119aa366c21f8d7d1aee031c1be8327072e06dc369900e86fb0ee4009884119aa015c6cd800f02021c9421f8d53018a02dc0f288f303ce349c026876f036e0df41ac88a49a4f016c02b8d39058e349a6a9c0571aa535f602b80c5016e0794479805b1a720134169832b036a1dbc6a9c0e71a4f09fc6ac48f380de01c466581991a09210606480b7001e1c94241841b0912016c02b8d3902020ee44798ccb0072354c2608d7d0e5a1ccc38690d5010603646ac86531b4e2104138939d1a4d35f602b805b1a72031c06291db025635dc1938d578dc20e5a6a9c057018a02dc39280c911e6332c2448d53277a368a6a9c00f0072040400987091a6f1cb486b811891e7015c06491811b491c9602b800f029234640a380c5016e079a1dcc8f30026015c1dc87251aca23f61f28d5e8e4b015c1dc88a31ad508f601c806f020206a441b80d70e1e1c2c39786eb0e2e08f409343b980ba214c1dc80dd01be035400983e90e4a3de46fb88fd1dd51c9606480b70e4a195c244472580ba004c1f487248773003c019806300ba0ee44294d33898e211a384c1b7098e04a21dcc01307ce0fa47cf87090de2032405b805d00ae12249d6863f0cae4d347ba82cb05e1004e06480b700ba004c1dc928f10a6463c7d54d178e06018a678c65522f523f60649180906706dc09343b98772017441988ef202120ce1dc801300ba228c41986b902ce361483348afa5aa0d9a41acff707d6402a419cff507d640221dcc05d106a3bdc1dc8eef04fe3c5a1dcc00f00ba20d477b801300ba016473d8101115e016c773910d0e021c0c86b870d01be00cc08d88fd1e223c1c1e083b91e2e020c6ee82791dbe4bfc03a8833085e3c3a47ec05d08ce0fac44a48358026017402c8cf111fa20d40d48ea907d63a8241ac013001e053c019805d00b6016468b8fab1eb23aa47c38101221a1c04381872b21ae1fcc08d84c1095e20d48044d178026003c0a780dd0066055c72048fd80260374007803300ba016447e81571a66345c7484d3391fa055c009800f01ba00cc68b805d00b209fc75748fd99e2004c007805d1f56016402e8ea90202053c06e803311fa018c38087030e56435c3f9811b098212bc41a4d178352390a689c4cb0f6e48c2679c1a901ba390a678ccf10352016402e80c9016e122432a8eae99e3004c00780c9016e120c2448cf119e6106c02e86550cb2053c0198e0f1f1620dc895910c99e7032405b8489090610bc02e86550cb2194480c82d5029e037402e804d200e3e2c8f9917c99e3032405b848900ba016c32a8f5a906b1adc27f401380ae017402c8cf1001e358400988351a2606a40808149025233cc39641578ac2055a679d0d700ae017402c8cf11a2605240808d7d00820462481c07303ea1ba2424c039106f035c041483580ba015c4778d8e8f1f00e408d44c98e4e1cf2009c0c9016e004c244865500ae01746c944c38cda12f21f7c4bd0cda07e632a85948027015c02e800f1ac207e41b2805700ba36340078d6103f201646788d8f02ce344c3c78561106e110426184c901ca06a4260810100b634cc27f890d07de010466e86a3101e07dc00984bd0cda38a42f2859f04fe4ea46a94013906e013431f80130bbe240a009c3c3077611ec3d380128f1f017402b8d8f0982032406288351b210fbe351878f07dd07e6260805d00ae363c28386870a02016467888ef1a260524425852f24c22122007c00f03f2228c9e041f9801e07e2677c05d00ae344468b83e51a25337602e80571b26361c1f28d9e91b70f9469b48559aa20f946ab473980b2015c67783e519e507e602b81f88b9f4b44321400f9cae38bc66e805d001e1ce445185ce8e73017442a400f8192395c05b84831c7e00dc717800f00ba074446d885327664eb439c8fb291b706b406e80c9016e120c02e8059009a387c734814d1c424eb4735844f00c61c0497c87171cc201bc46d4e579c7e0fac717805d1cc5391619587ec9c870534720d11300c538fe717805d1cb538f62ba85949c73205c3544e2f87ce0fa47174e3784fe3e02717ce5d1146397a716c327103938a613c859a8deb1bd423d4e2583da0902710c05b00ba38f4163827f1c85365630685a28df71bec3544ce980ba0164336866709e93396306837f25e1338666d8e4b07d2393266fc6710cd613d266eccdd114639ca001c0df058e1c5c87587010006018a66ec05d19ba39941f48e6c99bb015c6714cd787d23ee266accd519ad23f6176827f19ae335447e4cd780ae369266ac3e92041246e0fa881e920f0b3488448fd80ba404413f8f889047208c85a476b85e21d3c3b548e3830e4e8a469cef907d23bda44acf0707d23c222e7c8ef1e2d)))) (q (q (ReplayFast.packedGroup 6 0x4b0a697c37f216134ae0e691148fef01443fb4d278bee424a68ac2e1209134166828d15013d349602482389a47176c1ee4d21a4c2105268ec27d0506196a68ac01900360aac06784129a23198428b4d0f830e149a685c1871a13149433883769a0b02ec05e82ab005a104a681c4631a030b9406848ed80ea23b481788fa99fb061c4264cef86220d2266ec79f0b193356900902e99a319bc2e64ccf8c924b443544ccd8ce20d32665c30b06e5332622e82e50bf218da663c463039a1b6c2ad4cc383ea4e0a660c54924f9248e1e392d89207123c26748f38f7a1f043cf882d0b1a1974362483587d220d2477c377056641fa41cc0311071236e02b80e920c92296398812c9147057c866489583da0b4c120485581d2479a426c49d0a4916062c0802e89a719dc269484786ee0e62422c5b1272d2106101908c9073035495e482f822a148481f474788b6147c2ad47398b0610142fe46ef80664ada329c1c9072d18d60fd825a8c6718cc067863487730a8415d42158e9e1d5a062c0410429013633c856d26ee1a92009c5a12735003e0078013018a0f9c02c80c9016e013424486551d4903160078013018a01321bec1ab1045031602b8059019202dc244865519f1013602c873907ce0fa4751400f86fa0ee4009874707ce0fa40268ffd0d72003c0a580c5108a1bba026c37d077223bc062800f0e8e052c417801307ce0df408083b9019202dc02d804d0dde1224260883b0a121ae43438f0d1eae06dc22580dd108243ac7c282d50ca640123a3c00f07720df4062883902921d1c42385068e8f1ae43a348478d6e211641d8508907303141be83b900261bbc41d85090d0e20e42968ce89073015c35c84f7108a165442683c51b0d1bbe3778506906f1244259474780ae23bc68d46ef9a661a1a2d4c7cd0ad1134e37f86c0879f00e43a343cd8eae0902198c6db0ab908f696986a282af142c2ab40c5879e0df41dc8167028e003c0808013019202dc02d8057009a1bbc0ab8331018a20e40d48483083610bc11e8d311aa2331c16380e310921c342d4423d819202dc241842f083606a40808057009a0e9c02083cd0a5a1a1c11e80b1014a11342d4870d106e333c9d68cd0847b032405b8483085e015c11e88a3199d08f606480b70906106c0d4805b00ae013406b823d09a634f469582cb275a34fa1e6c041074e016c02b804d108e131c1e68ccd047a34ea423c1a90202016c02b81290e5a1c3441b8cc119863334163844b0e9120e602b88a31a350316009837d079e055c19886ef0772059c0a3800f0202016c02b804d018a20e422283ab108e34c46888d511ade0b1c0d480e32791211e080805b00ae013402088471a16346c68791db0e5a1ba40f682791a11211e020810100b6015c02688471a9e34ac6ad91db0e5a1ba40f682791a39211e020805b00ae211c1cf8d2e908f038c0d4810100ae0134163871b0ede1bac19581ed1af209e4690483980ae34546aa839f1ae50316009837d079e055c19886ef0772059c0a3800f0202016c02b804d003e031468a8d351afe35540d483a70082038c16385a90e761c34374890303da351c691883925364b146804839856e020466447498352038c87540c580260ee41be83cf02ae0cc43778167028e003c08080c9016e015c2448749035220e406280e30caa356a41cc65500b6015c6ad82c71a791d2602b86551a35031606480b70906106c24483ab088a031402b804d21d616a426084c70f260fdc28585570caa36a2198c33100ea032405b80570e9210bc24486551b311d2606480b709050cc603780c9016e015c8c78cce82af004c1e780570dde21541be83b902ce33bc0a3800f0662055c41c82c701c6031c0628057073e35d43a48d030dc20e523a4c0571b0201041d381a910723374080804d0b521ba40f68d248b531cb4423871882af004c1e7883900ae1bbc42a82c706fa0ee40b38cef01c606a40a3800f07ca055c1cf87488663015c1e786ef0026215466e837d0772059c677839f0b5210fc1988d748b53015c1e786ef002621541be83b902ce33bc1cf8839058e038c0d48147001e16a41f281570e9335bc3a481da8ecf0a4c3b393028e9306a40808057009a1d2444a872f00e601c43fb8d4319fa1c96193929c8b53059c677839f10720b1c0718cdd0d7206a40a38057009a36046ba804109a6031c06280571a060d641c744d3820243ac38b84c10e461c92198c0570192031c062844d089636846ce9301222a1b6c2d785a9066215742698672912b1d243a2872f0e2e211e1e681288ddf0f3c1dc8013001e1bbc13f8cdc9073016c02b88db1a611bbe02b827f108e194c6d5805b00ba172c02b810100b601341388d3d1b0e34a42d083a7008207b441c86ef2739211e06480b709110f3e1be83b902ce004c1f383cf108e228c7864847879e004c1f3800f028e032405b804d108e21042448659019202dc24486551f09211e1e7801307ce211a428c06f00ea3792425c2cb0e2d211e06480b70912016c32a8f568e4b1c9408d43cf8026003c1be83b902ce051c1e7884707d20f9c02d8f52908f0f9c1f4804d108238dc1f4884387ce3ff2420c1a901ba040488682c70e021c1439590e50fe60f441e691f48e4b12bc27f43cf87ce017444a437d819202dc1e784890caa004c490837c879f0df400983e907ce) (ReplayFast.packedGroup 6 0x2d0289fcb3516b602641f9860702f2119c32191e70ff5363614e829905220fcc37186e1227e36345898b0f163a2c6c2b785f10fde1f9c3e0882b162214cc91990bf1a5e05d41bd93a5159d363604c83f31b1a451c8a08b3d23e715bc2f891dd8fde1f048ee514796a22d1c2b785f1228e1fba6c6c6e307e62cc459c8d8d167544fe59a913f162d479e3dd91dda3f605d40d051d98cba1a8a8e4c0c90831463e04c817903f211442ca83b5083146268be9034a1db0e1c8765181830606828bec819228f1f4c91351419f021eec3e69226a27f0fcc5af8b411f021eec3e6925a823f047c4e74cd98ae619e466c50ed8d2e1b727c4c7b10fbd1dd634985d08d930ac40168418823f365414883f3023e3e24364877521d9403e587900f162d44ae33c920926a544569008f809c8740547218828a22719b433384eaa1ff15d487f510d838604340c8510986fe2b6a3bac9df13c60fcc4f089d713b2442434a869713aa273481787752069442683e829107e6443436e8387139a40d440887e926a617c488489dca21b0a441f9860708ba33242f784190aea1fac1d988130ce640d418889cca21315ac34990ff8bae171a87dc5d70b291b267c4811f1b2a0a441f986c921db277c4f089e52486182c3f387e910561fec4f186770d860e6c32250e988ba18e2807d00f16394286921867724111b2614886c8a1371fac40986a8a127204435446c987e6277c36489e313b615bc2f887eb10261a8c81a8675139a0e1c36e46c987e6181c22e86c90bde10643f583b3076a204c339831113c640d44e6508d86f605d41b950778baa15d47fb50678bc236aa832c5d51c7941263f4903d8ff6190a80cc6b91a19405e23a86429f2b14fc7ca50158cfe1834360500f963235245884f8b9f163162803d00705da0b0410783c50b25401e23a86489f13365436f811f07e6277c4ec8f8913c940161c2834a9fef1a342e34f9587a2405a7c5c60d18a13e264eb8d4913c13e1e30586131931314e305861318a530ce299853918653e161d9802b0d1e13d49c3831102793b9e305861316a9047e773811e9f0312449aa4f0996622d445a78b490a663c227afc49126aa19dc9004f5b8966132c1f285629eb300bc18c8f57894e19ca773c45d08fa0bec7734f1189223c448fd4f53a0764472788d09b09653c3e29990be9dcf1b8c32d85df1dcd31b629f8c6c9b4727947878b2b1b462d5a787c6770d460e4c40886130f762c948178b329e13184c2694ee78bb63b9a783c4a70272494a775c61307253b9e4e989e313b62774734d0c11c430f149348810823f0bec6ca8419076a047c2ca859b056e07e632a8438823f047c10781f88dfb14cc41141f98dc6277c370829107e6276c2b78e20823f365420c81f90766008414c907d00fa0fcc160809101a2047c0e89367037a0dcc33584f51cd2276208fc3f31b2a106401081f90dc60b0403e82990122034408f838b070a1bf272ed03b1a5d1bf64ec89d713c627944e689d3039f124481a877526a9047e14e829905220dcc9d286e1039e0c0408f89df1cba1bf2734c9d7260e275237ecb51169e2b5c1bf86fc83f3365473481f89dbf4ba46b34eaf8f721f2a0fcc419076a10e437081f90caa275c4ec89db13ca14cc80183c513a539a66ca841902ea0ed41f982b70b3639a2755c7b923f539a614889df13a6275c4ed91fb0ade49343df4d959b2a02640d0925907fe100c0c28181013239a475582c09cd301f47344eab9d560be48a34eab803e031c1584e6983fa089c7344ea981320682753c0cb03cd3a962b4848b89161aa2751c60918ad365e1e885a29b2b36546cb4ea18c16134a73dc5390ac939de0fe859a9ce342d4351867b1659365e6cb89ce9cd70f148404e698562399e063802e9ccb40ec7204e5f8bae165a71bc60b07251bfe33b86ff2239365e292867106e60a74255866d24fa0a4471b84031cbe0dec1f989df13ca27646cb89d50fce20ac88e4e63a486182c730c7e710561b0a72fc07d07e61b7c1c389df10b600bc72b89db1cbb278c4e68d858ade361481a4e378a4a19c41b9837b053249f41ff807d0dc21b8c71b885b01a20e144f289d913c627544e6911d1cb740f481a4e57846a166a721c813216938de0488e369c8318349784e3f8376034271bc47f0871369e02890ec9b2b36546d34e2f8452166a2f9c6770c2615cc90485f29b4f369c4e74e29a40e43026d5c2290b39369e14e818d08720ffc201807d1b4e122405b8daa9b4f0ffc03e847f10b6369a6d5cdab005d388671085f10fd6204c3cf86a90b1a2d3a710cb5f16962d7433b90469c3f08a42cb4e0f911e1eac3f484b30cc217c26f2c1d71251377610182e1056136ae07d82270581365620180971b29369e14c818b01a1368e30990a09b430b9431c4d959b2a06344e74d9793c2490c4f24d9580fa216c017829d139d363685a856f1b0b481c2f84d81837607926bfc1cb23b135f60d891c88ec706c43b143cf81ae0f3a6b9c67f1b293556037938c9aa7014c97b4d51836e41da481c67b120520d6233883491b701dc46d478f82061e3a6a7c03b0105248649090109a93182c9b14d47836635226a1c03525e934fe06d91889a7b0b749774d3b8382157269cc039010134d624b926290171114405480585a22012400c05510011d1e0e387469a6704349d04d3185d2)) (q (ReplayFast.packedGroup 6 0x19ca8c7d18f05554b765878b1d16222c5429991149fa70e5c1b8437986220de2714d2dd26dd17ce71491a6823f1b842f981cf161e2c4483e83f3163a14cc08f930726ee106423e8fd2a60f41f41f9841508a23f4e22e9307222a2c5208fc1cf162217cc5878b1d0a660fcc5899115162a3f4c08f8a389fa717cc0e78b0f163a14cc20a841715f2033c06683b325ea2c74567839706fe0f0c7e95115a34e434c88a41cf8dc2073a9e2c3c526734dc499c87de9f0b0ecc7c253038bb6171a0e7c6e3039d3e167c284fb09d5463e2bd8e76839f17cc0e783f316be2cd45ae8f5f1681248e1e284b2839f1b8c2f98923039e41f49bb841908ba105c23e930714960fcc8c7529386f64a4a8c7ca3d147e3e042998f5f0f822d5c41691158c2619fc36041cf924617cc0e79377082d073e0e785f3231d3c261e39268999309547844923924617cc1f98a4b147a28fc7af8a48924733242f9811f07e644545a78b0912462ce288ad115167a2bfc4918b2ea22b19dc9e2856f222a2bf41e39302a78b19dc88a8b30823f073c08f93c2924712444914cc98be60fcc4f28b51167612444918b0b19924f0e17d935092470f1c25987af0fba1e843f38923085647f4107807f05220afa9e0c2ab06e14efe18083769b4706446d18374a76f0f449db86a6a7771f2440753b7902e1f942d145f38dc217ca823c56d0cf2411a7adc67915b122263e987b70f621a0424785391eb517ce2f9888913624ece0c385250cda19c483f859aa75f19bc83f53ad86224ea634d834ca71b49d42754f538a4219ca444c8890be63d4c3718ac29ea722242f983f31ea626c40c392db1a161b8c29282910ce247f41b987e706f620ac5a28b2b223a2d927a9c6e3169d34169b3819c911317cc5228d0507fe17cc1f98889149626c4519938d147e4b6c1bf880f1ea628ea444c8890622292c4d8818725b6342c1b98a3b05220dec8fe87e71056447451f48898622276c44481871a160dcc1718385274b4b5c9d0c08f03414e6e5b2861316ad4e3681a8a32a70b09548a7535b88564d6c2c84d058be6341468589b0a7070ecc9c253078ba6383c2e5825d0cb5469e2b986130bd53c2634d8cee9a0b17cc682925713613426024809c8be71b8c2f98f0927051ea617d82ba8be71b842f987a905f642623d4cf09234e276478491a713be3c248d389e30be63c248d38d090a421ea2981c58b208a42d23d4d2ef07e64c1c4ed89e513a20f1c3d489cd206a20443ec8791124610ac107807f057d1ea6188837106f64e3498189d51ea61ea29c7c20f05754e3634d84eb09ea04dc284530793b6274498389dc8be71b8437185f2a707469c4e945f39e1217cc8d389de90ab21541605377876a4d8e2ef85949c1f15d42e985968be7383c78491a7052227944f185f3269a27722f9c3f30be54d362ba85d30b294cb6255818d0a49383e3708e0ea60f0f1c0264e0f8dc6383a981c9d113aa4c061e390809c1f0fcc78491a70522274c4f189df13ca19dc4e889db078e383a97ac311255d44268848b5ea5df0eb422c8412a4c719c41b951a7830e149468484ab07660a74209906d01260682784c11f1a16073e0e792f51e1203346c24f09823e4bd40e792f71e12008403e91a707064bbc22e85df24c5469e370839705ea426611482ba9e13073c08f83710cde38ba6d1c191234d073e0e789d298cb12442478c6491e70c441c28370839f4bd447986e10dc6047c1f98da3070a27644f289e313ae073c4e64da38dc21b8c1f9837106020c444ef89d91b4615bc4f189d713ca19dc24890991f01368e5988b4f16a2073c56b48f38dc6047c97a907d07e6368c1ba837706f619ac337831121a21b841cb82f505ce0aec2e8820f11e6274a783c49119b123ce4ef89d91e12275c4f28f810a6623ca6d1c6e3023e4bd483e819100560c6420c8371019e1b841bd83971e0e00ac20c845d08fa41f41f989d913be0bec32d85db09fe368a97fc371038a064297bc42f0cb20af297ac07d023e100c1ff8d090316063442d914505760af404b8219005d4bbe8a292a901a14ba61d9811520da106296ac6950ce54b462288488a58714fc28852bda06612ea95bc29d00fa498401091c90036025c94dc41908a210e2931c2fb0cb5496e00d8097083211f421c524d819a0e5a913d2350ac9472681984bc9b2b14bc3bb46c988ea15a208fcd95023e02648e486c9244e40fc0d052318d421b92913c02900560ac406784188d93032c06686c8a4130b8c8fac1c5072947ce3dd9238a3cf02648be51dda1822d628e4c11f1b2a33228c4c17905da119c6674021804247228bed17d0d51451e0e892909b1b0bec1604cc9999205e42288d8588320ed47174cc985220fcc6c68cc91b0a46248f387e923ba1fec58c91471639479e2f8856f16a2490c5a651dd81320fcc8ee5189966e2cec92187e90ff6451e3058643227f119c0bc50078d060dfc3614d8581322d2c59a8b1709222d7c5ad83f316824d543de87bf0f3e1be48034cc99b1a0a441f986df227e3324876914723122c4c58d8d85159d462604c91e723e62b5c8c48b3ca3e715bc2f887eb0fde204c3e99227206a2b528f3c09923e62d3a8a3cb31167236145694cc98132117466484190d260ecc1da81a106de19ca8a0c1dd01a144fe6c686df01322c5c5ae913f21da2b6c33e86a522fa) (q (ReplayFast.packedGroup 6 0x174e1f78af9163a2c3c58b8b1107ea14cc237900f25ba174c757518fa1da0b948c7543b833a0684075809e8ba705d42e99314a84712448215315840241fc2cb52ad8aea4ab27afc3f51ebd4a6e24893149e0f15ec2bc941483f3152496d40c9949207e4064929b198208041f7859b28463c1c83f54238bae4eba783c3011e0d507e007940ca6ef0fbc51c529b830e39c40fc86e122ce03241f78021287e50542bc84a525aa0c042ca85d714923c1e51c8a45147a3c1c5214e718036025494d4ce98c2617b2365c18302fe061c03c857b0af241b4a11941483f303240fc86e4840319bc2bd93d683f308049d781f90caa01dc04a843126ee50f41bb866f26c508061f7818702fe08042ad874708aa10c2100c18300f2047c21b8431012a19542ca859d0cda19bc3338ce9040103260648187276639c4369837306ea19c418c807b0a521b2c85ec095034139c606493b3030e4fa42ae83ff0a52030c33883770cd2117c231866d1082174424680cf212a0dec2968a491ce2208c4078b59165a1ecc85e53e9817e4fa2a00c45507fe10c298bc45b0ab9459e03b807d016a030c98b514f8ae618249db4fb7a81a0dc2151c01f041a0a8c06846cda83e505214ac079004a4f5a0b7c0f92185032606486e107de13fc010940102de00ac2bc9411028216542cd836704c609d413d82951d2a3d1c6b38f7b1c9e3e4c169832b0296037c8b342958af20fbc27f838907161b34368918f28120dac33991cb07663f0c7d68f471eca0a547db4021816e00820b7c3ef229e5004013802b0af216542cd827904f650ec0b792a3028a032c84a543b80560e2c0a2816ea8034a6ca008077012a19ac366943d06e1500694d943b00ee0254a009414a87319dc33e8679175903262aa94390dc900860648021091210c2a1fc57b043a166aa1ed18f018e0a8ca0a543b8cda19c4256859b030641faa1cc3ef023e10dc2188077012a1954a1bc5950af615e400794149cef2d7c2998b3487df0fbc36f8e76a86b44a429791f2a8670fd42378eae9cef39dca18c30b045a0c8a73bd2611ced469e35188190fa6158c2398a469cef0fbc3708e77234e28fc5248a47146619f4351881710321be43e98a37285f11cc324942d874215a2a15c5730c1217b2a14c67d0cf62b42757c5631d5e14528d3c4bd234e0fbe93083eea7eb17342e382530c710fbe9fa83eea84f509459d852f1659409e3059027284b14e42998b1e8b9f11c42e743ef90760fbaa11c55b19d1508657e852f15f5507e06382aaa73750241b98f95837e06721f7c6e507de141c25c866d26c50fbe2aa83ef269a12fc25e930f091a19b4338849f094216542cd907f07be192c0ba8f95046e428c8258167016e027c0d14f95a83e2d7459c8b6516564e6c7ca8b56a83f4774a0e8810a3bb42d48ee541d8f76291451b904314790fbe1f784c30be6166c1858223046e41fc97484bca8370dcc1ba807b2819506633d8d94a82f01e403d8374a62302d405f81e726215056a06802f2827060c9eb5411a7c2060c9f0940502fe04faa07caad22522a7a782cf051fc615847f5540d862e0c64017540b83be068c074816aa29f0c441c38697229e0dc2a04c19d034203ac0f351a78ce219b42cd91a720fd501e28384bea5374a6c21b51a7893e1b848d3841908624c2e21b924981de12228d3c0790cda166c0649249086e02548d34e7786220e1c34b93e106e205fc98582ab1cee0822985c38706220dc4a0280cf05ca43b4985855709ba12e2a01c2d905554c2e24d94029ccf19ec33e8b8e8d97061c20186cb0da64c2c7339094a80b0c441c3869727aa0d42a01c67106e20dcc0e38557019e463a693c31121da0e1c34b83711a4e19ca73bc6710cda0e1c73b8370a49301e425e866d0b36128424f841908a24f649245401862e15ec33953ff87ea35229fec52f23e640ba87cc05121f141ce34090730d814fee2b9861325324bc29fcc69b04aa15d42eb85c887df0fbc21853858d364e129fbc17520854ebe2ca93af0b394fd625f84bd0d66492a9f9d1ff0ff920c629f8830a5a74b4c85a53f186f64f6a9f7c60d0c854fb62e685c927d711841ed53e98196073484a53e78a7e1b0228bc1750a2d4b0e24b92c2a7b71a44188837106e621040bf818327b54f9627e84bea0bf177482f53e382ea4f86188838706e54f7e14892b786220e1c1b851a7843a40ca8a7c841229d17ce95b91a70be54f0e09e84f4a56f095c08f8a45256e277c12b93c314894f760bc89de84af1b8c12b53db86a233bc1ae813ea5ef0dfc88e4257a34e17cc12b811f27b64adc97b817913c54f6e12b8a4898e314fc2998c70a4b71a642834257a34e095c2f9c417076612f408f42578dc2469c92d8029005a106406780cd04ae0a749e18da284af469c92d811f062e292c016841908ba0334067907d0be612f4334866d04ae290a9eac84106e1095e2e8825710823f4a2f9c3f30be5095e336866904ad496e08f807d234e00849ea925b23914f5608f91a7004201f44d893d523924f6604a8438a7af0ddc1b982e305554f56228841927a70ecc25e53d188de158a9bac31126e9095e12b85d0a79f19bc1b853cd8af608742cb53c98d3219ca9e3c31107060dc28d3d261023d423629987bd105248cc0e7d08d217d047e0e7811f162d434e30991a721a64bc2983c3110d22) (ReplayFast.packedGroup 6 0x503c54f87bd0d12049429787b509992a5635388110f564a2c25a8491152942ae185927f2822510c1008a9114a240d440c87d3289a2a12813c30b2735405e1e1804c9f0f1fac409903515213c7ea2592d88ccb1a243324c69a67a1fe2606c31127aa33ba30bc681092e14fc96786c48403080430b8a3e958f00a4a094aab8a7e3032550c17521292a7604a81a292a3061c20190bc929b3e1c94c8ca0928b1e7c3e74943a50e1b123d8d0ab25111a1e88e839d0ac9174e0eb85648acf083c19142018042080430b8a40840308042b386e3148d159e36f86870dc6159c1008ac7155614cc18590af216625342e98a8e8403080452287b10402159c305945b216628e2100c7b10ace1a1c18590af2166251429982011286252c2e9c1d70aca1f343dd85d29287159c3d890b30d0e2514299894304030c2c1008a8c928b2a144a18aa88ba7174c9cd42018c16080480b49438c16516a3d8c6df0f6242bc52547b18dbe159c8598a9326c225440eb87cd0d911b1e1b286ba8c2f0c2c94145678c2e05d437186870ace42bc3638a47215e459451e8c6914751b1e78f85678c2e05d43718687154245942b38a9d155625343d891288acf45944a28c6912862a6c0eb860b0d8e20b43e984750acd1b1e69786c727e2294a634c68122521f044168d2f223a1b041bd860b27b6296a4a2d165128a2a5455481d70d02182c450c8a10ac92abe299853918d10d5e1ab83209543185c0ba86df0d0e2a845578951225214bc3d8c1d72609185e3d88617215e514a3d8c6df0d0e185c3d89026a2cb14cc8b247b18f620c4434893e528911ec685794270dc61ec4522502b8d021a0c56847b18ade28f45198a4714761a0c697860b092e209c3f488070f625182813c6171e3f42bca324edb89fa12ea75ac30b1481264629985391321185ea33939b06160c4430b837f1465185e34386df27360c2ca13946726220c6418881410aaa1b8c522946b204e3ad47f58edb26ee014496281af05d601c405d80cf05861cfc81581e70912185c78f901f01ca02caa35d39b0ce251a625e8500a04f29142aa80cb017203342448639148e11d48135467a7360c2ca32c6df149542560ce9409019606fc84a4e619cc251862b785ec9a0b3b9c3048b588d0f1b7c0c386871a0a4b6c2518547288e14a2682c18728c619c49eb801928751a1e0c38d050d1e4c4c96d84a30a5a14a43438403261242f685e940ca6134c249eb4d05830e1b7c68293e928021572682c1870dbe518433893d727420dcc1bb801f0a4e0ffc6825463830e48dc29493e9262d51860c38529246e0ffc9f4855ca8bf0f1441b545da68e19229d8c4752761516e23a936120794ce61e28491267151662a683ff0a4d515e22d8556a8ab4dec2f5545380422902990c187264151460c3939aa89f251c0928a96a89b250454181d70a5e1592a24d3d706ee00a4a24544b8f721f5aa24c02d095a0822a22c3c7267119962478664a34f061ca1b514f8cf6453a064c0bd0ab900860108187288a469c06454478826006ca1d54458042510e0c3830b286d5106239922ca87b075c36452038cf6480aa1bd07f064550c6066848280430084a1886df01914ece0888140a62b4ecc2b1524b819a121a8f9c4a525a9432e1f990caa17f0d4c1904f11a3e61442757c45b0829166611685989cef129433946cb88a210522e9c1752535008601086e50ba6177c3654e1d87e647ea61fc5330cee47fc3de8829253642fc0ba837b199530ce1f984308d9b05d4a1146cb861650f414a943687df1fa481d93fa804317841f786e322ce00821f7c6cd14f61b3453c86cd146e1b341f790af0d9615542808a810a6640a2366c3ef1cee0c2c98a81750d9a2a1c55183c11e220fd455a46cd87de39dc365830b262a05d4a21924b08de30cca1a83f518711b2e185943d262a05fc0c182950d965104a22801f1c3a1b32619ceaf286a30cc61f5445a0961662a20c4a528811b361858295005e1b3406383972425510e1f78a852497106c1f78e77061650f498a90af078211bc371924b090251042808ffaa8831a3c3658672a87b08dc191523ba476420273bca3f147a39dc51c5433878211bc8568836a77f14e480a53b38fa6200a848c4970a5e4242783c60b200d39c61ad86ba804339c40108f070b2949e61bb927906e54ebe0b3819c8f931f243fc52998c12326a8d3c5e1275d08063fd87f90fd240ec36086c70cba4a62064ca490ba6061c0648201147e4efc66093e128524ecc29691a7146d4efe2e982010dc94dde1cb9094a6c7116c209531987824202100c18704024d8a96ec52d25b548e6233852d0ac51ca60ba90aa860b0c1418187290231431e1ac90c48ecb07bc375876505251ec614893be8ba703241f785d3218e1ec45848b1b167250745ae47b181920fbc2e990c726ee28f451b849107824b7441b83f50f624c6456d4e7789220f0423792dd106e0fd43d58e7724714d5629991f326a9431e57f8ad5168a2c448638b2ea83b1244a0e52dd878211bc96e541d878211bc1fa92dd896610948c7c7a10f5d431e1e0900f8cfa431c41b47ad878220da2e9c0c907de174c9f092b702ea1b848c7852d0f5a28fc51e8491283a1f342b18475148d1eb657c8b0f162e50cc58845d3862203242e98a3f147a1eb43de8a4b148a28dc1fa8f808f5b1eb441b83c1146d))))) (q (q (q (ReplayFast.packedGroup 6 0x1b063058e3707364b4a30bc6091b2d159e38a847a8a6b1f6481e42958d021a0c5cc42018d0214fc24b92cf0d81047e05e855e82170e2c0bf8372818f124424b8c3c8043031c2b380c700423ad4085883b018e0084520811f02170a5408580c7004208045208aa5151230fc56042018042031c8d38a40823f080408580c700420c8c83f8175023d0a8e1bf8616852b0a5401080c71d690a56063802114820a541518ac50645047e5529203152d042e3b380c7818e042c1858a3e818f042c063830b1489031e5568a550216031c3cf83110616047c51e8a4b14660dfc37e411f895e13042b7831106160c0451e886b10d228cc08f90350cfa075c408881910361fa440387d30efa15942b4852d0a6a14c428685eb0c0e47e41bd90bd07451e7e0858a5506220c2c9418a38818f1e7c0634aad82160c2c1888a5522ca042c0638aa98ce212f23cfd0a726221e7a52fc09f033d2956085830b215d1b6634c86730b0315fc2c0420199fa1b642a4849d030e1b64984869d1529042e0858201156924360c383728e8314fc0e742018402042c51f856f06460cb610787b08403042c100832d1689133634081251a5e447c266432d821608041968323121a0a5455447298922073e408880f0f7640ec0e785128a8f480c5944307a14e259208fca3b1472429c49d410b94be291408f8ac714be042c18390a71276075c3948547149619dc29992268e53429c49d81d7146640d440c87d30aca15a42998a4b08ea3032183c11f158e297c52a86770a6628e4411837b06e605d4710410b823e2b1c52f872921560c9c2b7850b284e292c33b8a3b155a125c30b911d02ea209c41493d7100e1ed40f5810b099a0c1c3a092c48e53047c5638a5f0e512ab61bd837302ea480a3d8ce390b19151e8538aac823f1ec408f8a5f147a061c25192db06e64f5c294854b0a8e0e0c00f802d274a104a3d8ce5b14be28f452f818706e60dec3d88a3a823f3e1c35e8a5f023e28f454ac187152a4b6a08fca5f1a4e3e1c35e8a5f147a08040c3927927d2149c08f86e49f0f295452f8e5b147a33f40c381f91529396e52a8a5f1a4f1b6451e4ac794be42ba36cc1870db12a562a592788db30dcc24e8cfd28c61b649844a5f958e0cb452a8a9514bd2b1e1918295158b003c5544ab9893e12f2556d4052822126c8e284dd1a4d2aa6115821b23912a8610d822b005d2a568d38c3f155219dc542d0270d4514ee29e853b2179297e8d3832d14aa42fc542853314a2396c6974a55865a0a8c5258a9314be2b147c38a5494bf2b149008a5e950f0e5c52ec2eb05ce172a4a8cf9524f10cb6100832d1491031e0c382a30ce20c44a3192370a524c4c2a3854b26ee031c4a8944690e31a74863432d84022ae4822830b052a0804151832d06aa2b244a781d710e22ab429985650f9a1eec550929a94af12949574a5586a641ba438c35506160a543cfc18721290cb6185904505460804a218ac9155a29741bf832d096314cc94d912121610a8e15184b10acf008455844b18f3e0a8c0108a8914820084258830b14b240d440887bb28862a942b38a970d2a0c84191907f02ea4b842968a570a5a21c452a4a57a426484436e4a5586be0c2c5638295222e086c1159415094a472c27a44b1870e1a5c258479f85461d9e0108201157d159e1859129065b05d4a1b42a3865a28fc52a879f065a0a8c0fc8695156a2a8c248856714ae0e1c3b345678f3e0cb42b38ab494ab0cb4543479f94aa0cb615181f9065a1e7c54a92870d2a28f45228491251228cc3b3d3e1256e05d4148876721254a262b7867d206a2044403830106e60dc40ba82910ecd4a1e1c39283948a28cc900d035204f20443ec9370981b1b845234a9585462a54196479f952a30340fc879f204e2aa28ffc77f0e151e7e66581752426497410781fd05560b948fc852d25c21ef43cf91ff0cba1632606c387204e303452d5027a4ba3e1e107886e9c731f7471c4e21a4024b82606c67d1c421a8a561c67d204d2a561008ac303f24ce4556432d94724114151869504023034196486f952a1aa2196c30b03f21a541968ccb242605d41488a8d150a294493f894103ae40d440888190fd21d9c3e991fd0a1a15923b3c7bb0fd2144ca30832f8a5a181c36e432d861607e41bd8a85151a21bc528856f0cfa49fc4a081d7206a3e1c407881910361dcc3e9877d0ad215941d1853101ce4a0c331832f065a048c28685f103ea1d9a941c67d0ade21bc0eb90351f0e204440c881b100e1f4c3be83030ad215941d185350a62039c3b394610c821b845474767858a1d9a85ec0e70c820b2c3b445678cfa399c1858566a08b08045484c0d870e12c61a98c0c854712c451f84b1208a42f485582a322cb28f4394ca33147640d4297881110321eec3e991290e521592151ca45030e4f84a14856f146628ec81a848f1022203c37987ab060212cc15183c7146d42f625890af84022922855c3870d2e50441ac8c0ca08b12c451c42a3830e516414a907f06ee0dcc9eb88410716082c9d082a29ccf1a8c54ad045265512c6185927f061612c454a94111cce2ad4813c6a310222a7e3ec856726552a562588a5584022ae2258c30b24fe42aca2182012822409c0ba830b0962297452a920314a512c654f867d152a1a9c40883230fb21eac10784b112452a7e556894f0922) (ReplayFast.packedGroup 6 0x18a42e354a9a95200baa2ed45d0b25551e2038d0eaa8b118c22d91e8a8df071ca3755438d2618a42e455418946511a00fc02d004a007c00c8fb6aa7f19ec2979084a9430114a505097a102123c84b5329892e4ca27a9cf5306ed51fe2be947e84231d5c3a78210a37b0d4c8de553d8c1a19fc844553b8c3e47a2760c07300e23b02a9cc2e5056154de22983e0aa6b177c90d55338cc6133a8c8c639232218ea9f9d3f30c911d4e3a98712aa63041c094552f820e05eaa96c209055154ae0e2836d032554a631c85c8a11f0824847448581f61212a93c2d30e2d54960888144831f071c0c755238396050aa90c07300e23742a8fc1491b7554764af895b0a7225aaa8dc0f123ad54662ba85d50b2d545ea049515837a0672a31c10d28c5544e07881e6aa23050c0a080b92a1f005c035550d88b20eb41f1400b8016542e008881e944b28940eb89389cbf15d472f5509889e1872a83d0cd050954162038528aa0707240a14171826e05c2a80c66d0a4a14a41da93628fb71f6c36254ff8ce219ac27754fd88e20f0c9a3c643268e162a1abc30906ad53ee12a94f98d3653de2be85c8a9eb1f9441554f3881e148aa78ce4121fb43f494654efa0620a1aa64c56f0fba1f9ca64858ca09341242f554ed8a92478a8c7c7e3231e420202cc0592836043401754eb8b423ec2a74c2a505320082877c1bb00f203e4877515781ea015c0e69156a9cf01ec17080d0855b040c0d3817a84170ab4154820b0bf9458e0db9162a9cb17e46d054e38aee17faa70c6210bfd537e3d5878aa9bb3d1c1958f92a9b715f490e46f78d021bdc88e5263830e498aa6cc359068d08fe11f85a4896b3e642d08f908213042408084b48997123c26554d7a2464302394c5330e515356107928ca9a73d042638f48a9a3052c0a48d1aa99f19bc333834ca99b34b42d08d60a9970c0437954c9a8c2083c14882baa98f130c2cd54c5a43a0a849e754c182925302a61c099086d236e0e688da9a9f03646a74d3981ae34e2715c0531c554cbe03a932e8edf01443b754c18352512a3adc75b0e0e018c0028242a79701c49e54363a5b20d8aa5fc30f064152f607c911aa977393c6b3814b1d2952e605d80bd0c7152de06580cd0c7152d62ff8d150ba152162ef8559290924864908da4a82b04e4278941509dd52ce09c834ca9630d2c12f8350a95f01e403e80bf22d64cfaa56c131069952ae334866b022d52a69579376a94f0bdc312865aa94b177c8d94133801e50340178183094e04caa42c5df1b565212a51c69b04aa4fb2a50c0e9013d527e2bc8594a93b416c0d152bd801e4af2a4dc569147d52661328350a92f19bc333834aa92b093410654938e761c0aa48c5c10ce5523e41281a2a91b079c0d1548b839a0e52a44d12103455216a428a34a90f148c29491e5038e0342a42c5df236600829f2c00f281a4f92a41c1bf038a067a9f2d03327ca00ba643c0bb1d4d31c60dd903e98d731c46358c86a6274c4c9f8802ea6b311f49ac5481805e060ca0d4e77894a0eda099c133022d247634e8e7691d723ac686891d19b551fe30f85fe9eaf1a647ab547d9a2a349aa3dc1bf28f34e840f3547780f201ec1bb54759f1e3e8c35f8fa6a8e7077c0d154718ab61d1ca37c1cd06e551b61bf8a4ca8d745a4293946788aa1572693c5cb1a4e41aa822c18520894dce2519372a8cb0b6416f85fea86302e4a185463838604fa69fc03d1a7d51660fe82aea8a7070c086813ca89b071481f52358f7248ca718c6772469388e20b85790b35338e73e8e3119c60534711544b820204a273ed44b19ea053c73e544b8292052c68c544985c60ac2a23c3b30821510e1a68349039204fa81ec5772079047e05c811ea8674c5c294463d85d618f2a0ac45f07b9504e26393caa823100c21848d391a63432a07d1c7272e196aa02cf931f7e1afc7e153f1895606149f893630a514fc629185250826061483653e9830214929f2d2bd0306045c0ce815d27354f6e96c8320a7af1a6c9578672a7ab0d349d2c1110ce54e8605d80b907294dde34e8f56a67b180c31282a8a613165c3378322a5b30c34187802ea55f0c4c9574335866a19ca967c0bb017a18f281ed03d0bfd4abe18a802ea533115424152899f5e3eec1f48d688007014c001528783ae4a0a863d0c728114a0e237856898d714e46355255a6ae0c8c186802e97f32ff43098bf8a42306640868168a38b06040ee819ca36b1a7425383150ce5431634e90c4a34f026421a5165826e0d1a4cdc50924aa13fa4ccc37f16d5264e7c98f7b073e3bea4c8c991133214fc4c94997933614bc4cb514186fe2de2617c46f185d427684e81a0852b19dc14a5121817a03340f3511f83be450288bc1bf0729431e0e0819ca17f0dfc566503d8aee387c2bb860308ba08a415d864f207942be35c8f9e8ec707d43b14f8788de3e1a855c5332865425604681a2a08b12ac292503d8b2e0aec2eb9054a04f11bc5834f8787823fea78fc37f09613ad604682bc9cb71b5c3394e378aee38ba710d2371a1e12a420947158e2a49ea6cbc37f0725349e34c85c8987b13c48da84ea981b15bc9b44ac585222b125ccc1870a511bd632086f4958f3c7c8214ac587e617c255ac0bb01720e5a556c24d069929562b785ea90d30a3489d82868f3f049474a476785ba0e5a38ad29728c1)) (q (ReplayFast.packedGroup 6 0x3fc0158017004650341b68daf0a1e351c39e87430f360fec2f388ef1b6607b4b0e42b385aa373422e8dc308c237041d584631b920b346db82c71b720b4c6de80ab01520b0c07f80290c5e0aac15882b306da36cc6d781ed1a8e1cf4b0ec6eb006a439a8a5c2d51b9a000c22b914aac3711742fa92faa7170b5426385a127155866221844d089237146e08dc300fa1fd2b0bc39f1b79571eae392a0ac2b0a0c6e5511b85be446ab09c15d221d583e86a8cc28007439c0018dc52c170fac6df55b1803601aa070c0e121cd45beaea8dc48007000c6e54895865622521a7c44b22de3702001c0032b6232fa001d5c31b6a014c0d28dcb069e36f40df81c5039a582c6d88daf1b92037403880031b8245bc6dd827f1b7236fc16380370ffd45be22784471b9a45bc6e14003869e36f40e28daf00e206fc6d880dd039a37240e48dad257e582c6e595c31b6a069422584c70e12000c83a8db90e0e44e4b0a516f875a2112404c39f1b610d3e1a78dad037a36c46e58dbb04fe1d561cf8db8869f372c06680b90eaa0d3c8b78dcc8eab570c6da832b05a6372cb0988091b62037472287552c1d585613a8db2ac271ccc86a95c31b6a0cac6e581a519d6225406f960f9b6609d46dc560b837e07246d8814d1b59574610482b0aab715f42fc85c8a39b037c873d5df197d20260de81bb1b5a439c6d7477baba236f21a7cdc72c26372c027834f1b6206f40dd81c1037e36b46d78dc91b7a570c6dd8db52c1e09fcb05877a869f372c6dd834f04da36d21a7c0cd028e584c6e5814d1b5a36ec35c88091b8203740d2804f039236f416b81c31b5e01c438d87590f060d3c8e684c10a0d4736aad83d29013137c1ed8505075e12f21a7c59f0b420d3c6e0477b85ae1afc03881a5019a1c84404877b0982131c30d91cd1b81584e6e39611889a113c2248dc11b9255346e1560f819a02e431f827f1b7219042448dc4ac1b57ec65f560b81be36e2afec0df2bf9570eae18dcaac130b2cafe560784ca36eab02d60121ed580e23083e2ac0300d4ae4515f81ee457aaffc43d07520fe2afecdcb04d236e2afdc26b1b75092613f8dba801b06d4028832b11561c6c8888759001a0922455c007001222aaafcc2c305b60b746da8dbd03ea0cac9c5c2490e624e2aafbcdcd089a113c6e095f59b9257ce26c8dc68b6716cc6e553a5821e4e92af8c3e91b8957be0a3814d2bdb04f46d64293858a0a4aaf5c1cd0db617e48bf55c99b76097c6d94787ab9236ca3c2c7850f0e41d486a81292bd30034121464f8b3e18ec3278dca80af015c07980d0a2970b1c1668db9229636daaf3c4570661579696695e3887e10f42218dc11b863734ae3950cabc30eb482655dfab62372aaeec15f1b8d576eaea92cca2af112c8ab8dc8abb3003412055d7a63a16843c390d5273957561f28dbeaba70cec6dd55d1866e36eaae7c0530e42207c3cd801107f518661b486bd017a0b8c15988ef05fe179c317863f0c32373248dc073123557366db95cba53a36ba8abc445087e370c6e2807d22ad1da616380530ed1572613b8dbaab8f16c46e555c584be36eaae1c26d1b7557060e495bfab76050cadec4dd1b8d56eeada8dbaab730bac36d959b0c79477e21f844d1b8a37348d186db26fa11fc8ef55b7834a56dc6d8917702b6043c0868daf036236f48ea80bb071e4e6c0f155b7834e36bca2995b582c2371aad9c0131b8156c61418dbaab5f137c6e3531d8b420e9c22683d29a47348c24452c581ce4ac2899d38b22664b122d7c5af263956b6ad68d8307d23feaad6c3e507ce366aad5c2fb2ae145068a08bf517f601345ff5141a282569c02695a986fe2dc2ad3c37f16e551b6a368a74ab4b18d414755a3a2822ffa5d3d035174d56862b685a6ab3f13a43395455892e5152167c073059d563eac782bea38306bc83a873f0e9604a48e0817aa9ef187ca7b559d86ee07141b8559b8cde17dc42355998ce60da43015597841e0ee25b7c37f16dd56562ad94af01a1361e1f483e51b0d4f2624d93c8ab270954146521f8612487a46cc4730ad1235e03d88d928fe235aac8c35321754c6e03b807b2635383e1168e0eab1f005401282fb047151561fa94550a2152be06194aeab13030405f807b00f251dcac442cf859e1dba302c07d00f61812ac6c66b0cde171a460d26b1181562e8cf86009c8f052c7235589872e0dd2738c6911ce1561e371863899a319ac6685585816a0054035437980f601e41c38378a8ef0c44a3b558380fa01ec301526b80f601e49355151900245446a355498d2615f4aa45581a4ea471c21a557f805a00ac18d557da19a0b02abdc02b0952063e294818f0a4555e604882c101f610e2abbc2b505ba0ddc0e280d0aaeb00bc0c6941aaae715dc01582a1063248748c9837708ba0634208525980f601f48c9409d85420ee415f80ed013936160bc94c308a249646c25571844a0aeaab7c3c726dd55b622e915aaac7558c58d556b81e244ea2d4d3610b5155a62e885e4aacf11d45945565820206dc0945563878e2c22ab0c51f20c104ae080812aaabf1f642c9555d8c0e4872aadc011048555660da944aaaaf03dc160499781da068a4c8c991132e267aaaac69b06a1554e2be85feaaa315f431485feaa9f0bb4a64554d89b241aa857cffd215e3fea447d269111d552e14e8376aa93) (q (ReplayFast.packedGroup 6 0x1d5439f8d471b91138e1fd802b07b6139c35e83431b9a1124011801d00060fec06880d30b5a36d4029810d1b5e01c408780a90982138c6e481b30a1e02cc3b8854489cf0d0c6e684490046007400183fb01a2034c2d68db500a604346d78071021e02a407f85af1b82171427184e71b9117161a18dcd08920fcc011801d00060fec06880d30b5a36d40868daf022202a407f86d722fe37222d7c3431b9a16b46da85a10fe10d0e00181b11b7a16b46da810d0222043c05485c50b5e179c1a186730bee566c6db832703ea433c69ec75722160a5a1a1c5c5000606c46de8343072d16be2e283fb036236f4088810f0c7a16bc6e547f18046007400183fb01a2034c0d88dbd0b5a36d40868daf015203fc22286d71b921d540d38763abb636c23aac071103a0c9cae046d780a601c4273c1b309cd1716011801d00060fec06880d3036236f42d68db500a604346d780710222043c05480ff00561b5c36d86731b9206cc21e8dc3088e139e059873f1a8d10f62fa914a87f70fec00180e11b8a577c65f80dd1b62584c6e343fb836236f41fd8dbb067256da1fdc01707f611642288dc11b8a02f41f48cbf2bba01aa1fdc10d1b5e01c4054843b0b5a36d402980b30e7e02f40d88dbd01fe005c6e18d471b92117c22a8dc11b8a0fa465f95c1026201aa0d8c10d1b5e03fc2e2843d0e7e06c4231845d059a37220d8c43d0e7e17143bd810d1b5e06c41bd85ad1b6a01c4088810f015200a400183fb0b3e473c6e087551b6e16ec27385e70bf237246e1844b0a1e573a3aac1b1015203fc01581f51236241c0bd84450eae142c6e1910b0832179c14b44e78b7617dc2fc86730a52139a1fdc023003a000c068843d0e7e17143bd810d1b5e06c42d68db50222043c07f802b0fe246ec1fd8dc31a7a46b483443fb805617148dd87551b821dec0868daf00e202a40d885ad1b6a014c08781110046007400180d10fe21c843cd837b01fe00a41d583fb0b7635f46db43fb80a6000c2f383fb0a16139c33985f70ec5139e36a84e70abd46ee2e2877b021a36bc2d68db50056043c0888023003a000c06887f1087a1cfc07f8dc9059a36bc69e914b8a4a106269ec0530bce17e43b1c7631b6d1fc63f88dc90896111c6e08dc32c06586cacf47f180061d546e0843f1b8a1fc42228dc28fe334f423f936326fa188433984e70ab91d562729602887b17143bd810d1b5e06c42d68db500a601c4088810f015200ac05987f11b921d5421f843d1b82370c27291cf2a191d56015810f022217140868daf036201c405485ad1b6a014c3bd80b300460074001843b01a21fc46e48dc5259a45643aa8db09a7b18dc31d85f50daa19ca3f8c44b1b82473c9cb477b803a008c00180d301c2034422b8dc48b8b04346d781b106f616b46da810f015203fc00e80230052000c6e685c501a603840688dc508a611542288dc11b92370c2d086bf0a1e1dec3f887972a12202c2f385bb1b6d1dee0708dc508aa37242288dc30a1e1cfc0bd45c59b9a04346d781b10b5a36d4029807101521dec69e871b0f06171426095af1b821684716d50b07a517160868daf00e202a40d885ad1b6a014c69e871f0f8a00ac7168dc90b8a16841ef8dc08b8b1afc05495090bce1712716cd3d005646ec6e08dbb1c5a56d4a914e2d8b5a36d42d0810d1b5e01c405481b11c5934f6087810d089e11342248dc91b82370c271950c8ef737342d68db500a60434015859f0ef61a6434985c51a7a110c2268dc5209a370269ec5e70b3e37346d781b100e202a438f80b30f8a1cfc30e86bf1b9255140d880ff000646b42af45c5821a36bc0d8837b0b5a36d408780a9005217123bdc59f1b9a04346d781b106f616b46da8111021e02a401486730afa17162dd8db7123616f6087810d0056113c221844d1b9237146e084e3209916ee1b982b08b5b574c088810f0052096c2d68dc10b6716f42e286728b5b0444087802904b604346d780a90b6657ec65f95fd0b5a06cc6e484552be116b605695fb197e3734226805500e216b42dd45b3ac1a008c00e800301a2034c088810f0052096c0568dcd089a01540868daf00e202a42d685b30b7758043ff45b38046007400180d1034e36c41f492cc8b5b000c0a381430d3219cc2d68dca81530b0c2dd8dcd005202a43bd85b304b51dee05496071b720b243bd45bbac1202a2166cd471b8502b62dd94908153028c16180ff0056005c00e80230052000c6da82d505a60b1c1668dcd1b7a36e46db914b1b8a02a469e80d100ae36c465f9377281a0db46d780ad055623bc8a28db3255618dc6e493eb022212ac6d68419029a370c89c94931a8d4fae8e782b2815b36d41668db705a636f49bb836d0056008c00e8017281a02a416a8dcd0052000c2fb80ad1b9215042538f5909ce045a2a0c6db2bd612ac2af40ad9b6a0b346db82d51b9a17e46e185e705a636f49bb836d1b5e0b1c6dc80230152007469e8db12296371405880ad01fe00ac2b0850f1a8e1d0c3cd87c707f615041d584c127d637029bbcdb5058e36e40018023058602a402b8cbf05a636f400e914b1b8a0b346db82d51b9a00ac01482b10bee0e3c45d831526ee18a4b0182b387d23702054cdb505a636f4161800305660e5416a8dcd08ba370c2308dc10756118c6e4801d059a36dc1638db905a636f405880ab0152) (ReplayFast.packedGroup 6 0x4b3465f87ed1b610cc66dc83431b7a47340088dcd036236b40d780710252370405480ff0006444426084c71b92118c198434382ae4734ae18db507f604a46e081b11b5a00740118003087610fc0688dc501ea4b3465f8e451b61055e8e680111b9a570c6da81b11b5a06bc0948dc1015203fc0158003019e0bac1728dbd1b6e0d0c1f1817b089611142858dc91b86106431891188023570c6da81b11b5a06bc0948dc101521684226801102ae36e48e685ad065616bc6de41578022033c0948dc12b8636d42d081b11b5a06bc07f800305b20b746db8dbd03ea57e4195938b098220146e487570e76055c0bd401182523704ae18db50b4206c46d680ff003a008c001801101a603840688dc508aa11446e491511b8500460948dc1089a570c6da85a1036236b40d7807100a202a438f872121aa1e242d685b91b7213a40098cbf002200141e981250ffd16e60d88dad2b8636d46dd81291b8211340d780a900e2014438f90d50b4209c49ce8db28b5b04a46e0844d036236b40d780a900e2570c6da85a1103916ae0948dc1036236b407f801d0046000c06980e101a2371422a84511b9235446e144e788aa155a1fdc1b11b5a01c40d780ff0152014487043e3836236b403881af01fe02a402887190e7646aa094c4e70b5a06c46d6802b025206dc0d78dc91b5e117c1f141298056008c00e8017036236b41fd832b1b7a02a4273859f025216bc19380030b5636e41c7940d0fea3714070839700a2246c6db929d1b5e045c03884a7103e1c7c0f687c51b6618641ed45ab89ce16ac2dc85bf08c202a4094859f036236b41fd832b1b7a16bc193802b002e0074011802900060e3c7ac83da8b5702a48e6812909ce167c48d8db7036236b41fd832b1b7a16bc1938dcb0b561da403895ca8b57139c2da85ab1b9a0fec193802b002e00740118029000619046e2904d1eb20e3a2d7c2dd05c636e46db91cd123504a6873843b09ce0fec19381b11b5a00ac00b801d004600a400181291b8e0534b088db11b9a34c42df85b91b6a0cac6de82eb01a20e3c7ac95e482530294057843b09ce167c0d88dad015203fc01583db098216bc09445bd9b7a4ae46db45b7836236b400e8023000616da273c02b09ce0f722dbd1a501f636f48a1832b1b69139e1fd8327036236b405480ff002e00a406780bd0876117c22c845304b637246e18dc51b6a06dc03a80e1065636f427390eb028e01ac8ea8cbf029a36c2273c02b09820f7a1fdc1b11b5a02a407f802b07f610ec22f845908a637246e18dc5036e01d4070911109820f7c1fd845f1b9206c46d6843b036e114c6e280e1015211646e1807500a21c7c86a859f1b9616dc1238db487f7439c1fd8db909ce371401583db094e13041ee81b11b5a03fc00185bd09b237240db812f20ea171436bc147029a443c6d845c5a39a167c0d88dad01521d6c6da85b30b86044c6e68daf089e4f2a2dec02b07b6129c83c81b12be613ba2d7d0750eb616b66da84f98b6e372a1fdc4e71b8a00ac1ed801d0046000c1fd80fb223657da273c02b07b657d4070802b07ba167c1ed84a7098206c46d680a901fe06dc220911100e222ac6d78db5022616ca1fdc1b11b5a03fc01583fb05b60b7416c8db51b7a36dc1ed83dd0982167c9c084e38e62330a1fdc1b11b5a02a407f802b003a008c00180d100ae034c07b8cbf1b6205340d4876f00e236bc1f1c113022a0fea1a1c73d0eb207d414bc32b048106c66dd95b503620a5c6e680bb05be36e41758dbd00060e7c0f38db0852f06c41f18db905b20b6c6db8db5052e1d5c1a1859f120d0d0e14b875703620f8c6dc82db1b6a0b646db81f52b6606c40679170852f04346d781b107c636e416c8db705b636d40fa8343019e02a407f802b22161cec14b817b0bce17a428584191b850f8e2718dc107c636d40d880cf0056094c1ee44e387c636d4aef8cbf009e04346d781b105ce36f41708db7239a03fc2268d7c87c747341a181b1019e04346d7807100560f8c6e4844f09c632fc2748dc12332473427344e9a39a1684273c4f90f0d138e1a18053021a36bc03880a90e361e0c38f90d50006138c6e085a1002620740088005064e0f4c3ff84c1028e050a271c1b1019e0444087802b07f720546e543e380560f8c221844d1b8a139c6e043e3a39a0d0c0868daf00e202a40d880cf0056000c2718dc10b42207419395be868706c406780bb021a36bc088810f005606cc6e495df197e0d0c6e083e91b8a122432a8dca868713946e5907107c506c60868daf00560fec0d88dc1068606cc6e484e389ca0f6a1a1c023003a000c1fd80d109c636c496683431b9a457c6dc86410886034c2d68db5021a36bc038876889c70d0c6e685bd09c5139e272904c89c704346d781a707f606c46e0802b233216b46da8053021a36bc03880a90046007400183fb01a2034c059873f036237042718dc30222043c07f802b123636dc0bd850b083217ec33984e91b9616d41f141b189c6370c1a18dcd0046007400183fb01a2034c0d88dbd0b5a36d4029810d1b5e01c408880a901fe00ac2d0844d2bb636c40d380b30e3e1d548fb881f0e7e1f146e4914b0022179c1e9861d0a7e05ea271c3431b9a008c00e800307f6034406981b11b7a16b46da8053021a36bc03880a901fe11242718dc10b42576c6d881a70166)))) (q (q (ReplayFast.packedGroup 6 0x74001801105be456200ec00d004a0054013807d1b86372c2228dc10b624e62008cdb11b72585c6d88cbf0876000c36d855d00221d1c6e184452be63702008c003257e36bc36d80af0876157466384c10a1644f43f9400d805604a46e080111b5e044c08a800d0876113422584451b9a37246e1851f083217d433986d50e8d00360088daf036236b405480ff003a008c00180571b92047c00680a11b9a055c23180d101c23714966916101ea36c46dc8cbf029a1d22070c1292baa3702050c1291b820e046da85a100ae372400682cd023e06c46d680a9003a008c00581a91b62577c8f795f1197d003608f83811b6a04a46e081b11b5a02a405082471b9a16840068dbd05c636dc483875f0f124c746df40a1819e047c1c08db500ae37240948dc1036236b407f80a101c247346e28db90b6e0b7c16c812f1b9a36dc39985a12c1d091e08f83811b6a06c46d680a901fe0bac1728dbd1b6e06d41959152823f0e046da80571b9204a46e080030982047c07091cd059a37146dc80cf0b6e0b7c16c85571b9a36dc2d08cc319ee138a08fc1291b8206c46d684c100ae37240088daf003a008c08f81a91b62577c65f824723de57c2123c0bb019e41840c28d80823f047c19384e91b7a04a46e083d1070236d40088daf0152246c94e8db6823f13a46de81b11b5a130402b8dc9015203fc00e80230006091c08f8dcd02ae118caf383fb0db6468c3b783e31b62193ca8f961501f913a60948dc1036236b426083811b6a0cac123811f1b9a055c1e883e381520e0440e8db4823f091c1c08db50252370405485a1103a04a46e083811b6a168430380571b9200446d7802b003a008c001807300ea21cc6db8dc308b6147c20c80d1023e17ec3ba4247870236d402b8dc9002236bc0948dc10056000c067824700e601d46db8dc305ca147c20c8dcd0abe17ec2d0877510e5091e1c08db5036236b402880a90e361d641238dcd05ca433c6db42478252370405485a1048d0e061c082db1b720b9c6de83e31011138e0088daf02523704285851f1016370a1f1c38105c236dc03980a905b636e48e681b11b5a01441738dbd036a1c843cd82e91b9a033c02b8dc9002236bc0948dc109c613041f190611b86142c40544e387020b6c6dc91cd036236b41738dbd036a0b846db8073017602a407f800321d6051c0f34381ac1a04a46e083e907010fee23186db1a750f8e22d95608703015c6e4801d0046000c6e2845501a203d41c08cbe873343dc01b8dbe870304a46e0834387ce36fa166c01d0046000c06980e101a211546e2405780ae0786ae18db480af015c6d882cd1b7204a46e083991b9a16840d88dad015236ec0f080dd068507860db84c70015015e1668db9025237041cc8dcd0b420e040d88dad0006078402b85ab064e0cac1c78dbc870304a46e081b11b5a03fc16c82dd1b6e36f419584e322c507861cc8dcd059a36e40088daf025237040d88dad01fe060c0f082dd1b7a0cac1c0877922c507861668db901ee04a46e083991b9a16840d88dad036e131c0088daf01520074001805701c237148778dc3100207840a3878487330b346dc81b11b5a06dc0948dc1098e00446d780a901fe000c16f877b02ae43ac8888399028e0c9c1958db11b7a03dc1c7818303c1055e0088daf005600a403980751b6e055c6e14399859a36e416f877b036236b40db81291b82131c05480ff21d60534a8f834384fa32fa198c5f92a710b368e68057836236b40db81291b82131c0088daf015200ac014800b0b4237346e5805700e601d46db8dc305ca055e22e85f90562063420c4057836236b405481b71b7604a46e084c7002236bc08980ff21d644440a38dc7064e1ae4457400ba3ee002c1e94011825237040d88dad00a202a403881af2b8636d402b8db9059a47342cf80111b92131c22587210f1238b2008c3431b7a008c02b8db902ae0074001833101a20b340088dcd2b8636d40d88175295604a46e08dad0056005c36d8399088a10fc8ab8dc31b8a4b3465f91df1b6217343f6864d064e53941f14399802237341a18dbd0db6008c02b8db902ae007400191cd066203440d88dad035e01c40ba8051015203fc01580170e321cec1fd8327073250340bd81170a16129c08f43fb80e2570c6da81b11b5a06bc02b8db9239a0b342cf80a910390d0e02b83431b71015e0088dcd2b8636d40d88dad035e01c40948dc1015203fc00e802300060b7c3bd833101a2015c07b80fb197e36c46e2814d087e504c3b78dc9064e0cac6958dbc866300446e6812906623702166c0111b9a04a46e082cd0663115c8b742cd9b7206c46d695c31b6a0cc41958dbd064e055c0ba802b002e00740118003059a0f8c00886d11b990b360948dc1036236b40018175295600446e68db902ae0cc419395c31b6a0cac6de84e91b92131c011801d01a247340d780a900e201441fd87210f8e1c6439d80ff00560b3435e85450a16143c6e185f908310b3696785f9059913a6011801d01a200ac00b80290db64e44adc8399281a3d642a0837687f706c46d695c31b6a0cc41958dbd064e36e40ab80111b9a05d40948dc10056005c00e8023000610ec225844501a237246e186db272217e41f1c399281a211a198cdb902ae570c6da81291b8206c46d6801d0046000c1a18dbd066210ec21f915701a2) (ReplayFast.packedGroup 6 0x472c1ef4717895612a48254705944a078c77d46db8a66228236bc533260a144a327c47508de305a31bd5671641189e6358ca28c3711c46674619805a0aa415782e50e71171601e80d7258e05ea2dec35f064916e615082be8b6f11cc32145af876a105a2d6c2271b1916ae24d849f2945157ea9d947f20a64eaa2abc135062240122a2c61f29b5150e312919a8a830f1c2c541518d52054439b881889f315fc1ec85c689d308948de44e584624972271c07d08b64baa270ce931c9a052c6b244198a5e31f21fdcc670a72320a1f1cc85155e323a1ccc02b08210e3e0e39456870319a4338834a869f56b41f58d8e868715f42bb85e4866b0fd494a8514856715b49a34293861e497a124c6090c85091e18881228483125c3a041e18c164d020dcc40f0bf9055e1f994c28253554c15d8607269d048e91b81231731049e04c8d8c824751bc98b4115839a157207ec2a10c05038620386028137026c05d80ef21160aaa057c431086e029e077809a80bb025421b40378cde199c1a440118452397a006c44103721c5a005c2eb25d900264b6837f12fd001e07291b8800b18cc31d845d0c05000e03b8095290100060f08dbb00020b1c6dc827f1b95000600280010022370400192cd2bc61104afa40038002577c001800501fa00246e18db1002237040058dad197e001c6da800d0e021cac872906b24ea13042cf95e90fe500260058dad2bbe11242238008801b01740064007ab92002c6d695df197e05340018db9000a034c89c87010ec200dc0038db6806f017400080111b8213e4818400380ba0004057800b1b5a001406980bb2bbe32fc00180fb01ee58646e28db11b9a110401b814d1b9236d46958ceb1b790176000832700ba36d405384411b9200446e095f32bc5029e0058dad000a577c65f8dc5259a03ec6d887ed1b71017619380111b8202bc0058dad000a034caef8cbf2b8a36cc01b8dc5259a36c40a691390e021cac09684c1229a372a01bc0111b8211042218dc91b9a170c08a4011801636b400295df087e11342258dc5259a00266e680111b9100060048db50252001405d80030002051c6dd833704be2ad41c7925d2581000602e8000800f07bc1494001825200246da8001000a034caef9605197d00060058dad000a034c05d95df197e000c0398071014e00040038db71b5e018c1b687010e56461c0934009abbe32fc1238db303da0014069812901c21c048728241064e00243b080371b720a4c6db8243001636b40ab929d1c5606bc6d74009848e36cc0f680e10e0243941208129000a034caef8cbf009e048c004871681c3091c6d995df197e00d40058dad000a034c0708062848f36ec13c8dca801301cc03880091b6e36bc392824080bb00140058dad035236c402e92cc82af002c6d6800501a6577c65f807300e2029c6db8daf0e4a437201bc129001636b400280d32bbe32fc07b8db103524374193803700e601c4ae64037801636b400280f71b6206a406995df073232fa006cdbf2bbe32fc01b800501a6577c65f800d00060fac03192cd02ad04a609481e08357049c86d91388253002c6d68dbd036a001406995df197e33ac0058dad000a577c65f80e1829a36c4b0592cc814315842a1400b800a002c07d8dc501c2577c65f8dc709be0aca005c0e1014236e40d58db501c2130400595bd1b91002e16380050896002c0d687628017001406995df197e04a400541ab801a000cadd95d3027904a612395f081c300340018334814356bc6e04005800a371402ed5df2c1632fa002c0e104923704229805d2bbe32fc05095c31b6a4734001800503564ae46db8dbf006e04a43ca87050eb2018c09190ce825309246e084530252167c1ee83a5069e370c6e6800300ba00140d592b91b6e17a41a183f903eb106c8c14129869e370c6e682491b82114c001805d000a06ac95c8db70bd2570c6da81f501420b1c69e8906800b0d3c6e1807504923704229834300ba0284ae18db5058e47340018129123600142de41298142570c6da82c7239a0d3c6e180752bbe32fc027834304923704001859f2a6e36fc6e3803709be1ffc36b8dac800b0d0c05095c31b6a0b1caef8cbf239a013c0068003103e2074002832706561ffc0948dac835736f42298003036a06e40d58dad1b9236c427293bd22f50d3e6e582491b820eb42298d228687371c21d82491b82017400196111b9a0d0c6e48441088e37146e190f124ea189c2444343ac22373412495c71b810cd6add813e82470c9c0068003028e048caf642cd82ba04fa123c5a1048d0926aef8343197d091e0708dcc814302846dc41b18f8a186a0abd5ef1b6104a60a3813c822b4a846e340ff8aee166a070cdcb014236e46dd80e104da36d413c8dc701ea32fc6d980bb016236c432684570d7203fc08f81151b81047e2d888450bca0ec42cd41158d720b1c8e6800d000604542cf83d10c6e17942bb811f1b5a05344069139000e334a08fc161027e04f426b84e1066904560f682c7239a0034001824321ca1c0489c8147029a57bc6d68339027e36f426081ab001503fe006834f1b9200448df8dac81c302a46e540b181f202a632680a588ae1222050c2491b95015e0d692f8803b03ec88d40119b6232fc0a680a5015e02c4008805b1b6a00746de8d2b064e437200ec0a5015e016c6758db48023)) (q (ReplayFast.packedGroup 6 0x1a245da4ccd90460e749134cc78cf6125c2978d12992331ac6484c1588ea11c460a461d834e18724b6c0f912d9207e33f881e852f0b4c14b4cc3880655ea65fc6792b412a560148a94997b11149da4cbb883a57fa423c0fb108d13e634c84f8997306f4b0942cd837a0b32659c35f2685328e2be9542982f0564a8d4b5f85ba445a5aec45d29c9016e02d94e696b701bca9041978386065a5a9c45b28e12d2e251948696830c549ea4b35888642f2593c3ad1f092c1633d93b6952b005c9f8496583f22a5249ac017220d095e2f3825691231484974488f88a620923e2c5fd0c061184680471fab4a0a321c7c51f071d187606b81da8c1f06bca984345803600ac09e80b900d50cfe015802d067e04f40a080cb07b2096a19fc33f068a472a29bc72f0eb257648ed401383da004c3ac876d05aa14dc9628f7a8a6f0fa46b382811f8114c606c92a70101134e3348ccc869f56b41a78ff489173d8c7d544798cce19bc39042ef83ae24d20eac3c7111d05ee9e887cd0f9e1f6440991d926d104860ea8b5b0dc204845ae8b4116be05ec3078b5f05de2d042b281211c622d72177c479162e0bbc5a581210c222d7223cc1d516b61b840908b5d1682075c4b290a7164e2d7c236c539073a208a183c56321961442177c9df03aa52145ad41d588f211b4245830703a20bbc0ea448b9682074c183c48b060d11b65a0846d0916158c29685370a62134a30dc3a11d4911e65a0847903b2122c2b442ef85de29140908b5d13be18fc948861a891704842458b5c83ab2244449871f0f8a0752183c6c9168107560ea8b5302422d745a08307162e187460b8b4a8c3b4d84a2d8811216a18720eac12116ba2d0486088170df2328c4ef8b35160a29141d081d502f12cd686088170df211cc59a4ca3968204845ae90c110321f4c46c8b050ad2119c9ee8a4495e3181c9fc430795e22c9c183812116ba2d040eb86a910321f4c3644af182422d745a0867b0d46205c40c86f90fa62bc4a178b04966b0e843244af182422d7433d89df02422d7435188190fa62d045788569228e2912578c4751681200e17681d588ce1922090c6df02422d4c3718b5b168211d45af81d50cfe18348448643100614e459345a98ada4c047c48540824304843718b5a82431b7c57889df16822d7c6598b1708ea32e459a81870b522c14a8083c124762c9c96d84a30a5a04849838ca28b532d0423a89df148a0264833819f169607442d44cb9948a2d0429993b120ce2d2a659cb4108ea2d7c6598b4103aa158c3e887cb0df240ec324839b223a417c27b8b2699672bc44ef8b410a5a14cc67e8b3490072d7c5a087f9100640ec3e992f10ad244240eb8cb312c932de29c885683ab0d6c0ea4151824a0542651c68315b5323e8919038990b07f4a9c48098d061dde29988568c234d8484941d596be2d040ea852d0c1f14e429984d3990a2c9a0eacb5f15b634bc414882d10261f4c647896506ca40d45ae417b8a5a2d7c33b812189a613042aa812110122d6a090c4d31682328c090877716b904865a0847512ca1304090817b0aba115489081d703a905ee5a084750c7e02e40e0905902f6075678e86b91df105ee0eb8b4082432d0423a863f12ca13042aa850b16be22444498cb70aba02e40d281c10396071ca5b90591e323ac476a902303aa04840bd860f0c22438a65bcb4108ea118c22f8455201a2d4c2ee90209947328c5ad84d3098215545a08b5f0eee2d7465b882d11122c5c24e8eda996f2d6c5af8b41277e44745788b5306f644241ae8cc89947134c260855510131b8c5a08b5d207220645af888924c22c5a269c8090dc62d74522880919462d045af82fb09a532ce1bd924706222bc2269d0b509a6206430387d32452196a651c809164e176c65185e316b9328e5a98b4116be4304411881906f61f4c9e88b0529ae44240eb89df0d3a2bc44b28311004204dca58812690132c9c4048b4b19462d745ad87771681328e3478ca309f632c62f086c699472d6c5af906516a6405441687d312ca323e2e98b4090132d6c4048b53164e2d0423a877716ba323c27b8563162e4d843e64c8f8bba2d045af8e712212215a404cb5f202a15b4a9e8809104e1f641f2858a900f0c04403491b923639aa30dcb050c362d6a642cb3515e24b6c4ef4c8387ca241a323c6c3210e191a634d1370e1d319e306867f0ffd305e0088a4492db115c005491b9f12162a483c56d0b450d3e1a79008915f1e1c8188370915722ac6598613197122ae305860d1961228665b8cbd0c1232ea423c45723a108460f6803b0421207e2b986130b490df60d6837c902b101c30186010cda1b3c291480da90e1034068854b8a964fa2405c62923d120262b6901529ea35ca29ac60b0a6a4dba402c6030bfa2006172863a8fff31a432147f581ee079a3f9d57f23951fc63068e4129ea16923f6c2a704191e1e173825a8f0b0b9c0e283968f0739943eb477b841e411a3bcc549094648fa3b8c56b0cba4ccc2ff476980a2013c0aa45c1806e172218dd1750c05081e26e9462815b09542e080ad040e0c6a3b1c3c50786301a3b0c4dd2a45026e2bb80e101fe4d740fe8049056e026a3afd1cb07b51d6e30594608eab11442084741888e4b2a39fc04903411cee05a80bf03c91cc612690c48c7b1c7431e83708e4b48ac119859a8e43) (q (ReplayFast.packedGroup 6 0xafa86cc6f92a9e1912801c17929863bbc07d92d09ff33c248494ed1aa92414c405431ba0063fe42878ed08117003ca82818d247e101c1b6831b0c02468c23f808b0869433e15093cf01f943169318b98a17b19c45cc50bb86be41ba843d08706da5412844c46322d5421e20380e10c0215f48c55067a47e551c336840701c254ac2935061801e0e64a79802ea097497418581872a8e1cfc922943aa04719cc808c00f22e9403631494daa01713948025009811a3b52802c00f1a1648dc14e83989feb31c40d141ab81be06aa2e7c5cf0d453eae9d2813e8c2f15cc30b423384660b027c4cfad1e8e16847e14f85883a1442554caa906453da66868d690ac235927b1c5391f7d246e1e2856d12353d4e28584109e3b089492e423d8cf2182411e4eef81320b0274fd4dd1d293a2e185890c9cff12f433883209c7f136c336923e9b3f0a9c1bb4843854249141ba866f06220734868921c8a9b15344264835906a367c421900a9b2714e49134d8784c655a2172c5fd0c060b94a964cd385c6334a41ac8351b0e364a5e0c46f08ea2f02658c4fb0d1e32c22f5c5eb0c8517a67f98fe10bd23da20fdc57b03f6165a0bbc4c902ed38ce6ee82ba9bef01e471f4dd7a84e38cc5974d519aa237fc0738df69aa3036406d8f789a571164aa0906a99ff3ffc80883e520412476073891c991301bc03a8dd6989701c487c451b8a36116ca234b9b86e240fa48ec0e51ddd04a608081288ef71a742788cff0ce21dea42fccab1912312ca118c2690b719ec5cd477b923a52a2361ce7f1d3e0e7c74546218ce60e6625584a9005d0b3e3368d50825306d416740b7816e04a42be8d2b13c218843bd4129816e26c44e782a1243a53843148f1c816f26c44e782a110be216c36180fd016e02e4ace831902520bec76a83b91b0210146844129939e26c415086c3243a3d4c07e89e10252001205bc9cf13621b0c90e8f53073217d407e82a110be216c1cb80d106e20dd418c80b703213d4e31686251e3b34ac4f046c3873226c44e782a10cde15f41b8959d1a560e5c4f082eb0ef50e664d889cf0542217c42d831111e60dc41c18399077216e407680d10bea160c2be8d2b13c2150c78e86008beb03f422e921c8733273c4d882a106220dc41c188f310b617d407e921d08ba4b5c1cc8f8900090e664d889cf0542217c42d91451daa024405b83988beb083c4e789b105420c441b8837b13ca15dc2be89db13ba19fc2fa86010c0e43f43614d578fb24a322fac57d1a5627842fa877b8dc627744f18d2b13c226c44e782a110be216c30094e3243a276c337858306e256746ab89cd256e0e0c3bd8f1d85420ee48a28401081a027400b8f1c9aaf0c9c823820f07720bd46ab4d2b93ba26c44e782a110be216c31f8d2b0cde15dc92283712b3a276c7a989e31ec6181c306860113ca0e24823820f077216e407680d10802103404e801703213d8e4f189b1139e19e411e904705da565a7a9c63f1a5627747b1860d1ea53d8e4e789b1054219bc1b8837b0aee276c4ee8f630c8a0bb41dc820f29e23d4a7b1c37b0ff240ec9788f538dbe2792695c9cf136203f490e845d0c0e277415089e110be216c7a989db1a5619143fd87fd0fb2204c946820f077216e4a32905501da4adc06889cd071643041ba89e303163e12695c9cf136203f442d82ed1daa0ee4024820f208e278c7b18d2b081e5032094c9b1139e0a84a6d86290c0e27947c48311139a401c41586f90252273c4d894db0c5227943038f8906222734803882910261a0c18c857d00fa26c442d86a51b02278c2078d2a9f13273c4d894db0c522794303857d05420dc47b1837b0726278a7a9ce37136134ae4d889cf1ec619ac3388f53139a487430380fd05423e141ba8d2b05d61b7c4eb89cd07e627943299007104e1eec4ec8f81205e274c4ea84f709dd3e164eb83f302ea1b7c4f29007104e1eec91989d89ec73d4c90e82a106e256748684f5381fa0a849838691062223cc7a9903724893c766d180cd082102de17c8ed501120ee405b80b5081e3604a06818d24890e6605e80b901760e646d14ef9855a524c0314edb8b0a0a7c2ff4e479c8e357276ac2a1057932764a68c9c914b06342558116852f06d419588a5052d340e03d8d029d4b01c486c4e6598060f146114e4d817203342444e45a2aa2812719cb470a7e2c822f5c41d0bd538c68459239247d38b686092072855387e25184ee9bdb17947e04dcd9f9253ac7a54dcba14642ec1c84dc9837e07926e3d06b0ba137161c8940d24f1018e01980dd029e018a455c0fb0911004e7e18f2d1f723eb40098f46914322ac4504dc380e601bc6f64dc18542538a6dfc671093e128455083229b7b19ac33785c89b774204a6f83ec9b7315b49b44db7853e1614a4a4db5853e08326d9c67f0a661b126d8c13706b249426d7cd4f21ea440a37dc6fb124536b622e84109b570bac1ca4d8f853618026c6c38105ce134a6c0c219044e00ba6bec37f1595354608b85809a8f40ec9784d3d9c66534473f4d23966a15a2689c5770bc2387a660c4a30a92330434a91e109dd288e0f68211052d0bbe1778a229a0340c412d82e929c533de2ef8daa99d74dac26e91e124f92fd6ad48bf499a719ac33895d0841319bc335867104123774a9c85c8832b044c0ca4b9b8cfa19dc5cd4bb5852a) (ReplayFast.packedGroup 6 0x1f4c4b98be312f2075c2b480111c6611d45f849739e3a1aa440c87d310221f649ee8973044a2f4c9b78e3320064f5a561cac326de2f8c4bc928717792b0e5f3897b250e2efa4b9c973107605524b9cf1d13f2004430889fe82ab0554a1b81550616477c01089c51a8a2b0c4e04155a8ae00442748f1d280e2dac35188190fa6203c3d988110f5605545f18bcb12f22dc45ea9081091e075c09284cf07ca15a20aacb6b0d4620643e98737101e20443ec8bc717a64dbc8718bc912e62da40eb81250ad20fac0aa50e38ade509a5e9cbe7179a25ec7fc81d721c62efa5e3c975178e2f4c0eb8f090ad244fc5dc5457802213a478e940716d61a8c40889ff26c227e2a03c6a1280d50de5379591286e511e6a28a6aa86f2dac733820f155215bc351880f1022298c5329427891e532c54f4ac3958626caa0dc183154135162eb8d44a3bf0c2c34d825506a6477c6774b6b8cf619f45b55415a826197c33d867d278a2e0aa09d3d71c5138ce2ed8e32a81b0edc33485cca7e30f0c6024fd3ab3a3f4a2e8c6990cde17448a653e985824fa415f53eba1b63bbc9f4c2f3056131a620d80991c3200ec634808693030f141e18980a7bb089455453db84ca0aea719c2fb2afa38ca6dfcdbf09794f5e1e283c3176d4f5604a804a97a32f441bf8b688ba30f642e8413986121a6c1a98255069a04e452b8aa0a1ef43dc2de53cf84560c929e5c30b1d6e4a8ca1b509f824a54cc84f53c387160e2489c53bf987204944c553bd87fa4fd299bd3b924ae074404985650a5a401296ecb01266e2cc2807c67d1626403c84292dd16614ed65a189671652075c2b290f90a5a33f459b51a192c21a841b381d716463bec8d0879e991f2bb40eb8b23191e43e42968cfd16614e9692e8be2846f00845354223955212f411b8222a72706848908df6a72315fc73b538b8c26365a9bbc91f24162452909c60b195143460e290d09997332c909817f29d20342775cb511dd62d228a2c1c302d116b604985ac8317062c8a285270ce251ba8a2c18b0a5138ce7198288831300ac00b8fb7228a0a640c480d0a6d717cc2935317a8de49e25fdd5a717f53d6e33e8f5a98db19e498b43fb87f614cc63648a5863222928aac325045645529b3c54b094641149e15363804228d29a3c30d06454cce337925ea63b56ac11282fb20620b04144828706be433298bc67b0cfa2e4a3c2c3710f0a0dda111c22320654c4e11685bca60b43341445301838e157297cc02114e135161168d44a5db20dc59b52eb957a2d3411292e9a4ba2fc296cc3c1184d4b5e16090cd06ce0a3a966c0bb04a621a2965c3c1185516062c085c8a58f02f417f52c58092068a960d11f03454afe2539262a573128495552af86224fea955c22f043a00ba953d4b901494a56a4289b0a43f0d4c90f52638d3a50526d5c1c51b5549569b185f2a4a3359c727814f1df5491e2978c9aa47310e4915c47f08fa0342913c0bd019a07928dac5872369481e57784e914d947de17d82a126a1152e251854a8417082c30051dfa3be0d328f9c0b9017a156a064c0b9019147c614e82baa3df0e0c1c280d0a3bf0c2419c8320a3b715740e38528a3b319b425d51078622441c1b951d189be33428e7c1cd01a1170634d82dd05be17028e6c315295947261078eee96832d04a2144a5894a1b624a8c80f2076061c697852d246e19c44a8890ca0170c2c2729245030643f2745c18706163a2c80581cd24f113b693e84a309da478a8dfd30f237d13b6284945309e613b41ec92748def049437b51bf9b7e12ea8ddc197033946e6315862d01a133ce01a8cf2a35b18ac9c9845923d1371e6e391e8a21b44341a851ab84f24972118c4bd1552128424f8231043e00ba660c5491981469617982f901a1468e03582888dbb1a4c31486dca34306f40a1519b9f623ef41f28fa48aa315440684dff9bfe3ed67da841f083a37e27dacf9d084637f26ffcdff1f6a10847cf4ff59fea0682690d30f09ca497410f91708a9b061c67e93210a9a210c6904803900605e28ccc4071015461e0e484f4a2ff0a2c8d08286a2eb518ca8b4f95a8a6545a2d5c66d0b55340e0e28f94801f003c6814df7801e37da3bdc00f0ef5188600786208733003c1cc42cf801e0b3a6dfc00f1b7d36060078d809b8b003c6e247c5801e1f12406c00f101925b6007896c8e2f003c38b4725801e1c92271c00f09c5160600785808db3003c36c4543801e150a001c00f000543c600790f0803b003c00e400b801e002a8b8c00f239145be0079576a2c7003c9eb5161801e55d28afc00f2455456600795949eb3003c7ac4fb7801e3eda8abc00f297943be00790ee86c7003c1b15155801e4f6a8a9c00f262545460079480a23f003c88f4b4b801e2d2a8a6c00f25b1452e0079254a28f003c9574aa1801e2a828a2c00f2835450e0079366a27b003c95c5139801e4b5a89bc00f2289448e00791f0a23b003c8f7511b801e468a068c00f01a100be007802ea067003c8195119841e42ea801d32b041e400a885c18727c144262c191f2a20f518c1a5510386160d7c94050fda022487287cc52f191d33ae2e591830cb5330634a8ceb198143de107932aa1eb003c04c929102f2530c87781a0a1cf0a441769350a1c744fc2b450e187e654ea28bc099298606841f98516a1bb15f4a5a50db8132)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5040a192a32a06043c01480cb0b750bc67408e891d0e33d40f682c71a86037c3a6875121ca1db41218e2d05e1287e0828a1f1372287c0828dbe943f26340aa8105044a0bec98e85df143e49744fc4a1f9dde40d440c87d3143e261c60092872749287e92e9414931b40d440b87e50cfa0414350850506ce36144c68c35143e37b44ee89bd150530d60828c3514712a0e2b98609276e2a0a61ac1050d420d9c6c285051f8240d440b87e50cfa30d42eb82291bc926363508505131a1e7c61d4de59632333c58a4c35820a1a841b3903510221fa43ec867d099e30d26c2c1050d4214141b38fc10bbe274c3508367186a40d440887e90cfa361461b8dbf8042298a6c2c67d0d420d9c61a8e291a8a361261ac6a10a0a261c3cf8c349b0b00849eb4d45a06a20443f487d90cfa33a62678b12949b00845264cd3a4ba293261bce670ade2856107811c85b70b6c12d49899432285c50a89378c124362499cc3b186e38b411e8cc71505249e33e8937126624c4716823d1cce249c14882ed271d25064c4898d1c5a08f44a08cc785220bb4ab84a319e3a0082510c22d0bbe4c222d3c48f065315cc66c83d10b4e0ca4481492b9d6e050ca8881bd1ce636940a78f208f3f24aca88879e9403050c951951492571e7c0a181bd24a108fe2b98615047d173e92e8a0082a340cc14e93a6820b173c518892b020a31b435188170fca1a840a88a2106ce331c568861707a22b742ef949f07be3ec2663ca330ae631b43518811197f1fa43ec8ad726563034107811d159928c62e78a21020a2b62514c229298d173e51085cf26c60542510c32d02a1286e0108bf6937b08a466745cf82a2041463686a310221f64350892b065a0d9c2e782fb290a286c2b98a21160a184c4de8a258dc225aa4dec6a1137928865918a1d23924caa50ecb23181a2bea50dc9630d420d9c59289bd8a0e3e543cf45cf937a1a840828c6d0d460544495832d06ce286c59489eb0b9d286e40c87d3102e1f9430b93b515e5173e2e78b2893d738b4873823c8b9f15cc35188170df21f943048249199e168c2e7820f04520f9496f8c0e937b04143508c6d0d46205c37c8151065a0d9c5aa8aef137a2c0c23886490c362cfa4decd8512f3141c6f6493985760b0481895069257054419681208ed728ec30b8a4685df49745df4151820a0544350850703c627ac4f8892b07a212e4789415182a20414350850718da1a8c40787b305de1a84283926d137626f44df83d1198d0bbe9368a1c842b27d44f5861713e10546350815106ce078c28389791df5054651482fb020a31b435188110fd21a8411295ab052240c416090cd05de078c283815113e208543708938842b3b847788ee91a320b1c6a182151c490546514822505f61a8408295ab20620bbc1488c6d0d4605443b549398ae633a451241518ae60b0486686a10a0e4d5c0a086a310221fa42f686130dc2078c5128939143639f40a8476b8dc21daa50eca21142e24cc8488a1c8ed7203c81d8a2114624bdc50b42ef8582433431f81e30a0e0bbc7708ef11dd234641638d4301be1daa514c6a1197e0d9c514810518da277c4f082290d46205c3f289dd199f15cc7168609047a0a442d282ed057208eca834cbf945628a2647cf191df60a0c68c83eb1e1528ae1148aa8945304146478a2b1451323e35081050bca4f741b38c6d0d46205c3f288110fb2277c995820f191e277459483d1197e3ec411d83df003645fa647c6a310221f649b788170df21f9464189dc99132e945d08ba30c2e2e4225cc3df075e12e2515cc6d0d46205c3f28a151456185c5134c838c12320c1244bf1a6c626c20c4c0230311170616d85c097cf49ac8054bcba67e40125dac67b1769028622080a0887b19b421e4223a61e088a54ac02b15292f1e0388c88977b0da46694b6b86ca05b2083c10723812c9e03b916e901b128c4064007835a001a050c1ad014110f61da843c958b505c8b04059a82e016243fc68f164d1c969a287248d0b505c7db46178d0a185a391c6a910321f4c40887e90fb204842678b4d0dcf2584a1e8b3c899f15bc9958c0d150a083c08e8af883e307c44b38957285e257a0f8c12516522beca208b20820b0414350813906ce176c2838fc0820b04140a9c5d71c7904165de8139143e1aa4a148153020a25846478b3c82a750a435488190e6e203c3d9877303e22d3456b8961164604940a8839d02a60e8484f83e9199d07c635488110fd21f642b7932b181a083c9b18b6b023a2bec4ab815103ae2bfa08ed0db158a530a082c80f0f6620443f487d9095e15bc9b7932b24160eec02184bd091a1bcc0f88105023a1c8c373805100aa133c43f4b6b95ba2dac5664bbd827204822b8c02114dd0eee1dd85710b152dae8c48eee943f04e4a0386a106ce14147e085d713b6277c35488110fb24dc44e949ed9262075c50f492b93da075c49549799bca27624b9c37f16a104e609c897312f229bc98983550b7a29ac526820f0cfa399a4bcd0a5027125ce65981388cbf2a1432f93c4827356444b981390042293433e897302720084537832d14c62a14a23432da61e36fa09cc97302aa26d44e28139065a1a8428481e31372249c4df89b303ae19f47908a850bae2702196c9b506164f242b5857513820cb492e4139a4d604e48de49739e3a089400886a91032) (ReplayFast.packedGroup 6 0x333c4f0400d810e090c00682170cfa1a8c40c87d325f2008449e943d14d100365f88243010e1a841b38229002224e4176867d0d46206c3be88190fa6205c37c87e50b1228a42848fc11e5a0a041348d671e8e00d40f682130e9a439433e800d199e4e74322400d809e225c4b38b4316aa01840eb85d3047e0e8c006856889a311d41244243810e177c2ac86a1010e4d8c0ecc5df045200449848448810f076404385a683ef26c44e381390aa2270a043c1d903ee090c04384d126c604e42a9867d0d46205c37c87e510221eac5358abb157a07e42b986090492168c55283e5106d07de0ec81f70b4f13444e041f783b207dc09c86e109a2154e55d938b158107de9b181d98aa607dc09c84d1048612bc35085e503b214240f189ed1e4107660fb81390aa61a842f2822509a2090c25785091bda07c424085a703b240822d3c225206a20643e988110fd2169c17683a1044a55c4974829111b250ac64945a78cfa4ba49f9823d08e6324a2a9c1f7044a04e4268824305f61b842a98a27271628b22a9d03510321f4c40887d91dde154c1e0925d1585154e615938b184507de268824303ee2d3481a88190fa61b9a0fbc6a106ce12bc37081f70bb614247e045518c1209241f285a289a34804121444986ce0412121c215048636fc4dc429387e653b2121c215048604e433e8293206a204440b880f0fd21f9437c903b141638a44fc8a0d0616320c9fd8a0f0dc22842149c243042a04e481a881110321fa43e98293130e311c2b98225023a30049438c42852740d440b86f90fca20443f487d90cfa38a461b8c0d1806320c60382fb2992184c3708c0a84872fc410a8d4513a508ce60689d0842b20ec04341f792e63baa0eccc2708ea30620e9c5530aa1055617d85db25ad041617d8938810f041404381d302aa2e5481c881113e61eac0ec822d19a608b45c4930926322e04777827f268507660aa8087172a04145c489f3207220445d18f091702293404c917d173d055604381d9153607640e98155010e0414546894b18da1a8c40787b3024a240c1e88a1b145d07660e981d9045a021c0fb925d17ad07de082808703a6055463681d9045a0854350850503ee49744bd41f7891e1a8c40787b3024a240c3cf892b04fe0a0c13695710ea233d47408e891d0e0b1c0fb8d430e9a43941e8824283b3021c0ec85711389085692e8bcc83b3074c0aa8087020a08540ec8c751cd231ca0ecc105010e074c0aa821518da1a8c40887ab03b239ac4d141d9820a021c0e98155042a1a84282822518da1a8c408812503b2173a10ac6a10a0a31b4351880f0f661dcc40b87e51892262c61c8c51277e0f444958907213e13442f286bf0dc231720ecc22503b2436c77787511d2a09fc75b41d9a4ba2fbc7848bbe83a70484043c08703a60a4c1168cd30526074c0aa8c6d0d46205c3f288110fd21eac043810505e207641198215172e11245c94215845a4c642d38b7f042a4c2413f8eee8b4f123c66c830124bd112611e8cc728550bc62ef931c8527074c0aa8c6d0d46205c3f288110fb2021c08282f1052629449b88a5885e331b46448a8503b10a4e11287ab0fb20bec149937117224c644f78eef16f90a4e5c28b872992184c3708b8c83a7021c08286a10a0a0d9c7e081d30bae177c1498a5315ba1aa440b87e50c2e2b62149c6a10a0a3f042eb8c6d0bbe162435488170fca08a41498b97199e2e4a149c6a10a0a3cb47e08939050209a46b38f47006a07b4109874d21ca091471285730c2a2c120eccb83170e453c5c541d38d5220443ec8105010e2b3c9b88ad6810f074c043815503b208b414982f08653123c33e832885e340d440b87e505e2497453242f1a4ba29c430b8a6c85270764043822d05264ccc2cb4293820a074c043815503b2085c119822d0d421414141827f04da0aec1788291052628647168a168527049492e892c846708b41924217845a4c24192827f052608cc049872483b3021c0aa81d30eda40d440b87e50cfa041435085050bca2a140ec821714d6513c9e542178d4237b42f29035102e08940f889271312049449541d983b24b647ff41f19e6a3bbc634826503da3d820eccfff0782399430b8c0e810f074c81a88170fca19f408286a10a0a0d9c7e081d90bae021c4f089dd137a26c2043c1050d4214141b38fc103b2175c0e99035102e1f94043876b1485021e08286a10a0a0d9c0ec858903a61db41148f2d0d420d9c81a88190fa6203c3d988170df214140f8841b0132380401d80870ea6085a0f8c6a106ce141424081f11f723a5431b95112b5a240a0ecc76d0cfa25049b181d3020a1db433e87231281074e4998a2103a61db433e81d9150a27020ecc1d3126605543b69035101e1ecc40b87e50cfa00845428bed0b4e2f520e9c93302aa1db433e81050d42141498e85df03a6195454281e313da323a0e9c933044a0bec77781050d42141416090cd02aa4c742ef95ab20620a443b6903510321f4c40887e90cfa2a149d281d314622fb20e9c5730bda17c4224861300ea26341d081d703a607647928d591c563cea4c6d2830dc230aa4a0ca8513b524ce08286a10a0a0d9c7e085df0eda19f43508505150a468459e476d8cfa04143508505131a055450f8933128204943cf892b04f20a0c13f826d05e22a3c5418a8a85e355c414882f10ea3)) (q (ReplayFast.packedGroup 6 0x87e9b18087843e08fc04381510651021e10f823f010e087c0a88232846f124428b42338cfa133a10fc061001a087c31b800d0466440c10f85d284670034881821f00c20c14006421f810e01840a8800d043e32cc33e823315d9087e04c86a1046e49ac8c0830b09ca4974372821f0d2a00bc9c394c2846f19f4119851082a305442d389b5290a08da2d3c23702a2521411f89ce82a308dc00681510e4a4a520a8c00d046e5214881934d13ba4e2c0a84305a14e274a11bc00d0b4e0c144da85a70c36480411b461b801a018485385a714c60c1601089b1138219f418245a78c36003403080870b4e18de85389f90cfa2a144ff461b801a440c0068061010e169c85389d30b4e174e33e89408b4f19f411985a719662bb22d3c0990a2251cc93581a302f211f432c8ccb22864d42288d1e716790c1635288110fb2446499542ef8ade201c54f42338d4a08cc40842438ade285499542338fd230da0eac07b00ee563c15e417785220bb484c4087810e05dc5f88243001905de043800d02ee4c4c177417797e2021e2d380870cfa05dc4ec89d10c6e33dc4f04177810e08cc81a4087801a32cc043415589224c9c41b942307ea14440208103036605dc08c40878cfa186c0438aff0ba62c1a043c61b03aa021c81a88110f56018433e86a1060a05543d68b2f0c9e173c59b461b99ee021a0eac087001a0184853867d0de607540088b1483ab429c9c586e11639021e0068061214e40d440887e90fb219f430d8087214e19f40ea8aed167a0f04237900e810f021c580461ba14e33a20aac1f9047901860aa8061001a186c391823f136a003403081550c361c8c392c22d21751c8e39189c10cfa1a9440788111372438c4dd4723a20627fc33e86a5101e20444fc90e313f5186e030800d2626003403081551966008433e86a5101e2044531823721c62992177c2ef046d088e9058a5523fa0b443b241f1a2a207c40174155801a01840aa82231456090e85289b482ab0554030800d214a32cc4da4155801a01841218cb3046d01860aa8061065319f430d406186520554030867d17e2133e26789eb0022174c59f44cfa3ce2d0a194cbf102aa133c03080110cfa1bcc35288110f561c8c98c83288e472c8457d863716511bce5888af90c6e2c62194c67d0d4a203c3d988170fca2be457d83291605133e26780608dcf4cec25e94c715724ae231bc4730b9d133e5148bf0860b2bcc5758bc10b9d05560aa948500c301840068147099e276c33e86a510221fa42b78e291cce482c021867d0d4a20443d5880f13a6216418289d4899f133c5918b3d0cfa1a94408888d10321f4c3dd823715da4cdc8f392dc860b123c1df928b060a1bca267c061010f19f435288110fd21f64267936280c32fc40308087167a2d3433e85d2810f19f4043861b93c227642e9c4750b9f186c9f940878cfa399c10786a5102215bc3f487d9023a49840438c0d143a2c1c6ca8afc80c301840aac67d0d4a203c81d89d913aa4bdc0a8c6e113c901865f885ad05f64c3c030867d0d4a203c81d8151041e399c0aa415185760544101917080c31b8433e80610d49054633e86a51022049c3ec815115da3034571415182a212f22d3ccb30019090e2b782430f6108ce40887d90466276a2d1c02d05f636048f84571841e0762224d31317e10c1e989800c85df19f435188110fb243da122c52f060d090e1078aa8847b521437242178aea4f2210ac5091879084e83485f283e3060c6818dc482ab1b845a892f71679021e6068afe80c3203c81d8b2115ce2cb4697895128490036006806113e600340308155010e04e45d481f1045a49745ba41f18cf22ebc35488170df220443ec8ba3251a083c1968b8903aa2e0452d81d990063bba0aac00d00c21a840aa81d914b5055600680611746296c006806113e60bec0068061010e04e41128ba91dde19e45c081d5065a2e22043c00d15b60186006808700c226ca043c00d02aa021c09c822500c227c44fa90c10c1238b440b82910df24d3c15d4155810e04e4006806105e21aa410a88110fb227a49b889ee810f00344e68061801a29340aa8087001a018409c82171e3a2dc45b48b7316ee3fe44f58b6682ab00345268087001a018409c822505e20bec3708eef28724974a098b70810f0cb4030c00d1466003403086a910221a841b3808702aa16241148011127214241768fc11e5a0a041348d671e8e00d40f682130e9a4394122823d15b905563f487d915ae15bc995820f023a2b3c2a08acc810f28a40068ad70d5220442b78cbe80c31a840ec8ad70ade1a843d8820f02aa1122006c00d010e2714006808700c208942e74087801a15c4030821700c2168c0068087044a19f435188190fa61a841778243044a3bbc837827f0a1207c2177c67d0d4620643e985a705de268c6558c9528823092177c67d03aa0bba2d3c98b18b23014a208c448b470cb403045538b0e4b52043c00d010e27140068571010f01841128087001a173a043c2fb266219f400686a310321f4c35081d900c20894777832d0dc2021c92e8bef03aa2efa121cbd317dd021e4c58bcd188a317474581d724de3102030c121001b021c0068061045a090c92e89b48aa311d453d4243810e018411fc22d2666166a030c00d136219f435188170fca003404386a104520044224836713ba) (q (ReplayFast.packedGroup 6 0x4554016802b003621b482f86bb127216f2436ce7f10da4e442804a2f8f3e17740b9886c943702ec05e863a90db18cc4368320927318cc80885f7018224e2436c6710cde21b23cfc9830f3e0c843378cb302e60c343728985001a568c1c883210cde32cc1868985001a4c4c3258e7f13e63f52507c481141d2866a508165034521b61db958322a91e7e3cf8a19143621b2515c5831309287e2bf940c90db24844368cfe9437193450783249433286450d4a1d85be0bfa50dc79f090233fa50cc79f142312044f7c34f04f60c923cfce7f0a1105ce4c1807d08ba4554015801b0f3e32cc0b986e31422417c4f74a1193061e7c19081730dc60c94659807d22aa006c015845d26fa13ec508943b2546286431d86330196103c81f4a198cd600ac9fa8cd1081e09846388168942305cc3cf898319661b8c03e9155003600ac22e85dd13df18ec31980bb081e216604f8ff482e71e7c192845d10b2283c241882500d205ca42cce7f09fe260c3cf8325041e0c843358cb3262601f48aa8e7f0766006c22e839110b227bc5088a150c9e285e938948e942b52840b2815f03361d1c27a4a1197ea568c5e883c528724b7a4f7c5db0ca227ba42cc481142218ec2f280cb106a057c42c4a11890227bc13d830693df27bc41a479fa6861e7c190499993322f72507c34f04f633fa3cfc79f08ba0e4450784810906193407a8920941f0d3c67f87510502264a3cfc79f13061d1c863479f9cfe1404335898300fa45541d9801b005613d4a29879f027a02e452f487798c23a8c62e43fb87f621da242c723090a0a32506c655069d282e6bd8fd707d63fa24fdc4ff0aaa189c7f549f393e227cc62649f780c22afa4fac57f20fa4ef216dc28f05b60a2a4f9c3c1078a30a24f8c3c3078a30224f7c26119a127ae3369583206527a61f28fd4938f2ecc0928c7a938b3fe44fb479f837a1e7a4decfe31aee0fa47ed486d81ea21b24ddc68d24b526e62ee86e49347033c9634983a686260a4cec86d219a263607982c093171b8c284494b8616453430c894a93130f749cb9275019e082a4c3c5db28fe15f4a9d861f28f9254628490a31b96261c0048950930f23ac1398992930b4cf42fe4983a14626d24bdc19124f1254624085090ba63f8a4a5c66f126645324a0c1b71d9524f63358671039a461a481c555120524e62c184cf20da18ea499c4050c0524ae22d8600924f18249094907a8661492481c6271f7d23f620691e48813152c2048b4a87f70fec645852f18ed21de1fd8c9a8c4f31ac3138c910a5e31fa436d13b0649216600d866f0cd619c473b84f50e8e156c201943a900f14246f648039c8e3a323d9cc4907823092252d19d09491e7ea5f813c8edb2aa4284476b8a1e36623b2ce271a79193e3b2864f07ce0fac7ec47659f9e35bc1f48fca894b15f4252475389021c8a252cf57094a00ba3a8d56b06491d36240906b08a610dc392c08f09111c8e7ff902107d63692379d4d119f1193e6b883e51ae9173e23884750b9e30822e9c5d3133a11c44c14637a0d64b9c920440988120342288c5111a59186e0a58e908ba711bc23a89848b9f0ca460a8475155516f633483b68b4f41ac97384790bf9153660f8c2d18be3e1c64f45179f5a335c6b345119e820fa47a2448b89163692002c0050bfd13962679055000a160c83644cf8bfe180403e9010891739cc0a5892a860b11d418244879f7a35ac234c3eb1f49112630587fe860f122c18384691ac91066240834e87c7131c7d943bf9ad63ef41f48fb086530ca41df43c98cde0eda16cc2d91f410efe6378ca10a7e0f8a194caaf08320f8a183d28f11f90c1698a864885df03e424342d99ace0f9c7d6421f88e2087a149cd1b2032346210fc3c107a236ea0fbd3bb0d490556248944482a31fa46198a5482730c446619146824f3bbc86d82d92ba1018609c806113e600360308139173e00345c091e702a100360308139024e2ebc5cf800d02aa2e548538b891ff2087c5d1415588e619ec2e7412780c204e40aa81f71702521409c8061001a429c5c48ba3078a1b845d890b510221f643d5892314b61984093820f0b1d07de0308139001a05548538b891ff252145d14155827201845ca8b9f02aa2e0452d867b0dc24a445d881d11b25055633d86a310321f4c9e885390dc22ec209cc13900c200346598151949a26ca09cc13900c22fc456a91e7139904e609c830702a104e60308ad5139a018435488190fa620443dd87ab17e204e40068147159621dc5668acf266e0554569413982a2018409c89b31456273209cc061001a429c5269485145604e20a8c1f700c205444d941f780c229340a8c00d196601844e6806102a22b5c5678ff915990546030800d214e28cc0a8813982722b4456a8acd15ba2b2c2a684732a7e2b4a0a8c00d214e0184370813990b62b4456a8ae10a723332030c151060e07dc03089c502a201840068139214a2fba09cc67d0d4a20440a8800d0fb207dc0308021027216f4a6a8bf68467061ca80421fa62604820fbc00d196605460308120810f083c2c64061801a0184043844880c319f4352808702a2018440b86f90fca27042b781f71c51018600680610cfa1a94407903b02a2021c10f90a5214e4be47838a630d4a20443f487d914d621b453a8e2926560bbc1e483bf0922125453382930445) (ReplayFast.packedGroup 6 0x3bb42b285690a760e4a1ebcb6f17d5029e3b2809f07ae261c327832d014d0f5e04f89b4814f027c006836107221d941af85bf0a120f5c14186551379027e78e87651442029c01080a7065a027c006836106be14245488abf078a497413c8ffe813f029c4dc94390d4e20444d6809f0c0e17e431294390d4e20443d58a89154a269c96588368c4b4d845498d9714a117e618585f90ec9027e0538765001a189492e822b04f209c404f865b0b06285c22885fc8c4b0c2c935800d06be1ce492e85e9a8364e6a053c9b90eca029c31e85e90c4918f6185863d019e21dc4c293468c4b189400688a586c22722312c8a50c4a26e4a1c86a710221f644db48a5801a0d7c0f1830b131e497413b82790de624c2312c765014e0c2c2fcc6251fa617e451740a7801a0d844e2800d12a21d944e189b9001a0d7c185898f24d60d8492e821b045609c432d80a7114a45c44bd48a5845649ac4528aa1202206e24bdc5090cb6271ca18897b0056503c49049c78e72560449049c3a35600324dbc9c31b7226da4dccf1d138e26e401049c79e3a26e40068361138b01844e449c181960aacace49b9801a1d942ed861f2a7615f4693825f24b926b61858187262e412a4d3ca89154a30fc558409fa4ba08ac10d830b24d62a848a88183156a49e404f9482933b1a9440889c11aae270a4c7d45324f207241b949898c0e4d924c2d20f1fa5260e04b804a92a309dc92e494b819e096a49cc56f29f922862be824f1b6921de0678105278121b64fc89c513fd21664e389ac8f67269c1e2898e8ecb00341b086e48de71d943798ce68a9b15344f98ffa8e9b4f3416d464fa4ea26240168a2a8bd308b4a9a45bf97a22fd41e29140879316141e44599a8ca0bfa2bfc9eb09791566913916c89f34b4421b43d78a123fb21e4d011127201ec2674345828a05a218fd33f07321492129c225061e3fd44a5943b013e02e481f400da14600320b9c1bf2a250416067924c801b260c1a2810504a605cc4c1831f001a4a04ad58209263900364c1825302e6041418f800d072239fc2ac86e32b462afc2cc83c909f221b42df43c989fe15fc7e8431f8b060f242fe9281263a0eb4ac6410584a60f5c4c1810502e60f24006831f0bbe178c2ed83911cfe2afc2cc85bf078a195421883ad1f96193c53685a104de3d3a2dfcc5b18aa184c63145999fae15fe1e28bce87af260c129810502e60f2418f85df0bc6176c1eb441f97f22ffa1ebc00d072239fc55f89f11fae2b24536861314dd0f2600d802b005a1ce451584cf081e0f22082c5db02090f2615480bb10b10c7e2ef85e30bb6568c5fd8bf51cfe39a45e842afa24234ea129c17304a61ce44c1802d05ca0abc18f839111423e62198c87718a63e2a18fc98302e6094c39c802d28da0b9611293ea855f05cc4dc84f904a6260c39c800d07220abcad18e7f09fe3fb2157c57f06c60cc43a6843084a7094c17283b10792166473f8331005a05cc18f83d70b7e0e441578fd51fe617a43d983c51f1621da1ebd34328d90c7e17283b1066205cc2fe425385ca0ec41e489831cfe0cc40b9839107b212042fe800d04a613fc18f425387ae0f6473f83b10036009c346905f0b9214041298cb3064a447ca1d8261254a05a21e4d343130605cc17283311cfe0f2420f839102e651b4240832504f6282c450ca7114de1824536441f876217f21e4c3b107220f642ee848109fe17f4006831fab4615347f142e585ca0c7c19043b78cd2199c1db431f8ce20f22172c173076a0b941b18983003600b418f841f0b7f0894659899d05b5107e240883519fe5284a4e431f890227bc35982e593060ed418f8173001a568c1c8848105ca22847ef8fe907ca3f5a18fc1730b0617f4240831f106a107c1128cb31339107e240839128da3f744f48fe6863f2844359831e86c717747fb431f8ea20ecc0b98983063e39fc24085e5106a33fc28484ff064232cc3358a14863f160c172ce7f063e0b942e3431f9cfe175c1728d8706490b963358699063e13fc5074173930605cc19882e513ea28bc953843085cb260c1728345a61e4552172c98302e60cc401683b11cfe0b941a286e3005a54e4ad5800d2b460ebc00d8391290a27cc7e6836307b24b3c8c1809f1f9e381c20f8a7e868b54ec4c28105844a32cc08242e582e600b4698898308c20d1417286331b4218e42d8905f05be4b34146957114310b961d8833108c2201473f83af07620cc41ec85bf20be140465982e4868b260c0b98e7f075e0cc41c88345001a18ccad183d906c70d8c4fd4345868a1d4611680fe868b0d14659817306620ec41d78321090b19ac172434593ee05cc73f802d1a62006c230850922fe12141a2875112a127de0b985b10bc90cc603e83ad22a905ce0b9833113ee28be328843093ef0cc40b989830dca27d431985dd0d1a18cc99d843122aa115c2bf93f493eb4ceca61879fa2aa16f62c1861912650cc60b985bd0dc6260c03e9155005a0cc40b985bd2b5610140068e7f0722568c3cf9313152227dc325886d878a3f523cfc98302e601f48aa8405001a39fcad185bd072214247e88fdb07ca192c3288fe68b7b01f48aa8405080618cc37285dd0d1a27d20b9c79f0dc605ca1b1c5230a52118c98041738f3e05cc4c185bd279e0c84338866f076e4c3c1b145bd8f3e05cc4c18a2f2622)))) (q (q (ReplayFast.packedGroup 6 0x2ff41e3856f17b619945bc4215a45e074a044c15506a600243498629233a554c17891e9042a556c206840f01110bc63148ed1042a554a115c325194505560aa835702aa1b7c0044155ab220e8c78e83a3090a00841d18155090a08ac11280990b7108ae1d1815500121214185927f1f2a0bc401a925d045649ac851939b04ee060c8088aa1126618941b68ccb02de140c4a742f186160bc419144858746118e78e8462874712940aa835f83a606561128cb303290c3e9c1843682ab05548518155061e0036ac8800c865b0bac190430f82aa4d0c36f81d285131204284854c845b09841a34191a0a60c1a0aac191044a497411683530012121434a835f02aa152414494ed25de4d9a144c155090a0d4c660800882ab00d41b0822d032208942b284e926120cb45f98bc317fa2f840aa8bce845b0644112925d045a064498d84850aca0d4c1af82890a9623f48d285f885130d4c0048485198208b60c88225090a15941a9800906be0d8401a83230ce219bc187822d1406193c2fc422d86c2086e01a832d14050646144830b090a0d4c0c88965074506460c8828924ba09dc1a980090aca0d7c1b086e109150646144925d045a086c185848506a600242a989c1004241fc28281908aa70d4c1b08289006a497417889c88a0b129c2a9448b8a121d4a242c35300121b8401a835306c20d7c2b28485044a0c8c18781410bd11216242856506a60d7c1b08035091608b4144802105e2141231ec35f06c2141c8df45e98a0e17a442c8eb68bd312042838c1f2041141628285e8890b0e8c112925d06a60d7c191830f028215940f1848504fa21522f4c9f31ffd17461e38ac68acb0d4c00486e104f20d84191866f0a9f166c2f245038a12338a274c361094b00d4501448ba4ba0a22231c03513910e8e01a88a485130d840e9c03514e5029e2ff86010b06104201ac0a72686029c2748061001200d4314931b044a074c39c828919460994160809722950a260e980a709d2018400480350c523b6c2be86932636089413f826d1b8e0b0404b85d10949074e05384e900c2002401a880b0c52554c349931b044a08546519549235a3b441d680898112099416040898c52554c191914b0ce2022402d854f03a50856405857d0d2618a41368dc70eea414c695854903a71b7494e8524806b029c9a185e9042a0d7c0e98034842b029c27483a283a7029c1128195aaf2026477782f32726068a01ac463014e13a403080090bd21a841af82252af24c6c0f180350d2a1de4554828904fa0bcc0e9925d064619c418781950a1208547908da51ce63b7481492751df2143c80e4289814e089427482890bd100d605384e906be078c23186a1044a1594281863d04fa099479a8f211ec2369401a8d4301ba122c3a78d168c7b029c27485e906be118c1128289aaf255c481882890582025c03545f9844a0b04ab89031260917a60539343014e089492e80a709d20024370863d06be17e419680a709d20024030931b044a1a8419186710cde0c3c2f482f305f22034327c6951fea0ad43019053042917a6053822509d217a231ec6a10bf20d7c19685030c7a09f413f87528c7b029c274835f044a17e42f4c2c12ae2023404990312346118e23185e88c4b102c31785fc8bf31594053822524ba118c43645e98d4217922b2d3dd014d1216379892c88c7029c2748462814f029c90f80a708c71d44030441f8a8617fa190d1f5291614920dcc4cf00f640440dc802e814f029c184841f0641092612490cb22550f5e2b685a484a7118c40241518c86119c0a840a7883e0184053856504a60f5c987879e864b3454aa8425380c2029c20f84850aca0c949878321279e094a242c49d264a0184053841f22aa0c842c1840f0909159603080a71369107e1a9841f014e018220fc41f065a26d229dc6930c5247a483590dc883f0d4c03080a714d6184453143d794d6298c7fc8a6087471b8400440a7a146029c92e8009013e08ac10d820f061649fca28926b0746411c4a48ab3154e1ec40eb856b21f22a6434a91091eb10e8e185927f28a249749358009154a2ac44a381d721f22a5c88485e885e308ac10d830b24fe49ac00491bf27ca442428340a7a14600244d9867d24ba083c4ce809f84f2097c6514009801a0d843b2809f001208b4a9a806114e600243b28e0f05e1002604f8765001a0d8400480612b462ff4539822505f656ac16082911bba2de45f98bff14061a0c04c808d1cc2181c20f85db19d500260068361013e1d941af80a7044a0becad5933105360b041d195a300120f5c35488190fa60e742b28e451dde023429d9287178914ee1bf926f0a722db44068998874700341b0809f07462fa41d18765014e0bec11282c100fe027c5f18beb13fa42d4777881117761e4429d804d085643845f2453b878e0cb45e443a38eca029c17d8225058256ac14d9331001a0d8404f835f074625f40eb8b7917fe280c341808d128614e42998bdb101a2f821d1c00d06be027c053876505f60894160853b2b560a6c9988391074625fc5e28b7b206a16fe40c87d3250d0e8e41183930dfe42d429e85331032206c39b87d30efa16fc04685f903ae1da42b483a3166a22dc40688b48bf325dc40689748b7f078c496886310c2075c6918eec8a770e4404c81e3125a279c81a88190fa6075c4318a0510c2) (ReplayFast.packedGroup 6 0x5624325853a82fb5624a0f84a51fa505ae0b58439219a05ac350850900120d9c76f416b82d600d43be86e103be0774004930f27b2018401a85430e721df421c84310332100451a8dc504360dd20b5c30900c200d43a786e10c7e1df42f386a102d6529c7e090211e420394391806904fa09dc68e8f8d1e6a0674987861f0a8643cc34f817f238a05f47b985bd095a54b20b5c061006a1d3c2ed816b050609ec137864b0e72201a0b5c77d153a01843a780092676422c218816b080a41ac51a802f0a2e507c13c826d0b45201e1ef8012861300d4370800926760c223a7c77d261e00d435084ff0dc20024184c77d153a00d403084312186101451a892d0fc6507c09982a706121d3c7e9416b925a46ec0b546cf85364d42129c669097906e60c1837682ab094c2fe4035801200d202ec405005d00d60aa877d10da1a840308589129e201c203805d24461b9401a88150d9e061414f81b8929f05543be886d2622026403086a10b12201c372894f0afa202c80686290d2610142a68edb005e40cc84e494f8b121a843be806102aa21b44038367107625e2403c09906ce201c372880b0802068c8b681789293086443bc22722e121b64a3815500c21df4354881710321be43e98a3f146a291c98884750ad2190c0e88607153a14ee39c84a527ca00a4267438f92620b3a0aac6a102aa1b92170c06712910b3e43b866d10d90556030877d0d4216244a790a7059e02640aa81a110160e3c10a42cf8efa01844a791671572429c4a886930c525544405853b059e12941708401223e2a724a8c94f214e31b435488190fa628fc5238475285a4fca4a7c0610efa1a842c4894701320554aa8880b0536100437941558bca055403389491bda09dc13e8eee9293416c94841558132051c20d8155128202124a3c6a910224d8451c494182ce4a42499ca9d125a2302042cd6b010a380a498c1870069193e822864e914b15f4452420b819e100447e820a925b060c0ce48fd8802115c21841b38366250473a41b3835e06cc74b401da96e007487491a691831ce42ff82a7005d22968dc828890ef101c5cc42898bfe17f4a74828890db101c26d9547030e062c8444863a6ba40fa430c20f06f61dc42c647e38fc6454241bd453027a0c641b9477d801220da076c2a101da1df437a83191b01216615085b9012e024437a8077283e1a14ace93c303a62156200860081db0a841dc85b90dea01dc04b941f0d0a041407648399362181c30694db13b920de05b80609037101ca5784a326fe45a491f81c7103610d404891590a86363a40dc6511b1e48aa3f6c2a11fa51f8e15386848f6352bc045479f8c0e536a045c40701fa433c336808a8efb0a84a6d862d1fa51de69468d470fad1dd61e185928edb0c5c2d1476980121da409889da8ed31da400489d08ed3002405b89df1c7230323b2c53f28a91d4e34b862904aa0b3a3a8c57d22c51d3e06582e3083d102601384088b4716143f64025804a168a195c02b257d0b4e19582d28c4b160c312473789822ed221ec45d08791bd62c18932815b002405646f3a61e4b0236ed26b1d151a660cc91448c9f4cfc830408b8116421c8334631835e312a29bc681196d0b4e16985368b8b069c2e24247a216091a076c0ed164d18be5858db916b10276150809d002e006c93085eb0cde4bfc92245eb81fa17d4208457b85424874ace91b9000915e630585ea8acb36e42a5d3d108de0f0c60685330a7210948a483ec890b0f1c2c9416d85961bd2098ce5f298e159434c862f01fe193c24286a10b361674a1f866d0cde15e42a5863127d215ec098850909fe0d648ae887104de4842098c48124c60f7c09890cd069d04c61ac813122ba06640b6454b8b3615e4a1f859d070e0de48a880930a960b0234cc0ff0ccb00245f8464f847a159231ec093009518c6012807727d115ee2cd857b22be024c9f4454b84fe152a317d4850ac917e600489e48bd300244e94565890a00242f480ff13be273c4ee86a91022203c3f4903b0aca4adc1488e2d13c117a667b835e8acb277c4f289cf255e27722a9c0cf2191153600b8ff48a97166c2ce8269006d152609b816c8a0b072c42645038ba63ee2276c009146513a60048a34894b0a9c9f2423d8d4208f2245d2ed16310d8640b86f910221e441b04085810a46c2242c0ff00c1118e00489ce87471a647ac43618fc616dc192c3f306490d7e00489b086a746e40dc43258c0e490218ed10d06e50c3605c924a841b08343394309a6764042106c20d20650bc631494e285cb49d49cb8600859f15f46e3428988020342112d50d2c06180210dc2a501a10856aa8929d0db9074e318862f01a106561fa904882ab369441c8e18813f0fd49ad40898cde0b3a01ac4072a0a149c33686cf09b500367718e83029a34a2004d59100121b7c0aa80090d260034185926b21464974112809f04f2097c83f803503062a848e59383143d00d6231800d801a05540ca830901120d4c52b8035118245520cac31d006a08540448009032a1524276819524da074c112876c832b055400486e1006a086c0e9822500220c8c18684a5032a0b941444195801205540ca82f081130224006c3610dbe003218ec035196629ca044c089006a08569a18a72811312941af84a506a6055401a821506020c7431e8bcf1786074c008808917e6)) (q (ReplayFast.packedGroup 6 0x173e34786ba859f16c4973409b880e026c16794c30e490dae1b592ba8a9b448450d8ea70c7514164cf837f12dd140e6a58f6d07ce3daa270c1a30fea0682256d38308211136361839f029a356a202d12122d90df605d91ae84230f841ef80bd2b610776227844d1f5d019603281ab0d42141c7a3821103ba05ac370837d24a225521bed12122da3b7a0eec1ab0d42141c0328f47042216f420286a10a0e2714123837d03b910160d586a10a0e01947a3821103c60772108cfc1064e4334140827b1c023dec79682c704210df61be947b068d0df60de890683bb393c77d83271ace494401980630e021c0c39590d70fee3a54a318ec9020604620d5c065035605ac0ee86e10dbe141c4e78731065a3e8416c8edf0f66114c8b6925083bb06ac36f86e112f106ae1be81dd03550cb6866828e83bb417c48189e303ba176c19641dda0be1b920d5c37d00ca077448181ab136e3eb20eec6e312fa39c40ee90cd050209ec190c28f058226c20eec4bb138a07748ba8935048e0d1c7bd82dd064107766b38e4f138a142c0f189c113b63bec9288fc31df207743198ec90e46518ca67437d8a0e01944be946880cb095403286a112f21b8403286a10a0e3f04137826909c21a842838fc104d209bc0f187051df60df47bd86ef0682264a032c0650dc2019420282fb0a9a1b8c28382fb1ef624d44f1440580ca1b8c52441ab96ae0f44595406584aa25e403286df10ee06ac2028481090d06ae202825512f209bc13481ab095a1404270c9351ef512b68ba833f0d6649b219fc4810aaa279c270883d0b9e0ca20d5c26304d209bc12a81e3090206ac28092510a0506ae0f181ab2a1a4a7c1ef833f244623ac4f341ab83c612b428281aa895b12042564405880a21de133854d84c255f2202c25512f210147388501049a21dc12a824d12f239c42809469130640ca202c26904c63bbc0f182550476101428087051df63dec4f689dd13c215b41cf87f0880b098c137824d080a271a256c5551bae4a22032c25512f212b4032854d1ce214044bc8691090212f43388721233515364c884ad84aa1b7c4bc406593220192147c1a3034206eca894065851e433412a89791ce2140412691710872019427c428f84aa25e47388501051e1a44738825504a212b42a684bd062200849cd91070cda0db4002499184de09a44f585011ef626c449ad175138a3a5437781af034a06a40da8ec91df63e4c0c39478851f2ae40f1824d051e498469285550872393449a88eb13223f12147c25507be094414782ff01f60efa469c55108de11c455b45518aa229f20d5c48119c20c9c46988eb0ba635947bc8f2b1d2604040d481aa93d709542f2869104c609bc12684bd0ce240cc39089b127aa27a6240830693cf155424085d313223eea4e4c4570c75271e02591708423084471249c58aaa375c7df45bd8cd216f2377ce951ace0c9ca5d8e4f0dde040498649c38052005c11c444b9e82112c7a44935926a04fa4e0c9e113ca18344ee4117822e408a4dec533215a4c9a0becd8d02f91fd60dd87f492ff1a744bf47f18cfe1fc24dcc27b0b3526de94f950d07be0ebc29146a3aa1a54dc21842498d46205c37c8248831f101c0c749b5a45610d24d9c67f128526b629c899c934f11e42ca499d8ac64a1480a4889911220b22a6c69109ee498409982391a4a15324ccc60d19591396a3284e4932f103c0aa864e8daf124436b415782ae412227cc4f90901261626b9194883f0c4417d8ed524324914150808d070a260420f457b862248644039245070626042bd82f9201126062c181832022360404985b892ff0c54a594381827607041c0925292eb4e0c20b47318d3604cc12a850712ea4af2189c3130e61241ea31890692fb1a442dec66d0ce22d02196d17506591416a3185050b790cb612a93ad27520d1c269832d1b7925ee1e28af88f071e0c9644977893a091a4bac017097619c4a214965891e4f124a8c5db2b25253e18892188a2f1a6c12a85168f931f242684725a6ba082c392908a926741ac21b47c98f92185a436cc31078e318a0b5c69702d5205650d8a1c900f0c441c39218831347bc0c4474f804a00ba398c2191b6d1c8e91f84db01c2541406481c7001d1a7e27e905e8b7b127448345a389fa39c229dc255275114c618987308a2f176ca7b45099dce0482005c4cf0c06117400544ad85160a3c12882ff20ae265a252c659086911fe0bc86510e71102614f864e880b025c8b8401f853a007a184c80d0812454a10dc0930a99077624089810ba63fea0a8c60b02a105f61ca838082d70e1c677413380520c4c1269442806b0bec76a40318efa04cc04c80350c7e0184350800905f616b49a88ed505361b841c8816b08fa11fc32a86f306ce01ac6b58f7d1c063e5c16480310a6105ae09981790ef904ce10d84e9001200d40b586a102660d9c32a8d8b1f8104ce01a816b0ca21df4030803502d6562432a817d059e11fc23e873907ba0c240ee866d026612f42024133859e19b433786670b0a2d4c099911309ea057454e44058d42155427f8dd720510c262fe860129d2447c4968a9d2021077649981dd0511086e370803482fb15f4a3f861f2a7624cca748401223d05ae3be806102d60c249ec8009006a086c37094a702fa28d2184c4050861086e03080350dc21df40b593d909d2) (q (ReplayFast.packedGroup 6 0x3b946f180d501b245b46968f39050253da01ccf451c7600e405c8f3f07d634fc696870f0e4e3d1c08c8e3b0202040c74281e91d75187671d80b90982137cab28e848b8b55347a344e7800e460c94c94d289bb38ec0808039017234dca60444b883638ec00383f3085e1c4c79f8de30e1e1c44386806f01ae1c9c397874b0912137475d844b1a66578474284c12981137671d84670172040c30e85c50f1e12bc9fe860f1d0a057c4c5444b9c76112c0e3851f09ce130426e877fa9823a12225cf4100aa38ec05c80071e92112c0d687030e32512c1618e85038643c238ec451000e120a389ce3b083610bc4248de28e07130426386f128c63a12378c4c7133e3d1a2b3c3eb1a5910f60af919684cb55347a442079e9a0b2c79c40d38caa3d2a05cc0d31e8a02e477281471e8e362c079c6e30809034e05c8ee5028e001c71d80d31a5a052c8eb8e8481a745cc79f8de301b6051c003842307ca0fac7a08d2d1e9609ec03582811e46006c79c8d4f108a1c4c7a686f105964ac205cc0d301723a12069c9831a5a034c0798f451e8e3cfc0f4cd33027f0f947a040f39e96034c03c89831a5a051c003827b219a0a047918de31e7201bc06b839f0eba3d1c79e870b1a66081c8bc8f411e92112c7a68055035a212a069c9831a5a051c00380d31e8d03a600380d3aa1e44bc7a48e3b000e3cfc0208ebb227643347918de301ae09947a18f4b05023ce41cf875d1e7a1c2c0e4813d027e4e7c4c28f41089610f402a8ea505963d3205cc1491c75001e7a38f4b13ce1c0c7a280bd01720b3c2d88f3f0982137c26c899124ea3a147a480f301d203c47a18fb510a2014479c8de31dca261c385877f03d2001c65d80a1058a179c35e871d1e6d02e67a68f3f01723d243818f450886034c1f58d2d01e603a40788f391bc63b943208423130e15842b340b98e063d1422189e701a602f405c954d09b23cfc7a183db07d601d420e802b003634b482d80f301d24e7c7728f391bc63a144c382cb00a206a488249e78e06271e7a28f41138b0f9479f49bb9d763a140af8206936f18fc82e499f82be3a124c3cd4f04f63c8a381c0ef01ea378c6968987236203e477280ef1bc638ec381870d1a71261e07a80f9130d018e0318e3a932334b47a283eb1e7d261e7728d2d1307053c71d41578ade026421c846702ad25f604c935c92f318cc7e44843830e0a84421496f80122c4a4a4c229026124d60c284ab2a0924361c780208813086432742df85820aec0498408803b243416f801c921b3bbc6429350920f527c955859c915f4a440bc88af290a077c04c84f8915f5214202817890ef127c2508d809087210c685486387e603f44c0870090670c446d8481f811a555c84a4785893a063a3b9c29905791b0e0048b568c5f1fb490c82eb17cd13ae340860b27cd0f8e7e383e31d35129e8ce91b8889b13ac27984a722ed0d9e1858fd2867714e4839433780120482132c3a908421d048ff8082849711548e74205849608147e9400d801211345ac86790d4a20443ec86c316a200341ac80310c5d0036004844d16b208ec35086c316a219e412f86a5102e1f941eb826504d609b41b3896b066e0cec00686070cf21a9440c87d30ee62d8c3048a4b02420ee457b4773968e489432d46c384be09b42ce444d80120994135825f04da08ec3b98359066e0ccc19d844d001219dc35288170fca207c09086c312aa253c49d46c3801219dc35288170fca207c09088190fa6003436183d70c0e18343c28af30cb6119c2b48aea8f0b183430386770d4a20643e9894f0012291c004865b08ce526a361d21b15da253c520444d8012258c903800d001219dc35288190fa62cfc9378b33121a2772006c1d1089a075c00686c319e635e23b9c6770d4a203c3b9823b206220cc56c908315de0c043c2483380c2486c81886770d4a203c3b9903b047620cc56b90072106181c57683010bfe1614457483380c208ec33b86a5102e1f9481883d70c0e17fc15d866f0b0a22bc51a47f78a1615523fac02f228e2ab20aac1550a451ece1f98607248204823bcc4fb0b9d1d568af859a8ddf4fe4030469f8c0e0e4a2a4c4fb0a91187e30987788b8f01849ef8e2c8937201c377433f86b63322166c2cd05d30d9434f42cd8bba12fc3349121093e128424d849d0ce219b49f6875f0b8e0ba416686df2b0d0b36890875f0b8e0b340f186290c3e45b421c86b7051e0cfa398c2a11b451c9608088328e0b199c3379499292d16ae02a8075088a1c6a2afc2c71c49121e27884f3094647ca129c4bd0bb6094c2d5806084a7145c2be95830c3e54ec2ed8253130e0bec32d8451090e252477744878906209484a4253801215f42ed953b0c3e1a840188487214e41ac12985c6890f54eca3f83671f8226ec283855f2756136496d42a99ac607f66b4850f19f5011e0fe87310012011c15480bb0196033ca538483290a1c14692801710c61cfa023d48503fa1cc40048d2524ae1c14023801b0dc653a4392807b258a1cfc0dd8755090e187c9cb8834890f1c14023865b04e2121a3aac755104a455c88e85fd08a619b433384bd124213fc9ca84f48e4b01ec392922b290a05fc39f87048e630084a2c4725a7b25214382c1fd001208e2380d2450cde03f2377c08b0aee37041508e570dea1a14a0f82eb248a56743f690371cb5) (ReplayFast.packedGroup 6 0xc45a688af148d020e5a190a712ce075c36f8b610d5220643e9856908ce05e4523405786f60dfc02b406392d20e4c6cb837b00af254c4a78954801b525c0068350809f19e40fb85a4808b024c15e4041a99a35b201cc009162100ce01c94eb1f91001e01c8d2d0066020c7a180751c7602e40038f3f008213040228f49088e0fac7a58f471e8a137c2298e85091204040db813f0cae43ac06f8f38808b010401984d91e8d01060228f45006601041ed83af07c2001c7a58f47091212f405140459e7e00e42b340419e7e00e4696803308a60fac7a240399e8e01140208ee502ca433401c8de2808b00cc0208ee51e8e0594828898b107603ca019c9c700823b9401981bd2c263d1a019c0411dca00cc02284c11e8e059486680411dca378c0798038808b3a14022872d21ae00cc71d810101723d2c13d8f23007e0462023c36d289101160418f431e823a1402283ab088a00cc71d810100aa01d405c812b0e12183caac83271e923aec79e8f4b04f63c8c01f804707f21e5437581ef253a3cda023c00700f2446c041929d269100ce0238e3b1a5a00cc0228e850202020c7a18f410756111402a80411dca01d405c85111e9602c47a6804f1e9206dc38491850e5a1cd40f587930f120fe41e985e72692185487580df01aa3ce46f182b52805013e0208cf11dc9011e0228e8501063d0c7a0844500823b9426084c71e92070428883d122f6418ca338f4b0c7e142c35e80b1027e32f47a681b10f3101160418f43008e3d1479f84211bc64d2c0208ee5008a1f0c7a3404781063d0c20e8f3e80833cfc02080391bc603647a2856101ca020c7a18447035a01d420e83eb1a5a43341f28f471e963d040af828104f63a1479c805102da3d34167861d09f61cd43d389b7023d01067a380471e7e03640d680831e8638ec05c80d3020e01046f180d708422124074870f0e161c34297872f00ae040ca60804f1e823a1469684530c3a070c21e404181a63d1c02380d9035a020c7a18e3b00823d0405285ab0e5e02ac9a5404180c612bc7a3804701063d0c79f83a91c76010406c8447035a01d405c800708a6028426084df0c3a3a14396907500a204043c980b30dda1d2406e8f391a5a069c17b8488820f018c2578f4701063d0c79f83a901b2111c0838f4102061e4c1e083f6820f020c7a18447000e028430e872d0f2607d41fb40a188a602842444103808e020c7a180d9088e06b403a8055014a1c62069c06301063d0c79f83a901b238ec75d850f055a1d0c3cd83c10e81018e71d8f3f008203640418f430172034c75d81030a1e018c08d40e988420f3a069cf47008e020c7a18e3b01b2111c0d68075000e034c24084890836114c7a08055014a1c6c38c872f0e1a21249a58de30157228c381877e814b0374071878e8147176427f406389920ab2023cf4700c634b40238007098202947a0904d0586114c01380d101463aec0e28f3d05920b5c79c88471e99028e0318d2d01b2011c00384c1014a3d04826801b00d6057c74280a301063d0c79f83a90172041c3cb87410836139a052c0d90e06131c37880e91e8d018e02f80470982020c9a58f4b08a60f842d885b51e9a47a43af82d705a23cf45de8f36808f011c74280631e8e4d2c161800708a6137c82683e1004e46dc7a58f3d0b620b5c7a64063808e3a143a5800705920b141658f3d1e6e3d3403d9178808f02ac16180831e863cfc1d48e3b0082036422381ad00ea02e408094c1230a1cb43c980631a5a13746f181a71e720b140528f37027e0a1c15b80472201069e02281eb01063d0c1398f2303de3cdc15a92f30556106c2f383f8814b001c16580a51e99018e83a870700c504fe32b864d040d03667a38f4901063d0c03a8e3b017203647a08055088a0eac0d38f45007214440728de3027e3d2c866828104f6057c79c8f231d0a00fc080839f1e7a236c7a682cb0c821dbc3a490df0d120f44262830303e61f6c99741a79e92115400380d3091104fe0d381a91375036626c845f07b60ebc04180d90dbe476c2aa40d989b2117c1ed83af097a13fa050c6e309fd020e7a3808301b20992041c0a11bc6020c772803908a23d1c38e844b269503660418ee50142378c01c84511e8e001c835861d0e5a1c3424140a181b210bc7a280831dca076c7a48561088204fc7a080e508363cfc7a381e909821cac30e87a50e6a0fac23d87c71a5a18fc05090cd0d7a13ec37241e9827e1c420edc13f0b8a3d0209fc1e901b31c747a28f3f1e8e03640ed84d9027d076e38e872681b3020c772871d1e8a039405c8f49035a15840ed87450e560362074c0e91d0903663898f3e8107020c6f180d908a210bc41240d99e8a3cfc7a383eb1a5a059406c472b9e7e3d1c39583e51e82136430e8f4881b3020c8668de281073cfc7a388451096020c7a080d907ca3d1206cc16508a245b441d898a810721147a384d91e92020c06d80d91e89212e69680d52696020e01c88451c763cfc0208f47111e136420d8f49010647ac30e48459e8e00e4079906b269503ce0b280f30a0d1e3e696874b9e720a047a547279e7e3d14389c3e50e2341ac7a041e9885e27147a240d98a5a1164003906b0c3a1cb438680d903d23b94241c713090507a60dd888f085e378c06a8d2d02ca443a06cc3ad08b241e493a906b000e4bec8c18713085e))))) (q (q (q (ReplayFast.packedGroup 6 0x7a62f091b283b719e4124418b973a0dfc64d417782ee2cfc109812103d22d0c0c58a3f03b607aa109c9d9147e05dc59f81eb147e07a45a1818b15fe11c41e182130442517410785b9034d088651f82ed1daa2baa109c18b15fe0f0c0f48b4308e205dc59f807f04262d14372880b0d520fcc4088791084d084e51f808d03162bfc1e18177167e15f444386df04262bac2fa8215a3de253a109cb47031607a42408b4315fe11c451f8177167e2b54341837f0ffe181ca6d83911f9d081e78390070f3e04820f9c7bb046d062e10381f3040e084c51f86a910221eec0c5803913b22bac11b910b165d062e0f482071686062c59e8177167e28fc44389d90d52205c37c8215024215c44374215a33218a480684bd1db6086c819421383162cf410980311689084e36f8207968e07a45a18177167e28fc4ec8aeb115e2cf406e812129b618b487a41f78bba53ea0f5c011167907a651f8177167e07a42a28aea83d304843718b4503d200e432f81ea83d307a40f5cb3d290a27620f4c6e3168a05dc59f825313b1062e0bb8b3f002228fa0bbc59f03d22d1c0bb8b4523ba203c81d818b15aa401c69786070a5a069c51f806105423704a62921d167a0414336877d006248dc053418b8b3e05dc0f48b4523ba20443f48b47031604840f583930c0e069c51f888706220a846e0921d248a2cf43368667208e083c15f89d90306024c811418b8ae6184c2f6839305224a4c0d3417783d22d1c2cf86e3168605dc6728e4115aa069c0f5831102424fec3f487fb0736062a0bbc1e9168e1b8c5a1817703ea2cf20bbc82b0df2209c3f481e9168e1b8c5a1860d0b3e28fc0fb81210ae617b40bb818a83ef344c51f41f58ada1834413882910561f643ea86f9259235cc1f2864283d728fc1bd894f15d507a60f486e1168507a65758a3f03d22cf40f58aff03ea28fc42c820f251a1f7440b90c103e507ae2b68471078636e4a7e87df0fb2181c30487a30ff6048432482a105da180476a83f300fe109a0f4c1eb15fe07a40f941eb947e221c0f581f582421b7c2e38b4483e71b7c5a241eb915e126a0f4ca3f083625220f0c6df12f1076e57f89390c162d1c36f856f15fe2d1471c936883870bd43b941b1a5921f5c81d8ce4834f002457541958c1a4b4a0c5cd050c89055e78b8f0d07ce346a09fc60b0675047e59c811f165504ae0e990fc823f04ac584411b820e084a031c00900af015c08d819480af04fc4b0806300ad046e36f8057834e062c4b3896b00ae257c23a815680af25a402b89610236015c08f8960834f06c44b0805712d225640d38957078e062c4b38471090242ba0d8c1a7027f255c0c58967036204fc49d41b1802224ea0d3c959023625844af818b12ce25aca2d93b10c0e182c2968533024238fc4ae419592d2015c4b0811b823624a20c5c18b12c252144944157a16654740ab839b0609062e02b86e312d1055e29b895a80c7015c36f896880af1a840ab893b00c6259c51286a100ad018e0c5896b00c624ec403895480c71a84030803100c6255a0c5c6a10315018e031896b031724ec02bc05712a9018e4b48063202e258a031c96900c625744aa89291276061c9f0884300c1018e4af847312d2062c031895529b624ea0c5c6070c5204842b7819482af25a4031d09302421fa45f889290fb24cac107936f0ade04741e1895680af25a402b815712ae018c0c5896280c70a84aa9860700c5062e80b896882af20fc045882312ba14cc4af413f92c6055c09f86df12d5055e20d8969202e25244b0413f827e0dec02b837f024225544a981e1067e0c443fd87f907de258a09fc471083618fc63389630bba00444b083c309023ff2095d3290241047e09882291275046e457893a82330c4418e41078012041c48689b0820f002408f811b0dc252bc08c818b020e04ac3d886e3013202443709159278e01844f1412ba802041a08fc11b0dc252bc08c8097023e06340c5829d053200bc9159410823f14a4338954b0731046e17d811b080601f46c082c10576025c14e802e8237041c20183ff0a3e01f4014801706322b14a378377227a0a640489238820f4cfc083932d267e148c2548119012e1d3a08cc18b086a12943b9922a820f022c081c0090be503ce0c3860b0eb6295414883f301d342f41bb40dd8c16055a06cc00915b903568dc94da81a7002456840b989ee173a059d0cd033502c644492f6814b22bc4a440a195e6020e52380a5010638dc0904083948e02842f386a910221eec03083111686020c59b80a51632278439488af16c62c1c36693e08107291c05280831291026e2bb80fd044208d4ab9840f005d020e04180b101360292058c0a515e62784055c8af004102965a180a501422c645a686a910321f4c40887ab1ff22c1c49183c5091a38c424540a581422c645a686a910221fa43ec8ff9160e04842b7932b041e278408e8a468143278452380a5169a02844a440a581422c1c5a180a51652429c4b385bf0d5102960508b0707862d0c81c88190fa6205c3c688110f221f6433d80a1160e01340518b550a964f449418b630a5a2bcc52381d1100e08540ce40a39c520482050d2310107278457980a301422d0c88593e1166e05d404185468147424c58c80a3166e27843dd8237148d028e4f080a300c224c457940a393c2442c57940a193c2) (ReplayFast.packedGroup 6 0x2a54a80852d079212a498386dd113a01d403980d51192227c341837f1cc50356906821b0f3a39744564033801e024c04c807500e6242c4878033034e210c5e595011212146c3059243260e1f9c453882b200d00ce0368529095612a41e481a6801f1b7c371803301aa061c0d38181030a003c0c380990905003e0468093042617f4301829f001e193a06ac6e30dbe026403a806f01aa069c14c879d117e0a8e90288b2853322dc3dc807100ea48cc46140d580661b8c36f80930132060c0cb80d50a5a1554859820104fa092413f891f11fe507446e427f80e201d4037920504361e7491a88fa849301c403a806f124a24044709205242e4b82100c071118e2424485890f066a23da0cbc21301f9035601986e30dbe01c403a807301aa2424485890f11ee490c30587ef040205a63e088e523f642cc01c40d5813201c403a806f04fa03548598169124a24044709205242e47ea0b4c16911f6086c47f41698306024c036807100ea01cc91985330f7e3dbc3d087e7056e48343aa937681ab02b40b4811306ae225a056c07100ea01bc492890111ea481490b912880671b8c36f80990e8e00cc15b80ad093609f406a85af082a105c06780cd00560ecc81f930710fe0d9c44e8113822605a603a806f240a086c3ce87b911d9044e03888ff11620a8c47840d584fa061c22340ad80661b7c3a38093081202b436f8033056e40f410787470dc60664049809901aa230c36f874702d2044c45c4169832e414c3478cdf09ea12b4066882e8227065c1f79053056e1b8c0368073022621cc34695530c5618b48b8816916d609fa0b4c6e30dbe1adc359919104c205a413f4113841e15fc08988b281ab02641f7808d012601b40bf818301aa43f401788732ada45c443f9215129e2274124811310f5092603888a911aa3c7c47c411380ea01bc2b6935b078e2374467829911a102b636f8033056e40f43a386e3011a024c04c806d118e242c4878905015a23dc1f781a702fe060c06a802f10e621fc14c88e4815b061c0d340338dbe1b8c0368249006602340498099108605fc0c182a1077203541f7821309c900ce12480ff0dbe1b8c04980330056160c207840b07660eb481f80ad056a2d741b181130d561a441dd41138012103c0cb802b207e513403683ad07661d1c939902309ea55fc1ad8065068e1a64137919a815b032c37186df099e001434680ad0bba4642019c06d04921b7c3a386e324e60664049809902260aec89383cf0c9e00bc829819708220eac82080cf08ba199c2be870509ea21cc12d857f00e600ca1e7c08d01320f3c76d8181081a129c82a41138332024c14f82b50bf600bc82081130ce61aac348868d07771abca7742498dbe1d1c3718099093609f4223827d00ea01bc0bf818724ba105c711842510fe09243ce920d08562c641e3891484931ee43f08249077623b224dc07500e62424485890f24861f9c4158f07034e229c0c38691062225d2241c27d088f22fc216c8bd0436230a13ec075119623344648d49118a061c459403384fa09fc5b581690d6600ca13fd0cd0a02140a13ec27d04fd109625e9261093e105a1f6cde71c36168470643d380de01cc6f843bba41623e2124c07100ea47ec81788ce843701d40378073249e48120bdc0091131035e3be8061006200ec06b849b02f613b433e877d078611bc352881110321e443e9842d250601fc0e881a282f71df401d803102f6293c53d867d0d4a20643e98a61043614b467e8a790a5e14cc53b8a81214e1b8449f88d32459086e018817b149e29ec33e86a5101e40ec8428d2f11a61b84540417b8efa00ec018806101af4c3c02684bc81030a84867870121a21802026c66d0942127424f83ef0bd6086c017403b8076184401c403b8c2200c4241817b078611bc354804d0492204440b881909821f643c8878d0fa60eec2c98425085a0fb4941844701ae00ec040878107a5133690184cd205d126e0048a3e8907002457c4249801200c4030877d02ee120c24d8ae315f6210c57e9203049213360ba83f30e01126ea1486a5101e40ec0308ff9161a2b9456792f7163a4034370849a8993002457244c5861618ba24dc0610d423d6c11084731ff24fcc58a82ed208e083c1dc8ae48917499c2c74483947211ee7fc8a36865f190c1978562889710c421c809500b9087e5a68b231626087c580444580f601f406080c32b1510f60048420885f026427c8178884f44b416044218efa278a1ffc009169d0fbe01683cf8b0a0f3a1edc07b07550f3e14f83aa879300bca0f954a858b23ac162422d84ee08b202ec07d00b90eae2ff8dad0c050ea6866898d00d50e3e06f82c720f6157a1c0cf771f220e7c77b401f803e008214ac2950e6e31fa1b5c0bb22610d460299526867f2834490431d87be0f84016894a84ff20d413f830684e309e4138865a860b0024110413f88ea04fa074c18701d10c0e995812084634c3c11842f780122c52168c94d192d0b3e0c186f520221a1486885fe83571a84738835b0bc206aa162c00912a907d60fa8e40855b14e434342ab88ea26b214cc4970a7e54f480a88270fb21eec7c292c88237046c92a40ab871e02aa132c35d0a91092633d8cd4846f06fc1c041af835e54ba11ac3590a6100960148024844302845b041c5838a0daa109c57d079107ae37b86630999)) (q (ReplayFast.packedGroup 6 0x6c3dd804700da0024056406d803a01b404580d4808f002443d400f808e006c03a80710f76003c8fd841b00de007400581310ed223e442188b880df106c00487bb003a01b444580ad013621e2023c79100de003a00ec01d00160cdc84d920a803b0074489804710ea002445789de808f002c00e8913026208a443a401d8016426c00e800b00c2044c4398073008e4884578891680e7044c4398073269a02ea039c0ab0016018400e811310e601b4038807500e624544658925026242d42f888110cc21eec82188bf11fe0c449568717112d02ae0058061003a044c439807100ea049c48a8925216a20443dd88bf062202ac47f91fb1a6a237410b88f0815702ac43341278016018400e811310e601d403981550ad6197435288110f7605a409386070bdd05a60388075122e22e408388f923f634d446a937511cd055603a80730be1049e377800a822701d40398154803b049c0898873003a20443f48791001601cc0b48e2d10ea24249068865115e23220b4c6e100ea01cc48f81558ae617c2093c11310e6002c03989131c5a1b8448a4113803a2044004888b0016018408993e10016018418892ad091a1eec004807100ea049c296851d0a32220a093c00b00c21fa400490ed0c0e488444941138016018403a807302264ab49fc8e5f0bae08bc10e95391ee2224476041138226175c10441138016018418a806d00ea01cc08983331cbe175c9558cd1075a3dc2089c0730bae3d9a05dc009111501be03a806f24c902b6038807510fa47ec4414047801601d403990a0803b1aa4005401b801221aa005c00b00122172007c00910f9002e0bd800910d6035400586e3001e02ec217400fa1ea002e005807500de049c00e800f06ba37f2007c00b00de01d400e80731bde0a741508bc7008e38240bf801b001e14b437186df0ab615541008455216609f4708824908e60dfc458400f801601bc03a801d00e637bc14e82a1178e011c70486df1c26003c85986e30159003e00e807500de002c70980731bde0a741508bc7008e1b7c704817f024e006c3718113015a1a3c27d800f03461afc70b8461089a37f2056c01b065205a410d837f114d007600d800b00e201bc829801d05423abc36585af082e10541d980cd260e21fc0568dd51ba60f946ec40ad8dbe02b200ec1270036002c5ad817f0302055400e86df1d5e105c43f80ac82ab07140aa86df02090606037807306ba37a20aac415095a3b54348868b0ecd049e36f81270036002c0aa948303022d6c0e28185082a12b476a86910ecd0616005948883030db4150819b224210520aac00b0036049c0aa905300de00742d78417082a10941d980cd08ba4484007930710fe066c0c0836f12ea1a34439903107da00246eb418180de01cc6fa8df30d7e37aa00ec06d1daa0a84a628b5b08ba00720aac07100de01cc757874705423742093c00b0dbe5224005806f00ea2f1c0398def06da38240bf82a100361b8c089c06f00ea01cc6f78da10ab6385c70986bf02d22492056c01b0dc6126c13e8113015900760bf91a48037002c92b800900361b7c4be8af700361b7c00586e300da01d4037801d117a049c0aa8e16824f1b8c00d86df117a05dc00581810e8e148420186df00da1b8c00e8181030a01bc45f860b1c3614e445a868f1b02049a0c0c07100de01cc5e38dd1080e2d746ed8af7117a055630588be80371b7c371800b034e006c0cf88bf11662f1c038806f085a11cc20682ef1bb1006e37181a70906006c28f800b00ea01bc14c401b8036002c0368155101a0a6c0c084fb07a5055600d91e3081e0614112401b8036032405e80bb030a0554291840f044b01b46c0881e8303138415e4155801601d403786690ce2148470988b502aa1bcc8ba415580ea01bc6e784c70ebe382a00dc00b03021b8c036807500de01cc00d866d0a3a14846f78e130f8a17f414d8e0b094e2724708815528c6079c6e78ddf098e44d20aac06f00ea0d946fe401b80da002c371827f0036060411f8155044a17fc2fe829b081a1bca112c06f00e615f443982a3057e0af41128dc31bea09742d08de0854701d403785fb0533385435a8dfc82ab01d40378073094e0a646f785f702a90a662068b5d20aa0af213fc1850302084c13f802f084e0a7c76d9465094e001213fc185042606040168353132d08fe0c0800b29190356004887880171b7c0054033a48a0a8418c8375071604aa005c6e30015003e038807500de240446688e123f61efc3d0842b078e227411f89168017003c04c803301aa05a400581a700ea01bc14c879d054505a60388075121e240446680ad241a42cc3ce8eab11c1002e007803301aa0234049809900e201d4039800b11ee09fc4848201248614fc0b487ee84ff49141858176801701b403880730436491438082a10cde0c6493984cf1d7a0dd4005911b1d72158475f421b80ea09fc4628d491191035603880751216249447f88bf246614cc3df87c10fce20b469788b106224e8c1bb924506f60adc9bb8db32a3221ca019c00f013200cc10d80d51196249423782b506f60dfc45893a3117d0ad604c821b011a024c038807500e63b4c75e8ecd056e0ad417182df1796116c0e6915885bf111ca4582de81ab024c04c80d501320c3423988b2861b01c476386b51db1086e939830d28d5035603688431796) (q (ReplayFast.packedGroup 6 0x15ec57442f5a9b62cca152c31123de0dc41b982a502fe03420bdc6070c1a05ea178c00913ad0a9e4a782a10bd60e141c1802b1b4505be0048769041e1aa440887d91362276c823932b13ba15144ef40e18b0a00a4153831702de038497f42ef80122d4216fc3270ef90b3e00489da856f037401040a981ea02a2122c2450c2618246574289994a249c6534245933232aa00ec01d2535003e299800e847314cc24887da83070234049894f062247bc92285f503064042115c18102ed042e305810a843f41ac3e2857d08f1080617a86ce832b075420f410b8fd620a438a404b836e131c100403b8dc200ec00489e10096042c01d81918012277c4e785c713b9012e350803b0095042e10f810b0aea0644314860505e2490487f83ad20d6065415383a303a708bc2cd4195821606440ca85d704550656008810a8323042c00482de821700ec00489db0076002430889d2809700242108245136100ee08580610dc21a8401d82f90aee165c72f804a82df0c5c6cf404b8686153a01dc03b0216018402586e1032a07fc0ce816f005618948b6844a82df00ec0ca804b03fe042c370812b00121cfc11c80610aee459c350821f22a2507c7ac838b0da219cc27f95250512502ca04403b82160654095803b00960be4117943a8077042c01d8195025600240988a408097064402582f9045e04c2025c191032a042c030816f02fe012c54e416f812a05fc0c1818700f24f64962843702de43bc0e994e907120a243378b9a832306540bf818300f2042c030821f2022064446081d3011e0b3a0c8c2b70216018403c8195030640440c386e105f24aac24091b306ae09e4177836f0322464a177c6e102160184350821f2212472c17742f9821600ec0ca812b06c10ade0ca810b007604ac0308009056e2902167c18300f20b3c153836f061e00ba15bc079030640442cd412b80c200ce15082a3057e3b5417c822702561c0403e803282570a8415182bf044e3b5417c807902550a8e03b808d012600cc095c18302fe04aa0cac4e9014a042c01d816b80122bb2085c6e1032a0adc1c3880722161aa440c87d3102e1be410f800902162a8c1d58b368217065415b880727c205d40b5838d0622042c1bc86a910220024197852d147e43b4151917c871b002451c847b14810cbe3dd8513092228e2025c1990096019ca89416b832a4adca74832f026246cc131827902d50cbe2bb831102160de400d80d1011e05bc0d142b7856e00240bb91e714690ade0048ae3099200241d98177032a087c7fc8aed0d5220643e988170df20024579847311b216dc19781d10c0e0e34a7192e3056e068a1d9c00902620d8a1a9c00915c506560ca81d9814a19920cac6650d5220643e988170df220443dd821f00121b840ec92b7070e4f84885829102ea0d4c0ca885f167a0cbc2398b00832b1aa440887e900120ecc090856f03290ece35488110fd21eec004817702423fe457e946125c2181c29691f928410d4e00486650dc2076488583870d5220643e988170df220441a983b316321eac3ec945f26e232321d9c21f26c20eac01c43538012199437081d922160e1c35488190fa6205c37c8811043e0d4c05083ab88ea0cba0ecc1d915e50d8e5768ae51ff22b8a0ecc6a9102e1be45728aed1ff20d8c10781d915c50d8e35488110fb20c0a1b0c00914810a8e04781d2848b201c4e7421f86c2087c34b803b0cce00245898e2f1471087e34b836100761a4c34a8009048a0d8c31f82a3043e2d22151c36106c6091400486750d4e1a5c0308177054600243338e2f146d0d8e1b080090dc20282122c69706c201841d5803b00121a5433a83630d4e204440c87bb0fa60ecc63283cd048a2c8a1e6c69706c200ec1ddc00916610ece333859b0d2e0d8403091b30d261a54345866709fe18dc1ab827905b10d8e1b0869700120ecc004866706c50ece01d8b3c86c738bc51f43618d1600240bb8b1b0dc208841b0836314910eae333866909b61b5491f43638d161a4c361869500122cac5a785a916121a5c57a836308ce05e421e436380121a2c34986c30d2a2cac2d48b090cce0d8c3e8856903a24a444f143638df224dc321955d02410d863338e2f0d1600245244357937246ca1a9cc8103e600e20a6cd911d5a053478a4351817e030c2ae43358ca60162199c107023617cc9c183fd28de4cd45a94329901e40ec40887e913ba27949fd89de861b0024592419595f204849918b0e809f18342b683270d52013c7218195208e0e4c40b855f0fca1be43ac8d7327de10fc073823e861709549c294632aa90bbe27f841885bf00445f842b5873a39ea151c3c106c10a664718a3484ff14fc41884eb0f6640b213ec21b0799002e005835082db002c0b6424980162cd2062c00b018908fe0058d52844b002c6d3421b80161ba210bc00b0e310826005881c8403002c888418585d619444e4418188ea409a0bdd5530d8505a6082811482ab0f0c4bd41278a6614fc5c741138b12075206ac009166502ee0048a3c815b1b7c03a40ab803e454204dcf7d108e3ef203ac009167501ce26b93b280e30584a29406f83ae00e2036d1c701ea56c2023c009167100769bd9322801f07cc0bc87cd2451002e0059093001221ac06a800f0f760074005800902ee217441d884311021334441401b880223f42fe400f801e) (ReplayFast.packedGroup 6 0x47440b86f9001a041c050815113c9003600486a910221f640028303041e1fa409080f70ade04744e74005801200c435488190fa603dc1898085000a145c08986e10122022c203881b02ee003400b80970f0a063c21a848d08ce1bec2b18b1d0a722c32006c40702720e64a8285230e46478485c866700190246018800501ee0bec004808502261b8410082a1278e23cc76a8da3012206242a188548403002404289ce8227044c07b4005810a0024018800528ee273a002c009010a00c44e780a10d52205c37c88110fb203dc1508311278e23cc1bb808b100e1bd43989037002e1d44002856b0b1a083c15d82ed0c8a20e44f24085806203dc042947723ee15ea042c0f700121aa440885890d42021418281d504020b0c49a804703e62b92161c2fb1dde11fc6c0408581ee0264018841b0b121a8431f82c3007620ec3a984bf0a0e17944a082e1028e0212161c63f246109f6291804684b3213402341cf85aa09f207bc009128e20ec06b8009136228d451d80f712ee011a07bc009147e035c51a80f727c6480a07bca4b146a035c51f86a9062214cc0e7848d097903765a8817706fe3c3a056c2c3015a1aa440c87d3026e09640e880dd06b214ec12a831122ca06fc5af80f700d2079207bc00912a22bcc3648aea81bb02b412c82f5062e489c197831101ba03ac07b80f101f23b548da869d028e0d6443883431b02098c9c18dff01090d0eabc8768865f0964231431784b21cea17ac009058602b412c82f50a5a4db402389bf0a66272a17ac1d11b1205da161d0a700750966056825905850a6e14d817918090b0e1aa817684b30744853835505ea00ec3088b5103a2429c35488190fa61a842b48d89088214b409b869d064e49bc29e80471c3e128c8f1927d26da059c4cd81990b3e1164379847705860964104800685eb1aa440c87d3007600e46c4852d15ca2c7496d926f008d0bce9dc804681fb260407e42a3854616e2178d2eb14520b7e0048b1884773e8c7ce850f1d85081e3f487d90ade15e49b741fba8ee253c1508215223624aa06ed47723de20ca05cc0dd015a08a405c8009148e04ac01d800914961aa403080ad101e40ec0048a3319ca07de52185d7236507d611480dc832b24cc229924882570374056806124b22ae495c84bc81bb018407f80ac8173018405685df236602b606b800915ae02b441d80b1001202b416f86e115da04ac9308ab1152e2af4a0c804681630024520800913b6002456b80ad1076216c0048061016200244b940b18d4a203c81d8aed1646210c5a880470a7e42c2056c0090d4200ec0308b13084229045768843015a011c40881f30f561eb458040ada16a2e9a04dc1fb1a0101d60c18ed4808f002403a80ad032a011c04d8b310d1a17543634075966602e405880748173037458f80470dc62cdc155817681631b7c02340ad832a037458f804701722b4c27e8177161e02c4056419582ee037405c8ad300ae011c36f82f481bb011c056804701362cc46588057008e05dc0eb809b16621b8c59b847501722b4c2b487cb147a40ec5749007040e38dc28440b9808e1b8c00480b901362cc459b85e7008e17841ad90650dbe2ccc31986091f9102e604d804700122cc40f481208137002404d40a78542253c0c18861057d026e0538ad3008e1b7c03a86e3166e026c303860d0c162ccc0fb81208137029c56980470dc62cdc2c482f101362ccc2ee817728b62c3c2d180b88137011c3718b3701361b7c03a856d01ba08ec1cd87f081bb029c56980470dc62cdc1ad86df00ea07d4023869101b9026e0538ad3008e1b8c59b835b0d221b7c03a809b166619fc30686450ffa1fe43ea903b07ae4bc411d80dd86f633bc574409b808e1b8c59b86df00ea09542ee809b0c0e182ca7c81208137011c3718b3702ee17741ad847501363f22053c009147a0024574819500122cdc02386df00ea0dfc341832701ba2bf417982a102ee11cc053866f243a03f430383f3200e191c41382ed0f220af403f8428814f0a841b88fd3020a0bac05342f38012037457e8195166e011c36f8075024215bc30594fc81bb0bc404c82f301ba13840d0836f26a10376179831706320bc40ca8009166e011c36f8075064e0cbc06e812100ba0202179c2f1013206540048b37064e011c36f807501ba04843f682f31da90cbe11380670c790bd603a837f163e375c0f542438c1604820cac6e3008d02e62ee835b262202e403240bb830616e2023c04700ea1b8417a40478486065402380bb00c21af471b82f1166213145ef4243832a0bd417894851549065602380d70177002457482f5032a33dc05d40d58132070c1889477094a26d49a8842702fe0e142dd40bb8622011c354880f207620443f480bb27f603541dd80bb008e1aa440887e90fb20bd4178825304860cbcab7800915f90cbe0048b0e832b02ec2f382f10042299a05dc1950175080604c820126b21bcc6c584be861f11b473d41958012065217cc37b0d3d065617c8ae902420bd40ca82f085f3011c05282f085eb011c17880bb014a02ec02382f50d5220443f487d905e2002409082f91662083c2b78c0d023a2bf217cc30316610bd60048b37008e0c3c85a880f2076002405d82f915a6365c672860705ea2ba217cc0bb0012221417c430f801201d451e800905e200cc57442f985e2)))) (q (q (ReplayFast.packedGroup 6 0x4ac004800515da20ec123404f808e0174027802502560024052947714690176012812b0012017405294c7043a08bc81980610116028e51a80a1862219ca045c05d014a009409586a9101e40ec40887e9001219ac34b869b148628d452593fb14890186261802480bb011c027c005004a04ac354800915da20ec1888b230482013c0ba93e105dd013e0128005001220ec5919203167900ee20f857a804b0094004800513b6009400489cf004a013c11486a9101e40ec40887e903ea004401d800901fe0c4409093fb13b9013e012835e807700ec2fc8025807600940458009014a292a012c0090116029451c808b0076009403080a10146013c2bb81d321f650fc8d980ff00362014131827900ba25fc05c40a38012029402390b5102228dc3d587ac81430184023808b014a002401280a1001242d4408880f14761eec81d827e80c3022c0048025014201842968e431d420484004808b014a07da030c0090142028c09090b5101e40ec33b80a50012179c93d837b05320182051c57703a650fc3274091800a05aa045c00500122bb4012803b00120014177804f111a29042bd80b0809f002405086c102410096004803b02ee0014a42896f05de223457690b51022203c40c87e920761f4c04285ad004a022c090804f00c22c041888f5f255e011c1568b4907322a5436c8b2281170014004888d1086107c02380dd15ad021600480051481013e002810700c2011c354831101aa204440983f3066607cc8468d21189d00fe01d880702550016002804f0d5220443ec803f0ed2083c3ba403f81ee0244107931f010a03dc01f808b0cd219c406b866d057e024c819824d0419022e07b803f010a19c4148808b0646013c354803f010a127402380f7000a013440887e9014615bc09040a3a6460482048c6a910221f643ba804e811701ec43b404d893a127c33683db0099021625e803e809f013c0514083a4c2011a027c005007e03dc41d804f0106018435483111022205c40987d90f7602149958091041e1da41918b0b27c2442c0ba804721b2181c876852d21522bea042c08300c21aa440887d906220214045820f06460482045c03f01ee08c41814085800a281a041c04f01ee18fc35080d7100e1b92027c04f001200143708082809f013c0028084810f1274091404f809e069c002803f10762ee485a88190fa60c3a027c005007e20ec04390b510321f4c0458c13183a0ad4027408b80c242d4407903b10221fa435e8005007e162441d80a7015a208c045852d255e488c0b7825307f502b6002803f107601840538311216a203c81d88110fd21eec3ec837b27460dc40ba8291015a4cac9579461041e1afc3b48253030e0c348548046815b304460d9129008e4c8450340a78d7a029c1bd93a30e8e040a053d0b510221f6401f800501ee208c29685f301164cac10782310ed1022e60886ff1835021e002803f01ee20ec06b894f06f6208c93080470dfa2aaa027cc130dfe307201fc0d7009e3fe4045804f007e021c051c00506a5021e07b86a9101e40ec40887bb0fb20014188894f054249141bd817507261dc4303860107e647ec0238843010e1da201fc08b007e00ec07b8445009e1aa440887bb000a2f14188924502ea282442180fd1c3a011a045c005007e1aa401d804f0116204c0048ae3062204840418b0b012319dc085408381062b8a045c6a910221f642a0865d078e0024051408580122c2a027c085000a00fc6038bb70076302c0278c030cee1aa440980f70622042c602894f05f2536a042c03f05be17a4264808b010a011c0048121001200ec35488110fd203cc58e40858bd21324045831100761aa440887e90f761f64042809111be31742b7936f07ea4c8c02183bd0522088c1bb849927ed024610783110d52205c37c8811040e0c8c58b40858bd21324042808b862203dca3b86a910221eec3ec92450176210c0ba80fd041e011c1f98d110b1900fe00486a910221f6401f820f000a022c24286a910221f64407903b01ee16241b189d101220754053830281171aa440887d9007e083c99580f7101e40ec0028589251a0d8c4e9809111ae029c090403f8d5220443d58005001200fc023945f00722be435488190fa6205c3c688110f221f642b28090807f03dc00287690d4200fc6c5863f0d52204419382fb0b5a02b47c183a92abe3e847ff8d8304da022a01fc6a101ee00143b4803f00724c7c35488110fb20bec1ac85ad05820aec04680ad26de3e947d0865509fe3e7c11a830908de0a6a056c00500120552045c38f1ea900fe350858901ee0f1435488110fb21eac04584b30926125425b803f0226051c735832705f60d647d28fa11eea192c32a84ff1f4e3e7c09b80ad08860b2c0738e8f044a3bd2089c3271b163ffc7d0826d0c963d54800805303da073a048c03b163a3fe4585408b878a122a042c6a910220014aaf83c50fb24cac9f8955e80634cec8b8400da8ee1514150821503f61bd417284010c4611f4232400580621aa440887d900120014181820f0fd2048407b856f023a00340238085139e0c444f283290d36095408c837b0dfa05da042c6a910221f640048303041e1fa409080f70ade04744e7803b1076002418886e127c20e1c050830b0321003600692610075003635488110fb200240028303041e1fa409080f70ade) (q (ReplayFast.packedGroup 6 0x405429680492632028a024d22307e611c4824403b8fca185a00ec3370076011c00e81768077040c251803b07e62e64042403ba22a14b491b8084803b021400e8337115e02b423990ab014620ec05c833b064a4ff200ed3ff015a007400fc8af0109007600e80a30a664ec4002401d827e04aa006c0850dc2022c00681770216028c01d90c5008e00741ba837102ea0c4478f80a4803b003401d90c5008e1b8408580a3003e05dc19b8cf7000a15bc045829129d20074052868306fe08e4258830102ea16ea00ec00d0076431402386e10216028c0bb833719ee00142b7808b274603540ba801d015900ee006833719ee00142b786e101160fcc08d85f3076a0eb42968747222a0dcc9d181030cd602949818683131100ce05d82a1006608840068085219e53141ba91f708ba4df40bf91371d6a0122019c085017600cc431804a806700ec019808a8077209c15080bb0232401c01d80a48097012c02387d90f76020404592c3017220ec0518f8102ed020671b8005201a0a8ca6a810280ff11c404593410ff240ec1e18535066e01fc1bd9007014e253c052407f88e253f432e87fe8097210c0254049ab06150a022c00901ad00d677b86b91e2500c63f983dc801b1b84022800d0012042a006c0451076021c370947f020600d4a3b838506220ddc71b8175000a15b40068ed50b720bf489b820f0a8618041f9840d008e037428a8cdd0f79003604380450dc2003401a831106ee51dc0c1809d00620124064807f24460634207874e80ff01143708087001a00d4a3b818309860a9a01ac087008a1b840068105156a00d4018884301024f4c20840319a120272006c6e100fe00348fb803103860d9c042403181c2025c018407f85fa4aa2022c0870f521b84004808d010e0dec02294a5011651fc0818005041e15b407b81770b2202143eb8843207636cc0234045841e00240468087008a0dec19b8cf7000a021404f810300fe05d40c380c7008d01fe19b807f008e022c86983f5015901fe2b780e907e6067c869807f012203f49ad409f811a00240428087013e061c0748d0b06ee4bbc0e683110bb62a1a04fc08d0012083c19b8cf7000a011c04f8175018f028c05684910ba1027e0048085010e01141bb809f0126066a058c3190371027e0238337001233dc002856f03aa083c046808706f60c04188941f05f6176c15e807f013e02c41ec893d150d02c602380dd018e044c3ed409f8ade024407e809e811b00240838087008a02148e99351038a196407c4087801202140438047001202c41b68045011a067a043c291054202c4004808506da011467b8005066e067c03f8087015902c61b6804523a6012a046c2a106d20a741b682e300f608cc3708a95011a024c9b583c90c4207348ac845b08be0eda043c56f07ea4c8c1e1923c808b0bec0228087037e1b84a3c4087837e012c04382bd06da5024022c04506b202c2043c0b107060e1c022804b00124cc467b81bf011a448c0c181990126079c19b80872352058c0b3829d01be00141a7845f063e028c99c804681bf114c19f40b1808a012c0df86e1072e041417582e326a20aec4128270808b011403ac009014d0116022804b80120212022d33100960dec03a838905d60b8c1c181c30cb60aec0228cf72146066410781ff000a07c42ed802b0206133c19b861f011501d602581bf00ea079c89080eb0dc23b5415e8369156a002467b808701f202c48f980c904664dca058c3370be638840584075a662447c370810500ea012c99890a303be1b8467b911f020a0c4407c80df066e021c07f81311a1e02c6023800501e63e747d1850d07ea4f14058413188be0c1a07fc4e304ad037e998804b037e544c851911f0dc2041418880df01f347dc19991a681bf06fca898cf702ca12fc0798fa0809706fc07c81e703ca4cc409886e10096305c0b280df2456092c87891831a1e13cc07f40df85c64d441be404b80960b9c32a828c809706fc07c81e502621b848518cf7266225b4915824b21e203441cb843b064e012c04382a10c01012e07c918301e63dd47cd8fa71f460b646af82cb1972037c7478e490202012a098c1bf01f2079437088bb0aa64d44412410b810a021e41d8087014e041c2aa85f32985021e05380ad1076021c089833719ee00142b7926101720cdc02380dd092e0fd48e183010215021e0538cf7066e00142b7812b10760c4404380dd0217011c19b810b011602b43df87c10d020fd43f3882d0d8a4a5c2f8412b907602e2091ccfd008d047e1bf8536823b00440814005800a0ffa08cc00502f5044e00282948217001408f4103800a1b0a07fc005120503f6002886c81ef0014ab140f3800a27ca06ec0050c4d031e00280c681af001452440bb800a226a05cc005165502c60028c08815b001458440a7800a2bd2052c00515bd028e0028b1a81230014618408b800a2d92042c00513c501860028b650486088201fc36d241100967678ff10a1e3f82002c03f004a12bc004800513b626c4114801119ee38dc09889dd05e2076c4ef405da08a011a027c245051100fe012812b0012013c02e8697007e0294a6392590aee074c10e9033014500fe02e804f00120014042803f15d9017602e823d0121017602780250256562401d805d0942127c04292ab298d017625e8024809f0764012804f093a) (ReplayFast.packedGroup 6 0x3de0b7813d020600241f0817f097e15346438d3b035602fc0df81bd031203bc12d8e9f1f7e3e2407b41abaa260d3a0d3cab523a9067e0dd9513297505fe09e916c82b712d400340b3827a02cc890916d016644840bf816f07c233fa059c15b0165066609580b30cce16520cacd7d15ed03be1a78cff04f650fc141826f032a1db41c880ef01aa3e820cac34f19fe0a0c13780910c66004a0c7c63307ca058c80940ef9fb63f8c1f28fd0811f08ac0c7401b811e068a00cc019091245b407781a28033120422881030032006ca618664832304ac483401b8426006a0c7cffb07223f8c06acbd1078a2fd2002c0d5000906360f08004831306ac002418783d200120c2c2cd0009060e132800482ff173c002417385d200120b7d05f00090586983800482b71ab4002414f89f600120a5c6b500090486358800482131a4400240c58d1e001205bc68d000902ce35d8004812f1adc002408589fa0012038c36500090186002800902ce01c40308073012e130405987cd0f560dfc04286b702ce015c7588e6d02124e0405b814b0e663d746cd90d5112a09dc79940b782ce015c0a5826b1b3502ce00280970d1e05ec004807100c235f42b4856303a214b4299803305e613bc27d80b6812f0014004902b02f60184039837f15a214e419d848f0ac6181c3e687cf0f561ed425984cb07960f441e28ad920ee2b5a030c00500e20184004817b02ce396474e817f00a204040b38147029605246ba8f0304ee09aca898fcf1e623d440e081bb03da03147f28ecd0e7a14cc0d7407180c200240b3807102b606f441b8d7d02de3f8a038c00502420184004817b02ce01c40b080731afa0bcc2488183028e514c41b818526aa072c1f98f1b203e053c35c80b3012d05860b38fe51fc605843b0407182ce14b429982f31afa01c47824121800a059c1b280b680c300140b380610d7a0ce40e4839106ca02e2030c00502f60024030812102e6059c1ad837b0d7a0e445678809009105ce002816706ca015c0eb800502ea1af40b385690f9a1eec94d8049031104860028167010a0d6c05b406180c20216002836502cd01860308085016f0014004817b00ae48b44e680b70f960484371903b1e0e2782042c00506b6059a030c37b001205ec35e806100ae14dc0c3808502e6431c023418986b60e420b9c67100664e6c57340858d7a14cc0428172830f00140b3835b020905ce7378eb30292052c78d81731b390186002837b001205ec35e8167028e0d7408280610a6602147598ed70a6e4aca030c0050d7a0d741c895891a0606840ce93af24f219c40238061030e4ad40498a32830f00140828169039a45ac347803309e20eb46e24183830600120c2c9bd159e01cc404418382ce05fe1b2805681571f8c055417b801205da039c37f159d01c6002835b06ca01c43b0807282df00140b386b91fcd05b61e2878280c3011c030845b022905ae002868d0b9629748c84167800a3ee43598fbc82c7013c1e2833082af1acc002415588ea30ba01ac00502ae1ae401a829307ce3bd20a8c009168d053641d84b8827f0d6c002413d8dc6001206bc0d700fd04e62968533015904c633f8681061904ae2f08004823b0fc4934878a823714cc019411988ea2672089c0050d1e14b429984f524ea09f2085c53f0a66284a083c02913860b6a081c6df000903fe9858480814b025c18d83eb0149035e06b823a81fb01241b9408d96522d8c0468adc81f300245aa40f7861a2e7429c8bac81e739342ac834480df01bc49740d785520f9c06b40eb8bba0012048c5e3000901d60488004808b0f4429f814c800b0114002807481d30b2407385aa81c3032c85b4085839a021206fc3e90c36392a06ec2a907d2035e7d78ec50a1e3ea206ac35d1ad6214c371835d0ef203542348fbc81ab065424040c7861a14fc9234087810e35aa05dc66f0cd617242308cd08173263c087813c815b012402340a79f1e0f9c7c840a59db24094287901a814705d4a1a8048813f404400d403b80ba011c01d83c8800b0024002407380e6011a04ec03304f9025e6d4876b1a0d02463718480811b14e41bf81ea81172ad40828488810f0fa47de40858a16156a040c50b207d011e292804680ff149c02340618a52011a025c52b008d01260c38046807712a402340338946011a00ec0e700390036101800c803f1b440c2401d888605b2006c24d04090016042800d003a007c93080a300660cdc45781f9000a259405c401f810a011c00f80a3092200740198337115e4f14002401f801a1b84110801d02ee11d441d80b90a5e125c78883f32986021200ec033066e00343708221015a05dc239801d008e0fd400f883b27fa02e200fc0ad066e011ca0e80a2803b003400e81f90109007600f80b902ee007400280ad001a1b841109261014603dc8c7401f801a02b4019833707e60fd40238085218a1b4c687401d823a02b400686e1044200cc19b801d014605dca0e8047003e4d4ca1583f3052203a4042401f80660cdc00686e1044205dc3f487fb09a1007600686e1044200cc19b883b01721f240bb400d803a0884053800d0066029a00ec0a7003e022c00e8005014e00cc19b82b70109007e056863f003a0014019806100fd007667b82210022029c00f808b1c6e040c19b85730c1a02b400e80b90eca011c01d87af1056))) (q (ReplayFast.packedGroup 6 0xb491d4001827a036c0008039001e000c00c814f00122c3417b82ab163100660048057001205dc03180db003204f40078009009e036408c8ad880c7006406d800f0d060dfc0bd81d7009e250a00cc0010017140400140018002000c04280628003000c04280db0d7a003c00081a70122059c41d8003010a44841f086bd055e037c09e854d018e433400c800b28e9031e41e88030d7e35b2048c003010a00f609e8404800320ec06d86bd007a020c3fb80011dfa049c77f837f0122022c77940019076000c04288eb01b61af404187f7219a000474b81a30215000641d80db0d7a000c04288eb007a020c3fb800f042205247298e51012209bc0548001018e022c0ad403d807a03be74c8eff0292394a01ec1671076003c001808511d60844866826f050209ec0038d51007a3a3c77a81491c9100f602983e51d223bdc6fd8f771e5206a4211803d058e36bc235882081670e041f280b281b7040c06d40ed82a212040aa816681b7036c007800300122d4457080ed00ae02140a78b1d12362cb2076c56d02a2000c004814703ae03b4596883b13162c745b183c508ea162c4a2922c81db051c26083d1024a3a4473c912107c1036e007800902062d6206bc0fb05fd028e0818009003e3e5a00dc00913c1003e0bd8103027a002405380d722ce11d400789b1139e27344f280ed0d06277c1bf8448801f03ac09e817b01ae11d40b38e4d016e029c8b38009003603ac081813d02f6035c23a8167011600240078af71afa3e5a007c003027a029c0b38ea90206002402480a301b605cc0a78b0d001e2cb206dc13d0139035e09e817b014e040c00489e101b22bcc5b1868306fe035c233808b0eee215c07e86710271035e0048a4702f22782053c009090206040b3409d880a4a4200dca3517e246b4452916d0035013e08d81128067000c04284810ba6059a006c00d02a10006866800104f609bc71a8a23000d007e4f2837f1399002e1f28e911bf63ebc7d881b501b634fc220826f0e16002c00340199f1e0f947c84013814e3572006c2d10c1a3272001c003020600340b3813d1c9a0064a33816f2a6e00240098fad1f7e007c65a83d118f9007e29c8b288027000c006816702de0064a9b813d1932004c6374003820600340b3813d1c9a0064a33819902de000c004804f003e0c3477d8fbf006614e40bb4033806632a200fc00d02ce05bc00c9537003e004c04e401f801a059c0b780030c1a3f0c00f88471325027608180091659013e25f8009009e00340b3816f003254dc7d683d11619013e081800d02ce04f4726801928ce05bc18684bf00723d8c62b4019801205dc00c883b02de0bdc04e8019009e04f40cc816f001a059c240916700063bec0eb80331342289c0b8823501dd00ce1e2926907424d7a00cc0d7009e040c019815102de0cac09e8199001a059c240916700063bec0eb8a2d135200640b880ef826e2a74828877a81af040c01980091f4220ec1e28b1c806705bc006809d001200cc0bb409d907604f40048b1902ee06640b7813d009e00340b3800302063bec0eb80ef1f42035c1e28137134900ce062899d0a5a14cc019938d013903c67d981631f3503be229927501fd035e062848720b213ca059cf8f1eea0e7c77a404f820604f400681670116000c77d839d1f25004e1e88fac801b00240bb8103027a002423a8b6308ea04f4009800d06fe0362010c18b08ea32d41bf8baa801b00240b7813d005a00840628013033205bc09e810301663e4c1c8810522b6003493a83dd07620ebcacc804f1f850036081813d02de004c082915b001a3e22059c021020620ec059801308ce05bc09e8f93020a00348ad8f8924ea10c43b18fa0816711d40a8816d007100361c8800d0f0d025607092768043004c001816f02063e8477d83e51f5a0f8494f8461020a3efca02856102a1004e010816f002603bc0348199027a040c7d083e51f5a05341f0927508c211e406180cd0f8a058c7e14021802600240c4958501dd004e0018183027a119c00480ef219a10e41154003816604f400980030206033c01080f1244e02f4077842f02ce45ec228845309f202549c480d681e3040c0598013019e000c010813d09023b7a010c10904de305c0cf40038026033c0b7813d0206000c31989c911fa03c40b340039f42004c9138103020a12fc0cc816f027a03dc2288481298600842408451298602f42fe8739041613e42c280028043058c01080d51fdd03de7d08013020612fc0cc816f027a059c078843124ea10040c740f1827a039e004822a81630f042378038805b05dc23a8b54802704f48b680f7005a051c059816f027a040c0b380ef01e2019c0ac828104f609bc0038f7b1e5a3a5472780e703da004c1f083dd098203148e5829729fe3e4c8c580b080273a540b3816f027a040c0098fad22b6200421f8f931d3e04a47b240b18722450c6e480b1057605fe267802081ef02cc0b7813d020600248b6816701de03c460b828104f609bc1a394cf2286456c2ff82bb17e100b6059813d01ee03148b68167005a05fc13780ee82ff321c081817f033f0d341a38311222d05fe60b80ef9ace0fac7d0402d827a03dc8b68167190e078c081816f10761304016825b1f2a05fa016c02d07ba03ba0bfc103034e3a7c0bf8f93033e141423a897082ff3b2474a8e9f2265) (q (ReplayFast.packedGroup 6 0x179c2d380011abe06dc028844f064e0c1c6b08481074e131c20d812d0e5a1cbc3c98d5507f233149398d62801f018c0008109027a000c0058085028e057c0b28015002e0084007831107721c841a5834d02c60774078803f04de3a6477f8f7d1d863e8c26380e325f9003e03b800b00d2000c033815f0002042409e8023001e0094137802702ce1204726927305c21ce40be8193228e045a013c02708ce00b40d282491ef900b60118001021222ec02d834b08ca102c8a3402780a2015474840258002001ca67834700a617f401f92730366059c1248f7507ca3dda011c001021237741a68bbd068d008600a82bb002f01dc005806900060594033815f2942440400b800b000605940338009146a24b40bf40178002005c68a8841125a027c152401780020424a6784d3068e0284847401580160054160807b00d2000c0b2806702be0004084813d010a004c0d180170042345430c91cd0fe9008600081090622155c1a5834d08660e0c89c84011081005e09e836b1c9a43c405740158016000c0b281a30029004e240801302ce02c42a8401580120ae44d8401380020c9c7478e491bf247b477a400d80122772005c13d001a059c0058589000204240048133002e01940108079002a008c013807d2b0a4e6406e400d8016162400080090902459c032400b8006004c09e800d0a02002c23a81670dce120200ccef71dfa131c73c400b80061404006800b002604f40168025196a03b40eb83d10d463bdc00c956b298d0096005813d004a0f4407c40258016003429c802d0006140409e80010212009403a816703ae2f0418887211f5e0abc77b402d80061404006800b027a26ac4d7803307a214e4012c6a31f5e1fdc041400d8026061c009813d001a04ac0c6400b8026002c0048b2080170024596830d027a04c4005802503ae00a40c3863318f2184c36d8f0117b2078c1578122805311d43068167080a0dac4e48f00804b0c3409e899508ea18340b3836b139204ac7e440138026213c000800900c9004e00080090026246403240138026000408480090266005c0108065002a008c01380b5017e0304061958511d24e649bc81e70089008600185010002002412c807900c9005e000800906a20192009c001001224440324001827a000c0ab80010006004c0a781030072514ca8b80a28027000c01081210002024400b808702ba4a8c004812b0026009494880291c9a03cca92810f0ce6161c92289ce8053000400b802d010e0c1a012c001002e00b404389e8802700940108001002e00b40098087013602e2012c001002e00b404389a311560c1a010c013010e00a41b58025051a008406b4025800200a47268145021e549424081030116519c1b5801700264a8c0438009051a041c07d90f524f243c47228025009500a60008017005a021c1df40178026021c05b80eb0206005c2e585cd0afa4a9c1df40178002000c04880eb254605740ce8087006200d46bf80168027000400982e70206194a009c0a701d6000c000809102ba4a8c043819d002635fc07983bf002f41ac052807e802700040018091014e02dc0818085010e00a400b802b021e044402c85b30ce615d47d280d50025029e000831d010e029c05cc1451c9a0c1a053c31d010e00a412d836b060d026e004812b13860a12048c001028200ac00b80290286032c08183351402118a043c06b02060004001815f28a6305c866819b0072028a035c157000500e60e480b9072100d6835802b021e04448c6804b20e20292018c003029e413401580f2804308a4010402d87be0f8401580cd0289008672f812b0e99003e00783e08033000c18384050069003e05e80cd043d0006000815300020244117800f025604f40018031028e0064139826120b6021c01c836b02ce01ac0038021088200b2043c4c1134d00e6018801900d2000c0008091045e416c1308273028e08a4007812b000e00e40b38021088201ac016c02d07a23e5c748891d05a608fa016c13d001200b2035c09100320984000813d0256040c004810522b637340164021801e1304000812b020600840b48fc480430004048801904c2003c260812b020604f403580951b9a00847cb406b800204ac7e24039827a040c0048e4d21e227249208bf0803300040958039077e00040488229025604f400c403180020244114812b027a00c401c83bf00330dac00c403980020244114800f098204ac09e831d07c2268c1464031801e1304001850101220004095813d2ad644ec86680f5087203bc019401981ae1c7a007c001025638f4000800f012208a40048a42801f003c00c80010256040c09e8003001203140a7943f01da527c8b38191002e00e4048806b013640c43c3825d0c6a1a140678c8706d600c404383808137040c146881513460f746e6406b8206433403582612b02286c6e640918002018e095859c80730004095822907520b6a007c001027a000c0048019029e00e400d8a47001e05da01cc0010256040c09e860d1f92063450d8e370aee026c2cc88688033000409e8009164228ec4ea800f915e029a000c0030012003c06d8019029e000409e8039061a2ca459183c50362034a01cc0db027a000400780030032053c098800902ee14e401c82ab07a2425c26583c50f6e2e9441692f6807300e46538ba108ea047a01cc009078a) (ReplayFast.packedGroup 6 0x4f4000800d0012015c0048103000e000c0028011001605dc0818007000600640ca8147003e11d42b487cd0026003c03084050339004e3d5837b032a006452580130f5a07cc00b400b83ae05da003c015064e051c08181770016074400381a7080a006c5b1808d16aa26cc0278af3037a20da00dc4751fcd002e0bb81d700163c8200ac1030006051c56e8ae1139a28cc008817708ea00540304019802201cc58e4017a17e2c2a009c0fd009219c40094015813a1202009d0c70159004600584be8003052c000400781d6001c005c0970001001e0008071016e078c9889121190e001c09e81030016476425d81850126026495e804d049e54a2005c007000600f400a81e3262244846438011103e079c6fb81c10342024c00580131ea6104c02e8047005e19c44504013816e078c98880030026321c8908007020600f400a8011103e37dc0d08093011204f400b824f0b9218e414f919e802f321c89081e3000e000c08181a7002600f400a8011103e37dc0f381c10342024c9888089001633fc055813d002e562c2fe92f30b864c1200bc001016e18e415893db0b91002e0f180070126002401e80b703c64c44001800719fe1fcc1d6800b014a00ea008c0010022002405b9311027a040c12f8227043233fc04781f100560eb42c081970c7100560bc81e280273e540f1400f82ea1b5c024400d80e20002003c001027a001c038840480170cb40f14007801240840038475147d001e09e8a46800b2b741bf8b62800704fc000c1030002001c00580050016001c09e800104aa03acac9828b0b82000c1a3853b275a0c546de8cd101764e841ca92e5143a467c05f83ad1b01000e000800704aa0034075800b0516564c09e80030026003c8929195067a51dc97a857d11de518c08684df1b02268c0b540138002002405f813b02a60192007c0010212000c1a38349006e47447d5400d8002000c2de84d709a5001607580048017001c001800b065a057c0b2800104aa03ac29d819d29b24eb46d58dbc8017001c0a982cf000e04f40a9800b08ce03d424480c3001e017c004800d13a5003e0008003001220ec0428064801b0f1408e400b827a006c0b3800908ea2762003c0030012002c0a7813d000e0034866913b2ad603d40b381a3003611d40bb400d802a0032003c015000e00360358d6a800f000c005814f219a5614000801712fe001c483828f0019001e001800b029e005c00382810256004c09e800d00323ddc7ba83e502ce003c2408a9d209d0066001814f219a00647948f2707ca059c00781a280330b1c001814f219a130400083271c4a1d5c386875d1bf637e41f295d702ce02a4702400d801a002c09e801b0006053c41d800913b627940bb89c108ea00a415983c500dd005e13380030016053c86680090641004e009800b027a000c0a783b1238e059c00b90cd2b02039a00bc00300160ec48e381670002137c1ee814f22424e5ca6784d9002a20ec6768d691ed235b402881b71abe02c400e8d6b04d23532009c0030016135400a800102c2004c00b80191a3d004e005813d0006136426f814f1076000422983d508c244842a983470042433413382c12b02004a010c0151ad23da46b68d5d0d7e054200cc00300161354000816124ea136426f813d002a130419383dd074a005c6af8ced1ad2336c0218051036e0404097872d043607b40f780071a8220146ee40178006002c004814f24ea04f4866806d086608ac0b34015827a000408480150006002c00b91c723960c440a784df00be101416240178006059c1f58016802b000c00a83e7002f055c7d240158006055c7d8400f8006053c0008237221d002e00080030016003c02f8020801f003c0058003254204f404a801508b6032482c81670012006200ac001027a032482c816706a203840a380d11a76045409a81c729b2005413380b2802b00041938d6d1a1a35746768cfb0886039416b8630801f04f4001800b001e286c97380151ad2005c0ae802309120c1a011c00908ae3da40bb4017a5ce00046b0813d028e0c9c67681b7098e04b4397801722b6115c18340178002001409e8d5d29b2094413489c90c7635340b3845d01d2358a00ac001021204f4005800302be005413794cf09a60d1c050855322b50056005800302be0054000813d0012005c12889c90c76059c22e8019886208aa00bc001021204f414394cf09a60d1c82a80a1019a449200ac001021204f4319822d04c2456cab694cf09a656642a9400f8002042409e800300160c9c007801502be09ec116826102ca01a4a6784d3000e02842a983e1091237340b3830d07c600640ee82d501ca08240d681a91d2d00560078001001600146b48d6d0256098c13a8d4d002a000400382c700a604248e68d6d1ad2113c0018327026a057468680e3035a085c1048793008241ac1ef87212a6e358c6af83a50622059c20e83f7010207f2007c0010006002c00780170043055c002401780020424001800b0012057c0b28267299e134c1a380a105ba47d40ce89ce801f0004001800b028e0c9c0078d6d1efe3f1c797815f1d363954392873321aa157c003826f1f91003e0318003001600040078d69050a353400a815d068234341cf8d5c802b04f4001800b010a051c6768d5f02c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37542 : (runProg 6 (evenMask 217) (s37542,get4 s37542 0) p37542).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h36 h44 h52 h64 h74 h84 h96 h98 h100 h112 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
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
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have good : Claims4 f s37542 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,(R (R Z7814 u44 44) u98 98),(R u1 Z4 1)⟩,⟨(R u65 Z847 65),(R (R Z4975 u14 14) u29 29),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1900,Z5711,Z1900,Z1900⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R Z6997 u28 28) u44 44),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R Z4279 u26 26),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u84 Z1015 84),(R Z5267 u22 22),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R (R Z2077 u100 100) u112 112),(R Z5817 u112 112),(R (R Z2077 u100 100) u112 112),(R (R Z2077 u100 100) u112 112)⟩,⟨(R u57 Z3030 57),(R Z7211 u44 44),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4647,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1235,(R Z5367 u26 26),Z1235,Z1235⟩,⟨(R (R Z2290 u100 100) u112 112),Z6773,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨Z3351,(R Z7452 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z629,Z4849,Z629,Z629⟩,⟨(R Z1579 u29 29),Z5460,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u121 Z2548 121),(R Z6858 u98 98),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3644,(R Z7707 u98 98),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3875,(R (R Z7844 u44 44) u52 52),(R u65 Z27 65)⟩,⟨Z897,(R (R Z5037 u14 14) u112 112),Z897,Z897⟩,⟨Z1931,(R Z5737 u112 112),Z1931,Z1931⟩,⟨Z2853,(R Z7048 u74 74),Z2853,Z2853⟩⟩,⟨⟨(R u7 Z304 7),Z4330,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1058,(R Z5284 u22 22),Z1058,Z1058⟩,⟨(R u121 Z2119 121),(R Z5851 u112 112),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3071,(R Z7265 u98 98),Z3071,Z3071⟩⟩,⟨⟨Z497,Z4722,Z497,Z497⟩,⟨(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R Z5383 u26 26) u112 112),(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R (R Z1337 u74 74) u94 94) u122 122)⟩,⟨Z2339,Z6797,Z2339,Z2339⟩,⟨Z3390,(R (R Z7484 u44 44) u52 52),Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z4889,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨(R u32 (R u30 Z1620 30) 32),Z5494,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2632,Z6877,Z2632,Z2632⟩,⟨Z3675,(R (R (R Z7744 u28 28) u44 44) u98 98),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3990,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z938 u20 20),(R (R Z5202 u22 22) u26 26),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1986 7),Z5764,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2888,(R Z7106 u74 74),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z325 71),(R Z4416 u29 29),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5302 u22 22),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2189,Z6718,Z2189,Z2189⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7341 u52 52),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z543,(R Z4774 u22 22),Z543,Z543⟩,⟨Z1384,(R (R Z5399 u26 26) u112 112),Z1384,Z1384⟩,⟨Z2423,(R Z6819 u28 28),Z2423,Z2423⟩,⟨Z3447,(R Z7590 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4931 u14 14) u22 22),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u36 Z1723 36),(R Z5539 u29 29),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2657,(R Z6894 u74 74),Z2657,Z2657⟩,⟨Z3739,(R (R (R Z7764 u28 28) u44 44) u52 52),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z4065 u14 14) u29 29),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u84 Z999 84),(R (R Z5224 u22 22) u29 29),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2022 71),Z5787,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2945 57),(R Z7152 u74 74),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4587,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),(R Z5326 u26 26),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2225,(R Z6743 u74 74),Z2225,Z2225⟩,⟨(R u128 (R u126 Z3292 126) 128),(R Z7407 u44 44),(R u128 (R u126 Z3292 126) 128),(R u128 (R u126 Z3292 126) 128)⟩⟩,⟨⟨Z582,(R Z4793 u26 26),Z582,Z582⟩,⟨(R u84 Z1435 84),(R Z5415 u26 26),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2463,(R Z6841 u28 28),Z2463,Z2463⟩,⟨Z3517,(R (R Z7628 u44 44) u52 52),Z3517,Z3517⟩⟩,⟨⟨(R Z805 u96 96),(R (R Z4949 u14 14) u26 26),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R Z1816 u100 100),(R Z5564 u29 29),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u84 Z2707 84),Z6959,(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨Z3784,(R Z7785 u52 52),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3837,(R Z7823 u44 44),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),(R Z5011 u14 14),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1908,Z5715,Z1908,Z1908⟩,⟨Z2826,Z7003,Z2826,Z2826⟩⟩,⟨⟨Z285,(R Z4290 u26 26),Z285,Z285⟩,⟨(R u84 Z1019 84),(R Z5271 u22 22),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z2081 u100 100) u112 112),Z5825,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u57 Z3034 57),(R Z7244 u44 44),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4659 u112 112),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1265 121),(R Z5371 u26 26),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2294 u100 100) u112 112),Z6779,(R (R Z2294 u100 100) u112 112),(R (R Z2294 u100 100) u112 112)⟩,⟨Z3357,(R Z7463 u98 98),Z3357,Z3357⟩⟩,⟨⟨Z637,Z4863,Z637,Z637⟩,⟨Z1594,Z5469,Z1594,Z1594⟩,⟨Z2560,(R Z6862 u98 98),Z2560,Z2560⟩,⟨Z3651,(R Z7714 u44 44),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3883,(R (R Z7849 u44 44) u52 52),(R u65 Z31 65)⟩,⟨(R u84 Z903 84),(R Z5043 u14 14),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5741,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2862,(R Z7061 u74 74),Z2862,Z2862⟩⟩,⟨⟨(R u7 Z309 7),Z4347,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1070,(R Z5288 u22 22),Z1070,Z1070⟩,⟨(R u121 Z2126 121),Z5856,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7273,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z515,(R (R Z4735 u14 14) u26 26),Z515,Z515⟩,⟨Z1355,(R Z5387 u26 26),Z1355,Z1355⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6804 u52 52),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3417,(R Z7524 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z710 7),Z4893,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),Z5499,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2640,(R Z6881 u52 52),Z2640,Z2640⟩,⟨Z3707,(R Z7748 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4018,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z943,(R (R Z5206 u22 22) u26 26),Z943,Z943⟩,⟨(R u7 Z1993 7),Z5775,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z7129 u28 28) u74 74) u98 98),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4539,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1137 7),(R Z5312 u22 22),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2208,Z6725,Z2208,Z2208⟩,⟨(R u128 Z3242 128),(R (R Z7358 u28 28) u44 44),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z547,(R Z4779 u22 22),Z547,Z547⟩,⟨Z1389,(R Z5403 u26 26),Z1389,Z1389⟩,⟨Z2439,Z6824,Z2439,Z2439⟩,⟨Z3471,(R Z7594 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4935 u14 14) u22 22),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1732,(R (R Z5544 u29 29) u112 112),Z1732,Z1732⟩,⟨Z2661,(R Z6898 u74 74),Z2661,Z2661⟩,⟨Z3757,(R (R Z7768 u28 28) u52 52),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4189 u22 22) u26 26),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1003 84),(R (R (R Z5228 u22 22) u29 29) u112 112),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u36 Z2035 36),Z5793,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u121 Z2956 121),(R (R Z7156 u52 52) u74 74),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4600,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),(R (R Z5332 u26 26) u29 29),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2235,(R Z6747 u74 74),Z2235,Z2235⟩,⟨Z3319,(R Z7419 u44 44),Z3319,Z3319⟩⟩,⟨⟨(R Z593 u74 74),(R Z4797 u26 26),(R Z593 u74 74),(R Z593 u74 74)⟩,⟨Z1484,(R Z5421 u29 29),Z1484,Z1484⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6845 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3545,(R Z7658 u52 52),Z3545,Z3545⟩⟩,⟨⟨(R (R Z810 u96 96) u112 112),(R Z4956 u14 14),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨(R u36 Z1825 36),(R (R Z5570 u29 29) u112 112),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2735,(R Z6972 u28 28),Z2735,Z2735⟩,⟨Z3803,Z7790,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3859,(R (R Z7828 u44 44) u52 52),(R u1 Z17 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z5020 u14 14),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z1919,Z5721,Z1919,Z1919⟩,⟨Z2834,Z7022,Z2834,Z2834⟩⟩,⟨⟨Z289,(R Z4297 u26 26),Z289,Z289⟩,⟨Z1023,(R Z5275 u22 22),Z1023,Z1023⟩,⟨(R u57 Z2089 57),Z5837,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3048 121),(R Z7250 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4676,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1274 121),(R (R Z5375 u26 26) u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6785 u98 98),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3376,Z7469,Z3376,Z3376⟩⟩,⟨⟨Z647,Z4868,Z647,Z647⟩,⟨(R Z1601 u96 96),Z5475,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6866,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3661,(R Z7734 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3915,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z907,(R Z5050 u14 14),Z907,Z907⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),Z5752,(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,⟨Z2866,(R (R Z7078 u44 44) u74 74),Z2866,Z2866⟩⟩,⟨⟨(R u7 Z316 7),Z4359,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1075,(R (R Z5292 u22 22) u112 112),Z1075,Z1075⟩,⟨Z2145,Z5864,Z2145,Z2145⟩,⟨Z3105,(R Z7283 u44 44),Z3105,Z3105⟩⟩,⟨⟨Z522,(R Z4745 u14 14),Z522,Z522⟩,⟨Z1368,(R Z5391 u26 26),Z1368,Z1368⟩,⟨Z2403,(R Z6810 u98 98),Z2403,Z2403⟩,⟨Z3427,Z7534,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4921 u14 14) u22 22) u26 26),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),Z5505,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2645,(R Z6886 u74 74),Z2645,Z2645⟩,⟨Z3713,(R (R Z7752 u28 28) u52 52),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4030,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z948 84),(R Z5212 u22 22),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u71 Z2007 71),Z5779,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u128 Z2912 128),(R (R Z7134 u28 28) u74 74),(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨(R u71 Z333 71),Z4559,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1145 7),(R Z5318 u26 26),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2214 u44 44),Z6730,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u128 Z3246 128),(R (R Z7375 u52 52) u98 98),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4783 u22 22),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1393,(R Z5407 u26 26),Z1393,Z1393⟩,⟨Z2444,(R Z6831 u98 98),Z2444,Z2444⟩,⟨Z3491,Z7600,Z3491,Z3491⟩⟩,⟨⟨Z758,(R (R Z4941 u14 14) u26 26),Z758,Z758⟩,⟨(R u36 Z1773 36),(R Z5550 u29 29),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2665,Z6920,Z2665,Z2665⟩,⟨Z3761,(R (R Z7772 u44 44) u98 98),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4230 u22 22),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1007 84),(R (R Z5232 u22 22) u29 29),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u36 Z2042 36),(R Z5800 u112 112),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z2963 121),(R Z7166 u74 74),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4611,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1205 u20 20) u22 22),(R (R Z5336 u26 26) u29 29),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2239,Z6757,Z2239,Z2239⟩,⟨Z3326,(R Z7440 u44 44),Z3326,Z3326⟩⟩,⟨⟨Z597,Z4810,Z597,Z597⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5425 u29 29),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u57 Z2515 57),Z6849,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3560,(R Z7676 u52 52),Z3560,Z3560⟩⟩,⟨⟨(R u1 Z819 1),(R Z4961 u14 14),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z5574 u29 29),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6978 u44 44),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3822,(R Z7794 u52 52),Z3822,Z3822⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3863,(R Z7832 u52 52),(R u65 Z22 65)⟩,⟨(R u84 Z891 84),(R Z5026 u14 14),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1923,(R Z5732 u112 112),Z1923,Z1923⟩,⟨Z2847,(R (R Z7032 u44 44) u52 52),Z2847,Z2847⟩⟩,⟨⟨Z293,(R Z4307 u26 26),Z293,Z293⟩,⟨Z1051,(R Z5280 u22 22),Z1051,Z1051⟩,⟨(R u57 Z2102 57),(R Z5844 u112 112),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3058 121),(R (R Z7255 u28 28) u52 52),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),Z4692,(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R u121 Z1280 121),(R Z5379 u26 26),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2321 u61 61),(R Z6789 u44 44),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3384,(R Z7479 u44 44),Z3384,Z3384⟩⟩,⟨⟨Z680,(R Z4876 u112 112),Z680,Z680⟩,⟨Z1605,Z5479,Z1605,Z1605⟩,⟨(R (R Z2610 u98 98) u122 122),(R Z6872 u52 52),(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩,⟨Z3668,(R Z7740 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3955,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z915,(R (R Z5198 u22 22) u26 26),Z915,Z915⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),Z5757,(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,⟨Z2875,(R Z7090 u74 74),Z2875,Z2875⟩⟩,⟨⟨(R u71 Z320 71),(R Z4399 u29 29),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1123 u94 94),(R (R Z5296 u22 22) u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),Z5869,(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,⟨Z3117,Z7295,Z3117,Z3117⟩⟩,⟨⟨Z535,(R Z4750 u14 14),Z535,Z535⟩,⟨Z1373,(R Z5395 u26 26),Z1373,Z1373⟩,⟨Z2407,(R Z6814 u44 44),Z2407,Z2407⟩,⟨Z3441,(R Z7578 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4927 u14 14) u22 22),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1714 36),(R Z5533 u29 29),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨Z2651,(R Z6890 u74 74),Z2651,Z2651⟩,⟨Z3733,(R (R Z7759 u28 28) u44 44),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4057 u14 14) u26 26),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z961,(R Z5216 u22 22),Z961,Z961⟩,⟨(R u71 Z2016 71),Z5783,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u128 Z2924 128),(R Z7140 u74 74),(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨(R u7 Z337 7),Z4576,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),(R Z5322 u26 26),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2220,(R Z6737 u74 74),Z2220,Z2220⟩,⟨Z3256,(R Z7390 u52 52),Z3256,Z3256⟩⟩,⟨⟨Z577,(R Z4789 u26 26),Z577,Z577⟩,⟨(R u84 Z1428 84),(R Z5411 u26 26),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2450 u112 112),(R Z6835 u44 44),(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3501,Z7613,Z3501,Z3501⟩⟩,⟨⟨(R u32 Z778 32),(R (R (R Z4945 u14 14) u26 26) u112 112),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1805,(R Z5556 u29 29),Z1805,Z1805⟩,⟨Z2697,Z6927,Z2697,Z2697⟩,⟨Z3776,Z7777,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4259 u26 26) u29 29),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1011 84),(R Z5260 u22 22),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z2050,Z5811,Z2050,Z2050⟩,⟨(R u57 Z3020 57),(R Z7192 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4627,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1220 84),(R Z5363 u26 26),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2272,(R Z6762 u52 52),Z2272,Z2272⟩,⟨Z3335,(R Z7448 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R Z621 u14 14),(R Z4820 u29 29),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1499 u125 125),(R Z5429 u29 29),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2541 121),(R Z6854 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3609,(R Z7692 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4969 u14 14) u29 29),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1894,(R Z5579 u29 29),Z1894,Z1894⟩,⟨Z2761,(R (R Z6993 u28 28) u98 98),Z2761,Z2761⟩,⟨Z3826,(R (R Z7806 u52 52) u98 98),Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3831,(R (R Z7815 u52 52) u98 98),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R (R Z4977 u14 14) u29 29),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1902,Z5712,Z1902,Z1902⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R Z6999 u28 28) u52 52),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4283 u26 26),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u84 Z1016 84),(R Z5268 u22 22),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z5818 u112 112),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u57 Z3031 57),(R Z7213 u52 52),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4650 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1250 57),(R Z5368 u26 26),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2291 u112 112),Z6774,(R Z2291 u112 112),(R Z2291 u112 112)⟩,⟨Z3352,Z7456,Z3352,Z3352⟩⟩,⟨⟨Z631,(R Z4852 u112 112),Z631,Z631⟩,⟨Z1590,Z5464,Z1590,Z1590⟩,⟨(R u121 Z2550 121),(R (R Z6859 u44 44) u98 98),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3645,(R (R Z7708 u44 44) u98 98),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3880,(R Z7845 u44 44),(R u65 Z28 65)⟩,⟨Z899,(R (R Z5038 u14 14) u112 112),Z899,Z899⟩,⟨Z1937,Z5738,Z1937,Z1937⟩,⟨Z2854,(R (R Z7049 u44 44) u74 74),Z2854,Z2854⟩⟩,⟨⟨(R u7 Z305 7),Z4334,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1060,(R (R Z5285 u22 22) u112 112),Z1060,Z1060⟩,⟨(R u121 Z2121 121),(R Z5852 u112 112),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7267 u98 98),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z499,Z4726,Z499,Z499⟩,⟨(R (R (R Z1339 u74 74) u94 94) u122 122),(R Z5384 u26 26),(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R (R Z1339 u74 74) u94 94) u122 122)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6800,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3412,(R Z7491 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),Z4890,(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),Z5495,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨(R Z2634 u52 52),(R Z6878 u44 44),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3677,(R (R Z7745 u28 28) u98 98),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4006,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z940 u20 20),(R (R Z5203 u22 22) u26 26),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1987 7),(R Z5768 u112 112),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7121 u74 74),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4419 u29 29),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1129,(R Z5308 u22 22),Z1129,Z1129⟩,⟨Z2202,Z6720,Z2202,Z2202⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7354 u28 28) u98 98),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z544,(R Z4775 u22 22),Z544,Z544⟩,⟨Z1386,(R (R Z5400 u26 26) u112 112),Z1386,Z1386⟩,⟨Z2426,(R Z6821 u98 98),Z2426,Z2426⟩,⟨Z3449,(R Z7591 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4932 u14 14) u22 22),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1724 36),(R Z5540 u29 29),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2658,(R Z6895 u74 74),Z2658,Z2658⟩,⟨Z3750,(R (R Z7765 u28 28) u44 44),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4067 u14 14) u29 29),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1000 84),(R (R Z5225 u22 22) u29 29),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u71 Z2023 71),Z5788,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2947 57),(R Z7153 u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4594 u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),(R (R Z5329 u26 26) u29 29),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2226,(R (R Z6744 u44 44) u74 74),Z2226,Z2226⟩,⟨(R u128 (R u126 Z3301 126) 128),(R Z7409 u52 52),(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨Z589,(R Z4794 u26 26),Z589,Z589⟩,⟨Z1436,(R Z5416 u26 26),Z1436,Z1436⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6842 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3519,(R Z7630 u52 52),Z3519,Z3519⟩⟩,⟨⟨(R (R Z807 u96 96) u112 112),(R (R Z4950 u14 14) u26 26),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨Z1817,(R (R Z5566 u29 29) u112 112),Z1817,Z1817⟩,⟨(R u84 Z2710 84),(R Z6961 u28 28),(R u84 Z2710 84),(R u84 Z2710 84)⟩,⟨Z3787,(R Z7787 u44 44),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3840,(R Z7825 u52 52),(R u1 Z14 1)⟩,⟨(R u65 Z856 65),(R Z5015 u14 14),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1909,Z5716,Z1909,Z1909⟩,⟨Z2827,Z7016,Z2827,Z2827⟩⟩,⟨⟨Z286,(R Z4291 u26 26),Z286,Z286⟩,⟨(R u84 Z1020 84),(R Z5272 u22 22),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R Z2082 u100 100) u112 112),Z5831,(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,⟨(R u121 Z3045 121),(R Z7246 u52 52),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4663 u112 112),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1268 121),(R Z5372 u26 26),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2295,Z6780,Z2295,Z2295⟩,⟨Z3372,(R (R Z7464 u44 44) u98 98),Z3372,Z3372⟩⟩,⟨⟨Z641,Z4864,Z641,Z641⟩,⟨Z1595,Z5470,Z1595,Z1595⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6863,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3653,(R Z7716 u52 52),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3884,(R Z7850 u44 44),(R u65 Z32 65)⟩,⟨(R u84 Z904 84),(R Z5044 u14 14),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5742,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2863,(R (R Z7072 u28 28) u74 74),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z312 7),Z4350,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1072,(R Z5289 u22 22),Z1072,Z1072⟩,⟨(R u121 Z2128 121),Z5857,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u128 Z3102 128),(R Z7274 u44 44),(R u128 Z3102 128),(R u128 Z3102 128)⟩⟩,⟨⟨Z517,(R Z4736 u14 14),Z517,Z517⟩,⟨Z1358,(R Z5388 u26 26),Z1358,Z1358⟩,⟨(R Z2347 u125 125),Z6807,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3422,(R Z7526 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z713 7),Z4895,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1672 1),Z5500,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2642,(R Z6883 u52 52),Z2642,Z2642⟩,⟨Z3708,(R Z7749 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),(R Z4022 u112 112),(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R u84 Z944 84),(R (R Z5207 u22 22) u26 26),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u7 Z1995 7),Z5776,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u128 Z2909 128),(R (R Z7130 u28 28) u74 74),(R u128 Z2909 128),(R u128 Z2909 128)⟩⟩,⟨⟨(R u71 Z330 71),Z4543,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),(R (R Z5313 u26 26) u29 29),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2210 u44 44),(R Z6727 u44 44),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u128 Z3243 128),(R Z7359 u28 28),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z548,(R Z4780 u22 22),Z548,Z548⟩,⟨Z1390,(R Z5404 u26 26),Z1390,Z1390⟩,⟨Z2440,(R Z6825 u44 44),Z2440,Z2440⟩,⟨Z3472,(R (R Z7595 u28 28) u52 52),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4936 u14 14) u22 22),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1765,(R Z5545 u29 29),Z1765,Z1765⟩,⟨Z2662,(R (R Z6899 u52 52) u74 74),Z2662,Z2662⟩,⟨Z3758,(R Z7769 u98 98),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4191 u22 22) u26 26),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z1004 84),(R (R Z5229 u22 22) u29 29),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u36 Z2036 36),Z5794,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u121 Z2957 121),(R Z7157 u74 74),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4602,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5333 u26 26) u29 29) u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2236,Z6751,Z2236,Z2236⟩,⟨Z3321,(R Z7434 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R Z594 u74 74),(R Z4798 u26 26),(R Z594 u74 74),(R Z594 u74 74)⟩,⟨Z1485,(R Z5422 u29 29),Z1485,Z1485⟩,⟨Z2507,(R (R Z6846 u28 28) u52 52),Z2507,Z2507⟩,⟨Z3546,(R (R Z7663 u44 44) u98 98),Z3546,Z3546⟩⟩,⟨⟨Z811,(R Z4957 u14 14),Z811,Z811⟩,⟨(R u36 Z1831 36),(R (R Z5571 u29 29) u112 112),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6973,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3805,(R Z7791 u44 44),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3860,(R Z7829 u44 44),(R u1 Z18 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z5022 u14 14) u112 112),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1920,Z5722,Z1920,Z1920⟩,⟨Z2836,Z7024,Z2836,Z2836⟩⟩,⟨⟨Z290,(R Z4299 u26 26),Z290,Z290⟩,⟨(R (R Z1044 u22 22) u29 29),(R Z5276 u22 22),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R u57 Z2091 57),(R Z5838 u112 112),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3055 121),(R Z7252 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4679,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1276 121),(R Z5376 u26 26),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6786,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3378,(R Z7470 u44 44),Z3378,Z3378⟩⟩,⟨⟨Z649,(R Z4869 u112 112),Z649,Z649⟩,⟨(R Z1602 u96 96),Z5476,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6867 u52 52),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3663,(R (R Z7737 u28 28) u44 44),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3931,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z908,(R (R Z5193 u22 22) u26 26),Z908,Z908⟩,⟨(R (R Z1973 u98 98) u118 118),Z5753,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨Z2872,(R (R Z7080 u52 52) u74 74),Z2872,Z2872⟩⟩,⟨⟨(R u7 Z317 7),(R Z4379 u29 29),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1103,(R (R Z5293 u22 22) u112 112),Z1103,Z1103⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5866,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u128 Z3114 128),Z7284,(R u128 Z3114 128),(R u128 Z3114 128)⟩⟩,⟨⟨Z523,(R Z4746 u14 14),Z523,Z523⟩,⟨Z1369,(R Z5392 u26 26),Z1369,Z1369⟩,⟨Z2404,Z6811,Z2404,Z2404⟩,⟨Z3428,(R Z7557 u44 44),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4922 u14 14) u22 22),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),Z5506,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2646,(R Z6887 u74 74),Z2646,Z2646⟩,⟨Z3716,(R Z7753 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4038,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z950 84),(R Z5213 u22 22),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u71 Z2010 71),Z5780,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2914,(R (R (R Z7135 u28 28) u52 52) u74 74),Z2914,Z2914⟩⟩,⟨⟨Z334,(R Z4562 u112 112),Z334,Z334⟩,⟨(R u7 Z1146 7),(R Z5319 u26 26),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2216,(R Z6731 u74 74),Z2216,Z2216⟩,⟨(R u128 Z3247 128),Z7383,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4784 u26 26),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u84 Z1422 84),(R Z5408 u26 26),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2446,Z6832,Z2446,Z2446⟩,⟨Z3495,(R Z7607 u98 98),Z3495,Z3495⟩⟩,⟨⟨(R u32 Z768 32),(R (R Z4942 u14 14) u26 26),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1791,(R (R Z5552 u29 29) u112 112),Z1791,Z1791⟩,⟨Z2693,(R Z6924 u98 98),Z2693,Z2693⟩,⟨Z3762,(R Z7773 u98 98),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4235 u22 22),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1008 84),(R (R Z5233 u22 22) u29 29),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2044,Z5803,Z2044,Z2044⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R Z7168 u44 44) u52 52) u74 74),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),Z4618,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1209 84),(R (R Z5337 u26 26) u29 29),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2240,Z6759,Z2240,Z2240⟩,⟨Z3327,(R Z7444 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R Z598 u74 74),(R Z4816 u29 29),(R Z598 u74 74),(R Z598 u74 74)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5426 u29 29),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u57 Z2518 57),Z6850,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3572,(R (R Z7683 u44 44) u52 52),Z3572,Z3572⟩⟩,⟨⟨(R u1 Z821 1),(R Z4962 u14 14),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1871,(R Z5575 u29 29),Z1871,Z1871⟩,⟨(R Z2745 u61 61),Z6979,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3823,(R Z7796 u52 52),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3864,(R Z7835 u52 52),(R u65 Z23 65)⟩,⟨(R u84 Z892 84),(R Z5028 u14 14),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1924,(R Z5734 u112 112),Z1924,Z1924⟩,⟨Z2850,Z7035,Z2850,Z2850⟩⟩,⟨⟨Z294,(R Z4308 u26 26),Z294,Z294⟩,⟨Z1053,(R Z5281 u22 22),Z1053,Z1053⟩,⟨(R u121 Z2112 121),(R Z5846 u112 112),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3059 121),(R Z7256 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z462 u14 14),Z4698,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1282,(R Z5380 u26 26),Z1282,Z1282⟩,⟨Z2332,(R Z6791 u52 52),Z2332,Z2332⟩,⟨Z3385,Z7480,Z3385,Z3385⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4882,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R u32 (R u30 Z1608 30) 32),Z5480,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),(R Z6874 u44 44),(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,⟨Z3670,(R (R Z7741 u28 28) u98 98),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3963,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z917,(R (R Z5199 u22 22) u26 26),Z917,Z917⟩,⟨Z1977,Z5758,Z1977,Z1977⟩,⟨Z2876,(R (R Z7097 u28 28) u74 74),Z2876,Z2876⟩⟩,⟨⟨(R u71 Z321 71),(R Z4403 u29 29),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5298 u22 22),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R (R Z2185 u74 74) u110 110) u122 122),Z5871,(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R (R Z2185 u74 74) u110 110) u122 122)⟩,⟨(R Z3121 u122 122),(R Z7322 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z538,(R (R Z4768 u22 22) u26 26),Z538,Z538⟩,⟨Z1375,(R Z5396 u26 26),Z1375,Z1375⟩,⟨Z2409,Z6815,Z2409,Z2409⟩,⟨Z3443,(R Z7584 u44 44),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4928 u14 14) u22 22),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u36 Z1715 36),(R (R Z5535 u29 29) u112 112),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2652,(R (R Z6891 u28 28) u74 74),Z2652,Z2652⟩,⟨Z3735,(R Z7760 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4058 u14 14) u26 26),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z969,(R Z5218 u22 22),Z969,Z969⟩,⟨(R u71 Z2018 71),Z5784,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2927 u118 118),(R (R Z7145 u74 74) u98 98),(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R u7 Z338 7),Z4578,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1161 71),(R Z5323 u26 26),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2221,(R (R Z6738 u28 28) u74 74),Z2221,Z2221⟩,⟨Z3257,(R Z7392 u44 44),Z3257,Z3257⟩⟩,⟨⟨Z578,(R Z4790 u26 26),Z578,Z578⟩,⟨(R u84 Z1429 84),(R Z5412 u26 26),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2451 u112 112),(R Z6837 u52 52),(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3503,(R Z7616 u52 52),Z3503,Z3503⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4946 u14 14) u26 26),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z1813 u100 100),(R Z5557 u29 29),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u84 Z2699 84),Z6931,(R u84 Z2699 84),(R u84 Z2699 84)⟩,⟨Z3778,(R Z7778 u44 44),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4271 u26 26),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1012 84),(R (R Z5261 u22 22) u112 112),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2054,Z5814,Z2054,Z2054⟩,⟨(R u57 Z3021 57),Z7195,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4635,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1221 84),(R Z5364 u26 26),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2278,(R Z6769 u28 28),Z2278,Z2278⟩,⟨Z3337,(R (R Z7449 u28 28) u44 44),Z3337,Z3337⟩⟩,⟨⟨(R Z625 u29 29),(R Z4822 u29 29),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1553,(R Z5430 u29 29),Z1553,Z1553⟩,⟨(R u121 Z2542 121),Z6855,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3613,(R (R Z7693 u28 28) u44 44),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4970 u14 14) u29 29),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1897,(R Z5580 u29 29),Z1897,Z1897⟩,⟨Z2764,(R Z6994 u28 28),Z2764,Z2764⟩,⟨Z3827,(R (R Z7808 u44 44) u98 98),Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3833,(R (R Z7817 u52 52) u98 98),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),(R (R Z4978 u14 14) u29 29),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1903,Z5713,Z1903,Z1903⟩,⟨(R Z2771 u125 125),(R Z7000 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4284 u26 26),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u84 Z1017 84),(R Z5269 u22 22),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z2079 u100 100),(R Z5820 u112 112),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z3032 57),(R Z7217 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4651 u112 112),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u57 Z1251 57),(R Z5369 u26 26),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2292 u100 100),(R Z6775 u44 44),(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3353,(R Z7457 u44 44),Z3353,Z3353⟩⟩,⟨⟨Z632,Z4856,Z632,Z632⟩,⟨Z1591,Z5467,Z1591,Z1591⟩,⟨(R u121 Z2551 121),(R Z6860 u98 98),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3647,(R (R Z7710 u52 52) u98 98),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,(R Z7846 u52 52),(R u65 Z29 65)⟩,⟨(R u84 Z901 84),(R (R Z5041 u14 14) u112 112),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5739,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2855,(R Z7050 u74 74),Z2855,Z2855⟩⟩,⟨⟨(R u7 Z306 7),(R Z4342 u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1064,(R Z5286 u22 22),Z1064,Z1064⟩,⟨(R u121 Z2123 121),Z5853,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7270 u52 52) u98 98),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z503,Z4727,Z503,Z503⟩,⟨(R (R (R Z1340 u74 74) u94 94) u122 122),(R Z5385 u26 26),(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R (R Z1340 u74 74) u94 94) u122 122)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6801,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3413,(R Z7518 u44 44),Z3413,Z3413⟩⟩,⟨⟨Z705,Z4891,Z705,Z705⟩,⟨Z1659,Z5496,Z1659,Z1659⟩,⟨(R Z2635 u52 52),(R (R Z6879 u44 44) u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3689,(R (R (R Z7746 u28 28) u52 52) u98 98),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4010,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z941 u20 20),(R (R Z5204 u22 22) u26 26),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u7 Z1990 7),(R Z5770 u112 112),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7123 u74 74),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4523,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),(R Z5309 u22 22),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2204,(R Z6721 u28 28),Z2204,Z2204⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7355 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z545,(R Z4776 u22 22),Z545,Z545⟩,⟨Z1387,(R (R Z5401 u26 26) u112 112),Z1387,Z1387⟩,⟨Z2427,Z6822,Z2427,Z2427⟩,⟨Z3469,(R Z7592 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4933 u14 14) u22 22),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1726 36),(R Z5541 u29 29),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2659,(R Z6896 u74 74),Z2659,Z2659⟩,⟨Z3754,(R (R Z7766 u28 28) u52 52),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4107 u14 14),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1001 84),(R (R Z5226 u22 22) u29 29),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2024,Z5790,Z2024,Z2024⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7154 u44 44) u74 74),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4595 u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1171 71),(R (R Z5330 u26 26) u29 29),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2233,(R Z6745 u74 74),Z2233,Z2233⟩,⟨(R u128 (R (R Z3315 u96 96) u112 112) 128),(R Z7413 u28 28),(R u128 (R (R Z3315 u96 96) u112 112) 128),(R u128 (R (R Z3315 u96 96) u112 112) 128)⟩⟩,⟨⟨Z590,(R Z4795 u26 26),Z590,Z590⟩,⟨(R u84 Z1440 84),(R Z5417 u26 26),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6843 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3521,(R (R Z7648 u28 28) u44 44),Z3521,Z3521⟩⟩,⟨⟨(R (R Z808 u96 96) u112 112),(R (R Z4951 u14 14) u26 26),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨(R u36 Z1819 36),(R (R Z5567 u29 29) u112 112),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2713 u100 100),Z6965,(R Z2713 u100 100),(R Z2713 u100 100)⟩,⟨Z3789,Z7788,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3854,Z7826,(R u1 Z15 1)⟩,⟨Z859,(R Z5016 u14 14),Z859,Z859⟩,⟨Z1911,(R Z5718 u112 112),Z1911,Z1911⟩,⟨Z2830,Z7019,Z2830,Z2830⟩⟩,⟨⟨Z287,(R Z4292 u26 26),Z287,Z287⟩,⟨(R u84 Z1021 84),(R Z5273 u22 22),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z2083,Z5832,Z2083,Z2083⟩,⟨(R u121 Z3046 121),(R Z7248 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4666 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1270 121),(R Z5373 u26 26),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2306,(R Z6783 u28 28),Z2306,Z2306⟩,⟨Z3373,(R (R Z7466 u52 52) u98 98),Z3373,Z3373⟩⟩,⟨⟨Z644,Z4865,Z644,Z644⟩,⟨Z1597,Z5472,Z1597,Z1597⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6864,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3656,(R (R Z7728 u44 44) u52 52),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3885,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z905 84),(R Z5046 u14 14),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5750,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2864,(R Z7075 u74 74),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z314 7),Z4355,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1073,(R Z5290 u22 22),Z1073,Z1073⟩,⟨Z2131,Z5859,Z2131,Z2131⟩,⟨(R u128 Z3103 128),Z7275,(R u128 Z3103 128),(R u128 Z3103 128)⟩⟩,⟨⟨Z518,(R (R Z4737 u14 14) u29 29),Z518,Z518⟩,⟨(R Z1363 u28 28),(R Z5389 u26 26),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2401,(R Z6808 u28 28),Z2401,Z2401⟩,⟨Z3424,(R (R Z7527 u28 28) u44 44),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z714 7),Z4901,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1698 65),Z5502,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2643,(R Z6884 u74 74),Z2643,Z2643⟩,⟨Z3710,(R (R Z7750 u28 28) u44 44),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z88,Z4026,Z88,Z88⟩,⟨(R u84 Z945 84),(R (R Z5208 u22 22) u29 29),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1996 7),Z5777,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2910,(R (R Z7132 u28 28) u74 74),Z2910,Z2910⟩⟩,⟨⟨(R u71 Z331 71),Z4551,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),(R Z5316 u26 26),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2212 u44 44),Z6728,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u128 Z3244 128),Z7365,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z551,(R Z4781 u22 22),Z551,Z551⟩,⟨Z1391,(R Z5405 u26 26),Z1391,Z1391⟩,⟨Z2441,(R Z6829 u28 28),Z2441,Z2441⟩,⟨Z3488,(R Z7596 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4937 u14 14) u26 26),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1770 36),(R Z5547 u29 29),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2663,(R Z6900 u74 74),Z2663,Z2663⟩,⟨Z3759,(R Z7770 u98 98),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4197 u22 22) u29 29),Z194,Z194⟩,⟨(R u84 Z1005 84),(R (R Z5230 u22 22) u29 29),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2038,(R Z5797 u112 112),Z2038,Z2038⟩,⟨(R u121 Z2961 121),(R (R Z7163 u44 44) u74 74),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4607,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1182,(R (R Z5334 u26 26) u29 29),Z1182,Z1182⟩,⟨Z2237,(R Z6754 u28 28),Z2237,Z2237⟩,⟨Z3323,Z7435,Z3323,Z3323⟩⟩,⟨⟨(R Z595 u74 74),(R Z4799 u29 29),(R Z595 u74 74),(R Z595 u74 74)⟩,⟨Z1487,(R Z5423 u29 29),Z1487,Z1487⟩,⟨(R u57 Z2509 57),(R Z6847 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3547,(R Z7669 u44 44),Z3547,Z3547⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4959 u14 14) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z5572 u29 29),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6975,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3806,(R (R Z7792 u44 44) u52 52),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R Z7830 u52 52),(R u65 Z20 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z5023 u14 14),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1921,(R Z5725 u112 112),Z1921,Z1921⟩,⟨Z2838,(R Z7025 u52 52),Z2838,Z2838⟩⟩,⟨⟨Z291,(R Z4302 u26 26),Z291,Z291⟩,⟨(R Z1046 u22 22),(R Z5277 u22 22),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u57 Z2093 57),(R Z5839 u112 112),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3056 121),(R (R Z7253 u28 28) u44 44),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4683,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),(R Z5377 u26 26),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6787,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3380,Z7471,Z3380,Z3380⟩⟩,⟨⟨Z650,Z4873,Z650,Z650⟩,⟨(R Z1603 u96 96),Z5477,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R (R (R Z2607 u98 98) u118 118) u122 122),Z6868,(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R (R Z2607 u98 98) u118 118) u122 122)⟩,⟨Z3665,(R Z7738 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3939,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z909,(R (R (R Z5194 u22 22) u26 26) u29 29),Z909,Z909⟩,⟨(R (R Z1974 u110 110) u118 118),Z5755,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2873,(R (R Z7085 u28 28) u74 74),Z2873,Z2873⟩⟩,⟨⟨(R u71 Z318 71),(R Z4387 u29 29),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1105,(R (R Z5294 u22 22) u112 112),Z1105,Z1105⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5867,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u128 Z3115 128),(R Z7287 u44 44),(R u128 Z3115 128),(R u128 Z3115 128)⟩⟩,⟨⟨Z525,(R Z4747 u14 14),Z525,Z525⟩,⟨Z1370,(R Z5393 u26 26),Z1370,Z1370⟩,⟨Z2405,Z6812,Z2405,Z2405⟩,⟨Z3430,(R (R Z7562 u44 44) u52 52),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4923 u14 14) u22 22) u29 29),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),Z5508,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2647,(R Z6888 u74 74),Z2647,Z2647⟩,⟨Z3719,(R Z7754 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4042,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z952 84),(R Z5214 u22 22),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u71 Z2012 71),Z5781,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u128 Z2921 128),(R (R Z7136 u28 28) u74 74),(R u128 Z2921 128),(R u128 Z2921 128)⟩⟩,⟨⟨(R u7 Z335 7),Z4567,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),(R (R Z5320 u26 26) u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2217,(R Z6733 u74 74),Z2217,Z2217⟩,⟨Z3254,(R Z7388 u44 44),Z3254,Z3254⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z4785 u26 26) u29 29),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1423,(R Z5409 u26 26),Z1423,Z1423⟩,⟨(R Z2448 u112 112),Z6833,(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3498,(R (R Z7608 u44 44) u98 98),Z3498,Z3498⟩⟩,⟨⟨Z776,(R (R Z4943 u14 14) u26 26),Z776,Z776⟩,⟨Z1802,(R Z5553 u29 29),Z1802,Z1802⟩,⟨Z2694,Z6925,Z2694,Z2694⟩,⟨Z3763,(R (R Z7774 u52 52) u98 98),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4239 u22 22),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1009 84),(R (R Z5234 u22 22) u29 29),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u36 Z2047 36),Z5807,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3018,(R Z7178 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z367 71),Z4619,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1212,(R (R Z5338 u26 26) u29 29),Z1212,Z1212⟩,⟨Z2241,(R Z6760 u44 44),Z2241,Z2241⟩,⟨Z3328,(R (R Z7445 u28 28) u98 98),Z3328,Z3328⟩⟩,⟨⟨Z599,(R Z4817 u29 29),Z599,Z599⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5427 u29 29),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u121 Z2535 121),Z6851,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3575,(R (R Z7689 u28 28) u98 98),Z3575,Z3575⟩⟩,⟨⟨(R u1 Z823 1),(R Z4963 u14 14),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1879,(R Z5576 u29 29),Z1879,Z1879⟩,⟨Z2757,Z6981,Z2757,Z2757⟩,⟨Z3824,(R (R Z7799 u44 44) u98 98),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R (R Z7838 u44 44) u52 52),(R u65 Z25 65)⟩,⟨(R u84 Z894 84),(R Z5031 u14 14),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1925,(R Z5735 u112 112),Z1925,Z1925⟩,⟨Z2851,(R (R Z7043 u28 28) u74 74),Z2851,Z2851⟩⟩,⟨⟨Z295,(R Z4311 u26 26),Z295,Z295⟩,⟨Z1054,(R Z5282 u22 22),Z1054,Z1054⟩,⟨(R u121 Z2115 121),(R Z5847 u112 112),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3060 121),Z7260,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z465 u14 14) u26 26),Z4706,(R (R Z465 u14 14) u26 26),(R (R Z465 u14 14) u26 26)⟩,⟨Z1316,(R Z5381 u26 26),Z1316,Z1316⟩,⟨Z2334,Z6795,Z2334,Z2334⟩,⟨Z3386,(R Z7481 u52 52),Z3386,Z3386⟩⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R Z4886 u112 112),(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨(R u32 (R u30 Z1609 30) 32),(R Z5489 u112 112),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨(R (R (R Z2612 u98 98) u118 118) u122 122),Z6875,(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R (R Z2612 u98 98) u118 118) u122 122)⟩,⟨Z3671,(R (R Z7742 u28 28) u98 98),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3986 u26 26),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z928,(R (R Z5200 u22 22) u26 26),Z928,Z928⟩,⟨(R u7 Z1981 7),Z5759,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2877,(R Z7100 u74 74),Z2877,Z2877⟩⟩,⟨⟨(R u71 Z322 71),(R Z4407 u29 29),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5300 u22 22),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R (R (R Z2187 u74 74) u98 98) u110 110) u122 122),Z5872,(R (R (R (R Z2187 u74 74) u98 98) u110 110) u122 122),(R (R (R (R Z2187 u74 74) u98 98) u110 110) u122 122)⟩,⟨Z3211,Z7338,Z3211,Z3211⟩⟩,⟨⟨Z540,(R (R Z4770 u22 22) u29 29),Z540,Z540⟩,⟨Z1379,(R (R Z5397 u26 26) u112 112),Z1379,Z1379⟩,⟨Z2411,(R Z6816 u52 52),Z2411,Z2411⟩,⟨Z3445,(R Z7588 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4929 u14 14) u22 22),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1718,(R Z5536 u29 29),Z1718,Z1718⟩,⟨Z2655,(R Z6892 u74 74),Z2655,Z2655⟩,⟨Z3737,(R (R Z7761 u28 28) u52 52),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4059 u14 14) u26 26),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z997 84),(R Z5220 u22 22),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2019 71),Z5785,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2939 57),(R (R Z7147 u74 74) u98 98),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4579,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1163 71),(R Z5324 u26 26),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2222,(R (R Z6740 u74 74) u98 98),Z2222,Z2222⟩,⟨(R Z3263 u125 125),(R (R Z7393 u44 44) u52 52),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z579,(R Z4791 u26 26),Z579,Z579⟩,⟨Z1430,(R Z5413 u26 26),Z1430,Z1430⟩,⟨(R Z2452 u112 112),(R Z6839 u28 28),(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3505,(R Z7623 u44 44),Z3505,Z3505⟩⟩,⟨⟨Z785,(R (R Z4947 u14 14) u26 26),Z785,Z785⟩,⟨(R Z1814 u100 100),(R Z5558 u29 29),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u84 Z2701 84),Z6939,(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3780,(R Z7780 u52 52),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4275 u26 26),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1013 84),(R Z5265 u22 22),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2059,Z5815,Z2059,Z2059⟩,⟨(R u57 Z3022 57),(R Z7198 u44 44),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z386,Z4638,Z386,Z386⟩,⟨Z1224,(R Z5365 u26 26),Z1224,Z1224⟩,⟨Z2284,(R Z6771 u98 98),Z2284,Z2284⟩,⟨Z3339,(R Z7450 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z626,(R Z4824 u29 29),Z626,Z626⟩,⟨(R u32 Z1558 32),Z5458,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u121 Z2544 121),(R Z6856 u98 98),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3619,(R (R Z7695 u28 28) u52 52),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4972 u14 14) u29 29) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1898,(R Z5582 u29 29),Z1898,Z1898⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6995 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3828,(R (R Z7810 u52 52) u98 98),Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3835,(R Z7821 u52 52),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),(R Z5008 u14 14),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1905,Z5714,Z1905,Z1905⟩,⟨Z2825,(R Z7001 u98 98),Z2825,Z2825⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R (R Z4288 u26 26) u112 112),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u84 Z1018 84),(R (R Z5270 u22 22) u112 112),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z2080 u112 112),(R Z5821 u112 112),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u57 Z3033 57),(R Z7223 u44 44),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4654 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1256 u26 26) u29 29),(R Z5370 u26 26),(R (R Z1256 u26 26) u29 29),(R (R Z1256 u26 26) u29 29)⟩,⟨(R (R Z2293 u100 100) u112 112),(R Z6777 u52 52),(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,⟨Z3355,(R Z7461 u98 98),Z3355,Z3355⟩⟩,⟨⟨Z635,Z4862,Z635,Z635⟩,⟨Z1592,Z5468,Z1592,Z1592⟩,⟨Z2556,(R (R Z6861 u52 52) u98 98),Z2556,Z2556⟩,⟨Z3649,Z7713,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3882,Z7847,(R u65 Z30 65)⟩,⟨(R u84 Z902 84),(R Z5042 u14 14),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1947 u54 54),Z5740,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2858,(R (R Z7051 u52 52) u74 74),Z2858,Z2858⟩⟩,⟨⟨(R u7 Z308 7),(R Z4343 u112 112),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1067,(R Z5287 u22 22),Z1067,Z1067⟩,⟨(R u121 Z2125 121),Z5854,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7272,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z514,(R (R Z4734 u14 14) u22 22),Z514,Z514⟩,⟨Z1341,(R Z5386 u26 26),Z1341,Z1341⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6802 u44 44),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3415,(R (R Z7523 u28 28) u98 98),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z707 7),Z4892,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),Z5498,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2637 u52 52),(R Z6880 u44 44),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3696,(R (R Z7747 u28 28) u98 98),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4014,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z942 u20 20),(R (R Z5205 u22 22) u26 26),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1992 7),Z5774,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z7128 u28 28) u74 74),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4527 u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),(R Z5311 u22 22),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2207,(R Z6723 u98 98),Z2207,Z2207⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7357 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z546,(R Z4778 u22 22),Z546,Z546⟩,⟨Z1388,(R (R Z5402 u26 26) u112 112),Z1388,Z1388⟩,⟨Z2438,Z6823,Z2438,Z2438⟩,⟨Z3470,(R (R Z7593 u28 28) u44 44),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4934 u14 14) u22 22),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1729,(R Z5542 u29 29),Z1729,Z1729⟩,⟨Z2660,(R (R Z6897 u44 44) u74 74),Z2660,Z2660⟩,⟨Z3756,(R Z7767 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4111 u14 14),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1002 84),(R (R Z5227 u22 22) u29 29),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2030,Z5791,Z2030,Z2030⟩,⟨(R u121 Z2955 121),(R Z7155 u74 74),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4599,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1172 71),(R (R Z5331 u26 26) u29 29),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2234,(R (R Z6746 u52 52) u74 74),Z2234,Z2234⟩,⟨Z3317,Z7416,Z3317,Z3317⟩⟩,⟨⟨Z591,(R Z4796 u26 26),Z591,Z591⟩,⟨(R Z1443 u96 96),(R Z5420 u29 29),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z6844 u28 28) u44 44),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3524,(R (R Z7650 u28 28) u52 52),Z3524,Z3524⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z4952 u14 14) u29 29),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u36 Z1822 36),(R (R Z5568 u29 29) u112 112),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2719,Z6968,Z2719,Z2719⟩,⟨Z3801,(R Z7789 u52 52),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3858,(R Z7827 u44 44),(R u1 Z16 1)⟩,⟨Z864,(R Z5018 u14 14),Z864,Z864⟩,⟨Z1914,Z5719,Z1914,Z1914⟩,⟨Z2833,(R Z7020 u52 52),Z2833,Z2833⟩⟩,⟨⟨Z288,(R Z4295 u26 26),Z288,Z288⟩,⟨(R u84 Z1022 84),(R Z5274 u22 22),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u57 Z2086 57),Z5836,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3047 121),(R (R Z7249 u28 28) u98 98),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4671 u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1271 121),(R Z5374 u26 26),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2310,Z6784,Z2310,Z2310⟩,⟨Z3375,Z7468,Z3375,Z3375⟩⟩,⟨⟨Z646,Z4866,Z646,Z646⟩,⟨(R Z1600 u96 96),(R Z5474 u112 112),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6865 u44 44),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3658,(R (R Z7733 u28 28) u98 98),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3895,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z906 84),(R Z5047 u14 14),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1954,Z5751,Z1954,Z1954⟩,⟨Z2865,(R Z7077 u74 74),Z2865,Z2865⟩⟩,⟨⟨(R u7 Z315 7),Z4358,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1074,(R Z5291 u22 22),Z1074,Z1074⟩,⟨Z2136,Z5861,Z2136,Z2136⟩,⟨(R u128 Z3104 128),(R Z7276 u52 52),(R u128 Z3104 128),(R u128 Z3104 128)⟩⟩,⟨⟨Z519,(R Z4741 u14 14),Z519,Z519⟩,⟨(R Z1364 u28 28),(R (R Z5390 u26 26) u112 112),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2402,Z6809,Z2402,Z2402⟩,⟨Z3425,(R Z7530 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z716 7),Z4902,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),Z5503,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2644,(R Z6885 u74 74),Z2644,Z2644⟩,⟨Z3712,(R Z7751 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4028,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z947 84),(R Z5211 u22 22),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1997 7),Z5778,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2911,(R (R (R Z7133 u28 28) u44 44) u74 74),Z2911,Z2911⟩⟩,⟨⟨(R u71 Z332 71),Z4555,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),(R Z5317 u26 26),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2213 u44 44),(R Z6729 u52 52),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u128 Z3245 128),(R Z7368 u52 52),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z557,(R Z4782 u22 22),Z557,Z557⟩,⟨Z1392,(R Z5406 u26 26),Z1392,Z1392⟩,⟨Z2443,Z6830,Z2443,Z2443⟩,⟨Z3489,(R Z7597 u98 98),Z3489,Z3489⟩⟩,⟨⟨Z754,(R (R (R Z4938 u14 14) u26 26) u29 29),Z754,Z754⟩,⟨(R u36 Z1771 36),(R Z5549 u29 29),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2664,Z6911,Z2664,Z2664⟩,⟨Z3760,(R Z7771 u98 98),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4213 u22 22),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1006 84),(R (R Z5231 u22 22) u29 29),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u36 Z2041 36),(R Z5799 u112 112),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z2962 121),(R Z7164 u74 74),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4610,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u32 Z1191 32),(R (R Z5335 u26 26) u29 29),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2238,(R Z6756 u98 98),Z2238,Z2238⟩,⟨Z3325,Z7437,Z3325,Z3325⟩⟩,⟨⟨(R Z596 u74 74),(R Z4806 u112 112),(R Z596 u74 74),(R Z596 u74 74)⟩,⟨Z1490,(R (R Z5424 u29 29) u112 112),Z1490,Z1490⟩,⟨(R u57 Z2512 57),(R Z6848 u98 98),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3550,Z7675,Z3550,Z3550⟩⟩,⟨⟨(R u1 Z817 1),(R Z4960 u14 14),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),(R Z5573 u29 29),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6976,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3808,(R Z7793 u44 44),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3862,Z7831,(R u65 Z21 65)⟩,⟨(R (R (R Z890 u20 20) u22 22) u26 26),(R Z5024 u14 14),(R (R (R Z890 u20 20) u22 22) u26 26),(R (R (R Z890 u20 20) u22 22) u26 26)⟩,⟨Z1922,Z5729,Z1922,Z1922⟩,⟨Z2839,Z7026,Z2839,Z2839⟩⟩,⟨⟨Z292,(R Z4303 u26 26),Z292,Z292⟩,⟨(R Z1049 u29 29),(R Z5279 u22 22),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u57 Z2095 57),(R Z5843 u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3057 121),(R Z7254 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z436 u74 74),Z4691,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u121 Z1279 121),(R Z5378 u26 26),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6788,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3382,(R Z7472 u52 52),Z3382,Z3382⟩⟩,⟨⟨Z651,Z4875,Z651,Z651⟩,⟨(R Z1604 u96 96),Z5478,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z6870 u44 44),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3666,(R (R Z7739 u28 28) u52 52),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3947 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z910,(R (R Z5197 u22 22) u26 26),Z910,Z910⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),Z5756,(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨Z2874,(R Z7088 u74 74),Z2874,Z2874⟩⟩,⟨⟨(R u71 Z319 71),(R Z4391 u29 29),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1108,(R (R Z5295 u22 22) u112 112),Z1108,Z1108⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5868,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u128 Z3116 128),(R (R Z7288 u44 44) u52 52),(R u128 Z3116 128),(R u128 Z3116 128)⟩⟩,⟨⟨Z529,(R Z4748 u14 14),Z529,Z529⟩,⟨Z1372,(R Z5394 u26 26),Z1372,Z1372⟩,⟨Z2406,Z6813,Z2406,Z2406⟩,⟨Z3437,(R Z7568 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4926 u14 14) u22 22),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1706 u98 98),(R Z5532 u29 29),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2649,(R Z6889 u74 74),Z2649,Z2649⟩,⟨Z3722,(R (R Z7755 u28 28) u44 44),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4046,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z958,(R (R Z5215 u22 22) u112 112),Z958,Z958⟩,⟨(R u71 Z2013 71),Z5782,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2923,(R Z7138 u74 74),Z2923,Z2923⟩⟩,⟨⟨(R u7 Z336 7),Z4572,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),(R Z5321 u26 26),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2219,(R Z6735 u74 74),Z2219,Z2219⟩,⟨Z3255,Z7389,Z3255,Z3255⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4788 u26 26),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1424,(R Z5410 u26 26),Z1424,Z1424⟩,⟨(R Z2449 u112 112),Z6834,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3500,(R (R Z7610 u52 52) u98 98),Z3500,Z3500⟩⟩,⟨⟨(R u32 Z777 32),(R (R Z4944 u14 14) u26 26),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1803,(R Z5555 u29 29),Z1803,Z1803⟩,⟨(R u84 Z2696 84),Z6926,(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3775,(R Z7775 u98 98),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4256 u26 26),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1010 84),(R Z5259 u22 22),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u36 Z2048 36),Z5810,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u57 Z3019 57),Z7181,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4623 u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1215 84),(R (R Z5339 u26 26) u29 29),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2271,Z6761,Z2271,Z2271⟩,⟨Z3333,(R Z7446 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z4818 u29 29),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5428 u29 29),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u121 Z2538 121),(R Z6852 u44 44),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3579,(R Z7690 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4968 u14 14) u29 29),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1893,(R Z5577 u29 29),Z1893,Z1893⟩,⟨Z2758,(R Z6982 u28 28),Z2758,Z2758⟩,⟨Z3825,(R (R Z7801 u52 52) u98 98),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R Z7843 u44 44),(R u65 Z26 65)⟩,⟨Z895,(R (R Z5036 u14 14) u112 112),Z895,Z895⟩,⟨Z1928,(R Z5736 u112 112),Z1928,Z1928⟩,⟨Z2852,(R Z7046 u74 74),Z2852,Z2852⟩⟩,⟨⟨Z296,Z4327,Z296,Z296⟩,⟨Z1056,(R Z5283 u22 22),Z1056,Z1056⟩,⟨(R u121 Z2117 121),(R Z5850 u112 112),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3069,(R Z7263 u52 52),Z3069,Z3069⟩⟩,⟨⟨Z493,Z4711,Z493,Z493⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5382 u26 26),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2336,(R Z6796 u28 28),Z2336,Z2336⟩,⟨Z3388,(R Z7483 u44 44),Z3388,Z3388⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4888 u112 112),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u32 Z1614 32),(R Z5490 u112 112),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2613,(R Z6876 u52 52),Z2613,Z2613⟩,⟨Z3672,(R (R Z7743 u28 28) u98 98),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3988 u26 26),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z935,(R (R (R Z5201 u22 22) u26 26) u112 112),Z935,Z935⟩,⟨(R u7 Z1984 7),Z5760,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2878,(R Z7102 u74 74),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z324 71),(R Z4411 u29 29),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5301 u22 22),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R (R (R Z2188 u74 74) u98 98) u110 110) u122 122),(R Z6713 u74 74),(R (R (R (R Z2188 u74 74) u98 98) u110 110) u122 122),(R (R (R (R Z2188 u74 74) u98 98) u110 110) u122 122)⟩,⟨Z3231,Z7340,Z3231,Z3231⟩⟩,⟨⟨Z541,(R Z4773 u22 22),Z541,Z541⟩,⟨Z1381,(R (R Z5398 u26 26) u112 112),Z1381,Z1381⟩,⟨Z2413,Z6817,Z2413,Z2413⟩,⟨Z3446,(R (R Z7589 u28 28) u98 98),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4930 u14 14) u22 22) u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1720,(R Z5538 u29 29),Z1720,Z1720⟩,⟨Z2656,(R (R Z6893 u74 74) u98 98),Z2656,Z2656⟩,⟨Z3738,(R (R Z7763 u28 28) u44 44),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4060 u14 14) u26 26),Z141,Z141⟩,⟨(R u84 Z998 84),(R Z5221 u22 22),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u71 Z2021 71),Z5786,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2940 57),(R (R (R Z7150 u52 52) u74 74) u98 98),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4585,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),(R Z5325 u26 26),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2224,(R Z6741 u74 74),Z2224,Z2224⟩,⟨(R u128 (R u126 Z3291 126) 128),Z7404,(R u128 (R u126 Z3291 126) 128),(R u128 (R u126 Z3291 126) 128)⟩⟩,⟨⟨Z581,(R (R Z4792 u26 26) u112 112),Z581,Z581⟩,⟨(R u84 Z1434 84),(R Z5414 u26 26),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2453,(R (R Z6840 u28 28) u98 98),Z2453,Z2453⟩,⟨Z3506,(R Z7627 u44 44),Z3506,Z3506⟩⟩,⟨⟨Z795,(R (R Z4948 u14 14) u26 26),Z795,Z795⟩,⟨(R Z1815 u100 100),(R Z5560 u29 29),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u84 Z2705 84),Z6940,(R u84 Z2705 84),(R u84 Z2705 84)⟩,⟨Z3782,Z7781,Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z247,(R Z4277 u26 26),Z247,Z247⟩,⟨(R u84 Z1014 84),(R Z5266 u22 22),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z2072,Z5816,Z2072,Z2072⟩,⟨(R u57 Z3029 57),(R Z7200 u52 52),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z387,Z4639,Z387,Z387⟩,⟨(R Z1232 u96 96),(R (R Z5366 u26 26) u112 112),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R Z2289 u100 100) u112 112),Z6772,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3341,(R (R Z7451 u28 28) u52 52),Z3341,Z3341⟩⟩,⟨⟨Z628,(R Z4825 u29 29),Z628,Z628⟩,⟨(R u32 Z1560 32),Z5459,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u121 Z2547 121),(R Z6857 u98 98),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3620,(R Z7696 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4973 u14 14) u29 29),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1899,(R Z5586 u29 29),Z1899,Z1899⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6996 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3829,(R (R (R Z7813 u44 44) u52 52) u98 98),Z3829,Z3829⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37542 ok37542)
