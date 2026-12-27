import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s40646 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244351) (lf 7305793448880598712356) (lf 90117)) (node (lf 1008911880453079196) (lf 7822194192156302082076) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 5570617411) (lf 9150639026026098540640) (lf 5570617411) (lf 5570617411)) (node (lf 1859683) (lf 5682263784414951669772) (lf 1859683) (lf 1859683))) (node (node (lf 1155085) (lf 3260783) (lf 999906881764573252) (lf 1155085)) (node (lf 1417261) (lf 12214255656) (lf 1417261) (lf 1417261)) (node (lf 129207314800843) (lf 134702523662358) (lf 129207314800843) (lf 129207314800843)) (node (lf 69826438324327) (lf 7969885229540465754124) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 12013723795) (lf 9060401192) (lf 12013723795) (lf 12013723795)) (node (lf 11215841098488869093392) (lf 8043645207327418089526) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12544200349672429731860) (lf 1103500669115629636) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 8523800631) (lf 8191327227616722354196) (lf 8523800631) (lf 8523800631))) (node (node (lf 18143888236565) (lf 14227767307) (lf 18143888236565) (lf 18143888236565)) (node (lf 12013887643) (lf 116561655005256) (lf 12013887643) (lf 12013887643)) (node (lf 122610245001371) (lf 909815090625380360) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195149) (lf 6125057710773940551712) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204359) (lf 3293511) (lf 855785095410728998) (lf 1204359)) (node (lf 15235080355) (lf 8633941003393546321948) (lf 15235080355) (lf 15235080355)) (node (lf 116561655931074) (lf 82471626653704) (lf 116561655931074) (lf 116561655931074)) (node (lf 16040911075) (lf 6051207673089068548108) (lf 16040911075) (lf 16040911075))) (node (node (lf 385055) (lf 3506553) (lf 7969930293024530235454) (lf 385055)) (node (lf 130304007577771) (lf 123151745466408) (lf 130304007577771) (lf 130304007577771)) (node (lf 12249124504285802479628) (lf 1103490771094913056) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 17114718383) (lf 7305604288900155785236) (lf 17114718383) (lf 17114718383))) (node (node (lf 85771907383428) (lf 1008900880973791243) (lf 85771907383428) (lf 85771907383428)) (node (lf 12282388643) (lf 981884780365398070) (lf 12282388643) (lf 12282388643)) (node (lf 47834326425623) (lf 765688905285599240) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130777) (lf 828753600967917590) (lf 16712130777) (lf 16712130777))) (node (node (lf 103914654638221) (lf 136348502523990) (lf 103914654638221) (lf 103914654638221)) (node (lf 69823350956079) (lf 139651399532616) (lf 69823350956079) (lf 69823350956079)) (node (lf 761885) (lf 101166210138120) (lf 761885) (lf 761885)) (node (lf 3408153) (lf 7453250305681208459296) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483134469) (lf 3473749) (lf 828759099868315690) (lf 2483134469)) (node (lf 56627600613411) (lf 1008892084881113116) (lf 56627600613411) (lf 56627600613411)) (node (lf 927851487757353094) (lf 134705073340424) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2040009) (lf 6272613637970259607564) (lf 2040009) (lf 2040009))) (node (node (lf 1695903) (lf 3539327) (lf 8191327260602071187536) (lf 1695903)) (node (lf 8707709976289488437388) (lf 1144050653250650152) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040730831) (lf 1103490771497566246) (lf 16040730831) (lf 16040730831)) (node (lf 1712305) (lf 7305649324896429572116) (lf 1712305) (lf 1712305))) (node (node (lf 100065692762246) (lf 12214255627) (lf 100065692762246) (lf 100065692762246)) (node (lf 11437512780695877238806) (lf 139650191573046) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8120901719) (lf 882786895388639240) (lf 8120901719) (lf 8120901719)) (node (lf 2089087) (lf 1071957876451164182) (lf 2089087) (lf 2089087))) (node (node (lf 6375596055) (lf 15033171979) (lf 6375596055) (lf 6375596055)) (node (lf 140200686117023) (lf 126458065109076) (lf 140200686117023) (lf 140200686117023)) (node (lf 123710025195727) (lf 972874282441244680) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309861) (lf 7969930276531855818784) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1368199) (lf 3375457) (lf 972878686393663536) (lf 1368199)) (node (lf 26940786663433) (lf 136349911810076) (lf 26940786663433) (lf 26940786663433)) (node (lf 12101460473106039078920) (lf 720657312494387220) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 131407411962027) (lf 828753600296828940) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14026940557) (lf 85767678558219) (lf 14026940557) (lf 14026940557)) (node (lf 11745452199) (lf 981879282807259180) (lf 11745452199) (lf 11745452199)) (node (lf 15101206673) (lf 1103503966308384816) (lf 15101206673) (lf 15101206673)) (node (lf 2023651) (lf 882806691967041556) (lf 2023651) (lf 2023651))) (node (node (lf 1269787) (lf 1008916276754251848) (lf 1269787) (lf 1269787)) (node (lf 9076626847213796245654) (lf 119859653066816) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123159866671304) (lf 999881586956746760) (lf 123159866671304) (lf 123159866671304)) (node (lf 3187075) (lf 7305631313796454940698) (lf 3187075) (lf 3187075))) (node (node (lf 6509830173) (lf 1117019160485757030) (lf 6509830173) (lf 6509830173)) (node (lf 106115691421857) (lf 15704342614) (lf 106115691421857) (lf 106115691421857)) (node (lf 53332690018337) (lf 972885277557686280) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178801) (lf 7010555471708161441828) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 286731) (lf 3350935) (lf 8191246171619522560036) (lf 286731)) (node (lf 1335331) (lf 7822239228152575868956) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 139653412798566) (lf 14161584323) (lf 14161584323)) (node (lf 15772475619) (lf 6272559594774731063308) (lf 15772475619) (lf 15772475619))) (node (node (lf 95118293082253) (lf 3482023) (lf 972886383511928902) (lf 95118293082253)) (node (lf 26941055082509) (lf 1008911876090232872) (lf 26941055082509) (lf 26941055082509)) (node (lf 1053962173398212746) (lf 1103492969447112726) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 13503516619794991923246) (lf 6051207677487115059220) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7748434236364146507923) (lf 123151745089547) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751783085) (lf 9371810780636921724982) (lf 106114751783085) (lf 106114751783085)) (node (lf 117112149942421) (lf 1103503967784779846) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114800375) (lf 828750302432985110) (lf 17114800375) (lf 17114800375))) (node (node (lf 10477894764999764770828) (lf 1117009265149542484) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 103366039781530) (lf 1008916274136924232) (lf 103366039781530) (lf 103366039781530)) (node (lf 122060489179290) (lf 747687700647411720) (lf 122060489179290) (lf 122060489179290)) (node (lf 3326221) (lf 7010501426313609642016) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335435) (lf 3195211) (lf 936849888703545382) (lf 1335435)) (node (lf 1351717) (lf 8265042150715703230492) (lf 1351717) (lf 1351717)) (node (lf 116561454579844) (lf 134701314785288) (lf 116561454579844) (lf 116561454579844)) (node (lf 16040911047) (lf 7231799293808627335180) (lf 16040911047) (lf 16040911047))) (node (node (lf 1187979) (lf 3375485) (lf 8191246189211708604484) (lf 1187979)) (node (lf 103915460059277) (lf 1008926169741606952) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436465223) (lf 1103478676735262756) (lf 5436465223) (lf 5436465223)) (node (lf 140203773485231) (lf 828750302298767380) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 954848892909928580) (lf 864791193073483830) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 20669939748) (lf 1053942375477067830) (lf 20669939748) (lf 20669939748)) (node (lf 103367511432038939215151126) (lf 891789696731021320) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1121531563521802424) (lf 8191102048734865047574) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 846764701413228684) (lf 139646433148939) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 11732417495893667069982) (lf 14227783764) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332690001999) (lf 936839987327189000) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162395) (lf 891813892027105312) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11074117765) (lf 3408215) (lf 936849888971980842) (lf 11074117765)) (node (lf 88859811084653856798556166) (lf 1144000075715493916) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035941177349128326) (lf 1103466580496564236) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076801099) (lf 7969714092754625363980) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1140957193) (lf 109960223064075) (lf 1140957193) (lf 1140957193)) (node (lf 4228259887) (lf 8264961094718503436332) (lf 4228259887) (lf 4228259887)) (node (lf 14966972615) (lf 1103503965637296166) (lf 14966972615) (lf 14966972615)) (node (lf 974931) (lf 6494001592850987663380) (lf 974931) (lf 974931))) (node (node (lf 1543675913) (lf 1144014369970962486) (lf 1543675913) (lf 1543675913)) (node (lf 105015777091735) (lf 8043735284817523802176) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426865737) (lf 972858889278226440) (lf 66526426865737) (lf 66526426865737)) (node (lf 14093884496544902398014) (lf 7674728322658879438870) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12819112095) (lf 1117015860944044043) (lf 12819112095) (lf 12819112095)) (node (lf 17114325167) (lf 9371981933915436531796) (lf 17114325167) (lf 17114325167)) (node (lf 140202699612367) (lf 111063023042568) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260711) (lf 7305658340891777351716) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4899086345) (lf 3514795) (lf 7969876242132420296752) (lf 4899086345)) (node (lf 1333091880732508168) (lf 819749693805658152) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 14027399367) (lf 1103478675661520916) (lf 14027399367) (lf 14027399367)) (node (lf 1071986469458690218) (lf 828759097855049740) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 936845490254913676) (lf 1116978478555529244) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 16040452263) (lf 1144008871808516140) (lf 16040452263) (lf 16040452263)) (node (lf 6107603027) (lf 108864000188486) (lf 6107603027) (lf 6107603027)) (node (lf 1859763) (lf 999900282278887444) (lf 1859763) (lf 1859763))) (node (node (lf 10404368998033136959498) (lf 1053952273296474184) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12886417590) (lf 9150593972437638709312) (lf 12886417590) (lf 12886417590)) (node (lf 1117015867454554312) (lf 765696601867108360) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3260675) (lf 828753601236353050) (lf 3260675) (lf 3260675))) (node (node (lf 6510092321) (lf 819740897712603164) (lf 6510092321) (lf 6510092321)) (node (lf 106115557171377) (lf 123159932829786) (lf 106115557171377) (lf 106115557171377)) (node (lf 12986944728738600517664) (lf 936857579513495560) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3309873) (lf 7969786163542802956324) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548899) (lf 3473729) (lf 8191327236412815376420) (lf 548899)) (node (lf 3422871587) (lf 100066027552796) (lf 3422871587) (lf 3422871587)) (node (lf 15235342531) (lf 9150639029324633423974) (lf 15235342531) (lf 15235342531)) (node (lf 1053968771877191842) (lf 7231790286609372577804) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 774704907479523466) (lf 3506547) (lf 972891881070067792) (lf 774704907479523466)) (node (lf 11068262641749675245580) (lf 116554004594728) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7315529803) (lf 1103503964563554326) (lf 7315529803) (lf 7315529803)) (node (lf 16040943847) (lf 7231799298206673846292) (lf 16040943847) (lf 16040943847))) (node (node (lf 237589) (lf 126453166161960) (lf 237589) (lf 237589)) (node (lf 12953460909) (lf 9371846809433940754486) (lf 12953460909) (lf 12953460909)) (node (lf 9002984002601856041108) (lf 1103503968992739416) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114783927) (lf 8191075027137100775446) (lf 17114783927) (lf 17114783927))) (node (node (lf 10478164980977407000588) (lf 123154362794070) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1548445) (lf 119860189937736) (lf 1548445) (lf 1548445)) (node (lf 6241869909) (lf 855774093314916360) (lf 6241869909) (lf 6241869909)) (node (lf 3260687) (lf 8781388857392947822624) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597603) (lf 3457357) (lf 7969849215037097885734) (lf 1597603)) (node (lf 10773096719422698307588) (lf 8043735265026314502172) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 56630151028807) (lf 12349038600) (lf 56630151028807) (lf 56630151028807)) (node (lf 15503777959) (lf 6051225687487578062860) (lf 15503777959) (lf 15503777959))) (node (node (lf 1695889) (lf 3473789) (lf 8781587035567761784900) (lf 1695889)) (node (lf 130304007577741) (lf 1035951066443415592) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989323) (lf 1103490771363348516) (lf 6375989323) (lf 6375989323)) (node (lf 1958125) (lf 7674566191972782178324) (lf 1958125) (lf 1958125))) (node (node (lf 5838659603) (lf 954863182198259723) (lf 5838659603) (lf 5838659603)) (node (lf 1499191) (lf 119858981978166) (lf 1499191) (lf 1499191)) (node (lf 48934106603593) (lf 675621309442588680) (lf 48934106603593) (lf 48934106603593)) (node (lf 1007725) (lf 8191147084731138834454) (lf 1007725) (lf 1007725))) (node (node (lf 2214846491) (lf 14630871130) (lf 2214846491) (lf 2214846491)) (node (lf 12953575607) (lf 119860995244116) (lf 12953575607) (lf 12953575607)) (node (lf 52232909938767) (lf 882798990016725000) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293467) (lf 1071957877122252832) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13221798021) (lf 3391835) (lf 7305793452179133595690) (lf 13221798021)) (node (lf 127005338427555) (lf 9371927859933582409756) (lf 127005338427555) (lf 127005338427555)) (node (lf 40136939708425) (lf 1103478675124649996) (lf 40136939708425) (lf 40136939708425)) (node (lf 109412288176133265261609002) (lf 828752500785184780) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 2214731785) (lf 139647037456395) (lf 2214731785) (lf 2214731785)) (node (lf 7449468971) (lf 105564659515436) (lf 7449468971) (lf 7449468971)) (node (lf 6510223433) (lf 1103490771766001706) (lf 6510223433) (lf 6510223433)) (node (lf 811091) (lf 7674593213570546450452) (lf 811091) (lf 811091))) (node (node (lf 5972877321) (lf 12886007872) (lf 5972877321) (lf 5972877321)) (node (lf 100617327796375) (lf 8634031095177303195712) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288969) (lf 738672804676943880) (lf 6510288969) (lf 6510288969)) (node (lf 140204310257855) (lf 7674737329858134196246) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14966579355) (lf 15704342535) (lf 14966579355) (lf 14966579355)) (node (lf 9371810785588483047582) (lf 14630469718) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1144037465621479582) (lf 130854232637448) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3457321) (lf 828755800930730020) (lf 3457321) (lf 3457321)))) (node (node (node (lf 106507) (lf 3359083) (lf 8191327243009885143088) (lf 106507)) (node (lf 90068884478223274941366282) (lf 1008900880973791272) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14564270277) (lf 1103490770289606676) (lf 14564270277) (lf 14564270277)) (node (lf 1941613) (lf 882806691430170636) (lf 1941613) (lf 1941613))) (node (node (lf 1812127763) (lf 94567060045864) (lf 1812127763) (lf 1812127763)) (node (lf 26941189365801) (lf 8634085127377715462188) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295916739) (lf 134705074077790) (lf 14295916739) (lf 14295916739)) (node (lf 2007253) (lf 7453367392674450538516) (lf 2007253) (lf 2007253))) (node (node (lf 10537361555) (lf 116557292945492) (lf 10537361555) (lf 10537361555)) (node (lf 136352328261814) (lf 136352327729216) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232909840411) (lf 891797393312530440) (lf 52232909840411) (lf 52232909840411)) (node (lf 3514795) (lf 7305676349792728727578) (lf 3514795) (lf 3514795))) (node (node (lf 123705863954589) (lf 85767678656540) (lf 123705863954589) (lf 123705863954589)) (node (lf 869299194305118384) (lf 136354072559706) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123710025179297) (lf 936859778536783880) (lf 123710025179297) (lf 123710025179297)) (node (lf 3473717) (lf 909828290805055524) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 828759099599880230) (lf 1204357)) (node (lf 12013838499) (lf 8043645193033766928412) (lf 12013838499) (lf 12013838499)) (node (lf 5704851525) (lf 134699569741832) (lf 5704851525) (lf 5704851525)) (node (lf 61029808136231) (lf 7969660049559096819724) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647185) (lf 3408249) (lf 1071978769453793374) (lf 647185)) (node (lf 11068532859376786243596) (lf 1035944469373550632) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5436383245) (lf 1103500666297057306) (lf 5436383245) (lf 5436383245)) (node (lf 17114718439) (lf 8191029990041315360788) (lf 17114718439) (lf 17114718439))) (node (node (lf 5704491029) (lf 819749693805658123) (lf 5704491029) (lf 5704491029)) (node (lf 1466419) (lf 116560447045686) (lf 1466419) (lf 1466419)) (node (lf 52232775721031) (lf 693631310173929480) (lf 52232775721031) (lf 52232775721031)) (node (lf 206716307161176) (lf 828752501456273430) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 86322065875085) (lf 704523) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564735) (lf 9150593976835685220424) (lf 1564735) (lf 1564735)) (node (lf 794717) (lf 936838887815544840) (lf 794717) (lf 794717)) (node (lf 3227927) (lf 7453232291282698944544) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1409359877) (lf 3342673) (lf 7674737338654227218470) (lf 1409359877)) (node (lf 11074289796) (lf 8634031075386093895708) (lf 11074289796) (lf 11074289796)) (node (lf 98531217785703672605851654) (lf 108859906113544) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870067985174806694) (lf 7010456379322219577356) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1302663) (lf 3383707) (lf 8191291226307494019142) (lf 1302663)) (node (lf 8707709976289488486564) (lf 15704342568) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449862223) (lf 1103503965503078436) (lf 7449862223) (lf 7449862223)) (node (lf 16040730801) (lf 6272631656766815633428) (lf 16040730801) (lf 16040730801))) (node (node (lf 84023517546408279781031942) (lf 981884780365135883) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 65425170161703) (lf 8634085132875273601078) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526963769431) (lf 747678904554258440) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007277) (lf 909828289865531414) (lf 2007277) (lf 2007277))) (node (node (lf 2080595991) (lf 1117012562409111563) (lf 2080595991) (lf 2080595991)) (node (lf 106115691372719) (lf 123159530176596) (lf 106115691372719) (lf 106115691372719)) (node (lf 69825364418639) (lf 882802288551657480) (lf 69825364418639) (lf 69825364418639)) (node (lf 3490077) (lf 8191237162221244547104) (lf 3490077) (lf 3490077)))) (node (node (node (lf 188423) (lf 3539291) (lf 8191264189316566958122) (lf 188423)) (node (lf 1035927981531652230) (lf 9150593952646429409308) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933703852101) (lf 1103496267310956556) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407546245291) (lf 7674584201973245181964) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 5436088337) (lf 900805696441352220) (lf 5436088337) (lf 5436088337)) (node (lf 11879702699) (lf 109962706092076) (lf 11879702699) (lf 11879702699)) (node (lf 15101206735) (lf 1103490772168654896) (lf 15101206735) (lf 15101206735)) (node (lf 2023669) (lf 828759098391920660) (lf 2023669) (lf 2023669))) (node (node (lf 5972959241) (lf 1144019867529101376) (lf 5972959241) (lf 5972959241)) (node (lf 135801968320663) (lf 1053947873035206720) (lf 135801968320663) (lf 135801968320663)) (node (lf 136904298930389) (lf 882787994900283400) (lf 136904298930389) (lf 136904298930389)) (node (lf 140204243140798) (lf 7969930271034297679894) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1318945) (lf 16644104312) (lf 1318945) (lf 1318945)) (node (lf 175926223028256) (lf 15033172054) (lf 175926223028256) (lf 175926223028256)) (node (lf 1843297) (lf 999903577189629960) (lf 1843297) (lf 1843297)) (node (lf 3326251) (lf 7674611236765148987428) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1155211) (lf 3506539) (lf 891820490707484740) (lf 1155211)) (node (lf 15772000427) (lf 1144008871808172072) (lf 15772000427) (lf 15772000427)) (node (lf 6107553867) (lf 1103512760522489876) (lf 6107553867) (lf 6107553867)) (node (lf 1941739) (lf 972878683977744396) (lf 1941739) (lf 1941739))) (node (node (lf 10403094675) (lf 105562176487464) (lf 10403094675) (lf 10403094675)) (node (lf 35737416605713) (lf 139649520484396) (lf 35737416605713) (lf 35737416605713)) (node (lf 981901281160872082) (lf 1103490773510832196) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 8121147479) (lf 7969885233938512265236) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698143899) (lf 981901273039798283) (lf 14698143899) (lf 14698143899)) (node (lf 12684976283) (lf 9371999937318829768768) (lf 12684976283) (lf 12684976283)) (node (lf 104576584825608357357895706) (lf 792721498568917000) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3227913) (lf 891813891624452122) (lf 3227913) (lf 3227913))) (node (node (lf 123708011454621) (lf 1035913683047612444) (lf 123708011454621) (lf 123708011454621)) (node (lf 869298094524989600) (lf 126458870415456) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 123709958062240) (lf 1071971067906097160) (lf 123709958062240) (lf 123709958062240)) (node (lf 3408183) (lf 1071957877390688292) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 286725) (lf 3277119) (lf 7674728330355460833316) (lf 286725)) (node (lf 8265006124671624773776) (lf 94568469331996) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 6644359235) (lf 9371999954911015813216) (lf 6644359235) (lf 6644359235)) (node (lf 7181492323) (lf 5903624713299868942348) (lf 7181492323) (lf 7181492323))) (node (node (lf 3020136461) (lf 3285391) (lf 1071964475802632260) (lf 3020136461)) (node (lf 26941055131685) (lf 1035927976698888232) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314768067) (lf 101165137092630) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826438324303) (lf 7969930265536739541004) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14161207443) (lf 119855827861544) (lf 14161207443) (lf 14161207443)) (node (lf 11215908654132681342992) (lf 105565330604086) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12544200349672429617172) (lf 1103512763743715396) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 7986798679) (lf 6272586621870053474326) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143888236557) (lf 1035944471588290644) (lf 18143888236557) (lf 18143888236557)) (node (lf 104466222563498) (lf 8486457146985404858440) (lf 104466222563498) (lf 104466222563498)) (node (lf 120410684874907) (lf 936836688792256520) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244301) (lf 6272631663363885400096) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335431) (lf 3342663) (lf 882806693175001126) (lf 1335431)) (node (lf 12013887651) (lf 9150449837458353291292) (lf 12013887651) (lf 12013887651)) (node (lf 954873085387358340) (lf 134700509380616) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15504007367) (lf 6272568601973985820684) (lf 15504007367) (lf 15504007367))) (node (node (lf 647199) (lf 3539321) (lf 7453376426261984362564) (lf 647199)) (node (lf 103915460059301) (lf 704552) (lf 103915460059301) (lf 103915460059301)) (node (lf 12249124504285399777292) (lf 1103500666699710496) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 131407411994831) (lf 7969687075554907602964) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 954848892909928580) (lf 11543830572) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12282388627) (lf 1008906378532274230) (lf 12282388627) (lf 12282388627)) (node (lf 52232641372183) (lf 792710503452475400) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130745) (lf 7231871356900223533078) (lf 16712130745) (lf 16712130745))) (node (node (lf 103914386137229) (lf 136347495612427) (lf 103914386137229) (lf 103914386137229)) (node (lf 69823350956063) (lf 9150639012831959007304) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826911) (lf 882796790993436680) (lf 1826911) (lf 1826911)) (node (lf 3424537) (lf 7969786161343779700768) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483200005) (lf 3490133) (lf 7453277332776530870314) (lf 2483200005)) (node (lf 56628540153895) (lf 10469687324) (lf 56628540153895) (lf 56628540153895)) (node (lf 8486430125394151096454) (lf 134706147213320) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16644882632) (lf 828750301761896460) (lf 16644882632) (lf 16644882632))) (node (node (lf 1695919) (lf 85770966892555) (lf 8781623070961850581072) (lf 1695919)) (node (lf 1433647) (lf 7379517379178834346028) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 1103492970520854566) (lf 13893198023) (lf 13893198023)) (node (lf 130857723101360) (lf 7674584206371291693076) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 100066162565254) (lf 1035927978913873974) (lf 100066162565254) (lf 100066162565254)) (node (lf 101717107957927) (lf 9150639002936354357302) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287332425) (lf 891794094777597960) (lf 53332287332425) (lf 53332287332425)) (node (lf 69826438225983) (lf 7969849206241004863510) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6375858207) (lf 15033524320) (lf 6375858207) (lf 6375858207)) (node (lf 12819292335) (lf 128657088397396) (lf 12819292335) (lf 12819292335)) (node (lf 140202833862875) (lf 104465953177608) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162407) (lf 8191327234213792120864) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1630343) (lf 3408225) (lf 1071957878195994672) (lf 1630343)) (node (lf 26940786647049) (lf 139648446742556) (lf 26940786647049) (lf 26940786647049)) (node (lf 119310502125765) (lf 1103472078591655956) (lf 119310502125765) (lf 119310502125765)) (node (lf 131407411765419) (lf 7453232280287582666764) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 11879587985) (lf 981870489734168604) (lf 11879587985) (lf 11879587985)) (node (lf 12819226795) (lf 11543429164) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229322158224) (lf 134702926594110) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023635) (lf 891813891221798932) (lf 2023635) (lf 2023635))) (node (node (lf 10404098780955983101962) (lf 13422878792) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 9076653869361651826838) (lf 8634058116775067467840) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136354476007636) (lf 720660604922314760) (lf 136354476007636) (lf 136354476007636)) (node (lf 3195139) (lf 7969714100451206758426) (lf 3195139) (lf 3195139))) (node (node (lf 53328528777233) (lf 1144040758250029158) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115691389105) (lf 16643981398) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332689952801) (lf 999906875724562440) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211569) (lf 7305703376888051138596) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548875) (lf 3375425) (lf 7969930278730879074340) (lf 548875)) (node (lf 2617548835) (lf 819740899860201500) (lf 2617548835) (lf 2617548835)) (node (lf 15235326147) (lf 136355146301546) (lf 15235326147) (lf 15235326147)) (node (lf 15504007363) (lf 6493920523659648335884) (lf 15504007363) (lf 15504007363))) (node (node (lf 6346382602072256233604) (lf 3359091) (lf 999907981276201030) (lf 6346382602072256233604)) (node (lf 59926672416805) (lf 12885426216) (lf 59926672416805) (lf 59926672416805)) (node (lf 1053962173196812426) (lf 1103496267982045206) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13503584176538449985582) (lf 6124994653782087483412) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1220629) (lf 1105960) (lf 1220629) (lf 1220629)) (node (lf 11879702701) (lf 109963377180726) (lf 11879702701) (lf 11879702701)) (node (lf 119311307415701) (lf 1103500669518282826) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130791) (lf 7231844335302459260950) (lf 16712130791) (lf 16712130791))) (node (node (lf 85837127537679366701088780) (lf 1144030862645379156) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 104465551409306) (lf 13422477384) (lf 104465551409306) (lf 104465551409306)) (node (lf 120410617757850) (lf 765702099425329160) (lf 120410617757850) (lf 120410617757850)) (node (lf 3162383) (lf 7231862355198526914592) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597579) (lf 3260747) (lf 972878685722574886) (lf 1597579)) (node (lf 3020202019) (lf 109961632350236) (lf 3020202019) (lf 3020202019)) (node (lf 116561655931012) (lf 134701583253512) (lf 116561655931012) (lf 116561655931012)) (node (lf 16040911015) (lf 7453160222693544607756) (lf 16040911015) (lf 16040911015))) (node (node (lf 1187975) (lf 3391869) (lf 8781541999571487998020) (lf 1187975)) (node (lf 130303739125901) (lf 14630469672) (lf 130303739125901) (lf 130303739125901)) (node (lf 6376005711) (lf 134702523777060) (lf 6376005711) (lf 6376005711)) (node (lf 140203773452495) (lf 7010483405318030360596) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 116558702747780) (lf 900819990092513334) (lf 116558702747780) (lf 116558702747780)) (node (lf 20669939732) (lf 1116992771199778870) (lf 20669939732) (lf 20669939732)) (node (lf 103367511405016791359471638) (lf 909804095508938760) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1040507) (lf 6494019608349008805910) (lf 1040507) (lf 1040507))) (node (node (lf 846763051944411276) (lf 1008926169741606923) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11732696719620923834398) (lf 1053958868151484500) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 69825498701911) (lf 972868784883023880) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195163) (lf 936849888300892192) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221601413) (lf 3424599) (lf 999900283755282474) (lf 13221601413)) (node (lf 88859811120682653817520134) (lf 8265123215508996046876) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1646665) (lf 1103472078054785036) (lf 1646665) (lf 1646665)) (node (lf 61030076604459) (lf 6125057699778824273932) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 2214731789) (lf 116557292929035) (lf 2214731789) (lf 2214731789)) (node (lf 7449485359) (lf 100067101294636) (lf 7449485359) (lf 7449485359)) (node (lf 16040714439) (lf 1103478677137915946) (lf 16040714439) (lf 16040714439)) (node (lf 974899) (lf 828753600833699860) (lf 974899) (lf 974899))) (node (node (lf 5972877333) (lf 900825487650652224) (lf 5972877333) (lf 5972877333)) (node (lf 101717107859607) (lf 8265096213702441074752) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973385289) (lf 999880487445102600) (lf 5973385289) (lf 5973385289)) (node (lf 14093884496544365527102) (lf 7969876227838769135638) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14966595743) (lf 1117015862219309152) (lf 14966595743) (lf 14966595743)) (node (lf 17114325151) (lf 9150639019429028773972) (lf 17114325151) (lf 17114325151)) (node (lf 140202699612319) (lf 114361557975048) (lf 140202699612319) (lf 140202699612319)) (node (lf 3309863) (lf 7674593222366639472676) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4899282953) (lf 3539297) (lf 7674737344151785357360) (lf 4899282953)) (node (lf 1333091880732491784) (lf 864785690750451752) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14564270279) (lf 134702523645972) (lf 14564270279) (lf 14564270279)) (node (lf 1071986469458493610) (lf 7010555458514021908492) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1204243) (lf 1116978477548142603) (lf 1204243) (lf 1204243)) (node (lf 16040583343) (lf 119858310889516) (lf 16040583343) (lf 16040583343)) (node (lf 6107619411) (lf 134703731900490) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 1071957876316946452) (lf 1728691) (lf 1728691))) (node (node (lf 87421711769747) (lf 1117002667811340360) (lf 87421711769747) (lf 87421711769747)) (node (lf 136352328261814) (lf 9371954901322555981888) (lf 136352328261814) (lf 136352328261814)) (node (lf 1794139) (lf 792718200033984520) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 7453232287984164061210) (lf 3318163) (lf 3318163))) (node (node (lf 53330676293649) (lf 864776894657396764) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115557171361) (lf 9150593986731289870426) (lf 106115557171361) (lf 106115557171361)) (node (lf 12986944728738332016672) (lf 972886377069330440) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3375413) (lf 855785095276511268) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506497) (lf 8781623046772594769956) (lf 77978150488493595035746308)) (node (lf 6644097059) (lf 8633895967397272535068) (lf 6644097059) (lf 6644097059)) (node (lf 14161633475) (lf 9372063008604333998182) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 7305577262904345001996) (lf 1892455) (lf 1892455))) (node (node (lf 774704907278172292) (lf 3539315) (lf 999913478834339920) (lf 774704907278172292)) (node (lf 11068532859376786292772) (lf 981901273039798312) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5436432397) (lf 1103475377529241626) (lf 5436432397) (lf 5436432397)) (node (lf 17114718443) (lf 7305586274501646270484) (lf 17114718443) (lf 17114718443))) (node (node (lf 5704491029) (lf 128652189450280) (lf 5704491029) (lf 5704491029)) (node (lf 11879686289) (lf 954863182332723254) (lf 11879686289) (lf 11879686289)) (node (lf 1098995421161226388) (lf 1103512765085892696) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577781943) (lf 6125057705276382412822) (lf 16577781943) (lf 16577781943))) (node (node (lf 10478164982626875768844) (lf 123151745466379) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12953559213) (lf 8634058121173113978952) (lf 12953559213) (lf 12953559213)) (node (lf 761947) (lf 882795691481792520) (lf 761947) (lf 761947)) (node (lf 3293455) (lf 6494001599448057430048) (lf 3293455) (lf 3293455)))) (node (node (node (lf 7158066364012550996100) (lf 3490125) (lf 7305793449980110340134) (lf 7158066364012550996100)) (node (lf 94569074278532) (lf 8265096193911231774748) (lf 94569074278532) (lf 94569074278532)) (node (lf 56630687899719) (lf 134702925594632) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143526599) (lf 6125012663782550487052) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1302667) (lf 3506557) (lf 7674755370644922777670) (lf 1302667)) (node (lf 103915460010125) (lf 1117015860944044072) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731147) (lf 1103492970386636836) (lf 7449731147) (lf 7449731147)) (node (lf 16040960177) (lf 7969714097152671875092) (lf 16040960177) (lf 16040960177))) (node (node (lf 3691241495) (lf 100064618528822) (lf 3691241495) (lf 3691241495)) (node (lf 34638307680295) (lf 8486484158687564480566) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526426882133) (lf 693635708220506120) (lf 66526426882133) (lf 66526426882133)) (node (lf 1007709) (lf 855785094336987158) (lf 1007709) (lf 1007709))) (node (node (lf 2214846487) (lf 1035947770123173978) (lf 2214846487) (lf 2214846487)) (node (lf 12953575599) (lf 8486484175180238897236) (lf 12953575599) (lf 12953575599)) (node (lf 69825364451415) (lf 891806189405683720) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326235) (lf 7305793446681575456800) (lf 3326235) (lf 3326235)))) (node (node (node (lf 882795696851353733) (lf 3440987) (lf 7453367404769078444074) (lf 882795696851353733)) (node (lf 819750800901554310) (lf 123155772080156) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933703852103) (lf 134702523580428) (lf 48933703852103) (lf 48933703852103)) (node (lf 109412288176133265261412394) (lf 7010501415318493364236) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 3288473609) (lf 85770966990876) (lf 3288473609) (lf 3288473609)) (node (lf 4228243495) (lf 8633941012189639344172) (lf 4228243495) (lf 4228243495)) (node (lf 12396644407632502259728) (lf 1103500667370799146) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 811059) (lf 7969741118750436147220) (lf 811059) (lf 811059))) (node (node (lf 2214764553) (lf 12885426187) (lf 2214764553) (lf 2214764553)) (node (lf 105015642742935) (lf 9150539929242110165056) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120967257) (lf 747680004065902600) (lf 8120967257) (lf 8120967257)) (node (lf 140203773386943) (lf 7969885235038023893014) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12819095703) (lf 15704580202) (lf 12819095703) (lf 12819095703)) (node (lf 1581121) (lf 1035947767908483158) (lf 1581121) (lf 1581121)) (node (lf 9371954918371161129118) (lf 891817184522125320) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3162411) (lf 7231889378995314442276) (lf 3162411) (lf 3162411)))) (node (node (node (lf 221195) (lf 3391851) (lf 882809992917844030) (lf 221195)) (node (lf 10994736874783047434250) (lf 11543085096) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14564335817) (lf 1103500665894404116) (lf 14564335817) (lf 14564335817)) (node (lf 893035) (lf 891813890684928012) (lf 893035) (lf 893035))) (node (node (lf 3422740499) (lf 94567328481320) (lf 3422740499) (lf 3422740499)) (node (lf 35737416622121) (lf 126455380754476) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295916691) (lf 122058139721822) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 7674728321559367811092) (lf 2023543) (lf 2023543))) (node (node (lf 120407060603027) (lf 116554004594699) (lf 120407060603027) (lf 120407060603027)) (node (lf 16644571321) (lf 139650862661696) (lf 16644571321) (lf 16644571321)) (node (lf 50033349713947) (lf 936833390257324040) (lf 50033349713947) (lf 50033349713947)) (node (lf 3547567) (lf 7453250302382673575962) (lf 3547567) (lf 3547567))) (node (node (lf 123708011454623) (lf 981870486713860124) (lf 123708011454623) (lf 123708011454623)) (node (lf 869299194305118368) (lf 139652607492186) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 123710025113761) (lf 972888576092618760) (lf 123710025113761) (lf 123710025113761)) (node (lf 3506485) (lf 936849888569327652) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 7305703377987562766374) (lf 1335429)) (node (lf 15235063971) (lf 8265006121918684200988) (lf 15235063971) (lf 15235063971)) (node (lf 4899512325) (lf 134700106678280) (lf 4899512325) (lf 4899512325)) (node (lf 65427854647335) (lf 8191020978444014092300) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 385035) (lf 3424633) (lf 7674737351848366751806) (lf 385035)) (node (lf 97318390292645) (lf 1117009263874179112) (lf 97318390292645) (lf 97318390292645)) (node (lf 7315529741) (lf 1103472079396962336) (lf 7315529741) (lf 7315529741)) (node (lf 16040911055) (lf 6125012668180596998164) (lf 16040911055) (lf 16040911055))) (node (node (lf 5704425477) (lf 954857684640038923) (lf 5704425477) (lf 5704425477)) (node (lf 450611) (lf 8486457137089800208438) (lf 450611) (lf 450611)) (node (lf 52232775720983) (lf 720652908340805640) (lf 52232775720983) (lf 52232775720983)) (node (lf 25233924214) (lf 7969732112650693017622) (lf 25233924214) (lf 25233924214))) (node (node (lf 103914386186389) (lf 1138774) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738356211759) (lf 126457259802696) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510321693) (lf 972867685371379720) (lf 6510321693) (lf 6510321693)) (node (lf 3277079) (lf 7969741125347505913888) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483101701) (lf 3375445) (lf 7969885243834116915238) (lf 2483101701)) (node (lf 94569074278532) (lf 9150539909450900865052) (lf 94569074278532) (lf 94569074278532)) (node (lf 98531217821735768226848774) (lf 134703730999304) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2040039) (lf 7305604284502109274124) (lf 2040039) (lf 2040039))) (node (node (lf 1433735) (lf 3408255) (lf 8781587036667273412678) (lf 1433735)) (node (lf 8707655931444491223180) (lf 16643981352) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027448523) (lf 1103478676869480486) (lf 14027448523) (lf 14027448523)) (node (lf 1941713) (lf 6493992585651732906004) (lf 1941713) (lf 1941713))) (node (node (lf 100615985488019) (lf 1008906381149601846) (lf 100615985488019) (lf 100615985488019)) (node (lf 65424633159703) (lf 126456051843126) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288983) (lf 792714901499052040) (lf 6510288983) (lf 6510288983)) (node (lf 2007229) (lf 936849887629803542) (lf 2007229) (lf 2007229))) (node (node (lf 4228112411) (lf 1144034161180262490) (lf 4228112411) (lf 4228112411)) (node (lf 106115691372703) (lf 8634085149367948017748) (lf 106115691372703) (lf 106115691372703)) (node (lf 105784551419033653416149022) (lf 891809487940616200) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522845) (lf 7674737335355692335136) (lf 3522845) (lf 3522845)))) (node (node (node (lf 319495) (lf 3277151) (lf 855785096081817648) (lf 319495)) (node (lf 8486322024707295297670) (lf 9371954881531346681884) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 1103500665357533196) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307900334283) (lf 7969732107153134878732) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 5436219409) (lf 954848891969896476) (lf 5436219409) (lf 5436219409)) (node (lf 11879702695) (lf 954857684774584364) (lf 11879702695) (lf 11879702695)) (node (lf 15101206729) (lf 1103492971191943216) (lf 15101206729) (lf 15101206729)) (node (lf 2007267) (lf 7305703368091958116372) (lf 2007267) (lf 2007267))) (node (node (lf 1261056276323024916) (lf 954873081225707592) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 7010591510958326464662) (lf 1116998268757917760) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136903762026697) (lf 891795194289242120) (lf 136903762026697) (lf 136903762026697)) (node (lf 140203706269886) (lf 8191327228716233981974) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 2214846493) (lf 16643981323) (lf 2214846493) (lf 2214846493)) (node (lf 1441187619047604256) (lf 1053965465221333078) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332690051153) (lf 891820483057057800) (lf 53332690051153) (lf 53332690051153)) (node (lf 3391789) (lf 7969759141945038684196) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1269899) (lf 3539307) (lf 909834889216999492) (lf 1269899)) (node (lf 15772016811) (lf 954863182198259752) (lf 15772016811) (lf 15772016811)) (node (lf 6107521091) (lf 1103472078725873686) (lf 6107521091) (lf 6107521091)) (node (lf 15906726061) (lf 1071957875780075532) (lf 15906726061) (lf 15906726061))) (node (node (lf 12013707411) (lf 109960223064104) (lf 12013707411) (lf 12013707411)) (node (lf 35737416572945) (lf 9150638997438796218412) (lf 35737416572945) (lf 35737416572945)) (node (lf 1744981) (lf 891820486613844036) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 8191246162823429537812) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698111123) (lf 1008922873824018516) (lf 14698111123) (lf 14698111123)) (node (lf 12819259563) (lf 954873077937373256) (lf 12819259563) (lf 12819259563)) (node (lf 104576584816600607743361050) (lf 101165807435784) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293449) (lf 936849887898239002) (lf 3293449) (lf 3293449))) (node (node (lf 123708011454609) (lf 1053928081825529884) (lf 123708011454609) (lf 123708011454609)) (node (lf 1597507) (lf 128657893703776) (lf 1597507) (lf 1597507)) (node (lf 123709957996704) (lf 999917870841004040) (lf 123709957996704) (lf 123709957996704)) (node (lf 3424567) (lf 7674701308757696561188) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 548869) (lf 3309887) (lf 7674737337554715590692) (lf 548869)) (node (lf 1008911880453079184) (lf 8633850931400998748188) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13356277955) (lf 128658296356966) (lf 13356277955) (lf 13356277955)) (node (lf 7181459523) (lf 6051198665889813790732) (lf 7181459523) (lf 7181459523))) (node (node (lf 80999653353768227677749252) (lf 3309935) (lf 909835988728627270) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 1053942375476805672) (lf 26941055131661) (lf 26941055131661)) (node (lf 981897982089117834) (lf 1103486372377247766) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 69826438291535) (lf 8191327223218675843084) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12013756563) (lf 119852807553035) (lf 12013756563) (lf 12013756563)) (node (lf 11215908654132681310224) (lf 8486367065097252634678) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 119311307530437) (lf 1103496271203270726) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986798647) (lf 6051252714582900473878) (lf 7986798647) (lf 7986798647))) (node (node (lf 15944730714125) (lf 1117009264881107028) (lf 15944730714125) (lf 15944730714125)) (node (lf 104466222563482) (lf 8634031099575349706824) (lf 104466222563482) (lf 104466222563482)) (node (lf 122060489244874) (lf 972865486348091400) (lf 122060489244874) (lf 122060489244874)) (node (lf 3260685) (lf 6493992592248802672672) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597575) (lf 3457353) (lf 891813892429758502) (lf 1597575)) (node (lf 15235113123) (lf 9371810766343270563868) (lf 15235113123) (lf 15235113123)) (node (lf 109964384813188) (lf 134700912082952) (lf 109964384813188) (lf 109964384813188)) (node (lf 15504007335) (lf 6493929530858903093260) (lf 15504007335) (lf 15504007335))) (node (node (lf 647215) (lf 3187075) (lf 7674737355146901635140) (lf 647215)) (node (lf 95119232770189) (lf 126450683002920) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 1103473179177041956) (lf 1695823) (lf 1695823)) (node (lf 131407411994799) (lf 6051252713483388846100) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 116558702747794) (lf 11543085067) (lf 116558702747794) (lf 116558702747794)) (node (lf 1466531) (lf 12214517814) (lf 1466531) (lf 1466531)) (node (lf 65426780905495) (lf 101164465094664) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775325369) (lf 7305658333195195957270) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 720662262378037388) (lf 136348770959446) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 69823216672815) (lf 981901273039814740) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690034775) (lf 891803990382395400) (lf 53332690034775) (lf 53332690034775)) (node (lf 3490073) (lf 855785095008075808) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630814725) (lf 3539285) (lf 7969786166841337839658) (lf 4630814725)) (node (lf 56628540203047) (lf 1053928081825906716) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035937878814244998) (lf 1103463281961631756) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1925227) (lf 7010483400919983849484) (lf 1925227) (lf 1925227))) (node (node (lf 7600842271574581133446) (lf 9060024331) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288719403) (lf 819749695953223724) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 1103496269055787046) (lf 14966972619) (lf 14966972619)) (node (lf 1007735) (lf 7969732111551181389844) (lf 1007735) (lf 1007735))) (node (node (lf 819742003734659206) (lf 1053942377423388726) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101717107957911) (lf 109964048269376) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769429) (lf 909808493555515400) (lf 66526963769429) (lf 66526963769429)) (node (lf 14093884496544902529118) (lf 7305793441184017317910) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10805829787) (lf 1035951068658057312) (lf 10805829787) (lf 10805829787)) (node (lf 12819292319) (lf 136353669906516) (lf 12819292319) (lf 12819292319)) (node (lf 140202833862863) (lf 107764488110088) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211559) (lf 8781623044573571514400) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2751537157) (lf 3440993) (lf 7969849220534656024624) (lf 2751537157)) (node (lf 1333091880732508196) (lf 9150638988642703196188) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 13490512069) (lf 738671711003901972) (lf 13490512069) (lf 13490512069)) (node (lf 129207851638955) (lf 828755799320117260) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14027071633) (lf 1008892084880637963) (lf 14027071633) (lf 14027071633)) (node (lf 16040452267) (lf 1035922479141011500) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 134703329247300) (lf 1728595) (lf 1728595)) (node (lf 2023603) (lf 936849887495585812) (lf 2023603) (lf 2023603))) (node (node (lf 85232590831888008332066826) (lf 13422911560) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653868811560468630) (lf 123158187999296) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136354006204616) (lf 738675003700232200) (lf 136354006204616) (lf 136354006204616)) (node (lf 3227907) (lf 6272631660065350516762) (lf 3227907) (lf 3227907))) (node (node (lf 53330676293661) (lf 1117021358502264843) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691389089) (lf 17046683734) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332287299617) (lf 1071964470836232200) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244337) (lf 7453277329477995986980) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286739) (lf 3408193) (lf 8191291207615796346916) (lf 286739)) (node (lf 2885984291) (lf 8043600157037493141532) (lf 2885984291) (lf 2885984291)) (node (lf 13624729795) (lf 139653681234026) (lf 13624729795) (lf 13624729795)) (node (lf 15772442819) (lf 828743704692031500) (lf 15772442819) (lf 15772442819))) (node (node (lf 702640716170477700) (lf 3391859) (lf 1071965575314260038) (lf 702640716170477700)) (node (lf 59926672416781) (lf 13422362664) (lf 59926672416781) (lf 59926672416781)) (node (lf 8634058124478159274122) (lf 1103500666028621846) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13503584176538181550126) (lf 6493929535256949604372) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 172051) (lf 327691) (lf 172051) (lf 172051)) (node (lf 12953460911) (lf 8486403093894271664182) (lf 12953460911) (lf 12953460911)) (node (lf 1098997070630109380) (lf 1103500669920936016) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16712130743) (lf 7305631311597431685142) (lf 16712130743) (lf 16712130743))) (node (node (lf 10478164982626875818004) (lf 119855827861590) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1581245) (lf 1053952271081717832) (lf 1581245) (lf 1581245)) (node (lf 999919527894007962) (lf 792723697592205320) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211535) (lf 7969732118148251156512) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335443) (lf 3342667) (lf 999900283486847014) (lf 1335443)) (node (lf 3020234789) (lf 9371846795140289593372) (lf 3020234789) (lf 3020234789)) (node (lf 1630279) (lf 134701985955848) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 7674521151578461880332) (lf 16577781959) (lf 16577781959))) (node (node (lf 1302673) (lf 3416479) (lf 7969930296323065118788) (lf 1302673)) (node (lf 103915728511141) (lf 1035947767908483112) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449747535) (lf 1103486373316771876) (lf 7449747535) (lf 7449747535)) (node (lf 140203773452463) (lf 7231844334202947633172) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1237015) (lf 900819985864507403) (lf 1237015) (lf 1237015)) (node (lf 169328146415636) (lf 1144014369366655030) (lf 169328146415636) (lf 169328146415636)) (node (lf 1777753) (lf 936825693675814920) (lf 1777753) (lf 1777753)) (node (lf 1007723) (lf 828759098526138390) (lf 1007723) (lf 1007723))) (node (node (lf 846764701413179532) (lf 14630838362) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 96114251527134608588390430) (lf 1117009263874195540) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 53332690001951) (lf 999890383049900040) (lf 53332690001951) (lf 53332690001951)) (node (lf 3244315) (lf 972878685319921696) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11074183301) (lf 3490135) (lf 1071957877793341482) (lf 11074183301)) (node (lf 88859811120685952419553286) (lf 119857237147676) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535120453701) (lf 738667312957390860) (lf 44535120453701) (lf 44535120453701)) (node (lf 58830516477995) (lf 6272631652368769122316) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 3288473613) (lf 9060401163) (lf 3288473613) (lf 3288473613)) (node (lf 3154468903) (lf 8633895976193365557292) (lf 3154468903) (lf 3154468903)) (node (lf 16040845519) (lf 134702523826218) (lf 16040845519) (lf 16040845519)) (node (lf 1007699) (lf 7305658332095684329492) (lf 1007699) (lf 1007699))) (node (node (lf 2214780937) (lf 105562176667712) (lf 2214780937) (lf 2214780937)) (node (lf 135802102669479) (lf 116561118134336) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901717) (lf 1071938082556772360) (lf 8120901717) (lf 8120901717)) (node (lf 140204310388959) (lf 8191237156723686408214) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10671579287) (lf 1144037459715145824) (lf 10671579287) (lf 10671579287)) (node (lf 140200551833775) (lf 9371999948313946046548) (lf 140200551833775) (lf 140200551833775)) (node (lf 1144037465621479630) (lf 118759604551688) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3326247) (lf 7969741127546529169444) (lf 3326247) (lf 3326247)))) (node (node (node (lf 79791760605864921497911300) (lf 3424615) (lf 7969885249331675054128) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 900814488306286632) (lf 1400875) (lf 1400875)) (node (lf 119311039013061) (lf 101165002874900) (lf 119311039013061) (lf 119311039013061)) (node (lf 1062978719843958954) (lf 7453277316283856453644) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1543675923) (lf 1144000076319801372) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959783715651750) (lf 8486484153190006341676) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839151171) (lf 134704134553680) (lf 5839151171) (lf 5839151171)) (node (lf 1108019663920054450) (lf 7969849205141493235732) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10671595675) (lf 1144024265575612488) (lf 10671595675) (lf 10671595675)) (node (lf 136352328261814) (lf 126456722931776) (lf 136352328261814) (lf 136352328261814)) (node (lf 52233044189267) (lf 101165404733448) (lf 52233044189267) (lf 52233044189267)) (node (lf 3350935) (lf 6494019610548032061466) (lf 3350935) (lf 3350935))) (node (node (lf 87046201075363972919820304) (lf 900805692213231644) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115557105825) (lf 126458467762266) (lf 106115557105825) (lf 106115557105825)) (node (lf 12986944727638820388896) (lf 999907975236206600) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3391797) (lf 882806693040783396) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 8781650068370359042084) (lf 1106053)) (node (lf 11208532131) (lf 7822284264148849655836) (lf 11208532131) (lf 11208532131)) (node (lf 15235375299) (lf 9372063010803357253738) (lf 15235375299) (lf 15235375299)) (node (lf 61029808365607) (lf 7453151215494289850380) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 139275) (lf 3252619) (lf 999917876880851032) (lf 139275)) (node (lf 11068532859376786292748) (lf 1008922871206674472) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5033730061) (lf 134702523695130) (lf 5033730061) (lf 5033730061)) (node (lf 16040943823) (lf 7674521155976508391444) (lf 16040943823) (lf 16040943823))) (node (node (lf 172037) (lf 136348502523944) (lf 172037) (lf 172037)) (node (lf 12953460881) (lf 8043735279319965663286) (lf 12953460881) (lf 12953460881)) (node (lf 1098997070629994644) (lf 666609712007053320) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1144050661371723958) (lf 6272631657866327261206) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 88521223397525) (lf 123154631229526) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953559197) (lf 123158724870216) (lf 12953559197) (lf 12953559197)) (node (lf 6241869853) (lf 891802890870751240) (lf 6241869853) (lf 6241869853)) (node (lf 3326223) (lf 828753601639006240) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1089541) (lf 3178833) (lf 7674728331454972461094) (lf 1089541)) (node (lf 11544076450) (lf 116558702215196) (lf 11544076450) (lf 11544076450)) (node (lf 56630687883331) (lf 134703328296968) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805726941383) (lf 6272586616372495335436) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1433739) (lf 3539325) (lf 7969903275824812474438) (lf 1433739)) (node (lf 130303739076749) (lf 1144037459110920232) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989319) (lf 1103496268921569316) (lf 6375989319) (lf 6375989319)) (node (lf 1958097) (lf 8191075026037589147668) (lf 1958097) (lf 1958097))) (node (node (lf 5838725143) (lf 100061329932299) (lf 5838725143) (lf 5838725143)) (node (lf 30239992635415) (lf 123157516910646) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401685) (lf 720657306387382280) (lf 5973401685) (lf 5973401685)) (node (lf 893021) (lf 882806692101259286) (lf 893021) (lf 893021))) (node (node (lf 4228128799) (lf 1053962168632688730) (lf 4228128799) (lf 4228128799)) (node (lf 12953575583) (lf 9150566961834990714964) (lf 12953575583) (lf 12953575583)) (node (lf 69825364451407) (lf 909820588183601160) (lf 69825364451407) (lf 69825364451407)) (node (lf 3391773) (lf 7674728328156437577760) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1105927) (lf 3473755) (lf 7674737340853250474026) (lf 1105927)) (node (lf 1035923583015338118) (lf 8486511165991677591580) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120453641) (lf 1103489670241091596) (lf 44535120453641) (lf 44535120453641)) (node (lf 109412288167125515646877738) (lf 7305649320498383061004) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 5435957257) (lf 819740903148535836) (lf 5435957257) (lf 5435957257)) (node (lf 7449468967) (lf 7822320301741961707564) (lf 7449468967) (lf 7449468967)) (node (lf 123709085573321) (lf 134702523875376) (lf 123709085573321) (lf 123709085573321)) (node (lf 679987) (lf 6494019607249497178132) (lf 679987) (lf 679987))) (node (node (lf 5972959253) (lf 1035933476472012864) (lf 5972959253) (lf 5972959253)) (node (lf 135802505322663) (lf 1008911876090413120) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901705) (lf 792716001010696200) (lf 8120901705) (lf 8120901705)) (node (lf 140204243271902) (lf 8191246163922941165590) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 14966579351) (lf 15704342539) (lf 14966579351) (lf 14966579351)) (node (lf 35738356162593) (lf 1117012562409111638) (lf 35738356162593) (lf 35738356162593)) (node (lf 1144037465621381278) (lf 936853181466918920) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3195179) (lf 7305676355290286866468) (lf 3195179) (lf 3195179)))) (node (node (node (lf 352267) (lf 3441003) (lf 891817192172601406) (lf 352267)) (node (lf 11745468587) (lf 1053936877918584872) (lf 11745468587) (lf 11745468587)) (node (lf 972891882211819716) (lf 972858891627593748) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7315742765) (lf 909828289194442764) (lf 7315742765) (lf 7315742765))) (node (node (lf 5570224147) (lf 100064618266664) (lf 5570224147) (lf 5570224147)) (node (lf 35737416605737) (lf 128654404042796) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698569923) (lf 134706147819630) (lf 14698569923) (lf 14698569923)) (node (lf 8523817079) (lf 8191237155624174780436) (lf 8523817079) (lf 8523817079))) (node (node (lf 14698127515) (lf 116557561380948) (lf 14698127515) (lf 14698127515)) (node (lf 12819341483) (lf 9371981922920320254016) (lf 12819341483) (lf 12819341483)) (node (lf 104576584825608357357961290) (lf 738678302235164680) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3383707) (lf 7674611231267590848538) (lf 3383707) (lf 3383707))) (node (node (lf 106113677893777) (lf 1008892084880736284) (lf 106113677893777) (lf 106113677893777)) (node (lf 869299194305052832) (lf 9150639022727563657306) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 123709622460577) (lf 972891874627551240) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522869) (lf 972878685588357156) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 7674638259462424887334) (lf 1597573)) (node (lf 11476983971) (lf 105563585773596) (lf 11476983971) (lf 11476983971)) (node (lf 117111478853827) (lf 81372115009544) (lf 117111478853827) (lf 117111478853827)) (node (lf 13208400242012121219142) (lf 8781316788803793485836) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 647179) (lf 3449251) (lf 7969885257028256448574) (lf 647179)) (node (lf 103915728511147) (lf 1144030862041055272) (lf 103915728511147) (lf 103915728511147)) (node (lf 7315431437) (lf 134702523744288) (lf 7315431437) (lf 7315431437)) (node (lf 16040911023) (lf 828747003763834900) (lf 16040911023) (lf 16040911023))) (node (node (lf 117108525670547) (lf 94567060389932) (lf 117108525670547) (lf 117108525670547)) (node (lf 417827) (lf 8634031089679745056822) (lf 417827) (lf 417827)) (node (lf 48934106488855) (lf 738667307118723080) (lf 48934106488855) (lf 48934106488855)) (node (lf 206716307161176) (lf 8191093041535610290198) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 88521223348365) (lf 126452897726550) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738356211743) (lf 128656283091016) (lf 35738356211743) (lf 35738356211743)) (node (lf 761941) (lf 999889283538255880) (lf 761941) (lf 761941)) (node (lf 3293463) (lf 8191102054232423186464) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630585349) (lf 3391829) (lf 7969930279830390702118) (lf 4630585349)) (node (lf 11544076420) (lf 9371900838335818137628) (lf 11544076420) (lf 11544076420)) (node (lf 98531217821735768159698950) (lf 134704133701640) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892553) (lf 7969687071156861091852) (lf 1892553) (lf 1892553))) (node (node (lf 1695879) (lf 3441023) (lf 8191327255104513048646) (lf 1695879)) (node (lf 8707709976289488486540) (lf 17046683688) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027448519) (lf 134702523793446) (lf 14027448519) (lf 14027448519)) (node (lf 1941681) (lf 828752501322055700) (lf 1941681) (lf 1941681))) (node (node (lf 819742003734659206) (lf 1008906378532012043) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11437512784544503578662) (lf 128655075131446) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426882121) (lf 101165002031112) (lf 66526426882121) (lf 66526426882121)) (node (lf 1941693) (lf 972878684648833046) (lf 1941693) (lf 1941693))) (node (node (lf 6375596059) (lf 15033171975) (lf 6375596059) (lf 6375596059)) (node (lf 140200686117047) (lf 9150593983432754987092) (lf 140200686117047) (lf 140200686117047)) (node (lf 105785658228184424664121374) (lf 909823886718533640) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178785) (lf 7969885240535582031904) (lf 3178785) (lf 3178785)))) (node (node (node (lf 581639) (lf 3318163) (lf 891813893100847152) (lf 581639)) (node (lf 26940786663461) (lf 126454307012636) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933166948361) (lf 1103464382010146836) (lf 48933166948361) (lf 48933166948361)) (node (lf 130307900137643) (lf 8191093036038052151308) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 10805715085) (lf 954848888546885643) (lf 10805715085) (lf 10805715085)) (node (lf 12819243183) (lf 116559775957036) (lf 12819243183) (lf 12819243183)) (node (lf 123709085524113) (lf 1103496269726875696) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007251) (lf 7969786154746709934100) (lf 2007251) (lf 2007251))) (node (node (lf 1261056275651919880) (lf 109960223178824) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 9076653869361651925158) (lf 1144019866924793920) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136904298930377) (lf 936831191234035720) (lf 136904298930377) (lf 136904298930377)) (node (lf 1148553160883421374) (lf 828750302701420570) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 6509830175) (lf 16644137080) (lf 6509830175) (lf 6509830175)) (node (lf 175926222913568) (lf 1117015860944044118) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332690051105) (lf 909834881834975240) (lf 53332690051105) (lf 53332690051105)) (node (lf 3457325) (lf 8191120070829955956772) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1400971) (lf 3162479) (lf 936856486981271620) (lf 1400971)) (node (lf 15771984035) (lf 100061329932328) (lf 15771984035) (lf 15771984035)) (node (lf 7181393995) (lf 1103473178237517846) (lf 7181393995) (lf 7181393995)) (node (lf 1941677) (lf 7305793435686459179020) (lf 1941677) (lf 1941677))) (node (node (lf 14161191059) (lf 116557292929064) (lf 14161191059) (lf 14161191059)) (node (lf 91880723694654925561987088) (lf 9371999926323713490988) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 48933972369429) (lf 1103492972534120516) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523800679) (lf 7674755343157132083220) (lf 8523800679) (lf 8523800679))) (node (node (lf 8043492070650799079562) (lf 1008922871206674443) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819259547) (lf 8043735289215570313288) (lf 12819259547) (lf 12819259547)) (node (lf 122610245066955) (lf 882793492458504200) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326217) (lf 972878684917268506) (lf 3326217) (lf 3326217))) (node (node (lf 864779649745649808) (lf 1116978477548240924) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 4765294659) (lf 136354475212896) (lf 4765294659) (lf 4765294659)) (node (lf 1013431976446263456) (lf 1071975465952673800) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3522871) (lf 7969849213937586257956) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 155659) (lf 3326271) (lf 7969885242734605287460) (lf 155659)) (node (lf 1008911880453062800) (lf 7084369465202851627036) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13624713411) (lf 136354877866086) (lf 13624713411) (lf 13624713411)) (node (lf 7181459491) (lf 6124985642184786214924) (lf 7181459491) (lf 7181459491))) (node (node (lf 86321394720901) (lf 3342703) (lf 936857586492899398) (lf 86321394720901)) (node (lf 24741897609229) (lf 1116992771199516712) (lf 24741897609229) (lf 24741897609229)) (node (lf 1053955576127045770) (lf 1103490770423824406) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 69826438291503) (lf 5903633724897170210836) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14161240211) (lf 123154362794024) (lf 14161240211) (lf 14161240211)) (node (lf 11215908654132547092496) (lf 8633941017687197483062) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 119311307530389) (lf 1103500669249847366) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986667575) (lf 6125039690877872898070) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143888187405) (lf 1117009263874179083) (lf 18143888187405) (lf 18143888187405)) (node (lf 104466222497946) (lf 9150539933640156676168) (lf 104466222497946) (lf 104466222497946)) (node (lf 122060489244826) (lf 999887084514967560) (lf 122060489244826) (lf 122060489244826)) (node (lf 3293453) (lf 828752502127362080) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204363) (lf 3162443) (lf 909828290939273254) (lf 1204363)) (node (lf 8338730055520019054755) (lf 7822320292945868685340) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 954873085387358340) (lf 134701180551176) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16577847527) (lf 828744804203675660) (lf 16577847527) (lf 16577847527))) (node (node (lf 81605370723245044590002182) (lf 3219847) (lf 7969885260326791331908) (lf 81605370723245044590002182)) (node (lf 130303739125925) (lf 136347495612456) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436465227) (lf 1103475378200330276) (lf 5436465227) (lf 5436465227)) (node (lf 140203773485263) (lf 6125039689778361270292) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 116558232961156) (lf 11543863340) (lf 116558232961156) (lf 116558232961156)) (node (lf 1466515) (lf 1035927976699150390) (lf 1466515) (lf 1466515)) (node (lf 103367511432038939215151174) (lf 882782497342062600) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16711884985) (lf 7969741119849947774998) (lf 16711884985) (lf 16711884985))) (node (node (lf 846764701413228692) (lf 139647037456470) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 69823216672799) (lf 1008922871206690900) (lf 69823216672799) (lf 69823216672799)) (node (lf 69825498701915) (lf 909818389160312840) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522841) (lf 882806692772347936) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10000375941) (lf 3359063) (lf 909828291207708714) (lf 10000375941)) (node (lf 88858040197222780681601030) (lf 1116978477548617756) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035941177416278150) (lf 666609718919331852) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 59930565173323) (lf 7305631306099873546252) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 1187857) (lf 100064618266635) (lf 1187857) (lf 1187857)) (node (lf 3288719399) (lf 8043600165833586163756) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 1103500667102363686) (lf 16040714443) (lf 16040714443)) (node (lf 974947) (lf 8781388850795878055956) (lf 974947) (lf 974947))) (node (node (lf 2214780949) (lf 1116992772206690358) (lf 2214780949) (lf 2214780949)) (node (lf 105015777091751) (lf 954868679890862144) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288981) (lf 936830091722391560) (lf 6510288981) (lf 6510288981)) (node (lf 14093884496544902529086) (lf 7453367393773962166294) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805829783) (lf 1117015861950873696) (lf 10805829783) (lf 10805829783)) (node (lf 17114325175) (lf 139652204838996) (lf 17114325175) (lf 17114325175)) (node (lf 140202833862815) (lf 108863999754248) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227943) (lf 828753601907441700) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4899020805) (lf 3490145) (lf 7305793455477668479024) (lf 4899020805)) (node (lf 1333088032240467976) (lf 9371999917527620468764) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 119311039013063) (lf 1103473178103300116) (lf 119311039013063) (lf 119311039013063)) (node (lf 1071986469458690250) (lf 7969759128750899150860) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 14027202705) (lf 10469212171) (lf 14027202705) (lf 14027202705)) (node (lf 12819226791) (lf 1116987273641639980) (lf 12819226791) (lf 12819226791)) (node (lf 5839167571) (lf 134703463465030) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 972878684514615316) (lf 1859795) (lf 1859795))) (node (node (lf 10404368998033204142090) (lf 1035937874518523976) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 136902151184567) (lf 8486511185782886891584) (lf 136902151184567) (lf 136902151184567)) (node (lf 136354476007624) (lf 747682203089190920) (lf 136354476007624) (lf 136354476007624)) (node (lf 3252619) (lf 7453223280784909303834) (lf 3252619) (lf 3252619))) (node (node (lf 6509830161) (lf 1144050653854679160) (lf 6509830161) (lf 6509830161)) (node (lf 106115691323553) (lf 1144040757645852758) (lf 106115691323553) (lf 106115691323553)) (node (lf 12986944728738600517712) (lf 909835981346619400) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260721) (lf 7674638258362913259556) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 548883) (lf 3440961) (lf 8781587017975575740452) (lf 548883)) (node (lf 2886000675) (lf 8264961085922410414108) (lf 2886000675) (lf 2886000675)) (node (lf 14161600707) (lf 139654620758136) (lf 14161600707) (lf 14161600707)) (node (lf 15772442787) (lf 7010429357724455305228) (lf 15772442787) (lf 15772442787))) (node (node (lf 774698310208405636) (lf 3424627) (lf 936859785516154954) (lf 774698310208405636)) (node (lf 59926403915789) (lf 1053952271081603112) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436432453) (lf 972859991139221526) (lf 5436432453) (lf 5436432453)) (node (lf 110621361574202983892762670) (lf 828744804740546580) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 5704425491) (lf 1138728) (lf 5704425491) (lf 5704425491)) (node (lf 106114751766673) (lf 8633977046484216512566) (lf 106114751766673) (lf 106114751766673)) (node (lf 1098997070630109332) (lf 1103512764549021776) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 17114783975) (lf 7969714098252183502870) (lf 17114783975) (lf 17114783975))) (node (node (lf 10478164982626875817996) (lf 119852807929867) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1548461) (lf 1117002666804428872) (lf 1548461) (lf 1548461)) (node (lf 6510321755) (lf 101166075904008) (lf 6510321755) (lf 6510321755)) (node (lf 3244303) (lf 8191093047033168429088) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597587) (lf 3391821) (lf 1071957877524906022) (lf 1597587)) (node (lf 3020201989) (lf 954848888681562140) (lf 3020201989) (lf 3020201989)) (node (lf 47834058006599) (lf 16443179016) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781927) (lf 7969669056758351577100) (lf 16577781927) (lf 16577781927))) (node (node (lf 1433745) (lf 3441021) (lf 8191291225207982391364) (lf 1433745)) (node (lf 97318390243469) (lf 15033172008) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302214727) (lf 1103489671851704356) (lf 5302214727) (lf 5302214727)) (node (lf 9372022478413690945710) (lf 7305631310497920057364) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 3691175955) (lf 954863185621057590) (lf 3691175955) (lf 3691175955)) (node (lf 20669825044) (lf 8265123229802647207990) (lf 20669825044) (lf 20669825044)) (node (lf 53332287348821) (lf 972854491231649800) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007707) (lf 7969786155846221561878) (lf 1007707) (lf 1007707))) (node (node (lf 1302559) (lf 14630469643) (lf 1302559) (lf 1302559)) (node (lf 11732696719070564040734) (lf 8265123246295321624660) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 69825498701855) (lf 792726996127137800) (lf 69825498701855) (lf 69825498701855)) (node (lf 3277083) (lf 999900283084193824) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221666949) (lf 3359067) (lf 7969849217236121141290) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 9150566931048665137180) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964805) (lf 1103475376589717516) (lf 48933166964805) (lf 48933166964805)) (node (lf 109412288176133265261609034) (lf 6493992581253686394892) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 5435957261) (lf 136348502523915) (lf 5435957261) (lf 5435957261)) (node (lf 4228243499) (lf 9150404810258172526636) (lf 4228243499) (lf 4228243499)) (node (lf 1712209) (lf 1103489672254357546) (lf 1712209) (lf 1712209)) (node (lf 1007667) (lf 7453232284685629177876) (lf 1007667) (lf 1007667))) (node (node (lf 5972959255) (lf 981890280943468608) (lf 5972959255) (lf 5972959255)) (node (lf 105015642841239) (lf 8486457142587358347328) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769417) (lf 720658405899026440) (lf 66526963769417) (lf 66526963769417)) (node (lf 140204310388927) (lf 8781532967083465801750) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12819095707) (lf 15435874315) (lf 12819095707) (lf 12819095707)) (node (lf 140200551833759) (lf 1008926169741606998) (lf 140200551833759) (lf 140200551833759)) (node (lf 1008928926708908190) (lf 122058139484168) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375401) (lf 8191102056431446442020) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1138699) (lf 3457383) (lf 7969930285327948841008) (lf 1138699)) (node (lf 10994466657705893576714) (lf 94563771711528) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14027399365) (lf 1103486372243030036) (lf 14027399365) (lf 14027399365)) (node (lf 1071985919098699946) (lf 7969786150348663422988) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1812111379) (lf 1144000075715018763) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 123156845821996) (lf 1450033) (lf 1450033)) (node (lf 14698586323) (lf 134704671424600) (lf 14698586323) (lf 14698586323)) (node (lf 2040053) (lf 7305793440084505690132) (lf 2040053) (lf 2040053))) (node (node (lf 120407194837147) (lf 1144024264971190283) (lf 120407194837147) (lf 120407194837147)) (node (lf 16644513974) (lf 128655746220096) (lf 16644513974) (lf 16644513974)) (node (lf 51133398212635) (lf 882790193923571720) (lf 51133398212635) (lf 51133398212635)) (node (lf 3449251) (lf 7231889373497756303386) (lf 3449251) (lf 3449251))) (node (node (lf 106113677910173) (lf 954848888546983964) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115288670369) (lf 128657491050586) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025179345) (lf 1071965570347876360) (lf 123710025179345) (lf 123710025179345)) (node (lf 3424565) (lf 891813892295540772) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 828755801064947750) (lf 1138821)) (node (lf 11476967587) (lf 864776896133988380) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 134704670924888) (lf 1613893) (lf 1613893)) (node (lf 56631493189671) (lf 7674512144379207122956) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 253969) (lf 3375481) (lf 1071975470918910040) (lf 253969)) (node (lf 11068532857727317475340) (lf 14227767336) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6241787973) (lf 1103492969715548186) (lf 6241787973) (lf 6241787973)) (node (lf 16040943791) (lf 7969669061156398088212) (lf 16040943791) (lf 16040943791))) (node (node (lf 696341) (lf 139647037456424) (lf 696341) (lf 696341)) (node (lf 864788446912544912) (lf 8265096208204882935862) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48934106587207) (lf 675616911396012040) (lf 48934106587207) (lf 48934106587207)) (node (lf 2039929) (lf 6493992586751244533782) (lf 2039929) (lf 2039929))) (node (node (lf 88521223397517) (lf 1106006) (lf 88521223397517) (lf 88521223397517)) (node (lf 12684992669) (lf 8634085142770878251080) (lf 12684992669) (lf 12684992669)) (node (lf 6510321749) (lf 909817289648668680) (lf 6510321749) (lf 6510321749)) (node (lf 3211543) (lf 7305658338692754096160) (lf 3211543) (lf 3211543)))) (node (node (node (lf 872488965) (lf 3244369) (lf 7969876236634862157862) (lf 872488965)) (node (lf 94569074278532) (lf 8486457122796149047324) (lf 94569074278532) (lf 94569074278532)) (node (lf 98530627489893313900199942) (lf 134703462531080) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143297191) (lf 828747003226963980) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695883) (lf 3359103) (lf 7969930297422576746566) (lf 1695883)) (node (lf 6936768500368374268044) (lf 15435874344) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449731143) (lf 1103500666968145956) (lf 7449731143) (lf 7449731143)) (node (lf 1958065) (lf 6125057704176870785044) (lf 1958065) (lf 1958065))) (node (node (lf 5838921751) (lf 981884783385329718) (lf 5838921751) (lf 5838921751)) (node (lf 34638307581975) (lf 8486511180285328752694) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348809) (lf 738671705165299720) (lf 53332287348809) (lf 53332287348809)) (node (lf 208915397443676) (lf 891813891356016662) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 6375612447) (lf 1117012563415990362) (lf 6375612447) (lf 6375612447)) (node (lf 17114341567) (lf 9371927890719907987540) (lf 17114341567) (lf 17114341567)) (node (lf 69825364451359) (lf 101166881308680) (lf 69825364451359) (lf 69825364451359)) (node (lf 3440925) (lf 7969876233336327274528) (lf 3440925) (lf 3440925)))) (node (node (node (lf 73735) (lf 3490139) (lf 7674755355251759988778) (lf 73735)) (node (lf 1035927981061849222) (lf 8634085118581622439964) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166964745) (lf 1103492968776024076) (lf 48933166964745) (lf 48933166964745)) (node (lf 109412288176132714901618730) (lf 7453223273088327909388) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 3288604689) (lf 819740897712504843) (lf 3288604689) (lf 3288604689)) (node (lf 7449600047) (lf 900814489246040108) (lf 7449600047) (lf 7449600047)) (node (lf 14027448521) (lf 1103489672657010736) (lf 14027448521) (lf 14027448521)) (node (lf 13651140118577370775602) (lf 7453250299084138692628) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 5972860937) (lf 1116998269764829248) (lf 5972860937) (lf 5972860937)) (node (lf 135802505322647) (lf 12885606464) (lf 135802505322647) (lf 135802505322647)) (node (lf 123709622493385) (lf 101165136265224) (lf 123709622493385) (lf 123709622493385)) (node (lf 140204243271870) (lf 7674755344256643710998) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 14966841503) (lf 16643981319) (lf 14966841503) (lf 14966841503)) (node (lf 175926223028272) (lf 1144034160575987798) (lf 175926223028272) (lf 175926223028272)) (node (lf 1144036915530023070) (lf 972881979022753800) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3309867) (lf 7453250307880231714852) (lf 3309867) (lf 3309867)))) (node (node (node (lf 614411) (lf 3457387) (lf 972881985465417790) (lf 614411)) (node (lf 11611234467) (lf 1116987273641295912) (lf 11611234467) (lf 11611234467)) (node (lf 1663051) (lf 1103503964429336596) (lf 1663051) (lf 1663051)) (node (lf 892973) (lf 936849886958714892) (lf 892973) (lf 892973))) (node (node (lf 10134659219) (lf 100059182333963) (lf 10134659219) (lf 10134659219)) (node (lf 26941055115281) (lf 136350985551916) (lf 26941055115281) (lf 26941055115281)) (node (lf 14698569875) (lf 1103500668712976446) (lf 14698569875) (lf 14698569875)) (node (lf 8121147495) (lf 7674737328758622568468) (lf 8121147495) (lf 8121147495))) (node (node (lf 10671579283) (lf 981901276059746388) (lf 10671579283) (lf 10671579283)) (node (lf 12819341467) (lf 9150639008433912496192) (lf 12819341467) (lf 12819341467)) (node (lf 104576584825608357357961242) (lf 747685501624123400) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178761) (lf 882806692369694746) (lf 3178761) (lf 3178761))) (node (node (lf 123705863938193) (lf 10469310492) (lf 123705863938193) (lf 123705863938193)) (node (lf 869299194036617376) (lf 9371999951612480929882) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123709958062288) (lf 999913472794427400) (lf 123709958062288) (lf 123709958062288)) (node (lf 3359031) (lf 999900283352629284) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138823) (lf 3260743) (lf 7969786164642314584102) (lf 1138823)) (node (lf 12013854883) (lf 8486367050803601473564) (lf 12013854883) (lf 12013854883)) (node (lf 117111478853765) (lf 134700240912392) (lf 117111478853765) (lf 117111478853765)) (node (lf 13208400242012121219110) (lf 5682272791614206427148) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 385031) (lf 3473785) (lf 8781541996272953114686) (lf 385031)) (node (lf 97318390292621) (lf 119852807929896) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124504285802479684) (lf 101165808181280) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 17114718415) (lf 7010456383720266088468) (lf 17114718415) (lf 17114718415))) (node (node (lf 117108525670533) (lf 981879282806915083) (lf 117108525670533) (lf 117108525670533)) (node (lf 1499315) (lf 9371900852629469298742) (lf 1499315) (lf 1499315)) (node (lf 52232641470535) (lf 747674506507681800) (lf 52232641470535) (lf 52232641470535)) (node (lf 25233924184) (lf 6494001593950499291158) (lf 25233924184) (lf 25233924184))) (node (node (lf 103914654638229) (lf 128651921014870) (lf 103914654638229) (lf 103914654638229)) (node (lf 69823350956087) (lf 136352864600136) (lf 69823350956087) (lf 69823350956087)) (node (lf 6241820701) (lf 792724797103849480) (lf 6241820701) (lf 6241820701)) (node (lf 3326231) (lf 828755800662294560) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1409392645) (lf 3424597) (lf 8191327237512327004198) (lf 1409392645)) (node (lf 1368103) (lf 981870486714236956) (lf 1368103) (lf 1368103)) (node (lf 127007486189767) (lf 134704670638088) (lf 127007486189767) (lf 127007486189767)) (node (lf 16711999689) (lf 8781343810401557757964) (lf 16711999689) (lf 16711999689))) (node (node (lf 1433759) (lf 3506559) (lf 8781650087062056714310) (lf 1433759)) (node (lf 8707709974640019669132) (lf 1144040757645852712) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966989007) (lf 1103489671985922086) (lf 14966989007) (lf 14966989007)) (node (lf 15906513073) (lf 7231862348601457147924) (lf 15906513073) (lf 15906513073))) (node (node (lf 86871553228934) (lf 12214919222) (lf 86871553228934) (lf 86871553228934)) (node (lf 11437512784544503578646) (lf 136351656640566) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5973401673) (lf 855765297221763080) (lf 5973401673) (lf 5973401673)) (node (lf 16376496316) (lf 999900282413105174) (lf 16376496316) (lf 16376496316))) (node (node (lf 4228112407) (lf 15033491552) (lf 4228112407) (lf 4228112407)) (node (lf 140200686117039) (lf 9371954912317672259668) (lf 140200686117039) (lf 140200686117039)) (node (lf 105785658223678075989245982) (lf 936845484885409800) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3195173) (lf 8191246169420499304480) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1237127) (lf 3342687) (lf 936849889374634032) (lf 1237127)) (node (lf 22542605918217) (lf 128653330300956) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933703852041) (lf 1103469879568367636) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407411962059) (lf 8781388846397831544844) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 11879456909) (lf 85770967367708) (lf 11879456909) (lf 11879456909)) (node (lf 16040468655) (lf 9150539918246993887276) (lf 16040468655) (lf 16040468655)) (node (lf 14027399313) (lf 1103500667773452336) (lf 14027399313) (lf 14027399313)) (node (lf 2007219) (lf 855785094202769428) (lf 2007219) (lf 2007219))) (node (node (lf 1261056276323008520) (lf 981894675969933323) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 9076653869361651925142) (lf 8265123235300205346880) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1117015867454554312) (lf 972859988789870600) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3162371) (lf 7010483408616565243930) (lf 3162371) (lf 3162371))) (node (node (lf 4362346525) (lf 17046683659) (lf 4362346525) (lf 4362346525)) (node (lf 106115691421881) (lf 15435874390) (lf 106115691421881) (lf 106115691421881)) (node (lf 53332690018385) (lf 936856480001851400) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522861) (lf 828759099465662500) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1663115) (lf 3244399) (lf 972885284000301124) (lf 1663115)) (node (lf 8633859947400709554314) (lf 981884780365135912) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99740291233317385788735498) (lf 1103478675795738646) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 7674737324360576057356) (lf 1957999) (lf 1957999))) (node (node (lf 10403111059) (lf 116553870016523) (lf 10403111059) (lf 10403111059)) (node (lf 11215908654132681343016) (lf 7822284278442500816950) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 12544200349672429731908) (lf 1103496271069052996) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 8523800663) (lf 7969930269934786052116) (lf 8523800663) (lf 8523800663))) (node (node (lf 1286173) (lf 1008922874092453972) (lf 1286173) (lf 1286173)) (node (lf 12819194011) (lf 8265096218100487585864) (lf 12819194011) (lf 12819194011)) (node (lf 122610245066907) (lf 891800691847462920) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178765) (lf 8191327230915257237530) (lf 3178765) (lf 3178765))) (node (node (lf 1008894837821505680) (lf 7379472334386467536924) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5033746499) (lf 139653010145376) (lf 5033746499) (lf 5033746499)) (node (lf 123709555343520) (lf 5534689831825006821388) (lf 123709555343520) (lf 123709555343520)) (node (lf 3211583) (lf 8191210142822503530532) (lf 3211583) (lf 3211583)))))))
set_option maxRecDepth 524288 in
private def p40646 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x144212448d80fe1232929c06105b60312926c1bb00e64932928c4bf0bad493e26685d6a49b03c4925c3372361492632490e0891312ec2445243a48612323c9c0a70f262174442868ca22309848885245894e015c1ff9244a48f015c922c4550871444688891908f1f1e3c0535243804a03123c7c78f0ef201b2920c631088d1e563ca80a6a47f1d0c1d745698a1615a291ec64b08fd48ee05680b3011943be2f190ee8ecf015c3b352398f16029a91bc23d049148a691480a6a223444418252358e4e0db2446c8ad111a1b5a919c04d024148c618883f48fcb1de43f2522f87aa0c12916c5e309a546ae8d5824ca4571d0c1d652298f22200e4418802a44f0a0418b52258f321eb28cfc013014e467c3b1522390ba1f5a910c0f7243d050602f8140a43f017c0ea813ea42706ec0399212a42f017c07b9216a43b085c15e521b81ee464a90cc05f242f071c09f48239012208a90ac19d2229484e1d48163100a21743d852118092483e152920d842e08ca3c6c78d014d468605391a102c543be05384d321de1e2a905d1f307b9482606f8316a40f0f8c1b25205842a46a2901c05f03a604f2900c71706e547fe3bc8782a3fb163c27585a50aed47ee2d28bfe84df01d413751f985ea0f728fbc52d0bf147d63938372a3e7226c40751f1913247828f7c2db04a547b638d91eb8e6e226445688aaa3d31fc43e8c8890fa1479e02f80f70281479633f8638a3c713a42a685910ee1449689285e8a3c31bd438d4851915a21428efc6fb0e3545be8b785e89137227444d51dd8f26029a8edc4db0bfd47664268869117d20f6456883ca3af051c19551d583f20fd23a4c6ff0b561d228c5c0dd231522de45c88b722e9474e26080c4a327017c0e99192a3a3029c8cf87d48fa722943e951cf841e186412747c7912a1f1a8e6c1d30692050a3bcc8950ef1050e02f8142a3970f4c18251b180b2029c8d88138a39303942fa8204a38f01fc24451c5865245c68b8871a811f01e404751b58faa46d41804781914e1e028c6d18d0601438636b873721c2222a8ddc7750e9146be45387d4a35746bc3e347cb83f20fe23e1c05b23751db6066828906011dae41180a70eda1e523b0c7c30f961d843b58777104246aa40ec78f014d1d9e053878b0f1e1d843b38777103a46ae8d5806ca3870ff48e0c0a708721e3c8dfc895103946f63e5885d104146ee1078248a3730ffc291843ca36f021417e8781236b229c3f151b380fe12ec0624799912a1e628d8c799235f22543c751ad814e1e4c18187e98ed61fa28d5c0050871462e03c819d231546a61738061068e094a3d7c8830f5d469e03c808ca33346643e151a5914a1f0a3d5c8a70f55468e26285d69033229440c51a18f56467e453878ca33b02b418b519b81ee04f23cdc79b11061f228ccc8a50eed43fe03f90fea32f1dac3e55195917621ce4568872a3270d2409e423d8f96029c3b58792846b08d400d823ca323083c123518f85fa463605387e1114a1e2a8c5c047011546262858126a30f1bd43a39185a1ae1c628c1c063080a11128c0c7470eeb22dc3ba88a991521cda86cc6f521b145fe296871c8ffb1a643ab47738ee61ff28bec21f04421bb28bdc2431e4d1dc628088430e3a1dc445051798b3607842f451778dee1c628bac6f522a545ce195917191321fb645687eca2df21943b7c76f11361c628b6c89b0ede203c1eb516b85de0f5a8b4c63b15e5459e38184330a4d45962cc85e8a2c7030c2ea51618e1a1bbc1b38728a2bf012411b515d8e021d22405c80b22b707a41ec47f791721fda8acc6790e7d455e41e88ad10c545560f283d8a2a71cac3a447ef8fde0f643b7880ea2a322dc45c87eaa29f0cac10dc73704361fba8a6c137067d223e44786d6a2971edc41fc89d107d452638487568f4b1dc43d2514787ca1c9c2ff484f9172213a8a2c0e3062d450e0fc85fea2831dbc3fd833ea27f20ec423c8b9108d44f61c28387064a09fa89dc7b7227322743f7513787ea44d618a830d01891846016802f0c2144ce11282e504fd44c6383853b225f04dc294512d872a1cfa895c2e104fd44a638c91278bce449644d889d10c9448e380839f0679448629884e709fd447e00c802f08454476027842aa2370e141c4807d042e0b8c13f5119876e0e12876c40d21d9445e03f84c3081a123288ac0f70241444e090802d047144463e188a50fc1443e1c78388a21b02b405885cea2170e4c39f5109816203040ff444180c6110240fc81f220f220c3cd5105888618b6311862d0dd9440e05b80bd0065086e44e88ae8433086410d86eca203018c2618440a1ff131424650fd8e12173287dc7270ad143e626680c489f303f427c50f7897e43ca87acf011d32147477d50f38396173a103c0ab0172080a100c207015a0802878c6ef0e121ca2877c8a5106943b603f84c30909174603f840721d917362e880c10b9943b625d8484a1d71cdc1eb88ab115a2032874c6fb0aa61c72873c5930e5e11f433990e58aea438e39b884f21c322e445450df8e5e19cc23e8652a1bb0a4c86dc7370fba222445844dd8e5e164c23e857a89ab135426e80c4a1b31c6c3a390d7912e435645c88b6a1a71be42a0871ca1a3041c0be50cf8df61c72866c4f109e600ca865c71d21931b2c19450c7843a0b8412d50c58b1e1cbc2d284eb0ae9) (q (ReplayFast.packedGroup 6 0x1b299dc04b011d4ce60e383e704094cde0e48204a66b1acc39f533383a604fa94fc60f253d4cc62b585ce8c6b12fc2ea46338c6618d4376532f8e82175a995c0e326554cb6208840f0dd9468603a82cf2341474603a82cf23a146668cc8248a657011c95c532987da1cfa993c4bd08854c9634f8754a6474664123532180be074c062531f8be6081298ec02d02414c6e1f4873ea6330cc40a153178efa20e426953158d7a1cfa989c047011d1a9e3538754a62319e4987c6930cd54c061e88391260149fe02f927ea61b02fc0fe530b8d7e1cfa984c0c309c54be606f804925f143ee2fa90faa60f06ec0b15305839207f2981c3d126030c7c1c452ff872e19f415f52fd876a031297dc2dd03ae49d297cc2af011d43e60eb90f8a5ef0ff421b52f58d2a0312979c59d0e6d4bc62648448a1f30bac87c52ef8992111a976c6790cd94bae20292e989921102973d0e321894b962348440a5c712f422052e186521fb440683d6a5bf119422052dd8c52112296dc6bb0e7d0ace15a82b30e7d4b662028440a5af08ec96ac03108494b4e43487950eee208c03692d1800a10da967c6ef0e7d4b362918138a59705fc09452c982fe0482963c40508914b1601182328fab034c1628075050a00dc3ea52c38092469a960c21904754afe3bc806ca57b0ff421c52bb87ca0da295cc19d234d0aee40a8736856f0aec39e82b6a56f068404552b58ea60bac1e852b381ba023a958c44b09c52136426888aa55f074c0a152ad80924aae07091a6a553038404752a7880a109a952c04701254a8e39b881507b149e620584090dd9499e0de8868a4c30124930408d80920232930c2b5011d49363fb87eaa36b0b14141820d236a09c2923c59310f946ae163825d008303340208289235548f607284e2a47320cc457523781ee04fa917c46b088d48b62259294a39f03dc91951bb8e7e0ad411a51b9808e06740464363805e04fa1adc35b0dca0d8a8dbd1bd087146ae03891b6a30f016c91b515d80b646aa889c72b237544160319104a22312bc93350d9858e44423b0c05d0ec122e6255922c916b0b2491748b380ee48f2458c07724c122b6169924c915701748e748a7896246e2452c72b21b122760269112912b018c93c488f8952491a444c04d0465221e3959186910b1cac8ae406d80ae01b232bc72d0cad194e39686528cab1cb432a46518e5a1942327c72d0c9d15e639785788aeb1cbc2ba416380e6058a123c05b048d09c603a827082cb01cc0b2416980e605a221cc05d087102160388084886f017421b443d80ba10f221dc05d0875059e03981668497016c125424f80b6093a124c05b0491093602d824c8273016409c427380ea09ca23fc07708fd1d1639587448af71cbc2bd45778e5e15da3a3c72b0e8d1d2e395874a91072274447486d913a21b2425c89d10951fee44e87fa8f4722743d1487d915a22aa417c8ad105d1f6e45687da8f6b22b43da4765912a1d92434c8a524711d7e452875e904f229443e4817914a209a40ac81710291fd640b87f48fbf205c3ef47bb902e1eea3d3c8170f4d219e434886690af21a442b484d90d22132421c869108520ce43488328f7321a43dc4877911221da437c88910dd20c64448830904b2224412476991721da2438c8b910e12026404888690bf202442f4839901220e242ec85d11091f0642e87c090b7220c42d4763914e1d8a3dfc8a70f7d1cde45a8736915f22cc39b48ab91561cda449c8b10e6d224645787368daf224c36b488b91221b5a3b4c88b0dad004e3b480128ecb1d9400947638ec6004a3afc75f00254a860dd82cf0751464602d9190a48312f492051ef80c247ba8fec72f23f91d263958748a26701f4899512b80fa44aa242c07f0909024e03c809284a70184129448780fe121a245c07f0915096e030825a84af018412b425580c2095212cc06104b109fe03e827e8a1f1bc4287444380c6110a0a2c05f0289022e03c808a812301e4048413f80be04fa28ac6f10a29144637885108a1b1bc428645138de2144a394c6ef0e51434603d90d082fb01ec0be444580c61112223c063088d44062069100a18f0184863519b80be466a94fc60d00651f7644487dca53b0984917526387260ae23ebc1c702851f5613887d50fae229c42e87e30f0e0bf404283d324c543de2f990f6811b01e406e808ca45317d410045b18b6616c491483aea537072c2f881fea53317c4100444980c6112294bc1cb0bad4a563938566a52717c40e585d4a52344242ea528f8d261d6a402c85d10092b862d58ae0905b202441647a98efe22943d4528d847a093a945c071019a0a240208084a51300bc214528780f6074493a528581f200ca09ec061038e0d2c09e5283842a4a06174926f80c249ba93fc1c7018949f60188428a4f702b405885d6a3a34744139457385ca1aba2b7c5730ade43823c8c4bf0d85029e3c880a6a4f3039c25e80c4a4ef13ac873527581ce49ce25f80c4a4e30a04180526f8c560952936c3d3040949ae03a91b0a4d320643bb526780ae01dc3b59244a4cb1eac40d526382fe07f2888c0572221122603f8488a48301842349240a4c30ffc91e51aba356029a8c8c2cd2321497e073925aa4bb206c414c8a71051496e03e82d901891e2e02b80a70f1622943bb806d000648da92cc3130189495e07181fea4ab) (ReplayFast.packedGroup 6 0x1c0c4269166a9f7018402f83bd06b553e605e80ab09c544fe27394f7227e44c2a7bc11727b953d639d9454a9e70b1c8c347618ec20922a78c6e70dd6089aa77c27f29db0c7ca75c38f070953a60e6813ea9cf290c29c8a52a9cb082ca71c2d504914afe95f8836a9c30074012802b0062433428854df8996110aa6ec631286d536e06080b10409536605880af0ea61abaa6bc407090953563888756a9a715c40b4523f83860b5c91f54d1837203c409c54cf80b207048ee54cd882a1bb2a65c2cd049d53260818144a98f1d043a98dd507aa0eaa17bc05d0c3201dc325820f05ee531612494c1a9821f3217bc2f7298709c43ec94c190121a2217bc2f708f711ec34454bfa7021c7aa5ec4c70cbe105424354bb83e217ea42ac87710a952e609f8364a7c70e349f154b78222045c51a54b5804a00548ed842491b7044408b88daa96708b448554b19d823b1428e8e88a95f018412a8029018952b63589148a9570e3439f54a98d321c3c3aa54a78a1e14542788424a94b1b243659460a9471c441de8758a3ab1cf48ea54a183924ff29ecc59727b14c4e39e81a92626069aa4fc58f0b4e15d2944c019251152761cf83d8a937012c0495199a33201b2a4cc48f2045525e4238528a92b167c0899466a9271c1430190e08ffb1c3c3fe549185123992a47c10b0a0138b6a478e2d091e38a2a47c493092a3d22a46c1371e7d522e0148252a91350042f4548789a2106485754858c8215829bdc6f926f5520e2c991ec9c8b19e472254819116210c27f547f824e06aaa3ec5cf0eb53a767548e9d03063832a3dc32b28f31fd4451871ca8ef01e400b807d00525152a29c39300f201f41889452a8eb0c6c088832aa8e70c6c195546f872a01e403d946e88f721748ee447988f211ec8cf53cda79a1cda735c287050639aa7f0ce53050a3f82a38c07f00f6170c2c4546f83f206a2a36c54728d713a4280546980fe01eca2c514d8e0e4532a33c4e70a6a1402a32c59f0e0e04dc29a81130a5244fc280546388fa1952a30c50128bf0caca2ec7f51089516e03c807b03515166277858a8c431884376545584720afaa29c67d0579511e00b802904714c3ea29871a9c8b01fc03e930e9c73391471c514189d2169c8734eab8df65152722d4471d5606147224f5fa28222f271cce391ebd515ea29833ea8ab0cfc38e94538ee6228aa28c5a70aed513e195924d067d5136274944ba72a2242a24d3c309fd3a7e34986c29c733a7c0c38e38a88f06040c18e0ea88b0614724544385c2087412a544185b650daa1fc7ed10fa0a3c197422384460894376543d8dda08941c4543b90a2218c2f4543980ea0b148ee5437842a0952a1ad2a9072e469a92ec4af07fe10f492e847e8ebf016c105875ea867038c1f78316a86312cc1ff8619087950be30c843aa85b033406b8d1aa85717842f28df69fcf034c06a8fe6a853011c06f829f011d509e37e8746a84b038ca11c1c901895086071941f83960312a0ecee508b63b82a0dc4cb088d506633c8666916f22dc44b5417a7fa031403d8388a82b124ca09c48f1c2150468f590cea81f38640a88dfea81b1214337540b86d21ca2a04c0e501ba385aa03c45f08b63d2aa02c04d024d500e0dc80f102c5500643388aea7ff192c34553fd80fa0b8c06253fb85ce094a9fcc0ed01e238029fbc67d011d4fd60288238a7e70144019460b8c161c4c37653f1858a08341418270a7df073407f8144a79f130c9e753ed8ca24fae1cc826d07054fa63638744a7cf0ac406f808ea7cb44e440753e387620c7c1c150d7a1ae454a9f0c3f925f617fa9efc24320414f76273852f0a014f6627393d8a7b717a445fc867117d4f6629787490a0220fc45e41258256006409253d785c60f429eac5c1090d4f4e277850ca7a315649de53cf881a110a9e6c7bb032110ae1c7842aa7971bbc21553c98dde4f1e1cb842b8cfa1cfa210c421003a10aa9e2c05108554f0e42188aea78307642fc53bf8b1e17a29dec4ef0a1d4eee2778512a77305d40d553b784520ca2329c8a910e2194a9dac5ab0a7217a29d9c5450e394ec618d839f067d4ebe44988770ca94eb62d19174a757214c9d4c89b0e354e9e36a832aa74b09e488753a38b46161a3b8c5330ee14e8636f873ea73f07e41f9539d87320e129cdc7b9115d4e662d38578a72f214c9cac83f0a014e4e37a871ca6bf166c9af539189de16129c7c6e30b0949661859258a3ef07648fb538d871e1cfa9aac59126a94e2e0ba8586a7131a8434f80c503e24e1e27085faa70b1a8406253838e3a4e068f983d883e307dc0f880c4a2ff45fc2fb537f823206429bec7df052d4dee2999366a6f30e641ec537784f219a29bac7b70f76226c9b9c7370d8a1c729b8c27907054dbe1db9368a6db0c44361536b87324da63498756a6cf47ac38e53658ede1eda9b1c1d907e94d863a88384a6bf01cc038935d83ca063a9add1fd26b31dbc4295357897e1384062535589d215ea9a9c05b104246fc8cb881d001209229a8c077096621a29a7c07901ba03129a6c01904654d2e202846308814d2602591a6a68f013411c5269887249a4036527383960394939481f80b2148c453881f02714d163048666a6870b241ea91dd100a0ea2834d06920da1174833506988a2115c83453418afe434299fc425085211c4287533d8eee))) (q (ReplayFast.packedGroup 6 0x2e4055893b12aa2364393876b25c20814a818455089a37142858960aa071c9ca7f52e18896018c012801525c2540c6e352e18896009400a8455089a4b827d2d0c11b8d1dae4aa87210e4e018402f876b11930c7c1b0476b8c8202e446c80ab040a2554393893b00c6018402f80551192545c4958fa91f2a35ec7848faf09520cdc06a8133026e3e9495a8fb105aa1daca17555b907a218caa6c5970bd15506008800324d1546e1c8951aaa7b0e4c18883f8aa73116c7a2550388aa116c2139078a5c3109c6e2498380c6260c22a845b1ddd260e0318d43089a35024b0c05f2a71236602f89550e4e018446c83b106b523664aa87271276260c97088d908aa116c031805f1e6e41e40a4850b1dc523664aa89830ab61c9c377806300be0054011892b12ba04dc79b88d9072a1cfc31d86b10d7a08e4a8148d992c202e4055805f03fe23640f08f08a5c3255439380611b4225544c1855b2a7a24ac970895caa7b255439380632a9a4b8431d89430866371a970c13712aa1c9c02f8d56930752144aa48fd930623f2097c133025e467a860c45508b641e24e2c777103210da4aac95521822714aad8061002a008ca9e823925c255647e683ef04c6407a970c25f04c255941f78fe892ab25549705511822e140a860c9c512aa556c97080b90156081400a80232ab2097c11c9564938b2554aad80b9015637ecaa089c5040a36143209516938b017c6af91612a0a45840308dab00be357c00a80230472366c12e8dc107c6375c19b893e92ab556c49d806100be0054011956d2a8243044aa9161138a357c6d595050472366c12e8dc107c61adc8a449c5a2c2018c030805f08aa55ac7a9903b07ca427403588f5866e23d24aac0b901560814ab580b9015608146c280631bd6544421989550c7627124aac1e90c762552ab6c0631bf6115485e556b80c6017c22a8f532ad305347de52e18c8223ea783c06100be05440ac8f06a0370c6c9704f138a3a3c4a7e4cfc904c6406aaa9c06300c2114c22f8da4a03b01846d48fcb04c64072aa3c25d04be3702469c8d303ca3ef2a94c0631bfa18646f554fb8fca0c02860c0bd0172175249dc93b2a8e0da405c80ab040a4304a9f94fb002a008c11c95532ab65594ab48df51b0a54a412e86c11b8155a6030805f04be241c47c95290bd63c3c431886b02921fb440a832b07b20c64ab3c39906c9559602f95639e36366c0a68f8caac334dc0a58d50aabf09840ab8ebaaabb35540a58d3aaab71904aa75553aaa65566030805f1b56555e793814d1f3524eeaa394fb00c2017c00a802306ce24ecaa98dab1e4e08e47e6814d1f360fbc80f82632a095556030805f2aaa354c0ab8e8aaaab01840a8814b1a715526030805f2a91554e4cb95518a7626faaa4cd8902a23c4a49dd54706ce5524aa7863f1276550aaa7d54f132215444ae554f8a7614fc4b049839306090c497553f817a02e4a9f5549aa8e0d9ca7d805f002a008caa48d5f1bea54143608dc104ba08e46cd5549aa8e53ecaa4805f1eb20d9c00a80232a0a097c11c900aaa93551c1b390c129f602f405c805f2a92173c3608f2f04c2240448388f5227e23f4277850d08de53e2aa4c015004608e41b395050d82098412f8fe8a183551ca7d806100be5524aa5954f21823d6c81f955306ce5544a825553a9f6553c02f8f5b2a92552c05c80ab040a05347e1555184c21b04838554fa9f65524aa795512a96017c05c80ab040a0564788555180c2017caa78f292a92551c1b3863b127714ec49d89c50486241aaa7d54929f60544aa5c06300be37ec6b0851d1bd95526a7d954713225524aa58dfb1bb2253405c80ab03d208146c34dd980be35841b38933029e37641f28d86aa9753ecaa395492a960d9caa6c9011266090c31d899caa9726444a6954b017202ac02f81e9040a3c42aa5d4fb129a264405c80ab040a07a40a88fc2aa93017c030903f1b5a05447945547a9f655046e794fb2a82017c031909521163cfc22b851d2a8b19044ae5543933a24cc1218900aa8302f405c9540aa7b02f405c805f2a7a550c0a895411e7d550e05e80b9212a5506394953f8e121752a9ec0bd01721ca438485d51b9d548e6e6814f1aad53ee05e80b929f61754a915539aa6e54e469e805f2a77051c6ab553980be35eca9bd537029a054c74755379d5205247845535849e1e6c09c553380420054093553182923ceaa91c7272a4602f405584e3212554be0a68faeaa5b02e40558205072a07faa95c05f1ac254ac6c35523a9f602f405c85d52a4554ae0a38d4a9bb3017c6b083371bb154a648381e911f1549e6e78f3f02923ba289fc597227d549608b8970aa471c9c2399092aa43018c845551f873e2214a8ec3d711832054460551b82ea069aa8cc7ed0655545e4b081e912953a560a681531d2954561959513a2722192a88c99103d22532a7dc72729f5543e14d8316aa1b0edca85c38d07e9248e1168922aa13018402f83c72a0f0c7c1b254fb8c8202f405584e329f5540e47d89672a061864a808dd0a9ff018c02f8f371b8e05347d454fb817202aca7d820529fd53ee6e580612052017c79d8015004653eca82826104be417c7f98311046d5416480813711e9540e0308da12032098c7e3550184c2097c7ef54ff80be3cec6e5814d1f554176130905ca9fb00540118238909b) (q (ReplayFast.packedGroup 6 0x30d26d8c25d29e5352e8b894729a7f009400a86f1084d0bde6e780631bda37ec2298df72a9601846d68c41017202ac2fc8555134237640fe819f25b503d609782131a7e03d42f78dcf188247d415ac6bb10c903d669f821301ea0ad46fb844d1a96378a15ac213025e34fc07a844b0be20ad42268db105ee352c6e24db180c2352c6d142f785ee351623c8021002a1cfc393958285ef12a402f8d451ab235f40d982f6987312a417bcc391b620b34358893b0d7a37946ee82f71b7130e605d80230cfa19e413f44798042005423c47a3804200546a644798de2049a15ac2131a7e008400a8c3d1b961c9c3d18d3f042604bca99850b1bbe141c2f882b50042005409084790b0206644d6cc391be111e605e80ab004a162c989867b090d106e0ba831f07090ad669f8213025e54cc2858ddf0be2360c05e8025090a37c476d80bd004a12146f8807700be35740d980611b5202ac02a801508361254696819927ce023c6b98dbf056a03c416380d71b3226b410584789db702ac00a91a71873125469640f59a7e018c6f48c3901ea34fc0318dc70e4e37b402f8d5b0a5a02f405c85d71db604dc77aceb1128d3b6e37c8719112e211c29384eb026e3ac449b4c3981ea34fc0318dc70e4e37b40308da500be356c05e80b918720cc419b8dd30bae0edc1b64ed18b2251aa61ccc3912663ac63889508987302f405c85d681eb34fc0318dc70e4e04bc6f685f11afe036402f8d5b036601846d28c3900aa170c7588ed11342269c37a91e11132225c86a91530e8a0b4c19b84ad2362207400680f301ea1f1c4468615049d3b4669f806300be356c1098dc7025e1c9c09b8ed1128e0dcc0318c370042005409083950e7e1af41d891d49da334fc031852d025e37b42f88d7f0df21c6444c88970fda211cabc806300be475c6ad4eb180c601dc0398de70b0235c269fc12f00c6017c69f845b08a23ac485c8f510be205347dd4eb180c6017c2f785f51eaa05347df4d3f842634fc0974e818e7e35361c881209a97142ca994d458a163d8269fc021002a4624031805f1a7e11548548f450be255da69fcd3f215e3d242f8814d1f6934fe2f785f51e9a05347dc412f825e26fa699c0b90156018c0ff820502fe06741e991ab1d013076365832a9187226430dc7ed28e5100603180612076554c81c4335a00e117c80242138426018c19a8ef72ad6260a19ac0630426350c77d805f1d260cd42f781511df10ceea1a92da866b04bc10980631a86018476686c108023b6a109c213025e112c19a94f906751006130890686771154ac280611da2097c48343358896084c228845708aa017c19a833b1dfe17c4758433b80be17bc2f98e97029a3aca19ad5171de9084e6a5844b04261dacaa785671a91084e0308d3900be34c469e80bd00aa34fc69a81b3029e35242f78d47130612a406c8727066a10cc290852506761004109807700e63514699858129ad10060308d3905aa0b1c6a686b71a75084e0d991dd232e084a19dcd491a7a1c9c60e80611a72084444b871913b1084e09b824e8423084c1088768866b30740308d3900be34c402a88cd13420cd419d82d3066e20748d891bf001e03cc07a843d0c36185c74a433b9186353219ac61905aa20748df843d001e100c20091b106760cd474ac7190ed2225a69fc5f10be623a66a484531a8d230e69f88a50ea6269a097c44b017a02ac2ec84d11d2a04bc2718d46825f176474a84d10896018c09794f91bd1219601080150e7e0e5409047c984862452133c7f10fa2099a3d1d5830e7d04be2688e95025e112c00a802329f208e46cc412f9d2a13443b5812f2ae217ac43285698f46057a097c44b017a02ac74a84e3025d10c647481e512ad04be268876b025e55c46fa412f89a237dc6e58c3d08961dac2b48ddf07fa01143e4812f1b7e1af439f83e906e504be02f8d5d036601846d4820b04ba035c218812e8f9301c40398d2d1ae607840cc88c2825f0b1c02a91dd232e04bc123443180c236a4163805f1aba06cc05e80b900aa027425b8431095e37e41248df10f8a1f243b1880301e235cc2c094c70ba5560e0909503872a0dca74ad50309a2112cac184571d2a1c7c45088670bd602f405584e32b15563641487c4ab17017c0a68f588083018481e82c704be017c7ac80b9015605347e081ff040a05fc0ce83d300823a0a74ad58308ae3a54268876b00c2008c9a389152b13562412f8263207a1b0480f55899f9a402c13086c11fd1560e3b5957109a21dac0318061216e40ec360906d04c22454031805f2b063d4aac3c7ed065d3a56268844b017a02ac0318e9509c63bda74ac4d10896115ca7c8e952b0b53f476155838e3e2284433814d0bd53a560308ed104be017c3b589150e3e22844338e950bd53ac674a8eb0ab0302e40558204aaff3cd40a68fa6aafb421cabdc45120f93d860128015084d068e0d1808a9c8f55ec7b081851c8d55ee0c381811c7555e636a86cb0a4d55de0a68fb2aaeb018c02f8f0d02923abaab9c6f50e8955c62a78537134155be1f28204aadb14142af493b817a009449d556b8896545aab2c8990fda0ca268dcd1b1a6a34540c18d329a37559468d81851ac555960c381811a31545e01280150849540e225876b0acd4b8605c80ab12ab08144b0493b8cf2121a46cc2d5058e374435b8db68ed7) (ReplayFast.packedGroup 6 0x260c6a28d830382148c69791b91a5a1af46df88d9104610f430c86b11bf1236603882c7019a1e523d1c33b054e55ac02080631b8e37146bd844d0bea372a19dc2b5054e55ac07a8063036e1e8c6178dc71b8a12d422683fd1b96247446c833b1a49236602a8071019623643ca491d80c6371c02f8d570a4612d4411843d0c321ad46e847a3854e03d40318d3f123a350c3d181d90b464b6c2fd41a3a172068a48ec0f50b460764699891c9a8b017c6ac844d1ab9247615380411a7e03d448e873e9307260c6a34d3f804200543788127183534ce35d85fa9943017c60f8d59089a4b6c6ae491d80be24746988df30e4e540a48ec91d0e761cf400a80230e4e08cc8858372923b148c2d181d90bf602ac00a943503b217ec47c86c10f4634ea47cc8f9071e247247cc3911be634dc1448d14856b0a9cab5806300c2008400a8da51a72368c2268da91a9a018461492da854f0104225806300c2017c15a88f908b60a9c8128f2520724a542fa814d1f2d0a9e15a8041054e34cc69f85f5194235146ec4df3804200540904dd980be018c0a68f369a8b018c02f8d45029a3a4a650c063004200547578ca11d0134fe05e8d3301564ac2699c2a711f2116c15a956b00c63bdc17b805f00c63d440a68fbb1a5f37cc39f47d58e4e008c1b9910b11110a9e47c845b056a018c0118d2f1a661f54107820b0d76415415390049a67018c35d8ef69a5f23e422d956b00c61aecabe47d5808223e422d82b501ea112c03187270d7a1aec8358d2f04c21f52697c5a30bf6159a3eac0bb017202ac031801500461aec33c867d0d6224ec13f808f216642ec82a87d51cfd23e615a956b008203d403190791dde33e447c922d1a5e3ecc6f9873f00c6018481986bd20ce098469942a7854e2222699c06300c240cc05d80b90156005401186bd0cf219f4358893b20ce09fc04790ab2146414473e820f0fab192c3ea4d2f8b4607642fd48f9889653e4ab582b500c6017c7a280410bea55da15ac44b01ea0104ab5845108aa34bc69987270ace11e425a806100be01ac03488f91e923c8c35a85f5056a0cec7a78f0b1c520b5430c81b706da01c4198915c91f301ac47c80f49a671154228956b0082112c05e80ab00c6017cabe8f3509c605342fa8fa69a5f017c7798e9129f217d40a68eac990f017c0db81c11a9d241e105824691a7065c8d34401817200841c8817c866b17d4a7c42139a7a3b8c22a8ee4825f1be438e404181ea168c030805f004604bc4838d2f11a6010419a84b5080237046fa8d5f1b56036c1638523119a4d1ca678d9b232e082c12e8247066e375c2fb80b9015655bc10944018b46112c2fb954e866b018c2d1805f1bd237ac6ad85df0a3617dc4c8404180c6017c0208401066a117c7a8906b0a36376219ac0630802168c02f802320da3d4c9a383350bee34ccab440418b46008c22b845520de4d1c80585f70081241e07a85a30896017c4838d09190e114422b90af1a7e3ed474b4d3f81ea321c291844b025e241c684845108ae34fc7668dd91db93b36225845708a242bc2d18fb49a7f42bc2d180611f6a3b4a643c0f51a12168c0318061190e3b346608fb4990f03d468485a300c6017c69f8c871f6a3a4a69fc12f120e112c0318d3f2a2e41a269fc90704c203d468485a31a7e3bfa7dcd1730e353bfe0318ef91a0e3ed26ecc261120134fe28d8900920f241c684c44b29f1241e07a89070b46342423c92da9a1337cc2fc49078896018c6a18d49089e545c6a048e98e7e0fac2fc412f825e1b04469c06311a623a477c845f1ded23a622b84551dfd234e03188e91a8504be07a85a3004634fc6ec8d2f0bee34246f988d3025e084c28c8453132217846c148d380c2017c469845708aa3d64ac488f98a462402469c3e9017602ac0318401066a097c18b890111f2241c1cb853711a537662d1844b017a02ac6f985f909c534be0318d2f1bb2115c22a90909bb3422422f90869a7f112c03193151a7e37643608fb8a357341c22e8cf89f730bdc22a845108ae42b217bcd0508b633e2109c05f1b0a37d46af85e30a462642097c5a300c6017c6bf8deb2856356c28d899081eb084c07a82f7025e3ee422b845100be37ccab58fb7029a3d2a8c4c20f230d42e60108015072e04827dcc44b08a2115c85792db1f7142be69f8d009f73115c22884550896009400a8425215904be07a82f700c6017c0978fb908be05447a84fb980c6112c85b845b2a2e429a3e1c2cd0f8534261568888825f0bdc07a805f00c63ee47a9812f042634242f995689f730bdc22e812f042603d468485f3296a17cc031805f1f6605347a24d0980c642f4684845f21723ed62fc8df325b50bde07a844b00c60bdc7da8deb1bd21164a8b8dda9f6b112c7da8df5089a545c6f04fb58896114c22795171bbd3d5645b91e09be7008400a819f024134be0318dc71b9a114c6e542f7825e084c07a82f71a5e112c0128015084a37ca7a6c7bf0fc53bee144918c9be717cc6f94edb889e36ea6f9c05f1be635640a78d7c9be7018c02f844f1ab6053c6bf4d2f817a17cc031806100be01540128deb187e357c6d58d8503660cec6978071019655ac6f086c10d6a3704a948dfd058e12dc3ca88090d12191424384951be537961159186867702ac00a833a834702ac00a81a29bb3018c61f8c37089e)))) (q (q (ReplayFast.packedGroup 6 0x365e05780b104fe00c42434d6993aa19c403880750e5a35a46cb8da704521cdc9be8e7e9b4f1af403a80771fae410c03a80771b6a098c4864d979ad219f45a58e6d015e09fc00d82170d7a34a603b80711a5201cc03b80931b2e06646d34e6d8cfa2d2c6b48dbd0d7a08d403880771a53395c6948e6d04ba243271ac4cd05ca03126decb4b00e601dc048808f00360124023827f05b2369c6cbcd971ed5369e03b81971b4e365e4868dbd1b2e09847f24dbd84ba097c6de4da79d9e3e640a98da69ad319f4396873d0ce202540058001013a01cc03b807100ea131424391c7006200742038415081a160411d8ecd1c6a3d947b78f7125524f9c7ba8f6d1ad21134131806d0eee206421c8603275d3b360398071169609fc05782e305ca023c1c28e3f1c7638cc3728ead8c3218e44e74e9189924d2a740d13b065539fe33e89249cc71cdc3dd818e9c7b1b941c14e2982160cba6fcc5570bed37de0fc85fa9be705d46844df1842a094a6f7c31f06b937b608b94669bcf15643944de3a6b243126ecc3bd29a936ce16d82589b6300b400c82389b03037495b4d7d8686095a6b9c21504ad35c637583609adf0fbc48e4d6381c202423b0d5410ec1357610794ca987330e4a228f6298271c0c37c86ff182535661c4829b2235351e5c081191455351608c93d89a5b082c16982469a330a6c9064d0989de161a650c6f51a8d321e1e8838d07112da631494de9697087489542a79f9209841534991898a16042e9497b93ee08b4501491d81c607f49e383168f4701fc02f835906a245f4376841500651e063c08b4b0a662da23c0c52f0a722d4a200c27905710cee37086db0dce45f419ac2db04a90ad6025808a834714d429d8541177903d688581fc81db03b44bd853912e103b62a285331321032e18d90e080831864a71403f807e068c076844b0082115c02f84512a2e3d2a020c05f0896357c22795171ab100fe0d1803f01da3424ab582b4807f068c0768041066a00fc22885f500be112c0a995171e1500fe19a805f034603b460f833b0e7e34b468c8d1700be068c19a80ed0bea17bc6b08c87096a353c020803f0196061c02f80611aa601543608d55058e1e343c087a3010a354414080f48677112c39e951719410cd622580ed0346545c15ac05f1a8a114422a8f48834701040a4956b0676010419a80ed0216051c916872708961594378851309de100415a85f1123a11346f18523131a113405e80ab004a00542428ddd092615c40d188d31add24762f880bd017200940108df71bbe148c4c684851be215c424a8d730346065c0be4401817a00942fa85ef1b0e148c4c6891d0e7e10046b18571090a36026adc59109d213fa6a6c83d10c617b26a3d1850e89350e1058db09a8345b438f4d3fa80217b2699c5ef266134be37886ef0abd3466039807100ea34b468c83791a4134b605580152869236634683e311b134a603880771cc530e60c381811c791f561308914867701040a48041029603b4020810b089602e405581471b0a55ac6f0844d1bea0cec10285f30a2a37ec29195248677042ca7c85150fa90cd60208335067605240a58dcc86770cd4076805f1aae115c79e43358082042c4b080ed0896017c19d8d5708aa0cd4a98433b80820524ab5804102162584076844b1b8a113419a8dca81db03b4020805f00c60cec474c1491e6d0cee225951706751e8e144808486770cec07680410f4605244744983866248d2474c06300be54e47a847a38d761e8a3eac1f911b51e8e68485f30896018c3ea833511d21e8a3eac44b0de243ec8d547a380c6017c3d1815702923d4a3d1c5f52b010cee020833b021655d4076433b8082054c07642a784be3f8a07ac015258903b6031804100be371c6ad80f50676018c1538deb00be356c076844b017a02ac3ea87a309c637a23d1d58100c6017c6ad83e51ba606fc0308da507de36ec16383370f46036c4c191b1115a01c46b881971a51260ea968063186e129c6f388f992761cfa46cc74107a11f5603182a71bd6017c6ad872701da1e8c0fc83728f4701840318da500be356c05c80ab253607f40ff8ded07de0f942fa81c11b76374c6f482c701b60cdc25588cd23610a9e031805f0296356a07ac04100c6112c1538de901ea37ac22c8ddb02160054a538f6081eb018c1538de901ea010402f8d5b01da371c61b8137028e04d46bf85f11bda1c9c3d1873f0cfa12ac03080631b4a23643ea82c705aa36ec3598dee8fab23e403080631b4a02ec02a8023014e20743d788030f8e1f546d9827f0cba19646f38def29a648fc6b8837f1ba523e605d8063004601d403b8db31bce197413f48d98156018c00a80cf011e34a23eac20f059a112c12786130c851e8e1f58372854f0104031805f1ab603d4153833b828e35fa153c06300be356c2f985f51bda146c6f540f580c6371c031844b2a9e4a546f54041889602f405580f509c60a9cab580630082371c6e2844d1b950ad60318d7d1b0611346bf4041808203d491641a39a5a113469340f5854e55ac02080f500c60ad419d87a30346376c6bf8d430bea37a48dc84991a51068e69f805f034635046ac8d7d038217d46978c391bbd068e46c85f503461b046bc41a380be23642fa8d4f0a4634d469f891d0e7e1f540d188f8923b168c69948d987fa113425a8d3f00aa) (q (ReplayFast.packedGroup 6 0x43661bf90d89a8b35145e2559f8a8a53e26a2cc0f1a8a2ff2acec83d0a020464acdca5f0e5a5666339887cab2f05d486c530382fa4c0a71ece3d0eb1565658a839f176d564e2998a40ab230c7c1e28382a8ab00540119454aacb0c6cab2558f8d6a1d528a5d14b1ca5562e0fe85faab134afc38e55858da61952ac1c07f219a14342878407023a00caac0c6f1271942fe34090beaafb1bfc2d99112968729945bb81e5168538ce03f8033024238caabcc1e1143955de2a9855517294a1603f850d0a1e101c94255758b562f42ab8c86322f155a600e84072ad155ae1c992ceaad3144caa9c0f90241553e01f896c92d700fc4b55541873e42ca4b1c03f12c554e68d582c0aa631be47b95529805e549600e8126aa3f042c19554f7822e1534a7b5509822e0caaa69c02529a5482e905871caa0714e45d454f98a662f628f1c11723c553dea5291e2a9eb1be45f254f38a5e2f8aa74c3731955538e380839f0e8d534e05e848ca99703940d454c7a4b21b0aa5ac8550af5529e8719354a8db1c3c31c50afa15e22f2a35c54517b714cc5ed546586be51160e680ff02f950d638e8899285f1fb441e8fd2a85b1b54280542ba8ba1402870c39921c21c729b2d36520712d0e1cc83c716861fbe3f79472a84b1cac82c5395a0aa22443689394a80330545fa872b256d4fde37a93a910e94ece396887d20aa298444c86c727654f7643e8891113244e49e6cc1d0e354ebe0b094eaa75707940c9539ba736064a95bd0e3256d4e663938d7aa17f16cc85f537d84ba187a9acc6ef0dda53ac38683d0a17f10cc85f5341a83a34f299fc7eb06514ce62d385ab17494c561cc94eaa58b180c82a52bfab0e226295bc4e9293d4ad6274949f0dea4eaa958c5b32a3d4a563849324a45b43543a451f1a30a4c928ebc3dd23e61c6a87dc4e721f547464278860a357007411c51a18eb2461636c873ea2e7131c361515f89ce1dc2899c30f058144ae15d83daa23702fc10248b7916e1c7288cc6030d02195a45fc749117e55326a6c52f023207946a68e52a22315742fb50fb82321dc2870d1f322a943662c386dd27191dc637c877096a32eec51c8b5117962eac8aa86f90a721dbc40750bb8232419a6a2ca611a8a2f8a461c8c3219d42e642287f528e542ce9c090cea15f226c8f050a38e6e41543fa86d3065541b689c832a98f331dc637874318f141ae0e280c4a0cf224489c9472a0b321f48f850578e5a224482a8bb914a644e436981190655415639693aea0a751741975051807e256a821c1192072452c281503983ca06327f0cba90a6e2e027eec7090eb13f662a185450a5e2e3a101c1c504053f5e13a817901893f4e9d385009f9304649e64fb58e563ece37a93669f3347ac38f4f978df24d9a731c1e51cc5194e39686529eeb0dac6774f738a724d9a7b8c051267d3dbe0dd91a09edb06ec8e84f6b8e7253d2735ce6b1fc1207e0e0881e875f0b3c1d74f6581aa44427b1c0d321b1100633d84009ec3038c99c4f518b2e53da7a7c59128d93d2e0de94d29e9303849fb4ef7896e50ba767c2dd28493b3627394649d5b163c9cc426f859e09ba45ac0d7116922ce25988b2916312bc45848ab85a222aa453c05d114d35f610f8d7c9a33014468c499183a2264273fc0ff29d139b6069942c9cbb0e7c4424e5983ae4ad2729c59727b936f61c691188677189419d4da783a24d024bec6612265176e8d3804b1b4d125e32e82ab1171089604a807100ea19f433c85a111ce08946de867d0cf202542d088e7044a01cc03a85db098a471c2438581003a101c7b792a9092e3dd2112c73d1ad222e411284c5238e121c2c08031082a103476645db8cfa19e445c809500e601d473f8e53016212ec99d8091011e01246d38f651fba3f640cb85db0bf625f2729c0950cfa19e473f88b900ea121c018801d080e457c9548fd3092e3f624bec59d12f938fe33e8679117238fc0588091011e3c8c00e848a9c7f19f433c88b9238e121c791801d012522e66cb8d69011d025633c88b9012a01c403b867d1c7e08d472b4e3f8cfa39fa71dd1c7090e13bc719c4070a25089603980711696393c06184c7098609fc0188225091605d42c38e331c7e38ec3718eac9c9f471c24384132715025604a88b900e201d433e8dbd846a39fc72640958cfa1cf439c8d6925b602526b4c01b003a25be13f80c3090d02763aa875b0dc60dfc2c3409592de19f45a588b9012a027404d807104fe08ec06182e505b2121c2068e7f1cb2395472f8d1d1c96393c22a861904c21d824b7cd690cfa2d2c45c807300e200c410b8487098e130c73f8e591caa397c68e8e5d1c62392c22a837f0c321d6c72989cf0e8618f44b74d298c321d8245ccd691dee36f407080dd0bf6037c057867d00ee01d445c80871a52416482b8ecf1f4134a60578b4b04fe085c69448b9812a000403b80752936024c00d804904fe41647eb90531b6a415c7d08e6d08b64afc45c4dbd8cfa023c023809100e601dc03a8dbd1ee636d476b819702a63e827a2c1750b113bde6b48f45016203842438031003a19f46cb809304763bda7a2c67d0122023c00d801d0092121c06184bb04fe3bda791c73d1e1705d477fc5870dd60e2277bc07300ea39fc7b28fdd1fb2065c2fd8f831d9f178c4e04e7f921a39b611689249b4f007402393bb0915) (ReplayFast.packedGroup 6 0x3512851c26d08ee1cb408c86732145415e1c6831f07620e126a2caf501063114a554c018cee2bd25dfc3db169609b4ad1847720ae30045df8c0b0ce641543298a610c02180c33f81751a8a301a5edc39102ea51fa5dfcc0107b622e45df8bdb14bd2efe1c8817503562efc085943497b711dc136872d20ae19cc9d98bdb1f31351631c86e30b0d30061ed905718022dc41ed8c0120ae351460550579b2e415c2438413259e0de42c350578186410e18b8c6e9a8b415c08c817f1b2e2d2c136847720864b3c1bc85871a8a104c24380c1216712ecac5504397fa410c8fb9394a0af11dc136872d023207948218673258a1cdc3dd863b0326020c57950438e5a19cc57b873701061eec0c94d4588ee568c2c386e30dce104cace95a1090e131c31c4c01946605fc08c904317b71524299852d04da11dc9d38bdb0bee136c5c54bdb8ce6415a5dfc52d0b0e104cacf9455090d25be016802f12dd2d464578833094528ce2a28a27823250d2503c03f12550f6eacb83db13a316742d08a3487b70e3c9678a07071e565c4e895ad144e52a471e95a923420e641e5947907b62d423c0c52d21650f6e396878114762d4c5de867307b61cda3c0c72d0f022efc51b8a330ce61bdc9b38539145d1e063968b4f0ce61bdc3c09366977f1cb41c786730e6e43ac3fa83db05de2c5c15c8b4386364eda513ca071786565c503872d168628f451d86730dea4d9c2968a2f0a7a14e451395a514652d0e503838f13a254e45e28b4316991e063c08b4696871cb41c7847716864e3436f8383073219cc39b88af21d6205441982ef07b20af40ec80810bf6133c2504b438e5a2d0c339873710fa22641ed91df162d0f6e3fa8815071e07941ed83dd06320bbc9ac832896871cb418f86730e6e21f41ed889923c22efa503c38f2b2e2744ad68bdb1c7a56a48d08399079651e45038b43023229945108a1328d6433c18d889911461fb440a832907ae08a417782b89687288c5a18c00944751aca1a4a07871e2744acb95ad17b638f41e59479234256a4a54872d1a8a52945118a1b143e281c2a286030dee0c6c38e8899111a139c50b54a5871e2744acb95ad17b638f41e594791a8a0e64ad4872d0ce61cdc43e88150fea226453083d705de0ae4114832921960c6c2a28a0ea8f301fc8f88487004a031492c84e1057a4d3c2fd4d4593a251e263bc54528692f6e4e8959718ee35145ed8a5ea8ab12ec2fb4bdbab2e0e3cad68bdb271a3bfc36f817907060464a528c0a97b7300408c8bdb2869351663b838f2b2e2744a9c8d45143a1cb41c79455271a1b7c1c186730732298439b88151f3247dc1ec54558e5a296452d86f50ce6564c9b34b558f022d526a2c72d071e274403f8d451dfe05840bc81190ce61cdc7e487bb0102063415e945503b256baa52d4350a5a14cc2a485f70976136c270895d282d50d6a529434ab5f17ec25d92589a8b0e3c4e895391a8931de1c7959713a254e463b55ad815e030c1858487057a00748d35539862231bc15c82bd090e012401882388fdf0e7c3f743db8f7620540f2838f221e0e0c0b0839926ba0f6c04082ef057935164e895971a8a2fec5fe86730e5a51e4ac98f98a8f319cc396838f0e6e04643fa832f065608a418c82bf221e02040b08fc89a8b2744acb8c77871e35146058a5f16de151463b4d4593a2565c6a28a6116e219cc396838f03ca1cdc08c88150f7640e40c9816101020e1c15e839928f1351639685450ce63e6263bcc7705de4d646a2547985de0f6a9acc229057146b613b8275063e53bc1e29358a2e751e4a394fd78dee352a63bc1190a8a529463b4d4582325294ac44c7983ca4d9c38e889911421ed4433935d093617b263bc54503ca482a637c4bb22e5274e27b817b0b0d27461c78d4523420c44ad1959718ee274c5e18c0d14be27544e88c6f167a1c0463c92cf181531e608c8d4a98ef0e3c6a2827704da54e2638c533148531be1e9827704ea0a0403f83b129de4e3409294b718ee31c46378c6918f212d40e182c9235a131c0638fd6aa7319cc396831108ee22bc32988330cfe4db426784bb0942121c0409538a3430edc8d055ab8dca36f285dc4bb090d35161369597071e11dc6a295a9259e52a485d8d4d178542ee85d92c5178142ee39692c50ce6297485d8b3aab530f1cad3c7110eb14e5639693949a8b09b4acb84771a8a569a5ddc52d0a7a14e45c295a51775569e5e38bc317524b1439586ff0ce62f0439b90550fea1b4c31d8bc526ce0cac296853d0a72351c5dc95a589b617da6a2c38f259e3512ad0d5a1258a2f842978bfaa58b19cc96255a197f214bc5ef559d8e5a04649cac6732729556e2d5955b1ca54e9e296959f21b314cc2a485f709b62e32821d4a50e3a22643f693a72b39351613b82752b2e01fc23b8d452086436429685f90bee039425d84db12c63f5a86ccd4d0e5a436408c8a61148619cc7cb50d98e5a43645f1867329e7139ca254d459a9a35149e1d59f29e62ff26a6cc0b17c243ec52f4d4584da1cb4ad481191a8a2d5c5b28e530ce64f0a6a2c26d2b5204646a6816121b235146078399073e53bc59f50d98e5a5692821d0d92b41353639695a717fa2f8c3398d4d208612647e455a994a619cc9d955a78e5a0464ad2d4a50ce64d9a305c31f0c15568e20684c3090d56862c386eb29d5))) (q (ReplayFast.packedGroup 6 0xe6418c8382a28351345fe914117e151362ce91dea76719cc7da5303844a35366a68bfea58b045ca1a4d4d97e613a487385a517c925be6a6896f044a4c0c9625395806209fa981c1190b3e303439591c7091630040618031112209fc89c93e328e62cf2962c2251a9a46b65e691c69a9b08940bf838f091600bc8e380c3018212ec263936d07b625bc0be8415082630346a68c6f05de302c8d692b197de2dbc5f092b1167935364b7859f1a9913f613684fca087020c0c94eef97ca30245d0843308323bba791ceb71d8e18647604e4f82c20e1a5edc72d15ee2fc433a944c81170374045496f82fe08948e3848b01860304018802f02fa25bc13f8bcd071a0e2436f94aa92df0894245802f238e131c25d80c1018604642cf817f08ee0e3c9b683db04da25bc63782ef0ca618ec32092c5272a2f7c2988b9a8ca71cb43398c0f16e22fc432984e921ce1d0c875496f88ee167c0bf91c70976131c9b6848b005e0304061838f07b609b408c872d208650d49628549181218f45d044fd82c20c641c443db82fa4c0c1c3422587b61ce411284fd2b5231c404e8bc3146a51ac5e244fd844a2f0c1ed867d12de089451a84fd07b60894338847717b62f126a2d4b728e52f6e5e3872d0b4222a44388bcb276513f611283db0ce213f2511c8990222561a27ecbc70dea16846a2422587b61ce45ed8c71013a089452f8a23181508961ed8bdb013a1ce4638822514c238fc49d807f09f902767918e4f098e027227ed5a929521cf433884fd02ea06aca66810b2b3e53e2a66d5b11e464e2404e51a1927619f439e807f0eb638f426386a11b2e0312638c7091fba4a543aa8487297a104c2c3837d0dd908962cf817f0e5a0f6c5ed8e3f044a19f439e8671112244e463881192b5246825edc3db0cfa11dc4b78bdb14be19f4338859f181a2bd4041872b0232224c45788310f72210c250819317c2133c0ec8e532b5d140ea2f850297b70f6c33e896f17b6167433894ccab6b0c6c7e4c97b06512f6e5ed83db0cfa25bc71f82250e7a19c4638c0830232167439689d308ee224c4578fc90fba20c43dc81610942064c2c38eff03620364209826d169635a424392c5052a0a5c09484a51a86381a5edc3db0cfa25bcada872d0ce22be45018bdb0c762bda5edc59d18e21bd45ed55b588ee56d2adbc31f27c60ec4386836716960d72adac72d0cfa19c457c8af30b3a47da305c71300fe415c9f185831ad2088c3058032ab6716ac3a2496f92de3c8aad8c1790796161c3718758ab5f17ec5fd55ad86361c143b4522d870a1c741cc922d112d56163f688732b0a0caa8b5c39922d556960f48d3eab4316ac889559d863e1c4c1b05597902a47e2ac9d0b91ca550ae273942b28e515a62b4880e917f16ac45f55658a6615245c454a5a94a22baa66c97b046a52dca665539aaca433aa7cd4350b2e230c59a54cd865e1fd439b812518c952964218deca8ff517c6f65363a26a4d8a785c63b156d31c608c859f146653e4a1a47df83b20f721edc7df1e160f6c6388a34a8f31c243aa4c718fbe0f6c5e195a928d619cc39694a908ee2f045e285a118e151aea5486730e5a2f0458c85a122d31c148f643db8fbe3c2c1ed8a5f08ee56a478590d9a952436433994a90e5a2974530859d18e1436633984fd8e5a2974508859d0c061c1418d889101964d9c89c84fd06553c2e1c891f11c9d0f6e3ef8f0b2b520f6c8b481190b3e30040bf8af5167a020ca398bcd0fea121c39b802f003a024c0948c46944704642cf8a23286a14b486c516987b61f7cad4847722d25156339872d0b3e1cdc45787f5106604642cf91a10106128c20c9473167e190458551a1a8e62b2a8b4c6730e5a04642cf87370fea51cca1a853316493c2e1c691a098e3180c449870910ee1d5433f864e8fbf1f7c785916918e2167451a51698b4231c66388bc318e245a29dbc4cf0cfe1b0a8b4d169178e11dc339872d112621dc5e58bc5276718ec5e05169a3be2f1a6a2c72d23d931c63ef8f0b22d2297c3ef8f0b22d231c43968673112621dc23b8a6314c22f2c6a24c719e1631c29d3c31b065131c6396867318e23e62785c3911e1545a61ed91691a9a300423b8af501063034605872b115e20cc25184190c822e729acc4132999353638b817f1a9947de4498877179545a63ef83db22d1444626d9110a3cb0e349675169a3ca45a4396867301063f240b08eff0b0e0e342098bcd090d45a63968673112621dc23b8af915ee2f2c8b451e58ce6479408c872d0e6e22bc42188330f7611dc0418fc90942064c0b084cf03b2161c2fd84e52b3e14028f2caf923bf1cb4821c67320b12f6e9b3852d0a9217dc26d8ad8979b030c05890429797180c340864e977f020c25147df87b61f7c5df85a1146a25be4b78d6911722f6a5dfc59d0fbd2eee1c881750b0e1b7439f47df87b62efc3ef91df179a28e4600872b07224b3c5d58bcb0df22eec9b351dfa3ca477c51a51e58e5a22e403f8a350ce62d34727839102ea06a439b80c303b220541ec839922791f7e5df83db178609b43968add0ce6020c39b87df052e428e1168a969a8b18ec52e4bbf977e477c6a283db1696568c8518a5ea3bf05d4a5586dd0b0d428e136847729561b7436c86db0b0e05d433992c50ca6479452e4d45977e0f6c4b78d69117205fc09490a30232) (q (ReplayFast.packedGroup 6 0x1d6c1448af89cd7378c2438031004a00747194de3816242ca6a1c0830947128c0c884170216144a5dbc31f07860e0a5d9c67d2b0203ca52cc5a10b3229625a4c52d169251ca5bec0d71a8517761cf90cf2a82225c2ee90d511092c5e2cc8b169693042c9de4b178b42294a57fc10b0a5a143a3c0c59917fd1b5e277856d80a2013428943db8b4e214c45e8ead044b45d40b0939c81e703cc1128bc284770bd487542258dae03cc112823b238e122c263863b018600c425d877304fe0e3433992950e5a11dc5e38aff162e180c37e8bcb07b61e0443a839907060c642b64b178b262eca2b6c8830ada2ec257fc72d178e47dc5e047818d022f2c8ca9426847708948e380c30dae4a54060848b0826105444583d1098e445c31d801d006202c407984771636023c5e6823b0ce61e048888aff162e164c5a48bb32b2a2e945be86810866427a57fcb190d7a2bfc56e8e6b178e0e7c5a647818f022d3e2c98bb0962f164c5db47818ce61e043968b1711222bfc89c93a705062b7258dc6ef08552c5e339872d0f022d34875839f178d2bfe82a86031781222e377831f0e1a1bb236bc6d701e608948e3848b018612ec26380310ee609fc5e293e316321bec339872d0e3622649238bb08f032c7c58d8b15162e169c1ed47738cfa4db236bc0f31bc61e045a980f32b522bfc18d94a9169e180c39682250df62d2423b91c7098e164c3ad8399168e13ac44586d70ed2215c3b988970aea0cfc28d87188f03378c07982252b5252a48e384c7264a1d6c37983991e162f1425d85fb0bee2c640ec87809e171cb45e28eef0ce22c64a418baf176616648b44eef98de0bbc8b6871a9c7f19cc1ed4de3844a03cc3968bc7178a19cc5d8859320b1353618f838a97b70e7c80d496f8a72378a27ec4eb17590f6e5e59195299903ce079822512de0f6c0798225238e4c943798bef23c6302a1edc0f307b608944b743db844a0f6c24480f3238e122c061803117b609fc27e4c0589d22f562738bd489fb4c9437986e508ee301439e85f7071214b40b0859d0ce61cb427e4c05a64a1bcc60286730e5a56a42ce90d928aa21f444c917e980b0e448f84bdb81e608948e3932513cb1b64215496fa52a471a329c38d076e1d6c71e84c70d424e5424643db81e6089423b91c70916030c992929500621b9437983db0ce21cf433e827f071205842ce872d278613f6457887d10ae22649aa871d17e10f6e11280f3238e131c3ad8c6f264a0edc36c80b101864e3418b40f3844a445c245802f003a101c32989e5222218ec09380f307b62fbc5f08c05173a10642d9843321510f6e24591170c76101c08b8eee81e70894079865313ca1cb4245801d005e471c25d863b0bf6076433e80c3006209fc0608e3f0e7a19c423b896f09fa0f6c6fb859d115e1ee480694b720850f6e09383db035605842ce872d115e22a442b887126aa2f2c5f644fd88ee089407986710e7a19f471f91c7018612ec24580310ca6279431d896f04fe2bac27e8af293cb03cc11291c70976194c33889e50bee14b4a008bef181616447da49e58b3a089407986710e7a19f471f8653238e12ec4f2872d0bee14b4061848b006209fc00e802f018211dc45788571a9a37dca5b8fb517b535361ed8127035605849aa93b317e127968e384bb08ee25be39685f70a5a2fcc2c884e9115e210c42b850126aa042c08c81610356298a329c0f3044a19c423b859d0ca630343958bef256e2fea329c22501e6122c8e384c70ca618ec33e80c3006209fc20384bb0e7a19c423b8d4d0e5a167432090b109d213f45fc8b9b0832150ca244653844a03cc2ce867108ee45046068bef206a2fea2dbc2530c7103ce11285b70912194c4b780f3235a37dc52f40f3a25603ca2dbc2250ca603cc8e3848b0976101c3208c0d17de2fec5ce85a7290d16d608b850081e708944b786531e1650045f784e90b2208942448477289a29944f285fb1bee17dc0ec8b770a5a045c280883b108a213c40a87a70fea15d41ee83d902b6057c19585b30b6e16d41d0839f01e6034c8d8544d8dea478aa00cbf7182a1644a7b50c98fea432281ad2b528013c2e112865308ee2fbc6068c0b256a2fea329c65312de089423b94f91e1612248d6838d1bee471c2458673018600c431d827f201b298c52684fd14b93c2e23b91c70916030c25d84c7179a00c400e84070c7656dc11d827f04aa19041c68673206a42c427e8f0b15e62e6c5fc822d09a2169c80644fd89d21cb430186810dfa2f2c27e88751176220ca268746a06b2ffc5d08abd18122d0420c84d1048640d2a7cc65322571bbc9c650b197d22e448588bec8ca708948a0848912de194c8e3848b018631bc018827f0b3a0bbca7c95af225637dc530512b8ce61cb453083910bf61cfc0ec86df07060e648958b70ab5f19cc7da852d0bed53e62ce8a630bf607e4ad74653844a56e423b91c70916030c06084bb098e31bc01782ef0b3a4db41c791df17e219cc39688af29f2194aadcc59d228208948e384bb098e31bc9b682ef2b5f303c339872d10fa203444c8b730e3e0f7429681d90bf953e6136885707b64d540b09301070d446633a88ae89fb180c274872d10a221cc446935509fa4462a66c6810dfa1d12858c681083213448584e9586363a52a35c5b317b14c0e980913ca28308948a09302a89b) (ReplayFast.packedGroup 6 0x19f4605838f09de161c4e98df30de22fec5ae852d0a724ef4286804f080e121c05891030bb609dc15f82bd04320bbc5228b590de62eca5aeca5f17f62dbc0b081110b3621349b28f0b0f6d295e07984891be613bc2c3816108ee300443c8a57182a29945bb8afb14b21cac7314a5788ee03cc24484ef1be6161c0b08c0110f2295c2968539277a042c5228ad38b362bf4426819101062b4a57ec7b70f7644e439b86cf0655295e23b80f3091213bc6f9858702c2300443c8a57080e526c24380b10976080c57e8a6714421bd45e54afd980213bc2c381610b362bf45698b7901061cac5ae8e831d0a178c7244afd8b363ed49ba901b15f9295e600850d181a1cac52f86f50b362f2c5ae48799806295c578872b10f12f2e5e58a67140a1cac33b859926cd2f2e38e88990f6a166c63c901b0e562bf2426c59b2071153e29c854f1719182eac388ba891303cc305884d0ab217dc25d8489090e13bc203850c909b182c5e59117238e122c20984150c76222c2638641252a11dc4268e33179a38fc777484d97ca2e845ff853710993bbe5f6927717bd38ce5ca8bd917f242fc5f4484d8e5a2fcc5f28c0917422d045ff85a509d6180c18d884c979b169caba4bcb8c1603cc3788c7101e637cc30584ef0b0e55a43788487179a18ec3388bca9a87020c43d4bcb81e637cc277858708ee13bcab484870de22f3433e84ef02c21cb458b88930e6e20c443b87bb1a862f2c84f8a5c9a87298c6a18af8979b52ac9c68bcc8fdf0e7c3a446538222077c3f7460b81e61bc403f860b29a6194c57fc4890bf6471c24580c3018200c4017801d0826101c57f8e330a260e440ca873f0cfa09fc4b7913d26021b9499246538c16471c89595a9264a131c3ad83b70dca52a43298fc901e61bc423b905507221cfc338872d1152213c5f88eef17f9415624591c71f9200bc060847702fa4444887826d0ce64152888c4772221415682a8603180d44ae305865317e2303c5fe85a721ce13ac5f151118e5a298457b8bfd16e2301c59f867503ca180c43e889120aa203489c83dd05064e9a836c5a71cb93f265f8858f17f93bbe8628be29bc701ac0af4a1b92de1b9431c85b716960b9c1c3496f87120e14171827e8ca7182ca6980f312de471c24584bb098e00c4017801d08261dcc57f865314352bfe6fb8e329437122c01891c7018612ec263877304fe4f8c2038413003a534c50d95830a2614b4085867315fe1cb47d94c1da8222d0257fc7810dea45cc564cb350b1e2cc250dd1c70976131c3b9848b0062030c13f8415005e03041c6911702fa415c1c486e50b6e2c5c339872d1122226c8f0906d0e352866085914e92df182ca6980f315fe471c24580c3097600c400e8413080e444499286e512de17ec6f18513032a0e441c491f10cfa09fa4b7d5a9264a131c3ad83990de611dc4b783912b0647c429686710cfa1cb450c912b26cd2866289810b0e5a307438e95891f92226445187ed102a0cac1eb831b05062b242c78ac692df11dc7778a1b143225bc50b4eef8e5a3bbc3388b1723d94446305848b080e104c01891c70976030406180f30de201fc88885fb1bc6144c0ca83910e7e19f413f9302a223182c88880f2a25716642c98b5ea223122c20384130e5a43643398c1ca1b31664865c59317d12f5e37a86f917ad41b637b86f917cd3f2639a850d0a2614b4085871d2b0a2262740c399070d307644891390a1a144c296810b183a4d9a57fc60b15fd378e0608de2976707948eb4aff891600bc0bf8413003a00c4a698e3301e521e62d084a28c172bfc0798df314c22bfc07984ef0b0e05e45d986f1295640d460785a109de161c37894ab127619f4338816113a611dc57b808310f22f2c603860b167e21ee18d81111d02064243cc87b10f21eec4198d4295ff2ecc7e480f30de252ac49d867d0ce2274c6f9906d21961bd4277872d0de211dc4488893227221dc5e58a5d0c162bfc50850cb89de161c0bc86f1295640d46f98a62a0db2ecc7e480f320da1bc4a55893b0cfa19c4277858702c2274c396847711261cdc41887bb219643643058d431595436639686f1295619c4449887717961cdc3dd88310cfa427a865c89122721bd457fd47315fe4d9a84fcd4315e541b6277858702f21bc4a5590350cfa19c40b0872d08ee128c57c4fc981e613bc2c381790de252ac81a893b0cfa274c6f985a120da410c84f860b14c61bd4859852d14220c6c38e88990fda3f22859c4ef0a1a4ef4858c4072153013c212509f8ce237cc23b8a6314ba4fdc5e5506d81e637cc58b504389b637e281ac3b72341406e041935c9f674d9c4488f0b8d9641b25d9c0f309de161c0bc89d31be63c2c5d98e6b14b12ece0798df3176613bc4e9858702f23c2c3968af70cea2dc453081611cd62ff4731c0831cc53c2e07984ef0b0e05e44e98df31f663c2a806c22d155d3ece2778e6b162d3c2e0798df309de161c0bc89d31cd63c2c339872d29ce3ed49b38a630dee52a452e4f0b976611dc079872d09de161c0b08df30ce6274c0bc8e6b1e1640325aec891113614b47d990d316b9403656884a3915e020c3dc883309453c2e33980f30e5a2244457887d2272226c3dc8833101a13bc2c3816108ee3c2c6a18aee9e1713bc2c3816122aa07949ae903907320f74085850f1c7614b42638fb52196))))) (q (q (q (ReplayFast.packedGroup 6 0x1bfcad0536589de4d92ad7c5970b1e2ec2ab4c72f0e5a2fbaa8ad15b27ca0caa888c7ed0f41187e121861e9e9f45242668fdc940b28142944d3f898a173a420c39122221904acb9483108234fc57a8b3d173a2f0c2cc84d106363d3c3978bef02ea13bc6f98be10b16168c2e485371c76179c08595149e9f224489c93a71e1708b455c4d3f8c821664a41872d1e9e565c69f84d11e1534fe39695972b5e22bc42b956916c234fc29b8b56aad311f48628b569e9f565c56c8b0b0b323d3aa92c16123f951660ba945890831904a4188409e9f224489c8b63a74e2c061168a8c9083165c27d95972a4a21045808b9117de13443968b629083165cacb872f10823d3c26895689e9f3d3c58548418b2e2d144208b6e96c7165c7854b0196c62c04adcc11720cd56be2688b44ab5704dc57155a58e12502aa92c39102ea4d94a7c938b0b1625bc2e485cb064e121ca92912a9ee713ac7b955978ce63002acacb19026e2ea2a7cc01b005a53e2ac3c1a70352561602381269e9f0c6c7a74b898a9614d45c4409d82ea02742c451198e5a44629adc6f926b5560606084e2aaeb040c0a055698a8e5692ab2ca052189556e0f495970e6d547e26291c6aa3b006c0168126a9f3049c959536582ea0e449b254f78b460e647ee54e7a566534e02581aaa8bf13ac2d291309e9f045ca2f8f4ea9732d2ca4fc3470705521e923858aa7af0e249eb8384a22343840ba9110a8ff045ca3f53658dd613dc4b7801b26c9520e1e38c02a8ab02c42ea50e1876e438269fc87d10c605d41c88d3f0bce07642d181a91dfe22e42c44c158e561cb460a5451898a121a3efc71d28f6228c08588150fbe069a890c419224151360ba839110f2445c08588152566069c00d81d912de0f6437583990b1635a41c35449822e3d3aa13c54d25894f0e1c893c2a803168c3ac53b387224eca065c72f112244e49d38043063622bc42b80cb0c0e004a9fbc1e907b9004e39790e7110613740de860501de004a420c4e908fa150e2a1841909a213fc24f883110814fb637d91ec8027058c3d78012a7872ddc0b6817127854ace0d392b30355108e00d803108454f0e9f18b4b0e2239aa9d9cb7702da0f1cad494d5273b1a7c2e75395a6ce1b24a2453738b322dfa5fbc72d17ed1b2e88b87f50d960ca29b6c4e928a14d9609391f0a5cf0bd41eb4e498166392200fc07b003e475a7ecd1a107052ef65de8fd90aa6068c5d64bbd977a559497353038b5644fa5decba7177a14f45bf52e7973214c45ee52b7827e0d6a888c709076e41548a484cd0b9e02cc88852b1a38e13142639478a48f13142ea51f1872244ac1c281c9034d475e1c2838700fa46828e2c07b00fa0e1a8d6c0a901660814a2d51a1864a0c9c01951958b32453a8bfc391227a0e1c05788b9040a06a2870c387070a01f437290e0a2db166404a5169ab5641528a0c3b707e544ae0d381ab01ba08125fac72f0e5a2fd25b1c72f0e5a2d8a88bc8a326e51b2e36786cb26cd44460e88e48a1c30edc85fd13d070e42c61728756a13f030c2e7497d870625f43765055876e1d6281cc407090d40d68a8832a9f6711f443b4f738b4a439a785c5512b493bbe301868127da509a727c26d1c9d3ab60fa83f498f3139436a8c789d0705841c24e81aa3a1d1a735c3b1063e52e2731c22d0651392605f81d7227938fea71839f2a3938ce1cc8c0290ef163c43b48938df63dca43bc72d1152213c44988770b4e3ab4a4f81610da21b2432a911304da3a02714c10b28f5350e2d58539194131e6a8f851298e308a48e2457b82c215ea601c70d063e2b4e1c88ad297ef1cac3978bf6979722e40d54b79821607640d34b77863e0f1c1c24b5d863e0f1c1c14b59845a4e9a59cc80d07b92bfe0f28afb95fa064a578c52f2ab52b4e1c2838302da05c45a594b894cf16ac8bc4a6585120cba510c7ed10912816425885290f33ecc251c6c50d9e51ea20ac07f01e61bc425194d315fe128c24584150826471c26384bb091221e433e8773140a302c94a888b18de0bbc9588c0c940b128c8e38879071e19f42448bfb23e212242518bef0912303425191c7098e12ec24484770ee60e3c5b785a723c23d5444d839f07b60c7c59e49fb8e5e47b24e9d2bf0e3d21e6251848908ee30045fd859917de1cbc9738be0894703cc27784a310f215649e885f70a1a136c858487981e61bc425184ef0b0e05e46f9848910f252ac81a904314be42cc29686f1295619c46068c0b0e561bd42d0936690f303cc25184ef0b0e05e44e98df31cd5128e07984ef0b0e05846f984890de2128c638842b10f20e34adb92cf0ce2297c5328af1167216846a1487981e61bc4251842b18e237cc244847709de161c0b08c0110f229945338a0514421cac2cc887d101a27ec0f491f894cb166c606872b115e1ee452bc1110b3620ce0f0818c8bb7044442644a381e612242ed84ef0b0e05e437894ab206a19f433881611be611dc43c8833182a299457d8a590e56128a419cdf31066297a522ce29277920ce277858702f21bc4a5590350ce2058423b859b148a14b49de850d0216105c606872b115e1ee4419818d0bca127a522c6f1295619c47da8c0c8bb703cc6f984890de2176c2158c0b17f6297c60084ef0b0e0584569810b277a38ec29684c7264a1d6c37990e116dd176e24480f314ae) (q (ReplayFast.packedGroup 6 0x54c41cd8b2485f338cc33982f887370c6c42a941085f3166408d872d10fa2264a9890e91649046e04e8af70cea0e4408d8c0f05f21bacadd8fb317e10be604e811b181e2bdc33a86c70e5a0e443ae8bf11f92169c2bb8be28237027457b86750e5a0e4408d90e102c205d45f88fc90735046e04e8be3182a027457b86750e5a3a0c7e486e51152213c5f889dd23fa046c0b082f8982b02743968af70cea3a0c7e48bf107221cb433a88a9109e046c60a8be29d071b1c27781750eba4e2c2c583191d05490e18f83190dd605d49c5858b098a38ec085947b0df21bec594519581de484a50cd13507f121562968a190a1d193e29c85dc8af3193c42a8578940b0e441db90e1140a4152420c39102ea2102741c5c91c76042c8ca457789d622bcabe885707323a0c2bb51d9908e435427585b30a52454c0969566a2ff16cc112511980a24b5a871d1d90a5142fe2758a1a982b3a0c8fe4a1b844a1c724ebc4e9044b226444b885121aa08942bb48b78dea22da449c5ab1ea9220ea4b889681e70e440ba93d71c9203ca43bc5a3291121c60f481371e111f7e0358d8e8ebb05d41c883850de213bc6f995bb0ea250f23a5c67129551b2629c935a8d8f043c04e8391182a303c5fe8af7178a302c2cb86750d8e1bac18c86e9064a0c7c59f870110fa22ec3648bf109d221dc924874a8d932cfc3808c0b072205d49c5858b0b4653343a28c070cfe568c50d46c7813a043c60a8c0f17fa2f146058af70cea165c1c8887d11761b1c5f888770e961924a1d8be28d8f0e440ba838507321d245f14651969605b473546078dd656ea2d4c7db1019043e08785a917722bbc5fd86750e5a2f642ce937a8b53043c1c885a921c205840ba95690c0e1b1cacb86508d8f4f0c2d446518a8a1944598935b16491946ad794108c0f0e442d490e102ea56bcab4816117862b745d88675115e215c3ae45a9821e16a42cb860715ea1cb4571959726f5181e08785a90a8a165c1c886070fbe55a432886c71c662cf2363c5450b2e565ca084651aad215142cb867510e20f1c3888b7716ba0584136937b26ce1b1c364865117a121c62cb86750a8a5044365822d15011f7e1c8817516ee21c45f08b3d0df2433c18d88990fbe1fb49d3828b289921c6396867528223e5c59246078b2e2dbc396867526f62d5a2d4c59915ba2f0c33a872d0722446442b85a91762181c58c8b7702c21d768fe8ba88c0f2f0c3968add0cea224489c90a3274d16a61c8817516ee2ea44498b18821f02741c88bfd15ee2f1460585970e5a19d408790e102c205d45f8839ba1c647f45f1410f813a2bdc60586750e5a2ff42cb8391115e215c0878bf107362ddca928be287372bdc6058597021e2fc4274811b0e5a19d459f831b29261ff460342f9872242fa08dcb710cea1cb43ae410f8e5a165c33a887d101a22bc433884311222dc44ed89d7072205d45bb8be3167e14bc2738e531106042c08d810f0c0a181c0d3876503b20f642f483dd07360e742d482f910391d761cc90eb05ea2aea328d1191152215c43885770ca2168c33f875ca2a3036c165918c9d2b1bec74a4f1d8cfe1942719c39116ee05d49d94a058eae05b49ce40cb8e0e032a1d3c3d923e6434a065c13701950c9e35091351d5a0312065ca050aed02761938bfb15de1cb433a809d2b6e2cd418d83a717d2164c0654841a1c256ea065c8912272398c557409d864e2fec57786750e5a2d9404e948326ca2fa42c98aaf05ea38cc875409d864e2bbc5fd8675138226f40bf8b35013a2fa45ec872d0b260c6c8a784eb0e0e032a04ec327166a02745dc89c302ea4d942778df317b2162c2e485cb0e0e45fc71d831b0732042c09b944e813b0c9c5778bfb013a3c745f4409d864e2fec3968aef0cea167445488470dde0e449b2873f013a168c5ec84e70e0e21048974f1d8cea1cb42c88891227240349d34a218656288429443a7872205d41d34de5814e216c2dd4c038b262aa25fbcfdd1e9e173a420c64117111a0e03f9242874f43849f443a586365422193cc032b6e2104a7c8bf72b862f341938bef17c22cf42c784eb180256fa193c391180656dca7c88412b862f342e68bf70dde19cca558327074a163c5648bd115d604dc11a8aab045a3c721d2d151179a21f444891132b8e02543fc88bb22722f445758b31299a1d1418d83a5074e14ec09b868329120ca41a081e7045a3792ae3c3911f65570e5fb8be517e6303457c8b4109d616942c786752b7f21f4424913091070c6c3838882a9f321049f4c39102ea56ec37584ef29f225ba9edd3db22a50c9e9f78141005a0c9c4b74f73a7d21942601d5bf0b32565c4208bf70722571c6018f73179a0e4443e8fb311762f8472e95c30e913dce6068f7317c9300e5f98bd1179a1bfc8898399073e300c59855c796de2dcc7d98b60a877163c454884f10fa22ec37f874923fa15bc1cc816106320e12a16c58f0a7650ec862474b8b4e21f43a588bb27d14db62a381171c9f22448a7883f28591d2e2d3858f10fa22a445d884f10e21d2c9b686510732393aae2c1491e5d570e1cc8c031679454637f870116492b862d38ae0a27b45449d3512b8722069c89580bf039244f2ae0c31b2a2956fe4209365a6ca56eaa1ed43d12dd03ce0798588ab7b14bc5c555bb82ea0e449c5858b1c92491aad0cbc71752) (ReplayFast.packedGroup 6 0x2d637186e50211007e1c8807b00fa02cc05a9301003d50f60a981471aa950ee1ca81f903594f0e2d185f8a6e716749b950bfa34242fa809cffd2786404aa08c5992a6142fe85f8032a23702bc88d4c13835a06a407c940495c3304c57053e98d2e19a29e0d3c107b14f66a9b8d7b2a7634f29eac3910e7d4ce63488668a4731d0c7f550458cee2242820c07b00fa0e222a1d3b10d85127e26885970a86127c36692389fa34104a488fd0a02301fc99c4fdb8ba62644737c1d70709396e72d90451cde0a1c7f44e5b9cb60a0c1448e669cb7396c1428fda9d0b4044742828920e14f0e3a19010a7730e449dc4b4782e62d1a9d8c0c327614ece0569580a33b02fc8ce53b181620c5a9b2c0af01863bba9adc6b70cd14d36016934ca673101c01952fda5fa3acc6a4814d1d2d201e3458809100d4cce18882c0a5fb4b5c6af81531e1d4b5e0a381491b094ad61b7953ca4931ad42ff52438c9609c2916c413090947661b0933306b946566e6906104c240aa89ec2cf232944be1738254a2571b0c881c2eb0d5d05ae0b581a7038e042286bc7012761432e83b90950e86425a5dac4f702e62ed45ead4510b152ed62c28587090e05cc88140f381e62f545da416f82de161a85fc11d02e247c2858c03f180223ea857c6f528ae4e4a305c60b0e8d41b638983210dd91f7e11687de980330046c795011f8d099611682649f930d847d9c1030dd93d1637a93930732435a190c3211e893dce02592a89d0702bc05886ae98033a0c6004f45864600ca271c4bf09c53ce601f88fa9e170ba412a4bafa6722eba777c4e30d853a0e131825d1b4111862688460939b27344dd85a5134d39264c5852f134d270e50289c29c674334019811d0a1d2ebe5d385b3175d30762a38fe0982b16ac2d38a9e98034064a808db697cf013c0934bcb8ff622f25c3c70d16f12bc608b8af096f30c8c1ae4b5ba27a538a5a9c20f1ed92d1e27b8586967b0dcc95b4ae18dee2f9a56dd0af2ae52b561d992fc9387270c5a94a058a9a2812569c015004a018c2148474943713d42434a058a822d1a45fc8bf0a9614d45c749c38a6a2d6a4dec9bd0a9214cc56b49bd95b614f456a48bf975a14fc5c3488d826e3ce2244d51f091121de2c9889090ab05d42c5484f80260e44277817512de00c46f993d50b15212605780ad07a121062fb85ff0b8a07c23d4c4d909c2505a3b8c6ff23b119362d9864c8ebb04dc79e46c7878e1ff2327c3c729a91936275912e8c931ea4a0146478b864e2a303c4d90bfd17761c8816d1c91032e2c884e70e0e04dc065852902c221240d3883d291d15de27580ca89fb164c2ce8bb487370e441e5816d07090be61e486a10ead08be2e2875a82374e243aa40f389d213f204ec3c921620e0a009c0f3137e004c04e852d0236164c5f484ef02ea1d749de858b064a047cac1409d81e6004c2c98be9045e1bac04e80f317fa0c7c59a86fb063251ec08589c302ea2104895422f81e6004c08d875d2195046e0798013021f16745dc4013821e14b40798bfb0e5a2bbc33a809d17fa004c3758319229e042cacf850f1771004e0798bfb0e5a2bbc33a839102361d745f4801317fe2f642d98576844b15045ec401381e6046c3ae8be917f62bbc04e8bfd00264ecc59a40138e5a19d439b87f51152213c44889c1137a05fc37d831b0736453c19484e5045608bc009411b821e03cc04e8bfd2b3e2ee2087c0f317f61cb45778675013a2ff47cb8bd881e702740798c0b044a043c2c7859717de046c5e142258a722f82087c0f317c202740798c0b0df2043c08d956918024d9a08dc09d01e6302c921875c821f02740798c0b021e303437a8bc307222f8427385ab02360c7c1128a1b17dd089608d831f01e62f0c5f084e7021e303404e8c0b072205d41c28399117e2de43b8411b813a03cc6058af5167a3c2ca9c40f38b3203cc1128673063e1b9418c86eb0236210450285530e5a177417c86070dea2f3438e84eb0e5a226444b885110e6223486a90c50c9a19247b942258b320892303d411164917763968aeb0cea504459842f98e5a2be433a8c1c81e7046c17c80f30c0e0c7c2ee86730d8d177639688552b5e177433a8add15962be45718aeb09ce4ad43238e948bbb21f460a88bb0a8a2c645e38b4d20da2ec2079c2f902360e4407982250e6a163c2ee875d17e62f4437a85390e3a226444b887321aa3bbc3a48bed07321c4c56945dd8b2e0e4442a95af178e2ea40ba86f52459089617c811b072208943ae85dd0cea2be45718aeb15c21bd429c90be8bbb08943ae82f902361cb41c8953117a23ecc5f2422585f2046c396839110aa08942ee867515ba2be45718aeb09ce1bd45708a1a8bbb4d9c7da94f4844b046c42a82f9072205d41c28399044a19d456e8af915c64f645bc88be844b0e440ba838507320be4add84e50712046c42a872d115e568442185010216069c5e581d910ee3d12079c2f9023603cc3ae82251592163c5b08bf30c9e2f42112c0f30eba0be408d872d0722177433a8acb15f22b8c57585ab0a7213ac11290ce8bbb21f4a9888bb17a22f945ab906d164903ce17c811b10aa03cc2cb8bc7169a177458c40f38236215417c872d072203cc60a867515ba2b2c57c8ae315d6139c86785ab04493056a088fb516812156acf95028d8f0c7c37585990e5a))) (q (ReplayFast.packedGroup 6 0x237a122c6f3137e1c74451881507b21b8c2d188990f6a161c0b08585017a009424385eb0bb609122f5c6e30b464e2a122c3990b464a3c47685ab11bd07ae45188151142219c0f585eb01b60f720f3c94d073e24ca0eec0ed03ba1d0405580b9040a1c5c05e805f0baa09141b681e6848b077405c80ed0e2e018401088b707322cf20eec71701da0774122836d25c2077412286f3021645cc49942458e22269a0eec0ed015602e410289bf0de602f4031806100be0774389871113c625642ea88d103d200fc7888f9d1f7e361c9058131086a052413080d30ebe274a0eec1dd01da02ac05c82050e2e26fc05e836d048a25642ea871583d23eba122c0ed015602e4102871706da1b94010801512c2048412287510d9305d432cc3910709147e25b820b1671077607680ab017208144df87170de602f42e781dd0e220db4122c05f03cf3cfca978dce83bb25644dd871d03d2163c89240ed937e03b412286590a3e07744d389bb09d6434c364889702c2211c89890571291077649f851f017a02e432c85d5048a26fc076871707a61bcc02a88e3119a2634987858f0ace1c7445b8ca111420b5c43385e90bce07740f384ad014e1e5440188230e2a0cc41d4471588961c54309843b06de5482471c71707a61bcc86988b71942225c16b884711c61c4c49b864d242524de02f8f25126d238e86988a110ce45e445b8ca105ae1c5c1e986f30db21c5419892131366238c340839522b226d2909d0d31142219c8bc8897108e13ac36485290262484a987c06300c240fc85e9377133a1c4c4998f45116d24fe48180ec8a3f26fc0768553017a02e432c85d5048a26fc07686e3127e269c86988a110ce45e428f4f4580c2017c81f83371eb53c961b7948c9e03198c243493f817a02e432c85d50dc6161412280ed0db21b940128f45071a0e0c243865d295523c67ad8dfb02923c0232cc24501da26fc48186590e9a1bcc388871d1142219c2cc85e7099e24fca9c87732966248c47849458ce2166443e872d0cf22512481c553137d196636c80b9004245a41c683b71c7a1d6ca96817d2956196447cc42b00250eae35b83f4848b26fc076824511f20eaa480c11928e523e62a987110b461bcc47c89011e4a04dc46a890318413c9649988df133f0c6c61049018dca02e4010817d1b7923e638885a3072a23e448089330b4a24da480c5a30de61c7444c839511f221cc36c8137131a0edc71e94ab0eb609b432c867f21be267a47cc6d90dc623e42c243ab875627342d180ed0de61b8c9c589009843154ca7c490191be26fc05c80ab00c2008400a8901024207fc2a9811103c234d4ac4825f1d4d0eae07689bf0a7216ac4e685a30db21b8c9c588ed0b3604443a58878848b168c4df80ed0dc609144e683ab0b56200629c812f11421e9440081110a3d20060ad81e10a3f4e2c47643ab848a27342d186e3271626fc05c80ab00be008400a958111bd091607686f30e1e1c4412289330636550c9878340848b1c3c2d189bf0b4a0914a9689b2848b26fc2d680ed0a721d041e986f300be147c38e889711421fdc42388670a5610cc792831b06823aac30b8243048a3a543998c2128f60eac01c88010ef201b40a980d50bd93c96388893e92071c4436c86e30d9e0e349c588d50b3654c4338873e8a3f26fc2d285a30a3e54b4031805f00c23c9438889370486240aa96c6d90dc656da293c4e70a4d4dde30c8ca0910722dc19b8883025d1d1602f83371e7d03b69bb893b0e8a1c444a389a101da261402f8021002a049c2b18137022e3a5a724c9bf2afa02f405c85d5134203b44c28021002a049c2b181171e011d164df93771276279cabe80bd017217544c28597134203b4031806100be392481f8f5b217a1d1445d883d1bd91d1637991530e8a0cdc30c89470e262782724d3770ac624ee37189bf004200543b587092a7e392439289cd024e2584a96858512764b3a4e6c9bf139a16ac2d3898ca2f700fcad04e498e121c34ab3870b00c2008400a8e4912e2550c0938547022e3b4a724c06100be16acad78e4913c6245e8bd8916a6ef26fc031806100be00fc4ec876b0e121c34385953f2ace56842ad95bb0b5656bc4f1891704864ddc79355bb8db21b8c4d385a7131a56de2c2893b295556be03180610b56148c28d89e3122e090c81d55a192ba16ac4b6559f84723c62ac0c12103fe07840888e86aafb279c2d589a0aacf24cc2d58948a2470dbc4b04bcba9c62f2c891555f80c2017c37486e106c14cf66d086191b8d1d7e01d875f267954ee2388512a6ef14647925371871e4dc24e3c67b26ed03b607689850a5e271aa9bc6371e150ebe0dd83aea67319e499c4401871e10022b7c72f0add4d0e0da9342a37b097caaf51b78c3250c48de824c967318648db804094cb2994146c731051a50fc59c4a6590fa2244406913914ca0f72187c30f061203123b7c8770df21dba091c04f223e048aa92c3b707ea0c3c870551f8aca33ba356c70f0d5a1d5a890c59d224154262e385faaa0703948e955018eae0b9404e8387020a05f29c0d3810e3553e6088947aa70b1a7c9c254f58b8a4c92a4bc3f129270b7ca10549187820efc062548f83f60fd2a44c5c30bf545061c69140a90707942cd85e8a8af3b9c6e681491e79513e9f183b105360fd2899c0892265513603d807f0b15) (q (ReplayFast.packedGroup 6 0xe643f6884710ce1d642d1913118f2142c8b281d92245081e12f875e83d700fc0ee89bf017202ac030805f040e168c3b585e1040a17ac29685630e2a231c1b68929128e2584a7f81e921a61be4085850b1e1235ec7ca81eb241656247d381310a411c5675881dc8bd714ec758836d125207a47d645e1840e168c3b581dd137e3ac44a3853b21a62264450883d10ce3d448bc892f11aa1bc42f0420783ba03b482a81dd137e081c0f48eb11251081e10380ab017208140ee85eb0e2a148c8fa94fe8e2b081c05580b9040a07742f5805f23ea3c222f5c0ed20aa26fc29d85a5017202ac02f8021002a081497e8121024e176c0f48df3129d176e031805f1e1e148c7de420783ba03b44df80b90156017c29d85db040e552c7ad814d1f8608141f287588bb71dac0ee85631dea1bc44df853b025e2264450886722f23ac446a85db0bc30e544a2873e8bb71dac4df80b901560db449482050e29148613183fd0ebd077607681dd0bc2265c29087170172018401083731cd60dba290c52d137e04bc44b90d50e2e02f405c85d500be14843a28563026e3cfc4e684ef100114862968521137e02f405c85d500c200842ed8e6b1291176e097889721aa00fc031806100be16ac3a4908b205a0e649bb835b128618f44954521937e04bc44b86f9017a02e42ea806300c2017c02a85db0bd6559c4638949125233cc65088b71e7e422c81681eb05ae12dc1d1852126ee084494645eb8df217aa3a2c0610b561d143a447718c12271a2f0c1dd137e17844d0876b0ee245ec405c021002a156c09347718bc226843b581dd137e1dc408b880b12e11dc62f089a103ba03b40308883007e25743b88ecb0f9318fcaa147718bc2077439389a08bc31dc40ee89bf00be178409b803f0f921dac2d595a10ab6262c08b87271d1d1f262f08137017a02e42ea89bf00be55f43e48f3e8bc31dc40ee80bd0172175407689bf00c2017c464957d1c92159c4a388cd11a2178446f8d611e523cfc1f7891504c23cc246fc8d100c2017c0a48dcf07ca0d94375953a8bc32344030805f0bc20f94a8348d180be54ac4688eb5029a3a62468c14902a63c42466c9bf017202ac02f820512ae54ac0f48eb502923c42464c9bf0ed6559c441c8830e4e4b82441c3670bb51dc60ee89bf0042005409387712afa202e2ad917a8ee307740108015024e0484085852d017a02e42ea80ed137e1dac4f385e10f92251c05c806100be00846f98e6b063e26dc4ab83650ee20e6440547c986620dba392c6ff1ebe1d222f0c05f0bc252344a345e193ce018402f835b06c20e6418c90350e91176e030805f1191077607689bf00be07742ed85e10e4a14eca2b47258e5226822f0c05f0aa6515a2edc1dd017a02e42ea89bf00c6017c2f088830e4a1f242f088832726226441e89bf03ba02f405c85d50156017c46689cd277a25c42cb92fd022e07fc280817f09ca176a466c05f11e1220e48187c9937e1f2429d88828f9317840ee80bd017217543e4888393421f5601f95448f9326fc031805f0e4b16acaa58f5b029243d22f0c1dd134e26fc05c80ab00be14ec97e81d9040a17844f3812f1132228441e88671ea2262c9de89cd277e26ea2f0c03f12da269c4df876b06ce559c31f88d083bb008400a81dd134e54cc01f896d2aa204842f0864113cd17864d380bd017217544df805f025e22846f98867139a26ecaa58f5b0b1e05342f444318a3614642f08f0c848b05d4375838483bb008400a81dd024d079e2cb8c7683bb02f405c85d501da26fc0ee89cd0ed6079c4d08245126610c439247458e8a40b2392c10b22ea186c45d4431848a24cc2a98f44848b018402f82450732541a122c553116d079e0ee89cd017a02e42ea81e7017a02e42ea954b0ed626fc055806100be081c29d903f1eb605347e1820507de1f54838420780c6017c79f90950a3a422a0f3c021002a4b240108015024226fc29c805f1eb6552c0a686ff137e14e4030903f00be3d6c03190bd0a42220c05c80ab1f8608140ca83d31efe06e407881e702ca1ec445b880505a60ea20f3c5390dfe163c8b741dd817a02e42ea84ef004200549c5812081db26fc07681dd0a5a081c38b876b0e121c3412289cd2ace10c49de810b0a76269c0f395c0886324ec103c1dd12060774aa889a083bb03b40ee8245040e1dac39287c90e2210c2438c6e50dc605d49c5839126c110c64a389bf017202ac02f84308f9303b40ee8207017a02e42ea876b048a26fc055820503d20dcc7d7472583ba081c3b589a0840f03b40ee8245137e02ec05c820713421c2438683d12ace269c1cf803f2b421c9439190768e4b03b405c80ab004200542ad8725024e2552218c20506da21c2103c8cd03ba26fcabe871101da1c3c4f086e306d6251c4df85a5136e168c03187c9271610c41038fa88f93018402f85230f923c82466c0ed03ba233412248d18b56278c030805f2b5e245a466c70d137e16ac3848949017202ac02f820503d204dc78487251e1d09164df89570ed61c244ac85ab129907760768245129a03b412281dd137e1c5c37985ab12b21c44494836d0bd70c6c71492e0848b077412285eb0de626fc38e88a3102a1c5c07680b90156018402f81e922b608141ee836d1af63e54784826111e917ae38889cc848b09140f489be848b09140ee45dba716) (ReplayFast.packedGroup 6 0x54b418886ef06e654eca978cef0d8233b406a805701d6008401386d90e760c4c185814902a6320464e80ff24fe071c64a84a529b607f42f8817f023606ac14f8ccd26023dbc6715543838e4722a9fc6ef173d3dd63778f74aa771bbc1b98c6aaa5f54b418886ef06e6055c63550f5a2e643d2a96c31129f545ce377952d22e614cc5fe552d8dde1bc42978539178954ae2658448aa471bbc1b58c2eaa43510ca2082beaa33108467f54fb8dde0dcc6174f6b806200747b554b5a1c615946804c5588423152871c04b21c552ce3788420a92f1bc409281fd06e632740a98c6aa7ff0b449ff400f801e10da9cbd10f039e0e0a51bc117146d2a263748661190d15d627493970ae927ae54481e903c227aa544ca8903be27d29e6c25506c92bee33b8296932b04649e6497f81062bea4bac9750a6615144ca497592ea14e44bf5493810604640c9548d89ce14cc2804f9d80fe01f403d838b0dd6162a61cc1191f39060e61c8182a3b7155c8ed548b822221e2a26d4531dbe004c37492eca5ff01e403e92fea87b155c2874e499c923972820c287050a3aea76fc38d2081391e0a48ede9c730e7c71c4e2983be04447524daf9c8e38a2691c07900fa34766d7943d1a3a0a0c691543d850a0a1c6c6540180fa01ec1e38d4ca5db01fc03e92eca7d300ac00b8424a77f0e7c6e1537780fa01ec9b0c38d070d499645392651e9536be6908d8b051236ba133c26706594afe95f91e0a6731cb433985a110f94c3e1c7829f05ba0e240e780c4a5ab09e41c78401057e4b3606f91a6a593510c19d8668a54f166c43e528d8dde1bc42b2527d88aa341a931c6df0e764102918c58121e5484e06a80d319b9092e105825f049545c637d9171274d40368068aeea2f745ec3788adca2f71bc485151738de22ee287ad17b0a9a154c0ab81550dde1bc4617837321ea45cc5d351e982ea415a8bdc6ef0de2045c5e2517980a249f411c517383f230928b4c773002545960fc85f8a26309e49f150f58de243d42a68a2f822228ba891c45d08be33fa81cc2171191340e015903899fb1b6c39c93e898231ce436d86690dde333c65f8cfd19f2340c3258619182143d637786f1175a046452350e38de24a9a86fc117147541c61cf88c6a0731bc400b8428816f1b7405b944d0b9d40d638983648af315e423e90df0da252d22bcc67308fa164c2bc470584f209f411b461f8e0a187a132d1e904c93f260e581c522d13f0e1db8f4f1fba45241c68fc292fb0e046d3897c9f87525c8a04fbf81120b027cec59f229d3dfe37883970e7d104e209857d09193d7e1ae836103a63f2409f4f5d876e0fc27adcd9908ae40127a2c01b25a93cc626694929e53133426293449cdf07447374f25806e1e3a18ec31d065507b62f181ec9e2300c4014802300360e447ec4f0d8de21cfa75ac5a72ae53abe37f90e322a53aae027850c9d43013c0904d618c124ce263bcea118ee3582753c0f901fa161a751c69126893a860c38d609a5312dc6944e9b819201b274cc1b501b21e52746c4bd088d3926460949c9c8717dc07285f89c6f167c43e4e299c52384a0c1ce191d46060c7594e299d5e060c7504d879d36060c7534d619c86060471b4c77830a3d725b5c22d159525a632589689673522c0624a55aa4605640a68f3c944b28940ac814d1e5d289652a8d54886328940ac843094ab053c6e04a259b36053c6a84a1f84b209541a6917c942f03c40b249e7872a06a24f1c4c529ad278610e926e8fcb15ac0be42fd8fca0bf24e6c425005e04824dfc6f1295526ee25d9038936f00bc00c8424936b07540a145218a4250f469d49b380ea0b14141918e931b29540f48a1e92ef283c4fa824314a9256610e82e104a5255e4058259020602fc0a2495584b202fc0a1494f89861034224494d801600448c3494b83d2078450b4947928e2dac0f08a24928f07a40ef8a5a928b101ca28494389721a3a49fc05900b60d0249dc67d24c524de2e1858692530ba412c4917822e5462481c1190b3e50d247ac0d329f601b2479c5a5277d23c6262848491db433428645b98b72029a471cc6f0d2a199a46fc3bb07ed235633f877291a31684a1248cd872648c2464c0512021231e3808f5f1109220e0cc817c8f1f015c3c7480ba2fa095a3eac07d00f20adc479476b8c624b1a3afc07d05c203123a2c4af07fe10da1f0c3e10e7d176e0e092cc8a43054c0a68e8c83d71a4c33440ed81da07740f585211342176c758836e8bb726fc2a9803f12ba02f405c805f0bb6042c08b945725c225c4238851309de1d122edceb1118624ca290c1eb0fa910c60a68f1a83d7077407689bf00c6017c0f585210ebe1dac87885a30eb21d54405843110161dac4df85db0bc604dc02f86b51eb1202e05c80ab2add1d7e4df853b0ebe04dc0f54801a0560cdc83b475f8a4207ac198805f06de3cf2290c1eb03ba148409b80ed0ed6168c3ac8399137e1694383803f06360cfc3fc87fb0fda20f44078f510ebe41548ad894a8ebf202c2ad897728e603b43b585a3017202ac46d9055040a546a3a4d45d1ca51d162e790548e2b19f488545eb873250022f0c0d300d914860f58137066214842f0806100be0dbc48a8d5704be3c822f0c1370662017c00a802306de567a290c1eb063607742b181370a5a0cc407689bf21a63aac44c88971142)))) (q (q (ReplayFast.packedGroup 6 0x2024346861304b2510c19883af1c1158063608e16abff002c704843d0c26510aafec95900ea3822afdc33104a557e606a878eabef053470144138afa50342094359a52657340744353867612a416d80d508aa0d4cafb80350076381410a823886a7017462287770ef2206421c86132886095412c8e09043e0d4c1ac86ed1c1e573c0e181bb1c3638047888da6abef115406a84a900ba0b6cab38e7f1c0201ccaf986130c5610e470e91bf2bea0d4c70782d703762072afac253005a0502af9c2db28820964ae38e04abe3038c93f55ef858e57a2af6c4a92bd71ad470b55e98d6e382aa1cc61327f2385c1708e0905b6382c1748e1d00b20b0ca1c885d0d1a54d606180bf0e821d0c70d85d50be617bc701814f1c314fe61708e0900ea0b6c70582e91c3a016416180c3017e036c25687950f1a20243d586890d1a192c3a087431c2a386c2eb856b0b0238049fc8168801b06fc02c8337000e20748d887c7001a093a003c007001254d2af3c2e72a5e381aaf2c2c305b60b747038e0f041e0cdca68c24f0f365342536c2b70506098c53655e39bfe0d4c7074301858a0a0c1804fb382023ecaaf0c0e32bbf380c0a68d14abbb38544a78e12abb70534ac255d98a465612877c4ab21dd575e2348e16abab075c3a986630b16175aae9c45508ae385c2f78e18aba306d41648868ab9f01d4167881ca4bf0b1c1668e0b24be3822ae6c4c10ea617bc2ea55cba81212a4ae4c4a7095a384c70a8e1d0c52253aae3c25f1c1a0d2c70353f3a4f24fcaae1c1bf1c1a0d2c6ff55c181fe04faadfc6b71c3956ee6ff95b79cfe38024f0c2c3058a0b1c1658e091c0e278470e5403838206f4a018dfeab5f382c13180db0596510c18082831c1116b62d684d2ab43502468a954b04c600ecab3559f87c63832ac2c1451bfd56061bf8e08aaff072448e557d87de3832ab9c3fd1c21559e06a806caaa3036c269554b88aa34529ffc2e5098e198c2438031085609fa43fd52f1c0e085406d8827106a21fc8df885d096e017422a84d30b5a184ca2194371c120b9ca1c8e0f037e37fc12b8b51869638322d6c455096e223c922843b16a238542d694971c351f6632582c500ea4fc414187d9235e20243f1878d27fe0e8c18154c385a2530aaa2c3471c19462603a9188aa7f3824a9dc37f1c0154de1308d14aa5f3454a96c0db05aa0984a8fc4551a515466322868886f70b1c02d918723ba4634104820f10ba0a04704868906ea0dfc322837b12dd53160e181bb1c3616047005199800200248cc54978952531443f91bf08720fec00883fd292e3842a62c1af0596036c25486890d1a19143a094c5087246fc41b84d30bb251444c8802f1c0206ec0dc8e0f1bfe0d4c0a254c587f65142a4bc2cb0952278ca2885810afa19147008f71037606e47028e0f1bfe525c703861904ba5312a4bc35324492d461ff8e1507fa3844002800b07f60b2c06d84a900ba1e548ee88391012488c2698b510d121a2c30986191c0e525c70d89e30afa3dc470293f128863822a4bc0db05961d0c70782e71a2a50dc3c782631c092d462cc83ff07fa311c3398b50a8074fbc7005225835e050a856c61907fa12dc21e4627a9a24894a0146218c4e18827d6c46516d11e4606293850f224c926f0cfad1bc211548564fad889a11446fa4f9f8bc63e7a74ec54d0aa62ee263bcc771d393c267d68d7b02a23c229cbd0cf16813a1e0a8815702b23a1a9adccb5195e12646254e25871e4e5a710ce21050e0a0c7124e219c420a1478b527d985a0f546194f6b8222045c5004efdaafe3712779d4151de532563c18efd092a385a3c1c4990c6f123c70a41878622061ca7d43138932339214fc4cb2a6e18dc0188448830f1bbc1888373030e0a7c378831106261e0ca9d9219192933362b18cee8f7f49f46864783833a53a2189c187053e1bc41889585193a054ca9d42af8dde1bc42b14187999a03543df867d0e760abc01d86ef0de20c4c188828106e654b40c380850f0646fc3bc806d04be32f435b95210c6233d4309863d19ce12b4a9f843b0a82547a0c3c6ef06e61bc40bf9497024a54ec0c38149193a071c6404ccd8dde0c441b98ccc9a1f12e443447bf855e1bbc378828108961b0435b86430c263dac68787bf198a18c4995cd0526031144a8c47bf8076097c10594e50f8a1efc1184f6b8dde112c378831108be0dcca8f4c9582923202157c2af062254b498082af192a0a6c7b5831126561264377952ea6030abc64a829b1ed61bc498082af06224d6ca96c6ef06e6314a9adc2af192a0a6c7b586ef06224d6ca968ceb092a54be1b98ce499d71bbc1b98ceaaa5b1bbc85d837319d94d6e14d86db0cfa4d6aa74c047025134b602586f11a594cae378930180a210a295cc331115534b62038428992b0c443c442af86220abc3c4c6ef29d10a7e377831106e63254a96801906260a7c06880c9193a4ae4629429f8042009c6969259192a03e4a968db1195600ec36f873b0de20c4c18882810f1204940d4829f221d1e260178019094a1bc4092932b040a05fc62985d909b2021467687891072134c225845b084e3392696d52d1b6232ac01d8c9501ee32040108027005a1b6436f86f106160a04060814d024a32740bf8ecf033a0d7c6718c5304a603240428cbd0f06097c19b87c71a5933363608cec992b) (q (ReplayFast.packedGroup 6 0x38043d98e07005e009c01080d1018a12cc0f187af01d6386c6ac8e01090e20ae02d86450cc61c165a98e08896712cc70d84b50b7b54ac70944b381a254ac70984a91c2e12cc2578e1489671384a2886930ba9078e04c816501fe38040dd87b31c0e016c03981030202026c62280a703c612a42538e131c2a18cc4a741e3805e0404081809901fe38040dd807301361ecc703805b02ca029c013802101a2129406281e31c361f9c70b940924ea380c705929d1a29078e62284ab096a384c31995d729bd0596010802701a2031cb0f80c50982385a04cc0ff1c0206ec1cc87b31c0e040404d80eb0042009c01680d11c3a12cc063961f018a385c25e84bf0976384c70d8e150c321d0c2b88099110220ac4a188b10c8a2d447044099ac3e385c25f8e1b097638542b880990f5e216c0b285bd02fe17640f191091c0512ce70e95bb01fe3804039809b03761ecc703805b0966477442e9197005e1c1470d95c70c32384c4a784452572385423294131c2d571e3a183990f66381c08080ff013600b406889430c8a2d4470493191ab91c16259802f25e2384c4da87b31c0e186402d80ff1c0201cc04d81bb23ba465c1cc8019005a0cc46ae824f1c12082ca7787051c0912ce25b84b32bb956ee06895bb0e26050aaddc0ff0732040c080802d188a1bb4304838b16a353ac13f47b396a21eca937c0d10285497e01682548f6700b4129409b81360b0c01687b304a535667a58e148f67026c3d98e1d05ae583a3d9c09b058600b4937409fa9d62d2c1c5409b85860084013802d01a2381c16382cd1c16382404d809f24b209fa04fce07059a38241698e0f06fe026c16a8e1d01a2027c3b2ce1b014b1d4caea84f70bad027e70382cd1c120b5470e86631c2a19141698e0f06fe38041638e0b004e026c68a80211d9e380c92f8e17014a03ac2b88f4b0f6620b423f83ff282a384c9a581591c31026e70382d51c3a131c70a84cb1c260ffc2668e1b00420b3470482c71c160b4c70780a5013e026c075802f0032009c8d0837f06ea38042b88f4b0f5a1ecc416847f0c8a3564702820b0eca00ec68a525f85aa387406884c124bd56de0e192250692383aacfc1c1037a56ea6f2c0630a5a12ac0688c450f06503c03f840d098643b42b584491bca050c311801909ee41b26f2c0570bbe587c0688de50a3655f609f8dfea9a300c44a7844529a23852ab9c1b721dd53462329414a883192c70452b988d24b8a8e9c2d50a461864a684e99895a0b5c40e47a39c1e17860df8dff037656da209c0d1027d0d4e13085e080a701fc26286b71c3a474c7018e131c22112c0688c451a2a0d4c30986191c0e510416d92530676014ca218db304aa00b401895e108261e8c6ff435387fa12a402e8439029a208c7068dff06a626d473f8e070692380416a8e0f00e63a628e9c4cf01a2038c23a85f12afa0812883c2df23a50b461688e070d8210eea9b8e0a85a30ff425b844f0c2610e48df805d0a5a0b4470580d304c63814a0792050696383c4ac92252b9e3822168c1591c06034462282db1add003e00781c3036e383c701959f05ba0344622891c801f1154b0f84b700ba0b4403a80a710d21e548838777104655cc21d86191c0e51046d98e05066200ec03695f31bfe148c00785da887701d416884b72ae60174b0f91dd232e1e54411845501a21d9c21d8dff2be6381c95c8142aae70174b0f87951046115406886130ece10ec6ff813f0286571c6d88e04a38711348e1524385a2490a917c07505064632456d1971ab9034668a80d12c32385c4568e130182117c22d96131c310346b0c8e1701a222b4ae440d19a2a588470180d100e638040e6960a81a355cc70380d11c3a57bc0688e1d2c32385cb0f922f2ae6381c0d7878b04c257a296fc40525bd5886b0c8e172c3e48bcab98e07035e07140e48d151c02383c03982d30f16098406895bf1c15587e06a8d14a45f345430988ad1c26586470b80c1245e110c9e784052c3b505470a522fa45e22b42358e12915b586470b95731c0e016c0d788ad1bfe074c0e681d5038e383c7008e1b1c060b4c03980d91a2a1154877561b889a4bda456d5df2c32385c25495731c0e07140e581c91a2a380470d8e0f01aa148c45656199a2a0344b0bc6b51c3958560699602ac274d2c708561188ce3a32afac0d31a2955ceab980bf2bea3832b07d5451c1d58263188254aae755cc70e80d11a2955ceab996092c1b3454b05c14d1bfd582670181c9038a087c10e838aac071b047055573817e49ba068c0d1245f3864a078159038e380a068c0d12c06380a068c0bf029a37fc70680d12bea381a068c0c12c1205346ff8e0d0e4e582c70980d1035e015c0e98e0f05ae07347008073014e216c8ee885d103a46fc0ea8e1b0e8648bc4a186452c1a112c23895730871583670d8e01035e03042b385650bb234242de8571238e3852b05c46b269611042b29605881e144a917c6130c3248bc7095603ac12015c0e381c5039607246ff8e011c36383cb018e072c0a0b5c3a18073035e03043ca88ad1012148c3468e130c2648bab04c4b92c0e386c0ea940eabeb0d2cafa5607896e12b42598e131c2e38542339100ac07053470180592c06581606980d52c02382a21dc5230875580e0e48e0f05ae072c70d8743097207147008073035e02fc05387951006) (ReplayFast.packedGroup 6 0x382a05ac053016a00b419982e105ce0b6c7048e0f1c1606c43c5433380a6497a05ac24b1c26016c6ff8021004e034425b84a91c3a385c17495032bbd014e016805305ce551412940538666184c70786250c5610fc1258e131c3a12dc02d8161016a37fc0dc807300b2026c075802f00320084013802d01a231148ee87952362201441185230a3a386c70c868f0f36382c93a91ef1c2e0c8c836835f1a2a433439392450aca385423880528f37184c707862b1c3a189421f824b1c2612dc0b1c24b1c26016c6ff8073037203ac04d91b10a3a38642918e1b00b24774402878d0f564d0c1d481631c060f4c0bf92988f17092c709805b1bfe01cc0dc80eb013646c428e8e190a46386c02c91dd100a1e343d59307254205fc9a183d32532380a347c1b905c24fe47048e172a6a0eba21fc24b1c26387425b805b1bfe06e40398059013603ac017802d01a20cc41378e0b2bea094c4ac878d23ba030c70487ab10ba05a42b5940d091a38543258f4b0d1e4cbc70d424b8496016c6ff813300b637fc12587b31c0e383419b8e0f1a2a1e6c21f86130662016404d802f0032008401380d1188a1f8c3c58e0b112a0f8c70b83d12c3e1d0438791a10c4618a43768e1d020e380403987928f1734543cd843f0c26026c01795f504c220ac2658441089646643c5482b813657d43cd843f0c26345413091891c12016c6ff824b066e383c70e837b00e654ea3f1c2dd05c6382c70495f504c246223d9c631087d1e6e21f879b1c2e1ec625686291c391e6e01784a525c9198670793fd1c1118ce02d8dff0042009c06892fb01ce383c92983371c0d10fe02d802f0c661112125c05b1bfe026c075802f0cc2129426484c3097a386c70a8e17038201dcb0f91b10a363864125844508c6504a125c6610992386c02d8dff094a070425e8e172c3e03ac04d84c31c2a01dc8d8851b1c3201648ee91970c2610fc68a8e0d0c621c9c70385651aba093412584f31c12098470285131a32382a330c02f0cc21102382c70500d91d9613083530e0b000c123466180b618ce68a846b281d18863cd8d5c8b7b5784062426f85b600b4afd41e3a36206c6198825681331ec440292230f5a1f1c107833704de091c17a92a080b700bc0f18e1d0c4216f404c81e31c3a0ba4703805b05ca382416f8e0b2a6e4644198926e80b702640f18e1d05d2381c02d80ff1c020b94704820f05be382cafa81b1018601cc04d80eb005e1f143e391af0f5620741398169095e1914319462183c638740818101188a18820f1c09903c6382c07f82dd05b204041c546338ad6123470a41e383c6381c706834b24dd078ea9b802f03c612b425b8e172572384a0f1d5f51a2a06c407f8e0100e6026c04c80c3005e03440f18e130c324c648ae41e388921104309844b0f1506c604c80c3015e03fc70081030202026c0178021004e025c0de81b10376386c7018e0f21f23b3c1738e1d1a2a382c703826103c6384c694952d0896574c2718e1683c731143194099820604040178c4503c6026470986338c5a1122259ce150c26253a04cc4b31c3a20ac013802101a2078c06280c70132383c3d98e0701fe380404d8619096e18cc70181b10e0918ce06394090adf552c6948d14896720ac06880991c1e1ecc70380ff0206040404d8c45096618cc322856f0dda19845448e090662083c8c887c5235e09ca2b7c4b303c6311406880ff0202040c04c8e0f0c66216c70a882b004e008406280c71c02026c07583570ade0f441e991351c160c143f187ab1e961d9242dc65f0cc615bc37646338966078c04c8e0f020604040178c452206184c3198e1310b6121c70a485b9056009c01080d103c6031406380991c1e1ecc70380ff1c02026c25787050362380ca04954b0ec23452382c07322ba0cc495744b3804e008406881e3018a031c04c8e0f0f66381c02d80ff1c0201cc0818101013603ac0178c450e9e1d4c3768e1b037a1c1470a84b1096520ae013802103c6026470787b31c0e040c080802f188a20ac709910508d6345470c82611c163b3c0ac8e029057009c01080d103c6031406380991c1e1ecc703805b01fe3804039809b01d600bc4158e1d0c3254dc25b8e0b1d9e039c68a8e031c2e06c470680a723ba3d941a483e30f5e217470a884902d21d042b5868f0c8a1232415c7b31c0e1adc21d47058cbe121a2b7c74f06ae321a259c0a70f5e3d2a19cc4c51c29078e0f18333ac3e385cb0a8d1483c7026470781e31c1a0d2491241e3894a1ecc703805b01fe3804039809b014e47743d7885d03c6387419984c3098a384c30c951908290cce07f8e0100e6026c25287b31c0e016c05387af03c6387440e91bf01d638547a58e1b099212fc7098e170c32491468a41e381d60ce204cc0ff1c0203ac04c81e30f5e0ccc19cc4cd098e356470d43338132040c0808c450c42009c01080d1018a078c3d7809902ca03fc70081bb0f66381c075802f0966216c1998e15105643fc2b58168866700bc04c885b2a56384c0b280ff1c0201cc04d81bb0f66381c02d81010206009c01080d1018a12cc3ca882d23ba488c0f188030f5e0e64075802d188a0ffc3828b510d5e38243a0874d041e0ebc13786ed1eda05a419c83330c0219d42b7470580b60344622864508fe15ac4a186ed0cc21c124a1c74d0bad216e04c816501fe))) (q (ReplayFast.packedGroup 6 0x1dc7048e1505ca16042468e1d0bae199430c946d139d041e0838e0b016a381c02d8dff00b2026c40e87c703c638741728e092a6e46420f1c24b1c26026c30c95370499041e05a8e070496384c02d8dff00b2026c16f82d91c3a382430c8075047a357205ac107016a0b6c70595f500b637fc1738e0f037e50e205ac0071c36041c1708e0905d2387403a809b05b6382cafa805b1bfe01641738e0f037e1e54416821123ba201406180eb005a034405a8e0307aa078c0df85d70e8204dc1d64211808238041258e130ad616044588e14816b041c1708e0900ea026c16d8e0b2bea016c6ff805905ce383c0df8795105a0ba470e80c3000e386c0208e010496384c108851d1c3217c405a90f31c2a15ac4584211820e0b6c70595f500b637fc1738e0f037e0b847048075013603ac01681e2820f01047008107005e00640108027005a311412982550c4a41b20b2c4cd0ea64a4a05ac4c5246102662c084848017008401380d1018e587c06284bf1c2d001e01680071c0e002c17395fb000e381c00582e700b637fc0e0824b1c26148c0208e01013603ac04c91b100ea560204cc02d0169002e0038e07005a383c04c800b2bea382c16d80b5816a184c12a400b9c1e05941258e1301d6016c6ff80990bb61e7c4118799000e381c0e08523008238040828059013600b48d895cf0016382421e82e10c26029412d8e1d06be1c443a189a882cb092c70980eb00b637fc04c85db0f3e208c3cc80071c0e07042918059013605948d895cf2bfd05960208e01020e3114afa8e0b05b6287c30980b48133001c703826f1c1657d4198805b1bfe070401682572872094a003c05b1bfe001c19b83331c1d001e04c8e0b0496384c0b28e1d0c32084402d8dff0382148c04d80eb016a001c8d843338132382c1258e1302ca387430c82110b4603441988e0d07c60f44a3c83708423092c709805b1bfe03ac16c82dd1c12383c19b86210bb5059604c8e0b00b637fc0e0824b1c26148c0208e01013603ac06882df02ca02948d88169066e380c70783e701c605c40fe40a58082380401780a482d3016cb064099813234520b1c6192a6e014a04cd5f500b637fc0e0824b1c26148c0208e01013600bc13080530c32387404c80a580ea01dc7048e15098e198c0bd848c8133016c6ff809b038238341258e130a4603ac8d8814d281e0cc419b8e031c1e0f9491a4053a6a6253421e40418496384c02d8dff00b2026c03981b900a6381c1998e0b014a57d430980411c36148c25a8795104610f40089537230d01060208e1d0496384caf680411c3a058c7078753004e0ccc705809900420344afa8211018a016c6ff81b900e6016404d80eb0f1a1eac0b4856b24f5058e1998e0b00a6381c02d8dff066e058a199c0411c3a016c6ff8021004e034416f81650b7a08460208e1d00b637fc0dc80730496384c02c809b094a131c26684c10f2a385470d8e1710460842052c0411c3a016c6ff81b900e6092c70980590136382cafa83350f2a208c05284c7099a130470a8e1b1c2e08461ff85232a9610da052ce0b2bea016c6ff81b9013601cc02c83350f2a217c0298e070422383419b8e0f066202640208e1d02c200bc00c8021004e03440528e1b06b20ccc1258e1300b637fc29181b9005e1d042df856b0ae2121470a43598496384c02d8dff01a205840208e1d1c160264108833100a6381c19b8e0f1c1a029470d8523004e008406295f50372026c0398059066a1e5442f878d0f5603ac01783590e8216fc2b585711c2a198c24643599d06198c6ac40a5804e0084062802f0032536472c83df234202941c4433580b637fc0298e0704220cdc70783311c1602640208e1d02c2092c709802f0032008401380d1094a12d425780c51c3638543a994d90cc60cce8d08c868423382c04c824b1c26016c6ff8021004e03441088e0b02c6383cafa80411c3a016c6ff81b900e6092c709809b01d6008401380d12362148c28e8e1b1c32133487c875306b1058e04c95f502c6092c709805b1bfe008401380d10423129425480c502135024aef4099abea010470e80531c0e016c6ff81b90496384c04d80eb005e034406182eb05ca383c704833701321e2c0b484b5095e15ac70d8e15091a1aa42eb404180a6381c02d8dff0372092c709809b0c3212dc02081091c1657d41088d15066e1f8c70741098082030c1258e1300a6381c30c805b1bfe06e407580d105b20b747048e0f041e579419b91d30a3a22ac1088e1b1c321f14b0f87ab1c2e34cc0b440418496384c0298e070c32016c6ff80eb0042009c0688041018e587c0628e17097e12ec70d92651c2901061258e13096e014c703861900b637fc0dc807300b2026c8ee8795232e208c10881091c1654dc0208011026e10f2084c05b1bfe014c70382111c1a0cdc707824b1c2612dc0dc809b00e601648ee885d0212186406888d88423092c70984b700b637fc0dc809b00e601643ca882323ba465c0298e070c3206c68ae824f002210e40358d148213092c70984b700a6381c30c805b02c237fc0dc807300b2026c0758c4706620c8c08484e5016a47743ca91b122ba465c41185252a6e093c008820b042210e43e7806b04d502d61258e1300b637fc0758021004e0344063961f018a385c25f84bb1c36207c70a4053805a014c05a95f5066a) (q (ReplayFast.packedGroup 6 0x192c03a847a80a734540298e0d04be3814b018e172c3e382c007806300ae034492d829d1a32132426184cb07de0f8c7088e1b1c2a38747018e0f08b601dc16a81b521dd014eb018e172c3e382c0078063047a0344706820d24b6014c25284c90986132c7028e1b1c2a3874105807729ca0b548cb8339230d083670696031c2e587c705800f00c608f468a805701a2382403a82cd0f861f1c8cb8335041a031425284c923ba386c19cd5b7299e37fa106ce0900fe24441068e14866b382403a961f1a2a015c16f82dd1c3a383c3d18e98841b188c314866f1c3a192c4894053ac06385c705800f00c6034492d8d1909865872007c6c1001e384c68a80d11c2e0cd470a80531c1201f49298e070d6e3874a0a82d5041a346412f8e0480a7384c11e8d151c2e0cd470a92451042465c029833b1c0e0b346ae83391eca0eb619892251bfd0cee029826d001e034403082db27c62ce2029c26d066a38547098d151c2e115400780d1075a381c19d82db295e014c929866f0c7a25a470e43ad847a3454922881b235e083c1668f650d6e38743d1924305ba489a1acc3372b090ce62548d152c3e015c70683e31c1e1e8c19b95cf0f8e357219ac00f01a201fc9298e071c26345435b8e1d1c2e0b54106825f1c0a1af4622873f055a08d214ec2d92a1d083668a961f2a3d003e7098c45001e4ec435e8334801f1af4140823d094a345462286b70d82387470b873f053a0ab47048e05041a003ca618e1b0c960ce219ad31b1c190cce22a9566847b08f4b00426fabb6380a127d3172acd08f635b8e1d047a381c30c8e130c26093c9e78e15091e460c708424f88d211947088613129e1e0c70b424b88ca38442358e191a2a567c6f2424184be082c01d956704621f043bd423d8c26034416d94af0d7a08f49d8838f2a4108f66d9944327c508768be82548423487c70d42038952113495e41e39c26381c163805d2c3e129400380d12a5e387426384cd1c2a386c03b83ff2a96567c8ee8869103a465c3bb91bf086e576419881e2836338742668e1b00ba587c2528215043a381470482c5245e05cea0181698382070caf14165a9a25822084c4c90212112209cd61f05ce0b841748e0f1c1238740df80751d310426202840d2c39041e0718e03016b38341a5960a814b0b1c00380d10ef21f1c3b2940f0662051204dc261058e57d402b861323321ec443440999c320b2cafa845700ca381ca9b8d2880cb35cc1a5940e80b711a49e7932708221aec333405385d218aca574041880a3eb2006c0070825002e0739106800f00bc1258e130082380400384a5096a12bc04c8e1a800f016c6ff8021004e03440038e1b020e003470e84cd018a042400581691c05002e0298107001a387405280071c36002c03280b51c0e092c709805b1bfe016404d8021004e3cc4aa58d151c164b4c09c88211046465c3be81330ec904e61258e132a96003470e80071c36019426680411c0200bc3a2809981323852029c00d1c3a02d470380071c36008401381691c063cc421d400d80b637fcaef8139020e001c70d8021008238040298e0b250e385c032805b1bfe02d4703800b0136092c7098619001a383c013942107ce552c68a84c527623bdc12f8e151042381442e829b28821a2209cc107000e386c01080411c02014c70592871c2e092c70980b51c0e002c04d856e80a7092c70980b51c0e18640038e1b020e002c032805b1bfe026c01080272a6e014c0d98e0324e63454a968e16820f019405a8e070496384c02d8dff0136041c09c81651c3a18640068e0f05ba0b8c7058e092a6e579c3e18e170f9a208ca1890ad1c2a174470841398186019405a8e07000e386c1258e1300b637fc07580972c3e57d470b8e0b0c660b7c16c81391c3a38243ce86191159059603280b51c0e016c6ff809b01d60bac1728e0f1c1206fc19b926a820f019405a8e07000e386c0208e0100b637fc04d80eb0b02385403b810702ca38741758e0f037e492a0b2c107008238040038e1b0b0238542b58065016a381c1258e1300b637fc04d8619001a4974707864b05c63822083c0c300ca001c70d805b1bfe03ac04b961f2bea385c705863305be0b6409c8e1d1c121e5c414821080cb02d470380071c36092c709805b1bfe034428e8e1900ca587cafa800b1c2e382c06185ef0c660b7c16c85cf1c3a382430c8d5d2b1a0842032c24b1c26016c6ff851d1c3202d470380071c3601047008021004e01940d981bf1c06383c2f881651a2a387408392731c2e54b4705942107ce536a083c5f1015e030c94990f3077e05cc101406580b637fc09b80651c1e092c709805b1bfe147470c80071c36008401380d1020e3874ae6816521f21adc07440658496384c02d8dff016a381c02c809b066e041c70e80a5103a1e343bc87c7036210cc21a806503c71c1468a4065816a381c02d8dff00b203ac120876300ca34520d8c05b1bfe026c02c881d0f8e46fc05a8e07049606c47094107820e02d470380071c360104700824b1c26016c6ff80590136008430c81e3103a45748df87c72a6e093c7058011250e10e4aa58e1683c7092c70980b51c0e186433f80071c360104700802f0042009c068807500ee273c7048e15098a160424680c524f61994a364107816a381c0038e1b008238041258e13005e0344061810700ea) (ReplayFast.packedGroup 6 0x28c04c4035800e03440b283312b0a04f40b280351c1e345400780051c0e098416380651c2e04e4afa876101a207040d98e1b1c063834ae9956e82670cc400380d1026656120b2c13d00ca385c68a800f2bea001470382c704c204e435a8e1d0ec21144708824d0f9a20240b191b71c2a54644dd4163800e034409a957c827b001c0688099827e026209cc6192c2d02660328e172c2e02643098d15001e00147038dff00ca385c16382612bea034469484b702c6115c01f91890a4638647048e1b0bde12fc2ea93fd0ff902666ff800f000a381c1638d1504c257d404c8e1d0c3212dc0b189cf026e457204cd5eb00cb10b400780051c0e0b1c68a82612bea0344a9681e308aa12a470e80651c1201f417280c500be37fc04c88c50213015c40e878f25a61f1c0018137048d02660df81091c1d01960028e071a2a003c130952d1c3a10b40f1800700ca383c1758099021237fc990807b1c0206f41084109988a06e470080b58d620ddc39f4099800a381c10780750952345422a800f058e0984afa8057000e034440e92d30f8e091c09b957c80cb0014703820f00ea12a468a800f058e0984afa8057000e03442f0881d0f8e091c029c3372af900d60df83ac800b003cafa8d1500ae014c16182e905c20b9c70e8e091c1e01d404c8e17095a00d4709845502e6381410a887f000a184c34686890e86192c70d8e1527ea525c8e18e10800b345400795f500a60b8470480991c2e00d4709845502e638140028e0d00ca1c9c3214035800a026470b805301861dac3188e11279e18da002c05305d2387400780991c2e0b84704807505ce383c16195f51a2a112c0b98e05016a00140848e12800b112c25695f51a2a00143098d7302d2085401a8238800b06c400240b5801e014c16182e11c12026470b80750212384c10680b4821318c412581091c3502d67088d15001e3834afa805305d238741708e0905ce112c0b98e050132385c25680c300ae10b41fe8475027a35cc05a834b069a380c6ff8139237e10dc2918e1b0eae4a4a09ecd1500ae001c0688613111e04fc8df81391bfd026602982e11c120ba470e800f2bea34540b2844b02e6381409e8e0d08d211cc2378e131c3238441688098827b0b0c1748e1d05c238241738e0f046e030cafa8d15000e034412882730fc222d41828e0d1c060f4c8e4813d281d09ce03a95f51a2a015c06887d3102e209c43495d10d16070c0dd8e030e82386c70085f30ba609cc4c8856b002222cc70a425185d2387425b823d88d2384a11bcd152bea112c03a8057000e19143258e151376384401e806d0eee1dec3f488b51c1a380c09e8dff037e21a425b95a31c2505ce01d826300da1dec3f4830082cb05949208e1282cb014c1708e0900ea0b9c70782e91c3a0b0c00795f51a2a015c25b816502e638544dd84070ba2191421294c500a24774702922327e105ce02982e11c120ba470e8165096e0b9c707800f2bea345402b81730fb23812106cd1504c638140b9c21527e9059668a8e1108a2059402982e11c12003c17781731ae629b470241739a2a3844228803d02ca014c1748e1d096e0b84704807505ce383c161800f016a380c0b982631c0a383404c87270bea159a0b9d5f51a2a05a6ae1878e82cb014c1748e1d096e0b84704807505ce383c161800f2bea3454309862504a205a470a81731c2200f41fe845102ca49a20b9cd61137505a670e8e0900ea0bbc68a84770c960ffc3378165151e114470893f51c0a0adc1418a7482cb184c25b95f51a2a015c00380d104c638149fa8e1108a210e48df813f103a06fc6ff405380c2003cafa8d1500ae034462280531c2e46cc70a807702d2384c0b284af07fe098c35a8e051c1a3874a1b92051be20d2c1a1834d0596184c3128e0f1bfe1bb40df881d237e10e4453844b08ae114470d8e191c22574c393956c82d3014c70b806101a212f4062802b0c6211a4993416580a6385c03080d108ee059470d84bf0ebe031470486b51c3a192c35a86bb0cd6244a0b2c0531c2e003c68a800701a205a422b86b51c3238740b282cb2bea345402b93510fc2001c06881731c0602d4aed41738596472c8e44169895e01dc0298e17001e57d468a86b51c3a0b2c0b987670f1e184c01d94371c0905960b481c12b09014e0078d1501a231140b28e130952014c309862b0c5e189470e82cb036200141318e051c1a21fc9028df106961a343448e0f068637fc32287430dda06fc70d8f651c2a13142be8682800b57d468a8333006a001401d888f1c0a208410a87e924e208da0d8c4a91a2a1154afa87770efa206441c85ac80a70594709800f05de345406894371c0a00ec13183330ef61fa4ad78255036252ba007ce0b001e580c70b80531c0e0b6c0b2c63102c9014eb018e171c16003c03180d1053a014c25684a71c3a385416f807f0189014e70595bf1c1608f40298e09059a580c70b961f1a2a015c19a8075103a1f1c6ae8331053a003c031800701a2083470a807f018a0b741ac8e0e841b382c11e80531c120b34b018e172c3e345402b820d066b0a740298e09041e3834705800f00c608f406880a30f460b741f180c50d6e0c5c03f8e1d0502385432594c2853b014c70482cd1a2a3834b018e172c3e382c007823d00ae129426484c30996386c70a8e1d041a56dc0e08dfe841b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfcc1f88f310ead16b66ef84931bb9160e7168f468adf02047108f1505123caa292c081050a3f4225ed32d088112ce057930c89632a5c20c8a8c891b044451b447b81ba024221fc6931bb110f625d848488770b4c12f95f888730ccc25489c4886b06a402381a6885b013402481aa882715cc8818382882319ecab543ad8ce630321bdc39301450d7607c817c86b3011c955434d81f207140be415b8222056c888947286774cb422243398cee2baa19ac335067235e412f8f928673098c12e8d76866b3e146ba82611f010c5e33e9312857f19ec13c838f057d0c161db8f4e8603415c9f183b101fe510c1b242d18d221dc2166c69725e90b0e0ef94be853b2f5c14e86f90df62c8437983c70ead0a7614e8bd684e7167c139429d8df21bdc34c8bd284e7044ca25426f805e00740904251822e044451841a38346093611b854d0aa62e9a125c07f098a507a123c5a5285908f639e83f0846f068c5ee81a30a8e2eb210dcf3b1dca05246e542118a26158a107c1d11a7d0836a2b820d1d1e055c6ab420d82a2052c69e42039e1619a20f1c395273d06ce18883f0836337ec6fe87431bad05ce6f0845b1bd505a638681659cfe0d7a0b1ca551e1104f618d94f8827313ac8bf413384362d6204dc3910135042619f851b1109041e09b8541215d034604781a481374e2c04d8854814b0c6c48b889921a5028e33e8f0c813739bc923406783ae1752032c67b04f219b2029c3911e1900d637486e106b9003e25581c310d100361759422801304949ec4007a25a0c5a002c0f91105000e1ca83f4800300346ff8d152bee000400280e313c2382a000c0050002572c00695df1bfd00060018e07000200346ff8d15029a383470183472575000e0018e05041600240038777234a091c0008005018e345402b8133006a21a2003c0031c0a345401d8009001a37fc00280b1281e0534701940901460ccc0078e10800700240068dff000a02ac68a8007029a380ca0480530eee028c70880030f9a1f1c8cb882300ca01d403b8e0920723852032cd15000a00346ff814d1c0650240518e11281e031c02b881d299e058c70d8e911c261154968833280070024002800d1bfe34540a68e032812014c3bb80a31c22014400180011c1a0f94a078983048d000e68a80a31c22001405580a9000e08240018033066610147094053800234540068dff001200140638057234a00d4434813303724644a9f4009801a37fc0028d1504c2002201ac07500e654fa007d34b1c2500060068dff000a345400080099c16038cafb400180023454004826304c2029470282151c0d002600280c71a2a015c0068dff1c1e06fc004881d0f8e21a43bb80010162019470880351c0e0cdc8ae87650136184c0338333001d00d6000800d1bfe383c0df8d1500ae0014063800910d21ddc0328e11015e001c06895db1c0637c40298e0480130004707800d1bfe001405780ab000e01d403b80091c12385401a8e05042e232470880a500ca1ddc8d281071be2381a083c337048d029600280af1a2a09841298e0680cb001468a800701a2028ca04826e806b00040068dff1c1e345413180351c0e0cdc47b4035abfa00067078001006a381a029c0050162019201ac03500e6380403b8e1500ea382400280b1188a510c70686250e260d0c3768583245900d6198800d1bfe06fc00280c7015e345402b8869103a1ddc8df809b006a014c7058e110146098c70294dd286e384c3098202813700140638d1500ae385ca0480e71c064d0c7054053801a37fc0df8d1500ae001406388690eee02c405580a9000e311426780351c1603a47068343069a014c7028065ab421dac7094053842a4fca01ac005020e3452007d2c71c250006198800d1bfe383c0df8005018e02c468a940f029a380ca0480e31c1609840078e112696384c22a8109000200249918352801f00f4051845b0f1e1ddc00491a5048d001601a8e1300a60014264959f1c35001602980351c26018c0028e07001e3454068800d1bfe06fc0e081b31c1e386c70193fd1c1204cca078f630be249b2029c09b1c2e019401a8e13001e001470382c71a2a0984afa80531c2200f422d878f233201dc259405380ca00d4709800f000a381c1638d1504c257d402b840500a6207403b8e15014a184c8cc844b2201029601a8e1300ee385426192c680a700d470980a50882029403280351c26345400780051c0e0984afa84cb0986387470a8077088a184c029837b1c1d029668a800f000a381c130809b1c2e1de40518e11006a384c22584630149028e01e845b2acd026e35a80a3006a384c09e809b1c2a387401a8e13097a034403180a302ca04e49fe8e090c9600147038065001e0b1c68a826129821f0a0b2c09b1c2a01dc01a8e13097a0194031800f000a381c1638d1504c257d406881652312014c3304165806a384c051813d8c263a32029c065001e001470382c71a2a0984afa800701a2014c8ae41399c1e12f406881c3036a386c70192ef0be61ff42ea40a3806a08f204dc0351c2611a488040659a2a0034a0780351c26018c06896071c3a019470d84ab0962385c70a846723661a749e74065ac0e387401a8e131d2238440328e1708ce0266314941a80cb345401e80a3006a384c00780051c0e0984253845b2ace38543bb809b129d00d600380d1006a) (q (ReplayFast.packedGroup 6 0x2e4031806100be008400a802503ba049c465820d27b214b40ec91c9043625c4869889911461fb440a83d907320d6c49794732a7204dc1ce81151e6e355c79084a90875077601281dd074e254405c80ab00be100c0b1820d03fa042c0ce819502fe12dc37d8d4a896f017c106810b14aa3ac470589330a823cf473c8f7d24165624324928a804b07741d38809130a0094201c55701d9009640489a11dea02e4055805f02c607f41068195033a067c0858809119e0e9c225895100c60184012801500460c6ca398707026e1fac6418f371aae3c8479e8e270fee145c28c80c9006e45343b48f3f07320b4c1ce84030c2e25a425b8f3b1e820e1c2548f651ae208e421d8ff083bb20244ec83a712a2017c2ed88ab02c6155c0ee48ab874e02ec05c80ab00c2017c102855711560cc41e8892b1003200479e492b817602e4455833107a225442a0805f134e4efc1cf81511e6522ae05c80ab03fa017c1d382050aae08340ca819f021622ac4a486f527ae0c64a3d8541126522ae02f81d900c20d6c1cc959d115624ac2a0899692574e0c4a845db80c2017c0108015024e262c10693d90dea14b40ec871d2a82228c497881526f20d6a1d3c3a7101225ac4b0810b007e018402f81630c6e53fc296895d0df251ec18d892b06b65674758839912ce25b430c8886874f20244b5803f12a207641d3892b0bb6433c45188152a720f7411482ef1c590e9e02f806106b60e6401f83a712b923ee2858be69013018402f88fb1012557c4454a079c323fba47dc951017602e43208e2b07a2281c31d88fb073e553a47dc03f00c2259c9ef88fa940f19045034e358e161ca2716c061216138ae07690f10dde02e405585591c561ac4a99896127aa07f2715d0f10ab21c2402f8021002a1d542f8812727b138862ae80ec9c3b36e476d8dc09c3701846004e198c323fe270bc2631b55385613e83889c27013ca694e118cf64e849d24e0f89de4342706c3810dd918be1c683b7238a18ba705c6f90df624ca704d4431bdd381e92683409c0b0f1c9b44a5b949629042d98a5a9c0701ec8354e019c0239dc06d8e689c030334067905e8fff0a0c728457d8afa131491647ab871e0e0a25bc05d096e47021d7c1bb075e1ffc3d581668b0738b42c18e2b09323d5a6ffc7570bad37f629985451541379625684d29bc717fc0e585f689f3142427c400d8eb217e400685f69bc3019426389c69bbf012411c4ddd89c21b0a6bcce471b8535c62638f009ac301f471a4d5d80e6499a6acd46b17fd34fe1db8d33871a0e0a56bc41527212b0e2d08a2a93ff2b5c561868d13fd196e373865b0b1534c682080009a3301d4162881c973355dc29d8b989a2b0edc0014bddaaee2e3c2a88bdc990f19dc57b4c4784de38ea622c5c32951307605880c103f92f5e1e686ac897b12f431c4bd38fda17aa5dac5511bc52eb63ac8867174f168ca4145eb90c620340f4915b0bd617a249dc08112752e26263848496ff09842584b7b9d0e05545a9c14f1a612ce61ec91f323c12b8608b811114792a3e0138120951300bc00e812894eb17e40e38a6d9c8607f42fc4a3783b24f0a519c11121bd2856088859f04e61b548a749e1936e144a167c2d3059e405a4e2d4bd0b090cb6a2e832c937705849d1481b8202480a006c0e500190c8e0e1881a86030c8c18049a98dfe56ca2bac5910ae9260e1ca8eac92d3072c98f48e38cf2238a459c02d116525361ca91329287167c9bf493b8b364d723ecc6db0fb1244e254961a922351bca2648d9862224ea05bc0b3016d07ae01b8e9a805719e40f5401f8056007a455c7171155229e33e88a6869b06541a648d38cf23a8a065c535019523161e49500918313147ed48bf895a4542459c019176922c61c9944e8c9b1bfc326486588f22192456c14b25ad007e00b801e91571bd457048a787264cca34bc697117d22562a38b88910b0e3487048838b9656c243fc59f14652176202960490b70e348eb482d81ba4d22415c0dd11a5083e2c0820e90530484092804f27a5208602584070849207e0668efa90370b5c9154819839e4ff2404c6e31ae11e4e0e187430f2505ce0b98de108ae114c2278dde82e705cc404845d08b237a2404d0a508be376a0b9c173214d20167d290868fc715642fb47d98dc21ba419d47d385ce09623e7c67d1efd0cf63fd833c8f9b0e648a6457f8dd61b8c82a857f1b791f0e1c695248f831a646ec47b3a24a04ba3d8c5c926491e8e0e592908f3f0794724479d83d2151caa6479b9182454a3ccc5590a1d1e5e2ac813f01ee040c287478ba992466c2874783872a4f840f14131826a04c48cf400d898200323aec5410eb91dc63ad86b907e91dae1e694d48ecf369c50f417382e642da36bc6d725811d962e1947883670e4c0d94761a09a39ec14290628ebf3ec47a0814d1ba11d1604185a121b60a62382c39102ea4aca355c391259d1aa62b184db0ac91a5e2aa85410a9a2dea347cc1d17122dfc29f8ba68adf15bc7108e228d1b04dc0ad468384fa089a330c04f0a16447c093464b86be0d84173821c8c6f3e54790814d1b4118ce173825a8c5f0edc2dec5bd20a918a61c68f5c8c3f21b430f46258b2e4db2311c11715b9188689a80028bc308d411c867d2439176e2a0895c8ba7044408b8a148ba318ac49445bf8e1e171435587548b7b) (ReplayFast.packedGroup 6 0x1c24111843b01da1a4c28f8b952b7a2e02076c3750e12088c21d80ed0d2619e4355851f28f2168c5ca8b8114562d1439986cd0232145a1bac72d173a088c1ba8bbd0cbe042c2518b9e8cbf0dd41118bbd06ea088c2af8c75182e456411183911a8d0dde349875b0eaa1b8c36c858706ee45621bac43b06ea14862e186e70dc2161432f851e86eb10ec2e186930cf21d6c015851f06ea4612111c43b0f96220c27782230a26148402593b901da4f441008019027e4ef439393d88f9710ec11193bd0ace10ec07684ef0446170c49b95a91cfe0db46368c83029230c2290c52108761bc427782230a264ef4212840708164e442c585c30ace1c2470693108f9319ec9c646478a9e1bb2313d1552906176e1cc85a3251d16b62d18ad68a431cb45ce4223887616b42908709021603b4111852d168a1ccc367832b0fda17ac5ca4223800e10ec27786f10a1a013c2ed839102ea37cca2c9583080e0c9411145db887613bc859858b02f620a2290c7090ab214822d6c10b087613bc07687330e6216b488085db0b86191c49b88832b5239fc536852d06da33a46798c830a4621e45c745db8876159c85985ad887613bc9c888550b16170c0bd85671051153e003929e8447001c8eb83890ea2088a290c0070b8651c4006851f8b861d5228bc50122ae520a21dc72f17210bee1078666824f183447840ed8e5a1cbc1db80ed024e170c5c99369000e03b409385c30e5e1cb45c985c50b8e0edc9bb838d0dca34fc13d80c503f644da093c72f024e1cb45c980ed05f61b94370874d1b7a083ca0c42fb8e5e049c396936f1725049e07683b726ee0e342e485cb05f6049a19acb9917b90bee00391350d2619e41fa923d0d85049e00380ed0b9617242d183b726ee0e34399872d0d8a2e5c0938ba30a9e4d8c8b74127800e1cb45c683b726ee3f0c29d83670e5a2e345878143026e1c9c64740ed876e018c396872f251e2e4a031d0550db21b8c1db875b071a38f49ff858480bf170c2fc40558e5e439201fc1c5032a07f2012c3e72afd00867d9813e802b16b4693400781da009400a8021000e00fc0908395259e018c0fc86bb0bfd00fe01f80630a2a545c3208006807f018c02a803f004a001c1b380ed00420054093805f2aaa0cd429a82fb0c7e256a19ac0070f92257202fc015004a001c02a8021024e018c1b380ed29fa017c97e833503f2236c74b843b2a09018e02a8727000d0156031805501d9018e07680070ab23884031447987fa147a19ac02500be08341f792fc800f001c4854233a11240ac30c9096817b0e543e54007800e258a05dc25d185102e635e931a815735ec6e785e31b9501866d48d9904ba36fa011d1590025001e076802500c2001c1c983110cfa3c34a7e8865221610ec46d81f908f20cd2003c0bb0156005401180b906de08cc70d80bd0d7a248c65580068877018421d85171a72097469d451784be098c76440b98a2e02e405ec015004204840118233004a1af449180bd11b6318c98d8ebc817b0094378932923b502e600a80210a2e0484011823309b6009405e80b91c36248c21d88db0de2476c2ab93bd1bf20fac2eb873f0d62376228bc0250156008400a81f923b6049c047943a88f3018402f852108f231f41308c1e88f305340a38c1a8877018475b8d3704c23aea201cec91a76097c75d4055804a005402f820d004201540b140cb8b46032a0eec13706362882031d051007e257401280ab00c6017c0108015024e03b44b0820d022e07e494d81dc85f723f44b8892f004a018402f8021002a04dc793955500aa018402f81371e0e354a02ac1f90241009601291f529fa0152179d5c51db9015602a843b004a02ec05c82f329f6366c20182fb1b810bce179843b004a02ec05c826104be22ac3c482fb9ade232a179c055087602ec05c8061198e55647e6891d0806407a02ac43b017602e42ed94fd122a11e448e805511560984131954880ab02ec2ed843b017253f448a8479123a018402f80551aaa06e66a9825d1aa1015605d85db087602e4a7e891508f2247405581fd033a06540bf80ed12a2018c03080550c4e367c6d28d671a3e552417d82f300e606e4945877f10d212a428b85f32039189e05d85db087602e4a7e891508f2247405581fd032a05fc4b1802500c624ac12e8dbb1ad61474313833104860dc431f899c925702ec2ed843b017253f448a8479123a009405581fd032a03b44b1895100c636546c68d650a3a0bec1798073037203c43208371066246c425a84a91b3a17cc6cc4915887602ec05c805f2aaa24aca7d891d122a0974ab0492b82ae054412f8e88922b017caae45db80be008c48a934716f6176a48ac8cb0876018402f88cf866a28940ac814f086209746a948cb81da258c36091db15a522ae21d8061115605447f4825f203d22ae030805f1e2e21de12f8f1e9013347472d81510add106e1c8841a8c930e643644353a34a1ddc1a946178ad6121228bc06300c236b425a8da4887710ec28b89148bb7017c7438d4f029634d228bc6411e7112de18d947e88774804012440380c2098c12e8daa874f1cbc43b439d8a721eca08ac5f12a350096404806300be008400a802509f6049c10693d925c217c408a89a1022e07767478ee30a463ba208ac05f002a008427d8127041a14b408b859d286900961d3844b12a2))) (q (ReplayFast.packedGroup 6 0x17540e8858a9adf3cec0a68dca82cb0c7c6f78165013d35ae9c380c49acf0ae46ef82bc9acb13640624d61830e46725ebceab0a1d1cce37a858f0b4e44a236bc4ef0dad16fe2df8bd703e21cca6a5d4a3099a37623d9c58f0f6534fe18f83b128ca415a3a2c6770e8934ee18f83c72b520d942e38e7f027e0e2c01694ee9a57167c87d4d278b3e164452647338e6617e42e384d49a3f0c7c1c88b77078e33ce73f836491270e6444946d78de21b5a674c2c9001d323e395918099071cac3968c0c8a0303dc0c1436181ee0d82196c4e702320cb42804c7d83ca16ac1ce4c758e5a2ae2638c31b18e1045608a8df2946f4a8c51b9112988f0e4c8ac4bf7936a3cf25f3c36f0d491e0e4498b8a8e4b04dc39246b18b46058468446ab83f2000a352c1f928de1e0c8b246a38d461a9406246118d564d1219acc4728a1046e08d83350c220e341db91490d623c321efc6f10ab243c45d183df07d649248a44ba3a1e24b3c96d91472959184619a870902360be45d183c72b521ff49b48be70ece30c418f83c70e121bc45fb84ef1116184409f8365143e0d7a618c31f03aa074404f83648ecf0c7c1e387090de215642e390f10f2e0d943b3809e97cf52b40294bdda88a0d925d1c3350e12046ca05855900462c2c5158b950d1a2e2a5ccc7090d264da4a3c81d70cfa1a4c7229369024e0b8c2be4335866a2e7a3b7c3b7071a1c44a51876f1bb10bee349867926d24a3c37286e105f60e125cbc8cd0d264a3c87b87728edf25f49f143358ede046c5cc8ba300460e345cb833496c72d8c5854ba3876e4ddc1c686f10e7e018c8ac8885174623e48ea89e1a1a205f41ae89e097470edc1c685c71f921d6c99a83f49733046c1bd876e866b28ac5ca859b066a522a5cbc11b0ce23c32514c5a307391ece29c87b292cb19dc56c48838a42170c56b476f8ede168408d876f0de203b45a28b9f112a2e2c0ef86f921a64d9c90588990fda0444197842b05162b623b7cb970ede28a43b7811b00471bc43e7839100451dbe5cb8a2b12ca225439a88830edd2e5e515811b0de24f1c44a8ad90cee03b45cf8f9717151a360f0853b0d192e4e08893dc971f3a9c4144a298b4216645144ad583ea07bc879800702ea4d82218c43115aa3e340a88f0495ab10c46ba49ad95aa26b4249848f1ce126b683d84991ce9005600a89ad091e12646954ad59cee423c24a907c944b171c3ac49ffa166516244acb9f0a822e2a3b7c0ed173e2e2c3b78b9083bb1c1c0ee400d8e120034a3c44bd80961092182c6e70dd612f208dcb8102360e341db937715aa45247ee8b85060a1c249b485dd144a0d9c17c86ef171a08d444281d112fa23f41fa81d9126622542b08e5b13fd2e363778714970b171c47c948f134117761db9377071a0c9c0f788cd0bb92dee2e4875a91f30c5447c4ad595aa046a117c315061a07cc4d0822f01890c06031871120ae528c18085c702f92c3e35c875a95ab0edc3fe864292170edc9bb80031306242c0f7887113421d5a485c3b726ee000c4c181ef13421a9ca3e875b0dc212fc471916891f323f44d0822e8d4f0edc353905484e7139c139439ba2ca1ccc2e3890a80c7170c031411b82362e0211dc0df0121046e5a2811b047656f45ca423b82360e6c38488f926e603b45c58a8d1a8e139c11d944b15a719cc5ce48f982360e6c377870926e62a3447c823b81da22ac9b48ad9073219dc11d4007800e358252ac0071c0518be003862e801b001c006485b800e216a512c0071f85206600388188f07001c3c145bd800e16f2125c0070495288600394ba8c43001c31042cd800e0b32464c0071191002e003800a8f23001c3c84a1b800e4c3a476c00711d928660038fd8861f001c18749d9800e52424d3c0072a0526860039384933b001c85f4997800e40424cac00715a9262e0038e328f53001c3d44321800e0c82193c007064d26160038a1892e3001c8d0496d800e475a4b5c0072509259e00394a092c7001c92d4961800e50824aec00727f9256e003941692a3001c7674949800e4962499c007269d07c600381f0925f001c9c4492b800e4d5a491c00724e5247600390f8922b001c943490b800e49d247ec0072269031600380c489ab001c26a4033800e00ca478c0072199232e3498279119522ae34989c704f21ba43709311221e083c3aa46a7a73a1d5a1cdc11b26e62ef40768b9f172a2e2c27386a72a620e4433b867315b22e7413c8b5d00562c2c3008e9482372d14455811b1a8e046c51581df1716167ca33947f108a0c6418d87bb1616524c0c683c7275e2b6208dc6ef0722456438489650b3a2e2c5ce8883172211f400381170a6a15d4a3f85a306320e6c08d48db90fa224444c91391329232e09387549107001c2e188711106046a455cb9f10f31674a1348658b8656a2420d0531bd91f2e0ef83dc8f6716943d94733800e2102398c5c3126e286c2c446aba20218e2353cb9f1716351c8af465fa71e147a290c6930b86147c290928f0dc600ac1bf89368b6f0c6cad6933e8afb001ca7a9357298d145e06f81a8824f4c44093802a894719e430488d31e5243b424280310b6d10ee371922d0afa1a9a1bac38f1c2103b6076872b174109161c8824510a9088e399873122aa205488b4115822a4ef2076c2230e5a03b45c287330d9e51fc5c640ed86ea) (q (ReplayFast.packedGroup 6 0x2ca6291908c963b4bbca0d9478960f04dc5534acd80d60572542ca7b026e2a42529d0c1089a3712509d3991b0919d62cc867493a715045f249c389de0cfc203858a9377167458c48c38b3a3922459c2e90ead213633e94768ebb16648f64705a5fe25247df80c48ceb2fa42ca8a528a9b520c4dd884c8a5713acad644f989f21bb2272c58103a2468a19fc4ef17aa3422021c043067e13942a08b2889cb010c2a68541067e1bec296871717563c0438d88990fda14b41b694730216083219fc0431dd2010c71080430aaa15045c5804309ca150429586fb0e36225c86a8899067e1cb4acb90430b4639745f2887d0b26170c5e8452b808615045ab433f8086150419f86fb0e3622643f6867489cb0894021433f80860cfc3e7854d0a821bec38d88a3102a225c3fb88990fda0c6c9d39473029605541a083dd04ba2a4219fc0430e2e1f3c4e14043808613945428b07067e13b4566433f808613945428b070e3e228c40a88a10f4a22643f6852b067e284a295c04309ca1f3c43c8b1c89cb139402186fb0e3222643f68d5a89cb139437d871911321fb40218ab916b22bd2272c6fb0e3222643f683a500861f3c5e1433f83be1f2c122c11109ca0cba021c24500860cfa276c71f1146205444f87d105ea47e4116826b02a6274a19fcb030e3e226444f88a30fda1f4440a8a8116d62b2c17a91f9065e054c13542459cf60cfc38f88a3102a22843d28245008614ac39a9427141229ec0ef87cb022213b2295c24500861cb47518f9889db274c272c26302bd0cfe0218b02848b010c3e78879163109066d989290d85082e6d9825912524d92086c2611ab1010e37d871911321fb40218d450df61c6444c87ed274e39eca3a897a8087010c38b8371021a004c37d871911321fb4a39810b0636225c3fb872d0ce64d9c5a7875d11660cfc0a083991e7a0e4438284ed02ea09146b485f11dfd043637d871911321fb49d3871706e20a0433e8ead0aca1aa422593c7030e33b431e86c329f624a41208cbc8087230c37d8719112e1fdc44c87ed06361f3c0218e6315c656ac8a690d706820e6457c82430ffa2bca021c8c30f9e004c37d871911321fb4a3993a7112e1c5c1b8890d1546010c086820b0a5610cc27248c38df61c6444c87ed1bca1bec38c88990fda230c73b446180d61182756cf75278d39de7568a8a918719f402988c316ad10e61fe84389bcb51d450e44ff8cee167420c84fe98f312cc49940d182864fbc8f380ad038e0342461c0a5169919d6a3a8a428a57225c3fb852b06362e841cf914c89cb22643f6839128e6042c09b84e48a57180c39688990fda226c571867528e6230c085839129ce05d41d38bd08087010ca9c44e5912e211c44c87ed0a56139463c91831e6e05ae0a08143020205aa461c8990fda225c63c95ac8087010c4614d5ba8ea297a40fc81f03be55e45b2440f881e14320bbc02702ed30c61e28c308ed3036c6f241b781b206da27cc6e50ed1102620484f892d303944b448b3805e22ca5d0c11b1741206e1a7881a8263016409841098dfe04224bec37f12f905a61b381689a531cac9514327872a0c9a50dc0791435231605f88c4893f106424f443988aa10e209ec6fb02791496177852481af035cae84be78cf64b522bcc5930af107b616a8d28836f06dc0f6493f8b36406a086c31b0fee184c09b914d0086435c1cc87fd13bd010e02187f7063624fc396810c92b70714499481f943a07a452947c5883244846ad8bd0860b1b8c18247698dd639dc49b476383e2069a3aec59d2b290f2e038881e87930f2c1e4895a8c0b155c5f344ed82ea546cac3802d01f625ba105c5571e021d72086c10d041508962a9822484931684531420b8fee04dc8a6834104160b4c12487c50ec6181427687689e0305048f384f30a1d39d62d08e749bf316846fc4efb8b42164c4f94df98b3a37e277bc11929193bd62ca90669dd315045924edb8636140a767c6f90df62c926acc2c711e92f365e68d589d931bec37b8b3a943319cc5fd4177871e00bc00c8a1912da09d40bb80c48d6710542c44317815a0f040f7831700060744359875a969f16745a74b858ea62e12087c599021d3ac62a68bc69d5b2d645684eab86de0fc2507c5a1141d1e4e25c8792941f16645074ea795ba19d45e14ea38b3a16845044dfd8b3a37f274dc5a114393a662d08a109d2b16844fb4e838b422972485c31112150af615e82b88a07167c08c8502938b1b844e24e7b8de210aa73bc5c31ced39e693d85fa9cef0df43ac4e758b26293227fc4ff272939c609280009cd7450c7b9943a9c93164c58a44ff8d9a13fa723c22d2a7138f637d831b022e1534a3d4e3383f2004a716c0bf213d271637385c3138a147a026c30f03f60e4c1fa4049809201340d643cd879a1a84a6a47758b321dd44d44dfd8b4227ba54acdfd152938ae06084cd2b15080ea2182028a0339fc2804e2783be263215ed2c3057928963888b5d169634ea1e7c711079e2892710c5410a9a2ea270dc67308fa47da70cc67f29a91eae13c83990f5538465ef8bf91ca62f026accd5917d1382e37385849c07298c0418af89bbf2d2c6ef4df98b2628c26f9c0ad28a9377e82b81791cd537061e783cd1b5936fe37884ef0dd936b626b84df01892a565488539152936a61e183c5018925ae5eb896a9b3f) (ReplayFast.packedGroup 6 0x7e41c9867d0622126ca9e88cd06de0ee41dd87050c861a6c26c86c28d7f1bc4623465182f60c4420045ed9cde17522bdceb5276e1cca23dc6c30c7a11cc7be42e391b20c441c9847b0d560e6417183bb1eaa1c142d184d91bed118620c8460893751bc0fc867d09b623342fd894d123a1dca23dc1f90e2e4ad20bdc17b1cda2af457c822d08f62ffc3c0849a88f71afc0bd847b0aa61d2c0bd847b0aa607e48ed875c8aa72f1c2ce8bc71d624b1223dc17b15f22af41168e6d049211ec5ff849b8d9614e45f2447b82f6092419c8e0314c62be455e822d1cda0fb46268b9287db526c6b1847b254a02449dd8e788673298c5e38eb1144d05ee35f83ed0e2617b40bd86510aa505ee2f6871323c2226442887ed0dea1cac24d833923da3a5473a8e63063236fc9f1905702f618246ef43398e261cd4acb8f650c12234c23b8e630daa0c646df90570af60ce22f6c5ed10f22b743a5c7130ca31bc41ca915927c6415c0b886508bdb417c33889bf0e950fb635f83ed0bda249c3ae88b70045249e35f83ed0bda478444c87ed0dea1cac3ae8677208247b42ab8e951cea08b452245ed8936154e33b942523d22d3a24dc6f50e56274433b91ec87db1d2c378875d07da2bbc2cc849b072a410ca12449b87da2bbc2cc91e11142219c44c87b50e56410450181e10222154c24d85ec87db249c1f6905f116f07e48ed43ed8aae1bc433895972086136c8ed83ed1bc51d7638b86428e972b742ce91e1113220f46f68ae28d7f1d2c35f904d116e478444c87ed0dea1cac74c86770eba40349d38b349d332bbc2cc8acb0e564fb41c686f120851d2e7b688b70d7e043c7d990528d7f1d2c7b68abd0e2e0dbc35f8e989edb3db455e50618b3a21f27b6ca970b3a3db24ddc6bd137d1d2e3a588b796823e1457c474b93761c5c3a5836f0d7f1a940f180bd0a5a1afa3a5c6f10e951afe1cc88b70b4626fc35f8df6a0bf234450149bba0a6478444c87ed0cee50945ac89baa0a72b7471e8acaa0a32b7450189011595413655e8aaf0b323db2821d1592b2d410658b887c9d333d9474c474b8e963a668f088990fda509474c9039a8ea56d280ec3951d55406e0ba8bbb225a168c36f8f5507321962808c72f17e5402e9bb83f303e623f2802c39116b93fc688680069c0b1c447024fe987320bbc6a04fdba42e487c2fc4cf3863e33cc1c249c382f6270a24dc49b03253826388838f078e38245ae443b8876199a7ecc69329a93f3615387511b2913562ab84d486b74f8c82b9443288a0d6a7e2c1c706b53f0e2c589450b0d3efe5bc921f06b53ede0ea8d08905b20b41fc4fb38cee50927d8c2431c951dc626c87709f5b08b45ac8a0f0d952c3e47c95090b8e2c3a7d2cff51b9a098c8304d9983e636626f1c6c30bfe378c7d1c1fb05993e5e5f3804b057d3e4e0e880c49f0b08b48b84f818d8a4ea25dfc5a1177d2f765ee94ea9eff510ca4f4f7da886385a7bac67715953db637a872b1eca47b2533c53b14cd3d9633b8a729ec70224a654f5d8d6a05ca7a7cddd0189396e03c8e171cb61f520f6c9eb03d9089e376822711e11cf639e86c309b6190a6ddc47b1ac617fa54dc4c1097e1d6a53bca9b154e14ec55949fd93fa020c53b4da591fa4cd45bd4751854e369412e8dba8c23182430845a997e211f46054293852616a4973457d8cfa1d443a9857c919709e47a788ca9c4b38940be442d885a4aca7accdb300051c1633e8704980716646014eef8d323bba7abc67318153bbe31e8eee9d3f19e474f46ad877e1ab2527c5a10b26293a6d6c603156d2e5e9578143038e233226ac4d50bfd2b9e5cb869315bf0efc1e08dad0ee52a860418ae69537154c2a08aa0952b2c5c7cc452f8a822b8a110c25712b2088401544e9952a2acc553852f153501562748054947730145cf48b3898e1d52319cadf010628ea12dc25b0c6622ca7a7c6e100550d668dc83590bfd3d36ac785fa8c1b19a4335860d090905be2e5816e9e972f9c02382be866700ec1994eb99a623ae277fceff07093d1e1668668912b1c5c2aa88949e7f1be437b8bde9e73077c0c64e6d8cee2be20f6cd851f463f147cd8fbd1f6e39b422881ec9a3b02fc13f8d1c84e714d41394583870634741e84015992a00540a485829a3b0e0c0e783888adf15bc0a48d1c8edb3d343b64f33838e1e2a798c53f21113cae0a0820c89eb05d427a84830b153ca6a6d9292867b1c043a3833d1179301620c8bc4939719dc56e49a5980a512a4c4d1fb17e525d64ba8989139614bc4d2466f898619ba78fc65d07113c56a4385869af335e47994f0988322ee2783c45120093bce98585fe8247142c0914ef1aac6097caab4de9896a12ac6f44c95992a3bcc7784f059a6e097469c4b079eb2501c6af4a8784be07b24eccb07150d1dc64ec87709dff39fc1ad4ea39d463682774d10924793ab681581511e41368e6d2844f1b4529e653b8a7114de350c53c4ea3a04a11548144e778cd219ac03f854e9c9347bc9fd83f49c2f385caa38d9b04c23fa270bd01f1c2e3f326f2cd9b201611548034d9983f62682179cd9904c20bca6ccced302923c9a6b4c3bf0f2135666ac8daa9ab741a41308d59a06e114481d4d45815e02fc0ff4bd59b2a36642268d92975714b422e845720d2098c8004a5397c62fc42d98c0e900b2014529957b1b95)))) (q (q (ReplayFast.packedGroup 6 0x183e18f93708bb7139c38194808b834004801845517a90e8638883a08b6b13642da86c28b5b0c7c1e393708b0713bc78a452f8e220f1c0b244f98b3e27c221dc6791e8d100605f80c10d5d0e861e38dee8673110497184c91bed0c7612588b286131324265875a85c70b8c68342dd863a0c2416e4327806246aa18ec1f91a290b0e1598c12858304540ba84f528b2047c4b88f1e857f08d40bd42bd84f2160a0c8c7b9032109162d58a3e846307cc7d142238df631c4032413d84f20af2083cae7046901961188107162e091437c91ed0d9e1cb40328bfb1842297a032c13d1c0a05ec0838231162e04f411182450df247b439794250672298c0328bf2848b05ec1188107162e04f41118327284a2f645218be522aa0e641228be10e5a47b43fe8f3e848b08c40bd8107162e04f41118a43064e2f648aa8399284a3f645f2422396ae2d9429c95311f6a1cb45b98e0516dd04f60838b1702f6010c45b813d048a0afc395872f17d229345f981e50a72088c2ed839c857f3b3c58b823123d9091609e817b1d9e041c58b82310e2e09141b68201103e327a032c72b162e08c45ff806503ca14e457c839d26ea1ac449f424591224deca08936722722ee45a48b34827b3b3c0838bd91486267c592410782f61c5c0838245027a274473a85a110ca290c52f8a630df2478444b90d50b5a53348a98e8307321c4c1b98164848b04f42d08245020e290c37c871b114620544428a030a8213b474a413d820e08c409e81110d8904f6a128a4314c61be48f6872f10ca2932084c3250c1d041e083817b02120afc2d08231027a3b3c0218b410a4227ec59842bf8b423b3c0bd804304622f94592831b0a4219e43498bd1057e1cbc9b39067187214b4085850f1751042608385a104625092083c17b048a010c5088a43021239d408385210491041e18d839f020d0426508831b148605ec02182310212298c9f6872f0a422932084c72b1f6a0e7c08488a8848b22dc0bd8b570df2287474d823111a209145b9871109f227ec5b042bf8dce10ea122cb4d140a289a118c5c10cee19cc39a817b0462091415f82c117c20eb452f8a19078e079451495a685830c7c43c806508024dc474e8fe8857f2dbc56888ab16e509160bd831f048a19c48f088a3102a0afc4208a5f0582286215fc7350f262bbc63e8ae2848b2d5c5b78ad116ca224c9b842318b8219cc12282bf046221e2122c67117c2565c52f8d2b071e3c345e142318b8219cc33b88d5057e1e4c8f088a10f4a22643f687b50dea1cd429781df02220b0c905815f063a0cbc0c983a1048a00ec3b6823091ab05ec5b782bf15a1042686a87f7021117062e0817b008619dc46a8065159604f457148d582f6010c03287928b8319dc0bd88d500860e3c2e048d58f26272c6958ae2916f05ec50e8b57027a2c0a160c31f0581221618f88408b8310040c39158864f20344078f8110f90b060f2838f0dea478459c8bb311320e6417787b529d60b040b0893a857f0c7c15f8be7274a4dc420083270032073c0be8de10b82120470548799c0a39b2420d37122d6100227cc6f109de271427c48258cee2bba3c9c677140504f62a0813c8d8b4f7436286cf1f711e06287877197ae27342864683822e2102307c60f0d051dbe3958a368e9716444eb473d8e5a386a348c07b1ad519462668ad48c531bbc5d14335898a0cd2251c691094517761bc897c809b02a402645b5816238aa2bdc2d70f25036606c9572851b1cd4146455387a6389a24dc76f20ad0e6e3888d1e865b167c19642dda8de0e6a012c2dd004911860bf8250864f037c50d42fb971e4ef2171c4511a0105ee0bd82e305f60c066a58dd9087e1774a5142fb82f60b8c38b82fb0cfa0c44a29894d203a0f041df89a10f222b7c387864285f70b8c1808013060205ec17183b7072a0bea180c17b05c651bc18083bd1bb2352c1e78326860305ec1718717060251bc1ca8b8508c10c06a378301078207e41ca84610b8a11ee1b7898488c351bc0fc83951bee13843b843018ffa0c021dcc549144d0b8e0bd82e311b2229c1db8275119a3f24499869f15361dca180c75b0b8a171c47e873d1d550b8e0bd82e30602528c6ec87110e2e0e349f1905712fa1bc474e8125296e158c639430185c605ec1db838d162e1c5c17d87fd2b2e2214764846107723a741808c7515291186764956923d90ee637883b726ee0e340bc8f0d1b4a0dbc11e43019d3a1c6444c87ed1f5a4142171c71702f60e341db87fd26ee0c0417188f901820dbc80542e386de18a20bdc17b05c6008c23d42e3893605ee32882e302f61c5c1dc846088f70b8c2a94461875a298c124837b1906236c5e343bb987e337c1318cb685c70eec0bd867d05c62364188901b004610045a7874b1d3a1e048f0889721aa15ec5558bb1113e209444c8873107a1bd443c826d08c2478c2da8b910da23c7423d487997de51245e147818dea2ee48f18be88e972d3c33994271785019613c8be71f2e3d2c00c801d277601943748e25274901960328de109090eee1dd849b82f61c5c46c88a70e960dbc13a849a8e9754f40d9910901ba259a24dc3b120ae2334884895a877705ec46c88a7062219f438b827507760dbc1d89057119a20ac0e28933003231bc0be842b0b821b742c243bbaa7a06cc0f989330732136446a88a48773) (q (ReplayFast.packedGroup 6 0x20e41fd42a9916e40a425588e3018e0aa426943fb91c622dc81484ab018e134a154c0dd00ba22dc81484ab018e20dc41a91bf1152037c80c8da1116e40a40588cbd05920b2c1629021205e405c33184871b2e0fec9ac82a9111e1d3c3098412881b16ec6d0885f204e103480c8ac181c63e5453bca7702a63b2a206c40d05960b148178d71202d29de0568a7690bf22dc814885f2032037c53cc4931cc129de91b863690bf22dc81482cb205e0104a4c45bb916e40a481684ab0b76398406f80dd2032217c6d08057116e40a425580c7106a22a66ae8a790c6d217e47188b72aa240a22ddc8b7205240b425580c7016201c44548f2100b207043ca885f0932124c811902721da15ac2dd851b269640aa454c8b7205240b425580c7016202bc05488a91f2a57c46d0901900ae29dc559cd5d14f339fc7b44a7791c622dc81488350ed212648178041204526462499026915322dc81480b10932408c9a588a92055238e45b90290162112c471902b08b2114c81192d92049238e47180b113224d2c8114991916e40a422d8da0930712647304967891e409a471c8b71d45234e31b815324423b2a45bc0e5116702b46d08f95110318dc0a98880915305646d04881a46e3b2a403cf691cfe3c823bacf951b4218dc0a9919b1d950a4e1c8831f02ea106c1c4839904da0a4a1bac17506e91a8e1b788a88d2b04444f7468992ba001c6ff4665872e45621cdc3c70e2240141cd9369169505de0bb80c502fa09d49b046218b360444a3a81e1116d036616280d88adf14ec45944c3a1322ca47a042c3858608d2252d03d20de09846fa42a7854e385a240c53f22cd0eae2259183088a3a340178141160d0d6e3938f52864715bc3518eb884f7006c98e4231846209ec6c184531b0909ee22a84571f8108c67dd8d7f08be3ef20fac56b0b9906d601a801282f304948658ae11dcd00d6898823502f606d49f1827b20ae0e341d88679006a198c18f843f064605e4898823502d22d2411881f51e1a04945198ec6846332b439f41f58c8a0cc411881f486473b7c1c68e6f132223f47a7423185ae12e491f8743100d07d665c873e836b05e49f180350cca44c433c905707620e340b488e309020d6ca2283ef14f105e69f180350cc6199489882350cf209ec13e831f1dbe415c1d8838d02d219141e9833102da05e425288e30986131425d817b1bee2d240fa8323036a405480782311f210c8e7c48fff1ff608c62f18bfc836b0b5c118888110060ea419181b51f1d08c616b868b0d121d0c309900912ce18647e741f5a86632aca5541798c4207d40624035863e3b7c82b83b1006a05b40bc8695059a23f44c14179871a4f8c13e831f11a6259c1d88ab30cf2199c3708ae6806b0e349f1827d063e234c4b383b102f21b84573803482f30e349f1827d063e234c4b39131046a10fc33c8edf20ae0ec40b486670cfe1a541d581791e1a23f41fa8231024a05ec5a48c871466319475b8d371d7609843ba43ab871a4f8c13e831f11a6259c898843f04f63b7c82b83b102d229dc1d8838d0d2a4f8c13d905714aa0eaa53cc2351e1a04940bd8a3316923a24752814d1a6d29dea2286950cfe234c056831524f605f41ae83f5005e0394118893308920054321823508e21d4453c822514ee0a9c5f14a799c2e3a1453c4ab387620e3418f8efe954f047c478477595662b043ba8aa696932aec1168af6918f09dc009480f8e6e43248f647fb826e453446387fb0b46203c9e04b398b562e2a58bc31b073e5452578c1e915e117ae121826596b20bd413245478b2e045c2a3942f0bd52b9e1c68adf863e3dfc6794ad5a7d6437254acde51eb6117c2298d9494c701ac6c64a1f8e562b8463641058dda086408288c885d30ba43158a1e94bf0b1c12e8906931b2a2c1168ad08aa726342a981e116cd2916832903104c2375a520d0a315b928de3e7823494531bc44c4c39122b121de6e48dcf0ae235b23a8c751179a2f9239ec5930e790a6e14d8234819b033468c442d856610b23a8cbcd13110a9e43b82a7145209743a8851d1aa528a66ca851d1aa10a9e153826304c23c4a4f8c157237a054474548ada5fa3a1c4f888ad02aa353a4f8ce8716a634d243bc9f10a3a3c5c43b8d54919f233c70b45db828255d400c802f0bb50a4e17a8292944f2eac4f8844f1b71286e9ac90ba83db385c0f642b792b236cc15b496f9a3a05f44b74a05815e4c224fdc1730e460cea4f8c7511fc5275e3e9892922910d8602b805d1b8d0c86137812106420d824e6d2ef28361d524e2c711077a3efca51499f80e23c92358c6e30d61261681284b520591abe33186ae92fb14b435281a28a873a34223941b0a851d1617a874492cf510c8978382915322a41f942458b4e09124adc26f29c124fe9b88f569277167c77b49278e1a379a479c1df1481236e5d085a7172119be33783f291ab0e3c5bb48d18d8e382245bd13b032522ce8fe91d111e50d6e1ad87131a7d224e33c86f1112522a692b83f09127136c2ab91db2652378a442ce5322ae299a351c0011a620a2476a466f9f8a1e4a304c6090d460314337863890bb09bc42e4169863e0ec40b4905690f34d642454647823a191a420c11f1c26144a3c9cb87256d1db673f8f148d8b15648b046b18dce1bac7af45839cfe3edc2c145db884a1442298c5310bb5) (ReplayFast.packedGroup 6 0x6f40789023009649849f3808f0666406415587791a32405a078c03f019a3e540ce8ecb1b42176401c80a7099e3a8c81280f112ce03347ca803f197a068439f8da101aa067476581971ed203bc0bf80a7204a12a402e8497085a405c6008f6f004a4082078c0d50952093a06cc0472429029e01f80cd1f2a029c067d1b91d95029e6d081572056029c811846b2202259a053c03f019a3e5465e91b91d9605240ab8f212056071c1ea846302861ac43169182807f260c81180a7007e03046d08ead2696260c81180a71b423ab479080cd1f2a00fc0e5902d099e4094751852308e22e2a01fc0a7007e3ab46d0403f9306408c06c80a71e4239840668f95002232f46d081491d96013c01280cf03fa00fc0cf8493204e101c4b640cf997a03347ca8983204603640538f211b42052476580250a16013c06781e30255033e06c80cd1f2a029c7908cbd0022260c8118da102923b2c012902100b2398406781ff02fe06548968f6901e2041481684ab09263dbc81390170cba0a840094105819e0044748902509523dbc80b82d904962642053c0d91306408c73080cf099e03347ca8011038e485c0a1813f1cfe3b2c198802d004e04047b4818502ce409402e8da11d46055c0db8b8b2056074c2b285670be240b424981bd204e041481781ab06ae1c4481080a70e860b645a88a2d0cba014a0d5cb7907ce07f41c881aa83a7071c09f802f0032050c3c98f610f2e109a0dbc0cd1f2a485c76589832046055c238902a82cf03347ca92171d9639844c19023036e118c0b3902a836f44044c8416782ae3682082c2df098e49fa06cc0cd1f2a368407f89832046133c0668f95197a036479081c7020a112c751840507aa11140a186b10c590416082817f1cc2368401b901902ce3f1c600928b23fe559a0b3c983204629e4813840704e103664c190231b42052406c412381ee23ea082c983204636840828471024504164c190231b420414091d02b1d5a055c76580f71d4104160088983204636840668f95197a041460081231d96052479081c703fa1c5411a4105819a3e54008929b205a12ac4c190231b42015c80c8e6100e2133c0828ea3008240bc1658167117e0f2c14091191f8d059e0de82a8820b00dc067956713da1dec3be87e9107255442ec808304020f4c18340ffa0563ab40ab92171d9503763d0815e819b368406e81d902b240ac06681531d9618dc07b80ff020a059c092850b1a12408c090826f008e398424a8499204e10f4814416783a61962082c1d9110103fe0ec8e7f0c6d029e80b82cf014d03760ec81531d9618dc18f91e6814f01cc2d8807302ce0ebc3d785b8802302a405680110dca03fc7ca80a71cc2368406e817f02a61dd476580470641037605381b71cc1029e45b90290932408c05388b7205202c424980dc81ff02b405780b11266398405388b720521264249902301bb535c81340a7916e40a42b580a7020a3da406e8e61030a3b2c07f804f060903fe008856b014e04147b480dd1cc2061476580fb01fe342496540dd81fe00442b581051a123da4053817f01ba3e540c08ecb01f653a2082c011015a0c7c0828e6101ba1dd2082c41300220e0480b807506fa408416780ff205a070c1778da1116e40a407f902d0956004437486e50dd6238c65e80372bf2124c60090270932041481140a7916e40a407f902d0956004447180c7036e398403885bb1f2a038c6d0901900ae00dc1a783d51e42029c50b8f69081a121c042902119d21dfa053c03700ae01c43d687af0ef21e1405381eb05e20212243c37d00210f560809218869f03fc8168011037a07040e18f691e4240841a793ee836f22dc81480ff205a12ac00880c701be03746d090191f2a015c243881b20420f5416481b715661ef2243c0dd0c6d03fe45980110dd21b940568cbd1b4203fc81180211e423ab40a485f11d96142c238856081ff02c405780ad126603fa206c0110dd21b943758cbd050a383480b40119b4200448158ead02ae3b2c0569236860b126481140ff9cc222dc24c90288023004407f8e61116e40a424990270932408c4a280a9016202bc1828f9512c20fee74f9292860b076406640ff8022037406640d99d9611c433040cd9f2a234c6d04011916e40a40588cbd205a03342ef902b002240942358099088e0c143164011815a02bc05888b7205240b42f18f95126639846d0803701c640642ef902b11c6036481384990022408c8178407059603fc47a8c0104e311c492a40ffa0521264811901905020a241428fc7202e014490640d9916e40a42f18f95015a02bc058893314f1033645b9029205a103481280d91cc216ec7ca899107f60046071901900e2017445b90290956238c06380b1015a12643b49023202e101ca6b82c5090e191400891af24461e34a6781bd1e4257047b44011850a0b14203805d04e24fc410480111f8e232427b8807019a06f40e08f6901fe3c82403d1bf086e148c7b892171e4116ee2dd8da08ed312646b88407204516ee0ec8a7687f740bc1fd8413a0322b046d043fb80e2017445b90290956238c06382cb0ed220d44348d5d0553070440340d9881a409481682a9204e22dc814902d091e408c813807701ba3e5406f901900ba22dc81488e307f6036480b43fb8096037c45b902907f6483c199cda118020ccc7e343fb8efa))) (q (ReplayFast.packedGroup 6 0x2b6418f819d173e1c3454682f512ca03bc515839100a608d4116915905262e7435e8b9110f211f47f240ef85ea03b42d080ee833b0c7c5d091e1113604f456c86f101da259412583a714562e441c89159109d045609e8279022a2c2c36282bf173d04561c682791e1a19e45ce813d15b22e8408d8331022a2e7c0ce8a2b07da18ec0418b9b151a08d43408243045a397c4948e4a822b0c6c5d0870104f204f44b280ed20b23ee42c98ac3021604545c84279827a2b644b280ed172a166439b87f516c62e84076816920b22e7a09ec67d027a2d1413c91e5173d09e609e8b4506220e3c33e8ba123c209e40298b810e2a1b7c15e85a306da2e543558df707660ed43d442bd912e43545d091750e960e643648b9084f32e8413c91e111322e7499c8a2a84f30b443ae413d827a2c6c5cf811b07a6010c21582790dbe33f415e413d871e4f2c18f8b9f06ee1eac09e43af9b6205f21bbcb9f173a2b4c09e839917421bd438d889b11324ce41d38a2b08362e421b6cb39174106762ac9165228607e41ca86ef295606740ba816d24a109d659c879e827b2e841c7867d01da22947aa867f0b4609d45a2836d172a3c345c0813d0e7e2eec36d8b91138e16445699058827b0e3c33e8f0d17022e84452867f0dea1c6c4518815113203b45158e3707ae0bbc6ee813d15a50db63c18ba084eb0c7c18883b120ae4f8c3b9950b04ea039452a84d9172a442436488da86af043c1dc8bb8863b35cc86388d885d70f943e98d771b5605540a78d392436354a15ec38f0579073e3399462839352e467940cd8452019205ad47f0d9e5292031c1591a2d017e622805f00c61ad4a44405f8b86147c371858528f2018ca4480cd016a017c23985650a4238ea067caa1148d03362e184bb0982197a05ac5c306ee02d40319489019e147c26080cd0e61033ea4485c30dc6161413790ba819b018c2e18759019a033a05ac87100c6522428f84c1019a170c3ac80b5019f073c34840b580c6522428f84c10a421cc2031d4710b86018c05a81f7032a24dc2c486e3019a0c7406740b580c6220c092406390ca170c29080630dde4a543b28fdd016a1cc2031c3af079207240318521008651c42e1869f05d624bc4a8836d11061acc12c8011146639fc1ab43af8a42170c1d7851e879314842e18759075f1b8c20a85848703065c63c43579db234f4747826113b10d560f0897e869f17242639390868b5594a2f41918fe605840c843338a2a39ac00943218fae4abc1fa4307932a36a402143058d6e1d6a181d20706dd0bf61a2814085e3167416bd4672a2210645c542cf863614c215dc31f17b90ace92792510d850aae1b989ac85531bf474042a1a4723fda127c25928863532125c5a1208908461da950a840b1ad407a41ff9b5235320f9c25f140d07ae5b58a8083c72af41168af883a72d2465541b78e761b7c1c441af983643d461f41ab86aa08720d0c67d02ea10ac5bb88710dbe061c3d88bbb0d920f2472c8f630d8505ae8f3957502d5067e5198e70833b06a421a8f48830b0794a5f871f07322eb44504167808e03e40cc81208257090c0084105a76246744b140ff8d7a4b3a07ecdd104c2418a07ad33d1ba103c61e38cf281df0aec3e540d98c76275a06bc4652305033e0f880cd8b86147c175875881933c646c7814d1f0d029e75e8ed904c634f2050c4cd0ea6440a04bc5f309c5021645a80d70fc100fe6cf85cc807313340624011819a3e546d080ff007e39846d080c900ae01c401c9029019a3e5400885f5010a07fc94d81af0392071c81690211e42025c225846708da40944c290230a460ff421b91bf103a0b5c164902f0d72406204bc0cd1f2a004401c90290bea02149d981fe810b05fc01f8e611b4200dc064805700e200e481480cd1f2a1ad4360902f20320b2c04b80850efe1e1c3f4830307a647244b481af1a1e40b204bc281051208d47e3408b824a048407e850c807f03347ca803f034200e48148cbd25b500fe01c9029019a3e540088da1007e07fc2fa902b1d5a055c06c8eca807f36840668f95038e3c840a480ce807300e401f80cd1f2a03bc0828da10116004401c80cd1f2a03bc08281fd01e2025c05083d3197a00fc0539025050203d415982b12032300417e8332820b029c81280cd1f2a071c79081cb205a148c01c84cf1b423a8c75681491d9604942ab8b8a81e303bc01c803f019a3e540f98da101e2022e8c5808b1d9600640a4813f1e4103c665e8011019a3e5401f803901de07cc6d080d507a6029c81284a900ba0acc07a8fc705560ac408240ef819a3e54008803903fe071c79081c9040200fc6d081491d9606cc8c54039814e4094254805d007e133c0668f95002232f40bf819d032e06847658f6901de3684751814902ae00e4790902b038e03c410281850256059c816819f02861ac43378210833f059c0e381a1033a3d840a1813f138a1ac45a38513022e2ebc8dd8c011539059e0e3921f136a040c4e28166830b03347ca8011038e08140de81bb205a408490f89b5077a040c0b3c76d0b9904ae1e98da101aa01cc65e812b07c24ca481090191ede0b2480b95f924223002095c04b002249847e3933b27ce0aac082d019180226cc80b40f1807e03347ca819d1d9636840ab902b01aa065c7b481a1014e4094254805d002232f42f8902d0e7e) (q (ReplayFast.packedGroup 6 0x15f404084ff029645840ed822b0222155a11ec13702223a5a115d57502821f5c280949b0a21076e5399161014e052c2be91e709fe09ec13788890b7204dc78d810b0c8203b411e8d5f00d2184c38382d31e1e0784806890d063651cc11581db1c0d0b4e1f7918b0b75076e05380ed0afa052c787860703b611041ad842f230e2df41698f2f07c63d0a2ddce2f05123cba2dcd161150116c627f80810dde20a49e98c47138515f627f89f682b7043c34684b7177102068b080a7029613fc2be815b081a04946fe8ded10761fdc04089e9026e0c6c8a6838d1d2e0e642b340818296458427f857d02b637f46f688450fea1eec206812528e60cbc1c68229064202040008083114e29a2040c081032607644564321a2c205043eb83210a01056e206812513de2a1453d815b1d2e07640a081430a02006491d457d829614fc1eb4567a7de0bf41c2423d847a2ada068c141172e00640684557846a3a5c762813703d5052e0a58aa289ef020c31044c18e5e3bd20a5c63b029506e645683ef0371052e320814a86430504190801925990bae000823505d63b0c24c8ebe85d725ec5b582431b0d099e0888117141105568638d7d09ed052e5c58bdf0982458403582670ace090c053916105d6155c6d58155029635dc3eb8d528acf04445054557a18e35f46994267a2c22c945ef8b8d06362e2c0358243044a099a2a0c1e117691306260863b17bd100e70b8155080506e60dc8e168a631f4c7ac452196d24c9c3b944ff872a1bbc8ac93c925b6450c00944c18c260e543779159279238cc26044e382e61b041938e1686670e5437791592792138c21090a90665138e96d817289830e5496786bd279208d48b0816b0006029c8b083e30fa6233a25dc0a707ca0f8c70b8db1280a464c45643ab82562a8a11ec137086614fc1d58f5323ce3be209ecdb12809029e32080a71c6a4584076823d15022a8c219853f026e04f211ec64101da1304053823d0e521b8c71a84e30d4a14345c6812509763a349a044e38c8203b40538e3521e245842718b2516822cd421985ab0a7e4224977909489c7190426080a70e521b8c27f850d0d1d130632080ed1c6a460c0538b8d097708d425d8aa30fbe2b8a25dc4331e6110b685b90c30c3240f2106cd591b46117422b9032814f38d48b08b3b041a029c11e87291c6a43c45fc8bdf181216ac216909521fa4f4c85c8e10885b2f7c5fc853707ad083671a820d15e638d455b820d046a38d40538bf90c8208b40768ff50a6e2f7a106c20d08231904210420d882208340538e3521e2190433e953d03660c4491e912a841b029c3e791092a79029e39486e3014e1a941f340a7971a1a9409282350c8208f48b080a70fae0832053c0a70d8217fa053c3f7014e4abc216423d898208f471a8117178108f625d87290dca38d48b08117047a13042908a9089831904394810b0dc64584271423d8e52042c3719161047a144432084c08a43090c2908010847b08f40bf811709761ca43728e3522c2148400882430d29148686384f78fa634ca11ec1170e52042c3718e3522c2148427b85310ba2431c3e982571b66147c00d802d07ee08f41c98d811cee143c5008a390d021d82298c52109ee045c25d872902161b8c71a90f122c2004412189ef0f324ef44bb85cd182a14ec84a44f7822e12ec394810b0dc638d48b083950d4a143c5dc85ab0a3e00441218a850a7613da290c11709761ca408586e321e21484352850f17722a7429d84fe8a43045c394810b0dc643c42878a3c8a3f1f4c6d983f089ff38d48b08243002235cc6d98fa489ef2fdc84a44bb8c82042c39486e322c212ec271c511098326dc79544bba2c2045c58c44878232284218ed1610c760c4418e8e1688db35cc22283111ab60f866af8dfb0a4637aa124c85d088108961168ae2822b04541f0824923be274a08ac225112a0f8439682490a5a19cc08a806523da1be47678f3f133616fa233c711071e2ddc1e38b5d2b5207447f8875687c315045f042499c42119c296824909de0f82233c5930a822f42124c2490a8216842c98a3e8493089402f852d13a24ef4085824900ca08a495f44638b4a29420dcc40313e2118c0a581b88807100c782826304c23ada231c9f12ab910ee0ca8124886f3e346ba81571d49097612e8d92885b10842588efc884f01ac55444198cfa08d2209d0691c390e061c081971839022e0458514881b045c34a440587d23bca1f6c26f21510b06160859315550b062ac84ef05820f9e3208780858351a416084ef0ab20f869e981751f850b06029839105810f5e32080ec87ab27e45418edb15310e060e28380856f35cc15b43cba5da10ea1e4c677177d0ee602f8b9885fb040417e409781ca025a1d9c54909fd0dde07b8fda86db01f472d43538b8e15f21a1c7111a750b460fc8650857b0e5c382427586863dfa026c0ad009906762cd828905162bfa09ec3ab21110456114880e81df00ec1a98a5e81db045409e80ed12ca224489c813d15b203bc5c0811716020cba08ac0ef0b3a2e02077cba1022a2d140778b0b073e1c0409e819d14562b0c15e8b9f05a209d45ca42d192ca15643b742bd833a2b0c09e8965284a2e820cec11501de1bc41c8819d173e09e68ac8042833b2e8408a8b4501de2c2c1cf80231716156418d87fa81df04545a286f1027a) (ReplayFast.packedGroup 6 0x25400a818b0362156c09a41b1802a26fc2b0418b80e6214c42c884b0f76295c0c589cf037206c403b84eb0b4a0d142408169125906e600a80770ab625cc0b481da831706e431f818a83b70d14498418b83162e2a0dcc44b031606c64b9805311c1062e00a8077068a15840b4805311ad055603b807326aa214c41f94488297263c0a5897922da26fa0a5c5971bda21143fa8169074a24e209ac07300ee4d548628972824303ec4e48169135604841ca81350b2a2392090c9ab259e164c04a40fb81f6276c0b486ef024213ec0878095225a04d40a588ef11c24c0c46b414b80e601c40f0811303161edc41f8e530c4224d209ac07300e224f443d88e4824305a41c68121177224f42c18f0d1326025409b81350b42239209ac07300e201d40ba94591e06125c70f412182d20e34377812122da3c32090c071021e24c404a8621225a237206fc175072a01bc039807700e201d4a558bbb0dbe324c64b8c49098a0cfc6b880df01c21b0a07dc9c101f60e341db857f13460484475817510aa21c49c5816f070e1d5c00382d10cc61f0a090c07300e2166c04a8f0d130e04648a5894281f745b48f240f9872213bc27a817501360346420897081733b6479681491b6d005e00b8a8e814f129c269409786d626b2049c56d047102362e08bd508b63c1a040c669171219b2031c1f301e9000e0f7800280a331ac39f4039839600e200ac63b002a104400a823d00c6052c8b08051010219043478a0527663a3412c808d012636c411a9447280a0c4445684bb05e6025c4d38a45229206c46af8dab08da0cdc5884093a2c2052c11e8051010219047468a0504b2018c36082a6811b08f400a868f00c6138c0764081828619049d94051847a005408780630296029c8b086ef0c8201449f791e705fa05043eb80d1172e27ec01680190792024c6a3825705d501463208051046a0c9c29083a880a3029c391814b047a0054347806322c21bbc18e80ed13f605cc6be92ef088a02644e68e172a520fbc1f186bd27aa020417f4015814e0054046850d0a2a13c408f805107ca065442d40518c7600541ca86ef22b2014400a808d0a1a145408f839528b623b48b0853129e208f4463408da2c2029c04680b90c7e055205cd161011a3d1409a408d8c76014400a916102960e540b5806301ae26ec153408196d6403429d808080a328dc00ac0f9002a01441938641084900568b0823d01f219044ad80b905f622742ed88ad2212023491e8485002903e607c80a7047a018c8b080fb0a2255d40dc88ad1a8a0ce207dc0fb029645848f3806308620484467823d06220b4a090c27b047a018c0a591611c920e4c16940fb814e09ec137814b22c2479c11e806307de351488481db04a618fc22482a681f3029c19983e907c60c8420f8359024203ec07c838486b34584053833306b2018c1f483e30ace06e21efca5b0b56118a190d16106660d641f6832100c606e405343599b6647bc31f8f4486670ccc31d916102aa029a199c23d00c6052c8b083330fae442496f82a68667018c8b08641119e0c868f385da845740340f0897a8173029c37780b9047a0f9c2778e2d0b9a13c48b0822b1be2094c190827b0a2908ae1f384f104562e3411a422b829608ac8b089b5054e018a115c22b25d10c860a59161136a018c19082a713ae18fc3568f4504a50c8623292e88587369c5eb95530a1d08f605386ef047a17dc2fc83eb25b508f611e91610c82029c19983ef06420b0c0a58f0100c61bbc3c084f109de4ba438a8359046a175c15380c3067318ec12c43338bfe0c84161823d0c820f7c3c084ef24a10c8616180a7047a19040a591611e02018c37780bf0182072c0eb8249119a18ec202823504b20a9a161c3950dde4b6c8a1423d8c82018c0a591610dde08f41ca946f03f245948a183210c0e0ccca1d81a701c20744062863b061a14c497782c3054d0cce32080ed047a54a419c8332847b4584190863b0c8208f488084472306111474680b1003a469c0928014879304942468323170612dc586432380d614fc6a4423d814e049437788ad07d61cfc20c80a7024a0f2445683ef083a018c0a591610372256415b83231ed608f4a58441d814e04940319161255a03848d3801b04ae06e21e4c641084219041d4c17301d90cfe4ca8384847b2dac11e833f026e155c28c8e9286b3029c1f58628867f25ec5b58ecd14810c863eb89b50bf10bfe762901315c10b4e4bd8b6b0d1a403211ec22d0c4508ae31f92f083b7018c0a580a722c20fbc6a2910904a6110415341358c76095a040c1371de2357a031d1610296020409a853f01da18fc29d84ff0b72076c5578f0100c627dc08894730fd62adc040814b026a14fc076863f0d7e2aac55c8dad0455018e81c8dbb1df627dc3f987b9026e0444031808314e5018e031819284571cbc29541db8b7202040a581350a7e03b429d84ff09de4f4c9de85b1082e1074085882901f251cc2c5833f0fe211dc41881db13ea0f2453841dba8d2224a09ac4ff026a22740ed822b06b2229a115c57d026a076c2d8810b02964584540831b0d1a51cc55487eb09d61fdc42381dd229a19342d183991fba2ad209ac1db072615f427f83210afa052c11e857d0296044474b8135115a029c2be811103b60a041e983e507de3bb476e82c90752200c3f382fe83b7))))) (q (q (q (ReplayFast.packedGroup 6 0x210c451893b0e3e2ec4449811482ef062408d817700861c5c31e836b04422cc45f6812b155505de38883c7280238141e694d50ffa569cacb869f186255a45f686f723da16645a78e7502ee2fa20c4c1890e2e0dcc46841899196010a0bbc1f109a905c61d7905682df01340da849a82db12dc597415b88c2043c1338155096e28fa0aacb151462056c5d2414f8ce6203a090c117285d047e14282891fa9047608e82870512332a08ecca7050a32a2084cfd10a4a0a1c7ef40f9ab0e049204eca83157e2a9455881370e4a16ac36a8eae812b0e34048c7110e120dbc046c08d0e1e1c4428f801107e60fc40718709012a02740d98091046a05ec6038b49048627f472840d18b92258204ec0e326ee1b8c0b789a116f623f204ac08d0dca1b24046870f0e22147c00883f107e61c2459f805f01c60764388870f012a2c945088a0f073a14e448185a316321d6c684834f05be2952046c3f107e64ddc117808c812b2fe40688aae811b02341f885a306090236384809d15761c3c38887090a3e004404e83f303b206cc046809504862b3c11682351fee43cc3a68309140d037e3a4832e813b0fcc0ec870f0e22147c0d98709011a0254008809d0486037c564839c81bf0fcc0ec870f0e22147c0d98709011a025404e801101a3090c59a409d87e61c3c38881b303b21c240468aaf18060e7204ac7090e221c3c603809d012a2ac43d98aac813b2cdc3d98b32812b1c3c3848c0717f21ecc29c8e4715d9023628f808d180e2a945728f85164d02361d58b2480ef12fc7c94075872a0ed40b68211034e06a4a14936080170edc3ad800b2a1901361e78dd9077a528c6a58711071a4f8c01a831f013a001c0268a2480e747140bb4071879a2892037c72b0e890006000806f11320252019c11d12e23854019406f80e6000403886f100ea01944c4806e80eb1f6c114808d124901ce0378071071e19ec7864071905e1f6c037807700e201d44c0859d00e6249433b8295094221f417784cf0e563a7c4ef4073930201dc039885126aa1ed40378071128626bc1ba88e6811b01c403a8afa80df2754000806f10ea226c068406f800201bc1e98043011a037c4e787130e5a01cc03b807513be478433988990caa214430086d109ba26bc18f8dbf20c2260206fc07700ea180c3398654811b02344e780f9113221cc000806f07a6010c03b807513aa180c1e38e190cad0236000806f07a61b1c021406f800201bc046800100de47844a980df13bd02364a086fb0119037e21f87c1022a45dc4e74095811a1be44cc408d8e360002037c953113204243ed807100ea01bc378837b124a0e348ac9597011a0a5a037c7b5000201bc039807700e201d44c0894311ce16740ba8095295631245dd80df0dbe325c64984c509ea1b2445c8307054a2532084c89910a221cc084807300ea26bc4ea84dd0da2073a084c899021208a43f68035274e2502084c17b000103e600080d1822a1c7a000c10900020344492400181f2077c08f80f913b601cc038800126be063c0c489090b2a167c085890527a223fa000c7b72272047c00088f728ea03e208fc22d05ea03e403880750522077c07dc7dd102247e2000c001011b08b4486400193b618ec068823513b61c34377800100e601dc0388075139e02347268e571c62510c72580fb1cbe186472a8641279d03ee33185dd08290236068823501f203ec0398077023e02347b38167070238a2046c0d10002358c046411f8c82276a046c821279e0234076410981f6254a07cc00111cd03461c793cb13b500064ed80fb00ee04849e480d1000226ac48f85990cee02540298979093e19044af400180024f2403980770e5e04242c7809500a6047c48c80f91261047e9e480010212163c04a80530e5e047c48d8677026623fa08fc1090b1e1cbc039807726aa215c4578677124904260398077124224f42c9809500a62ee49aa885322722d6448440f98cee529a002c117162d00060028001063e1c341c891f11cfe0dfc1af863b15bd021e3868ade800b4f24009800104fa0c7c38686ef00de0014553811f0c8d00161c881b080030c7c068839100e201d41c49591070603e41a48001000a0d347118e41029e1c9c7334001a79208d41c8831f07064f2406880f9068e0e240b8870d00261bbc03781090002153c019822726b2043c04a866c80030e4418f83832792034407c8349068e56445db8389002601c403a80870002388c0a48d20810f1c34037807700ea065c04380c50c12273c0aa8ed71f42054c6da4155a1da131c0c5859902a9062e03a900d1b163e0c0a98f2281f30c7c1c88389200a1c34377807700e201d48238e6526b223040cb904b087a062c4e040d182ea4f2400984f507221bbc03780f90e121cfc32d8095021e13bc0688dbe81f34f24009839100de03e40d8c10f02a9062e7cf90488297045c5dc413580be4ac2090c64102420e449678095026a16744c041358b2627fc4d7412187224b3c2ac8135130103ee07d89db002a15640908980826b167404a4121802a14b40908135108a1fd41d2814b072a16740aac095259d052e0b488d6826b005429681170aba0bc2090c59f02421edc89c883f02323f4a090c07300e2250a07dc12101f604d44dc8155130e052c0f0802311d5052e07d8121026a26e403b8247134504d60a581550b1e) (q (ReplayFast.packedGroup 6 0xc015808d17722d3451a8bc103ca1bdc9b59380811b000c01c871700920224702836b011a284452e8a1d13ee090c132812b14061f4c12b821f26e1023643f8119166a3f5c5fc4089809200e4087863d0236022403982911132566c00180390aaa00ac1ab887f030a2d32044c0890522228c40a88a110ce18f408d808d000600e42aa804917722d343138a34811b00e404480490c7a046c2aa810f286a046404685ad140502361488899107a0eca044c0490072022458c8b35090e079a044c0490c7a046c2aa80cd2a7101361928e14809300ac02680730d261d549b481d71c8a0be41c8804902ea1ec406280891d3e248c07081a88113034428b4049809a01cc044802b05f2000c01c807300561a4c3aa85a326d20e6408784a31d92012438d88a11136219c04685450bce133c74f82ef1a822b445b0872f2089023641283a717d102261ba88ca809b3814026803900060e5c0d08466809b00e400940498e36013444c4039807200ac0678291113202341e683cf005653d41cb82bd278e21340c381f1018a012404485e0819f53d402f80730d264da433c87550c1a171c1bf868903ee37741c88516811b023402f8e052b2e1674ab4887c811b017c026c9cb169e21f43978bb08073019411a8039280219f401c83cd005653d41e7805f129203146ee869900ca50dc1e382ba8073017c015807326d253d472286930eaa171c1a98127015e2572015c02b009a00e402f87110e8203cc2a481770e5e1644046853315c62c9433b93ec811b023406740f3819e0234015803900be1c4408480f32a723dd2084c0cf0cf200ac36c822927aa0192079c6cb2a72230a015c0cf0cf21b8434986670072017c36c80f309b63a7c015847113c64a3c01285fc8057033c01c80f300be1d0422581770cf21a4c38786e10cce253c23b87110056431c0848709180e01340b2836f022e14d400885750c32168c77591e709850596067803901e6136c74f86790d26112c38786e10cce253c388802b218e1c24322804d02ca0dbc08b90871dc650a424c8e7282cb17643a09033214a42ac25682d50d16209c41a84d301aa376a079c7090072017c27e870f019e19e437086930cce253c388802b218e0424603804d023628ec2108433206633ec855861501e504263848be281e72cfc1678be2819f0424384871100e62cfc01c86d9278e1c24388807300be1c3c60380cf17ea03cc02695ad0fd6240453041098e121c44039870f180e033c01c805f17ea03cc5a485b70e121c44039803900be13f40268683165501ce0018042809b1c245e287110006010c01c805f0db22d3c58c8bb10e5e45c49f68229139619940324039807201cc001804d0de61c7444c87ed0e222c649d38229175221445dc80430dc2019434986790cce11dc86288711761013601c80730e22042437989030e3a22643f6883d009a21c40328b43142101363e2804c82131bcc8f1408d8dc21b9404640f180164502067c603181502369b8874f138d01ce3848039178a27943848711167e0c6c55d8be316922bdc643832d16b2298489c8871074e2fc201cce9d0e1208da005c3b726ee0e34005805f03f207ec03990550eae231401c4073801607e40da800300be02347ab83b703f63f241c686e30dca36f41ae817d003200bc8d3848b01e228cc0cf80cf00e62a6c2148c94819f000c5fa8a4f0c66033c29a89a481e3017c1ae943d13c1002e0da83b7071a03c4a51905500163f241db80f1071a528c0da86a281e30edc1c6808d01e21c446ec816519e618ac13a40f1836a0edc1c680f105a21d5c005c00b203903c61db8fc9071a1a8a048cfd102121ffc734408d81220edc1c6808d26d102461f283eb01224da2052d1eb0521000e00182be812b449c38f40038006242c04a400b87de0232001c09528de07e415f8003001637dc2e2830f2a19002e04a82bf00060b740fc946f0bde002a001c1f928de0f045878002812b0afc0e480f104ee0edc9bb83110ee623340528d99012909de1db838d15360c4426f80a500e5025604a86a683931d741db87fc81e30edc7ce838d0e2e024417d875706de00d49f1831f01e2072413b928085f702442de424587be296c1228a4885e7026436142f185ca31bc35742eb8cee4bca170cb5927ca47e216fc707026e1fdc423914d29ee14a2169c31b28e607743f585a30fee1f343ac42a5879a1c4406287911a964ec20c1cdaf1a36060c14bc45701d90a56148889910fa5094808429185221c6c37c91e117c90a4638f8e0502290a1611a8064810b510c1708b4b0c5619f418888cd0ee637740e28d64800300040424253800215ea098c0010261003e000800e848f00043c742078002081a11ec001299d08be0008794844f0004434422180022072108c001231907ce000918e83df13343a9806683b7169c2d98b22836b1c240da862e839f07840ef8b5e83731c9c40241b58e4e00520d9c56103630054a0541978e4e37aa0c7c7270021062e2ac801483130054ad2417797e6013408d81078c822fc2052cfc92a1901360bb804d023626c40528065020e053e03282290cea2fbcab4814e814b0c045988aab17d20c6c8748bd1113202943f68bb11cc61f3c575404d8e2e046c26d804d072a07e4a378df7170a54242e28dd908f501360328229076e4ddc0268b31149a2f449d387f30fea) (ReplayFast.packedGroup 6 0x158c028863d08961ce436187d7242e4864198802d1b623c2c05d80db081a07e41b9878901aa004206dc05118c631a40778c6680bb014404c844b00b2047437786f1185a30f46208c1f187e036c255846b186e01742b18e7f185e176461191cd09a606f461988350592089a04cc11d00a21ce436186ef0de2026408480ed0dde1bc42b287be82cb33e467f8455186904b60288cdd091e336a02cc11d00a21ce43618165046a4a0c02c812d0dde2f8a096c6ef025a19fc02886d90dbe1bc401c8ba917ca240c4438a4307324dc41b2901d0085016602887390d8605941938185046a0a04941811d0cfe01646208ce1199209840be405980b207042918180830b132c96e418180a2341466c8c371982036c25582c704c208420b2c11d00a21ce4361867f0e761bbc3788165030202ec3159443053e0ae40c28b490072078c650852319b2098c61b41859972148c658418180a21ce4361867f02fb05f437786f115762a5c55b8f3f00721c6455e8899113e328443785230c3a1b4c48b417d80a21ce4361867f0dde1bc434c869b0d3a243c55d8a97157a350c4818aaf144227da0b2c0510e721b0c0b2862b01762a8a0b2caa300a21bbc3218059023a1ce4361873b0176510c14f82b9027611c41128c27196a32e46548ca7196232bc90981c1095634648df8912827701441dd40db80a2484c06d8c2c823b14b42fb80d08177047405d8c2704c2329205dc263017504760288c2d1952097c65d40d980a21cec39c821501b1044e028811d18a2312c1418c4e81f30144616845d19ad03ae61a8c37184e11e4614404581f230d40228c2681b3359c11a405181d6036402886ef0de2061c11a8c27169226f4084c565187d03ae36080510212440437786f1030e08d4075842126b62d240bd82aa8213014407686f10d82042421082f682131b0402880ed0de2115498040d9850208d406c40f9807a00ec65740d98502036436080f900a21bbc35b86430db61b6460c8c271692042431c82db057e4822084cc3d00a244048718c3b091e30d207cc05101da1bc40758c5908b63152075c0510dde190c37880eb196a03e431890e3198a33fc12f84b081f3014407686f1265503ae02880ed0dde1bc422a845b08be03ac2b28d0681d7014437786f12969036636080eb0502036416c80510dde1bc407c94330bfe043c5de8c17196e0a3c7cc8b4881f3046c02880ed195633bc2a4917a81d7014494640d980a21bc421080d900a21b6c37786f10e7228ec07c806501d6440433680510dde1bc451d81150502565c01c86dd19063e6442a8b4e81f30144076844f0dde1bc407c82870aca32da07cc0510dde1bc42b28cd281d732c41438cd081b332bc1438cce80a3498c02840d18dde1bc48b9824c80a3036402880eb07de0342075c0e31ac207f2028c05101b1035601d844b08d611cc23885f10226339c6768ce519e2148c06a83fd1902081c075921880a303e422586ef06e653ec35b8cf50212314c97c878900a233bc235847319ce33b406a8a8700220b6c0c3914482131bbc1b9810900a233ba084c47308e20c4c67640518e761ce40a881571902485c02840f98dde1bc41f7813a81b3036408480f902fa309c093cc9b024e05920bec0d90dde05f408486ef01f205ec1b941098e761bc497c8c1281f303e40c240d981b2042437881250db21b7c37780f3185e0cc41b983d307c60d9473f8c1b184a30cc6118181227a30ac14d8c27030e25ea084c6f1024a1bbc0848a3318350426079823f0de204941778291113e1f44134840d183503ce377836f01a1036606c86f1024a1cec377873901e6317c028814d06de0d2c62e40f38de252da06cc6f1024a1bbc07980d90ac6068c651815318e503ce36c86df0dde4f64181837281b31bc409286c10bfe11ac2fd86ef03aa487c0c2802d003208e41b980f3099a0c3c0bd8a3301b103ce37881250db61b643778639030e05ec07940f9985e327439d86f10e7204240a981cd00a203dc07c4185993a1cec39c8c2f0212054c91b8050827707e44be8ccc824f326c377836f0e761bc40a9812718c6073409d80f882fb061c5a44165824e054c91b8c62826b208c11741278de2054c0a68c5d027a31ea084c1091901046e377823503a5034639d86f10e720494068411388e611c42358ce719da10e46724109985e053464e40f3980e2d245198f2281b32d2463140d1a96e0142067c1131109026e277809a81131c9c7c3404985423fe2015c039178a1bbc54b8641023600ac9e38a41046a01ac6c78039178a1c9c044402b809200ac01c8bc500be2ec40678b4d002a14b409294b7175213ac5c68a41046a0b4c75e83671631033e51a804900be37e401c8bc50c82046c54b80890a5a52dc03581df02be1e843da87ed1e7251d41978161163223545204089809200ac01c8bc50c82046c02f8bb10c762f045d489cd086602241dc8135178611f429f90b4811310cc52082350a7e401a024cbb90092112c7f08ba901122c6454b8039178a00ac06c863b178227341218433011b063c81d4049807201245e2408980722f140448b4d290a0052044ca9700722f143778e0508562f0c3968bb9021e2b74753955a8093190408d4039811201cc1488899009200e4087959b011a022408a8902811b000c044803900562ee45a681150309022604480490072))) (q (ReplayFast.packedGroup 6 0x1160288041007a1ce4361800f00fe133401b85cb0d42031402f80590dde1bc40748d2d0ac611d201ec0510e721b0c02080070c7a0bc40db403b81e64a2459e403780fe003c02887390d86133402080070db61b6401f863d0dbe1cec378803724f6173492782f1017e0754200891d06ca020407995290ec500de00780510e721b0c00386df0e761d4c1c24007801e001c2c084c503a201040288739041e0acc26d8e9f238d001e00781d100b201040288739007a00dc03686c308ea001c01d80e9001e17c4157403b80ee00f401d8037008a01b439c80510d8619fc01f805d001e133417281d112660a042d18e7f02ce025409393d880db010401e800f03a21b64036403b808200f401b800f03a21b6401d806d897e137c26d86b510321d5c31a403ba4220164020800f00a21ce43618475099a001c07483fb001e36c4020921f00a21ce436184cd24221b6401f863d0dbe1bbc050857306ca002c04b40378de245e401f80bb007a010431e800f00a21bc439c846f0d86133401b8099007215ca01bc0510e72010423786c30cfe01dc01f80bb00b2112c00785a3006e33646608cb1058e00ec47a8281012900de028804108de3a7c322800f03a200f439c86c3000e01dc909807b007e02ec020844b001e034401b83ff00d900de01b803b189501b6257806d0eee205c93d856b08fd034601f80bb0082112c0288cdb198632cc62b82c700760a2447a407b80a201042378e9f001e074401e87390d86001c238804b105617fc6f94077807a003c0e8807b00821b6c3788739187601dc33382cd09be30f4249848f183230d4025882b08e210a42ff81af03322a2203bc03f008218f400780510de21ce403b846f0d8613342b98039013245e405d40998dde2aea03bc04100b200fc61d844b186a01dc05d80eb18861ad42478c3c80ef484424a8c18807b1cec36f80410db618f400787390cda00f40508382807b003c0e8807b0082016401f863d0896014437786f10e721b0c23784df00ee0bb404c80390ed60efc608952306d600f408d8cd500220a0408640998082014439c86c309b618d4007403f8de2010404c84db09be003c25f80510db21cec3778739007e034401c8eef04b6431c00d821505724aa40898af681a30264053c04109b6003c25f86df0e7617b201fc0410132136c26f800f00a21b6c36c873b0e72029c31e94430cd2036415c80b701a202fc0eb8757007d03461528634807f010404c84db001e12fc36e8255006242ec01f40a78d6a026602c8041001e168c028873b0de21ce4361863d250619fc785824128860ae400d8031041202546138cb5195232c47f38ca71956015c25482c506960d1c63d8cad037e34648df8429008a32bc48983fd0261025637786f101290166020800f0b46014439d86ef0de21ce402c863d08d21b0c33f80992506510c61382b9012b2d2401c809481330164020846b187e11a461e80510e761bbc3788099184a17fc2f280a707ea49f45aa40a7808211ac23480990bfe014439c86c303de003a04cc09900b253ec1f28c2e8133003c0e580510e72010423486c30c7a1b6436f809906ca0d8ca95409980b2014439d86ef1d56548a02cc04108d2016204acadb03c50176020844b00a2017466b810d197d0176020844b025a0434661848f19890166020805108ca11ac31e87390d86016437786f1030a0a7c4a78327017601742748051242601042258045017601b43be883900ba176404a8099014e33fa04cc48f02a2322a04ac151191101766808d0d091e342a02cc00f00a21ce40ea80590d860d8c0c2405988d20106020805d01da025422e809880830174076809500b2014439c86c30082448a04ac09500ba03b400786d90dde1bc439c94b3186a113c61b86b525de490430881151809025602e80ed00a21ce43618c3d08a6116461b80411869017604a8c3f001e1bc437780d3186e03b4a598c35089a017461e4095801e025406880d325d63402069c00f00a21ce469785ef05e5034604a800f00a21bbc37880d301a2017466f40d1812a0344069c0510e720bca068c6f10dde03b46028039001e025406984c90dba44042f7803e812b03b400785a30dde1bc421080d10132116c2288c051a0a17bc08780951e11026607686f10842034400786ef02ca01762f7855e801f1bc404c805d01da0354007842101a30b8c22e845719f1003e06880d500ba0264007805901a71bc42108d0124822dfc66340d181aa017407680510de2337c21080f880bb003c37786f10d52003c26d86ef0de2068c00786b51a2203bc68384b500ba33dc0e1805119be0b2404c80d30896015c0078d130c7a094c0848619007a331c123944301b204ea02ec6d901de003c26b84db09be112c06d809900ae014406886b50eaa04746888cdf1a0e344c25c80d3059601746468523038204d497b405d8dba0d249f7805c823b1bc437789751b5226541b540d1801e042426d80d0821311bc68040ef88d2003a06dc00f00b2003c37786f10d5233ba06ac00f0dde1bc43544099801e1bbc37880590d5230fa02cc6ef0de2068c26d8696801f016408e86d90dba003c67785f71a2232348e68e7f0eb201762c38750801f014402e921300ae026422580590dde1bc42b185d90bf603546408c7f191632441b984ab07ca134c64288350592003a06ac6ef0de2) (q (ReplayFast.packedGroup 6 0x1904076813121e200543848369079e0f3431d94f5163a04bc7ae86c109c245240628413005201f403c91a906da049c3ea8d2308ae117408f8e7c826300f411a412f82e611d4076401d8aba03b400e92e9037104b62ae80ed0ab21c24210863b139a06e42f785f51e99049e1068e171f9a289c5d5844f04b9047605b90a88237106c0064007800e05ba089c0070355043600382e88213001c3584107800e286a07cc007043903ce003935881df001c19d40eb800e44b2012c00700490086003802081d3001c9e340e3800e192a06fc00722b1036e003895681b3001c40540d5800e4f52069c0072635034600394aa819f001c8be40cd800e4cb2063c007265102ee00392da816f001c93c40a7800e086204cc0070dd901ee003873e80eb2cfc5fe8be30d1a2982036d237027e13cc289405d800e017402180ed00f601d403687c9000e2c9429e812f1136017c006809927aa028633883a681332b2c02f800d0e5e0282036c07b00ba01b4011803680eb001c02e8075044501ee02e806d008601ec514822280f7017403d80ed16822b2c3958b250a7a04bc44d80990143092c5084099800e01d203dc05d000e0e3c13c406d80ba03b42aa807b007201b44518815112e1fdc44c87ed01322d3458c90d7293a051ca394099807201b444c807f8b3a048203dc039168238f45e3406da7264e5a006c07b000e00341ca806d00fe05ac0768aab0e2a2cc45e8806b15d608d409b822d1aa1025e40280ec80db01b40b4807a812b111406b840e80f701ec5b040818aa203b203fc64100d901ee003800d00f64f1c575407b80da2aac11682f5050208d40068391259e190407686bd14c501de11682f515aa43aa03ac989008501b65f8807700ea19140368b61022a13b4555407580ea2baa03bcbef000e26240064075800e4f1c006406d97e2017615f8051800e1c52022c007188d01060fc9165228601d4928400d801a01941148045149a288c148400d801a041c076400d801a2fc45268111053a15540669588807b001c215400d801a293201dd21f14e90036006804102222f441918aaa801b01b403b870d08960174020803b002e09ec1bb803d17e60f3c1e694f5001a18ec49580c517a20924555889d04aa17fc07182a6807b010401d805d06ee01b401e844b00a2077c3a08aab00d6284c60e8249252e0f845e840778082014401e836921e237345f9806b0ca629fa036c53f17a10176092811100822aac0358d490a962ec2020c03d008229340ef8b60808300f401d8559024a09443938ea9183a48a469e844b283a4b64109403b949a2fa401d8041007a073c028805d17e604443958aab063e01b45da83d680db166c08887a10f4a1ed4953881314ae4eac14683d902c24c54575405d808201443a08177149a2fa45558551022215043d3886b174e56a2020c051007601043a0870902ee29345f48675166215445e99474808301445f980411496283418d839f0e4a28fa020cbf300ba2cbc59081110a76010202ecbf30ca6014601e8b60807700f45b0805117d600f401d804480a32fc401e803717e6011452682911142219c2cd81e5276a2f4201ec06d0c8a017401e805117e20a4444c87ed00ca08a41948319071a4f8c10b934d12dd01b601e803517dd017601e905700a22fc403288b1038a05c202cc12110c501460b4803d807a01161118b30807b00f45f8403f8d02301a01ecbd1007a0114598403d802a00fc2ac803d01da14b45188b1508c204dca3a87f300b22a4a022cd27096d00fe01e80ed002a14b40228051007d01663d28acc80a32cc43468a4c808b00f40768b21179e28fca3a81e102221fcc3d28bb5153d01062d586ff0e56166c0f0868d14ce4f6c43183990f6a1fb4419819306560584a1f831929d62b1a01fca4b165e0444a3a81370fe61e94213815c807b0054225855b0aba05dc0ad8155007a00fc08780150a5a1caca7986712ad500fe00a855b0aba055422581770e5614b45908bcf147e0c6c3108a15093a140a01ec0150ab6157422581770a5a00f40aa815b007e010402284e703ba2cba022c15b02aa564c06f822d158d01060878bcf147e2e940909570807f1d040878baf048a2f44067816c807b27cc54f8aa9019e2a4a01dc675006e0a54142838f006e0a4444d831f007a00ec08a8a19075a0f6c248873280770a14032831f007500f6032831f029e00ee30793a5078a0eba01bc039006e38141e395a729aa1c44618869f00ca00ec2e7800708561b5a01dc3c70ffa0f347029437068500de0328043007208d445586930cf6017c05182ad054616d4306400f88b203b2003c6d9006e001c00786b50ead003e0538036800f003c020803709b602dc26f84bf000e014436d86d90e761bbc37887390dba075c0338dc11ad225742e783cb0072162c85d803106d6359c08d4037800e003c02887390dba1b0c01b858b00761d4c0eb924e807700ec01b80510dde1cec1fa803f19d653ec1b9805719da33546718011193a129c130800080771b7400380370b16003c02887390d861334020803f00b21bbc37881cb21e64a5c2f886a10ea611d468181f11b3200ea01bc00f00a21ce436184cd0082001c01f805908961bbc378807f006e00f435087530b96017c06280c7008a24cc0d185631a1a30fc6638cdf1a0e33dc62d8c9904c20b1c25481bb133d) (ReplayFast.packedGroup 6 0x4ce6e8908302224232098cd3d02223b8a00ec01d026252da00ec39501760e5408581f9026600741fc86ab228e000a00ec30d03f20e540d3891522860c54028943b2676023c00e8002826707e42fd8395017504c60c58002825b3fbc6c7810d1fe5049e84985711ef5047e2d5831b026e41c208cc0550a1d04560e5933081db1134076411388a603b2088c45101d9043622a80ec81f7116c076406980d203b2078c45d01d901ae03580ec81d7152c07640d3889e03b2068c45f01d9032e29f80ec818b10cc07640b58a6e03b2053c56b0bad00362c3800c814b162400640a38b160032050c58d0019026e241800c810b05d4006403380661f4a015c02b178d020e0928a1e80670b9c089400b80061904384800b00ba00cc01181b2806700cc001867d00160e5c96740338736002e02f805d007a0214005809b00e203b400189d7006608d45b6898d16ca28745818ad109a2020c1218fcb1ac6392a019c07101da026c01e808500be01744eb80a100662bcc5fc8a5d03ca0b82050c1eb14222cd456581e5010619dc17a80fb053100ce12185eb15de00cc571409b810a00f402e8a8114e627dc27b8aae8127017c55b400b81e2002ca8686bd01a50216038805f0c8656a418f83c70c9e1ad40388e05007a0f34388805f00ba2c7404287270742027c6d380f8810b03b43218015040208d40428230811b0494100881f296e3aca042c22b152901d6384800280e73ea43938fbc80e31904001406f8cc24f62032c0a70125017e31d800280bb01e4001400783ca04b2001c003000d0156277800c80870c7c04c403992b2095c3e98f10800700e41c880df000500e60018285071e037a001c03d00060a1201bc6490019000e01b800d0006478444d80a101a900de00191e1112e435401e8175057e010c038841a800700f4001805515f200e4006811517ca1be438c88a3102a00dc20d91e907324b9c5b940398006035433883911906164c052803900061c5c02e80431682136c0fc86051bee2f940658bc68073004c33e803901a2010a01cc0030026017c148831f112e00e486a806f00ca003420d817500e30e649d686b280df0c7c01c82911132320cacc8c0c80cb226c1cb813907b611f45f0405f8006004c33e80d114322ffc8f088991906010c18f887d0073043c04d90d8806f0afc02140038072000c3e780130072000c3e780730522226c02f800d2b2e0e9a001c003006d015603789f700aa0a4444c87ed00ca08a411a832f023239ec54b406f80aa03141c88ab90e5a0a4444d867311220e9c2ce800d152e028c18f884e80ab01540bd822922e22a0202ac043150203141114045a7760032020c585001900fe684800c806b1ed451a8bc703261caca1f403388961c242198537139a0232003c085000e00cc086800c806700cc5308595000e303c0228af700de2dc401f8035167e1cac0934033808a00cc5fe8023026500ce003806f16e200cc529800d007e00d459f8be3008214b4075859302c215da01fcbe300aa00342758007007d0156003810c808b001c0868045181600340038054808b01bc0228b7080df00f4003811f001a01bc607405597c6294c93b403f94a6439c605400797c601d4006807117fa14ec01f8a5900aa2984088800716e2077c18f83c7026202d457e8155178a1b3c277832b2a26153203ac03f00e229645fe805514c204440038b7103be1cbc2b7812d063e0f1c0b094eb15ed01c602a803f14c204440038b7103be017c042800d0e5e16540aa4055807e29840888b3f00ea017c04284c1001900fe0628f5700aa004c1c88007007e01c41b8403f807e0314605848917c616a41c8852f167e05ac4464055818a00fc006872f02fe053c2d48bc5169e0154adc85a32b522cfa096c14714ca2bfa003c12d15ee0f4c3a083b7000e1ff4005813b167e301ca868a61047636cc0418abb169208d47d8410d82b6047c5b8838d01be00f4277803f15ee298404185a115ae2d240868335065e06442c5415b978a0214607872b007e29841398be2823f047c6074155a5462bf41cc818d0326058453294ed15ed043601f810c826300fc5308147127e2bda01fc03f0066303c02f8391034204c201fc033023e2dc2019c03307a600f401f4033807a0e545fe89dd026613bc0ba801310824acc27a8032807f2dc41ca8af7007e07e459f831b15760dbc5ac83f30fd60e643fb914d17c5053e3e78a60828f1cd414693ab0f6e1ee489c8813065e06741ee4085807a321a01fcb7100a22dc48f48b71072a277400680df0276302c3a0905707624f8c18f8a531cfe058413680850af240d401f405580aa2f1209dcb71072a2774607813103f201ec18b83b711f2543209ad51b001903ae5f1839103f203ac82b89e7034e10d49f38b3f02161aac18d8399229a186c3fc41338bb204c45e2859715ee045c643835514c104c60628012825b0edc00588cc824f04cc55d406f95762bdc5a482f517b62cfc18f812700de2982093c72b07220354338859300ed047e55d803d15ee321c5a482f517b601bc59f829314c104360888a60818b19e406a407da10241ec2b88f7680f304b40c48079079e01f43cb9289027d01f61e3914921e201e402f870900fa22b4204810d2a0d01f61e3914900f2190403e80af03ee45247ee80790c761a4c3b3842080fb0f3c9f489a080f3)))) (q (q (ReplayFast.packedGroup 6 0x153c13e8668815f108c058803100be110c0f7812f0d6a00ec0bc8391071e02bc07080e7019e093c0fc40cf83de02c4018805f0886108c09786b5001600ec0bc839102de0554016801b02520e3c11a80af06f2033ca788259069622b2067c179072202c4018805f0886108c097838f03de1ad4005803b02de038407380cf03f308d4347817e82f302c4018805f0886108c05d812e82df02c4056819d034217540d5868f02f1039e058803100be110c073816e83e703440898dc6807713842ff400380760344086800283e3078c0dd897b1c7207aa0f7c03101621104072816f9e8a04ba030c5a50b662ffa00ec061003a385a030c4a51f9a0a5c030416d9b0605bc7e0407380be0252001c073000500ee0b68002802b005401d41ed85be000a0f3c0150aa507965098002832f065c0014087810e000a0f0c0152609077600a911a83af0b0400141d5802a0e02082c0150209074e1ad8002839f00542a141cd924e000a0e5c0150ba5072600a881e8387005453641c18fc6000a0dfc015096506f600a9542837700544c641b9802a27aa0dbc01512d106d600a894a836743c400141b1802a4ec20d7c015233906ae00a884883530054a6d41a38aba000a0d0c7230005067e3908002833b1c3400141998e16000a0cac55b0005064e00a8a8a832300545a6418b802a28720bac01516c905ce00a83d082e300540fe4169802a08020b3c01516d9057e00a8b0482bb005458141598e4e000a0aac7290005054600a8ad082630054535412d802a2c22093c01516e5045600a8b748207156400140ff97ca169c5ec4035806a28d207bc03513dd036600a8f28817b00545ab40b5802a4cda052c05502ba0462033c00d01461314033408d80162af2044c071011a086c0a88089220219840aa4089800602247d5808d0436054405a85590be210ec09380a4816b00540448fab00e2023410d81510ac20804a6d850702ea065408a80a2811b005400180891f56071c6e58e7f242e04fc772802d004e0064017810302ae42440468559133a0802046c0891f5601c42b085f1001a049c880911f02a902260388dcb02b2054c6b790911dca048c07b8097243e440473f9237024e030401f95290881004e73d801280f3000c296872700e6284c0888fa6802701c4009807900aa1e0203cc003002a1564100894703c608d404440138006015403c87990f9e004a03cc003279200540858af916e62af417a8abd045a013619787f10fa209ac038806a80270054026801280df005460e81cb014d014600a8368806b2a5c00a800300a22ee403c89d117522d3432081df019601aca5b815f007a1e8401a8adc80a300545d485d900e202d42b0808c808b06c4001401d82263f3200ac003002a1c9c0018045002a014400e948480a3000c320800302d202f4028806f008a049402f80150a5a34f40418ee3026203141ea40bd800601bc02281250179020e06b96111dc203ec7724051800601bc022812500a2020c54880bd8c8202f2041c05100de01145174051800619040018051008a01bc09280150ac2007405e405180a201bc27c40518016014403780450106000c00a852d008a10347b28e4e818f3fb420b8d8f018e03ecb088ff28193059c05240c79fde3fb40888d8e817b01ac69e40b98886025a04ec4212102373c03584b080df000c0388395008a00542b080ff017901b669e810d1dc5011600180150e4e01140c8806d2936000c036804503220e4c96782b1105901b6028800300da1aec8f2406d80da000c02280150ab618ec8c18361046a002c28585050322062c1e9872100de03643eb87a30022086c04e8e01180205cca93812d017240340f18de90b5e3494163828903e5027635e80c680db000c31d804501ae0054386855b0a1614140c8818b00de351407c806d0dd226dc8ec406d9116000a022c0030192011431d80150e4e06442ad818b001607d403680972202111c22280c1005e1f940b8406d8006062c00a855b03223ba4001809d002a1c9c06486c111be01b49ec409d80060054393863b2c22002c36083f7255e1f4c04e40c98016000c0c8818b002a0324884855b0c7609bc2228727247a025a064c003002a156c31d819104de111413d8727012e05a48f38257013b000c00a8727002218ec0c8818b0a5a1b0435a953d046a0fdc6008399019202743af822b0c3201ca0b4c1690005059e0b3807c8323000c0c58022810b021432c40dd822e048406e409d97be2ac429d809c831f355c6e380f50a3a2f7a0c6cdc320ee0a5c0789075230641ca0c4c423012d061e0358dc6830b370c7f5826320b5059e43b811102cd0606001863b088d0206040843082ff000c00a820103d905f66e6907f022242220bdc055008105de05f916282eb141c0ca8127008105ce6c78f1902923af2096c10d11d23b8a037c23500de39fc63b897b025905c6093807d01f621da0b7c2971f7505b65098d83022635fa0b5c12710ee04340b3d08b1ef215c484240ed81da3714086907881db03b407d8dc682cb04c47704161a0e6044483a415da15214320a8cf3b212205446e54081810240320adc0d11b8d055683e8dcb0222421a0a7c81527ed026e2fc8607014d007e488801e809b0e448d6808500aa028c026884101362672093c127211d051e04280a48277167407582d68273355c79e82971e6d) (q (ReplayFast.packedGroup 6 0x185c33486e7001900460088031000a002400781a300be07346008419064e08d4222808301d21ad4048848c80630104004401180260024002800f0346017c0e686c10d7a00440d781cf006204fa008c00500121b04009800f0346017c0e6819d01d20c2c246801106a2095407781888023002436080890d6e003c0d1805f002203b43ec8032802300140088009001e068c02f81cd01ae4f140314013821600e40048005001e068c0e693d90bea004a01cc0050012003c0d1805f033a0c7c0774033800a067401780428013017c004402f8212001200cc0bd036a23ca009c421012d00260388009005e2f940938bff03d2003c2b08abd00d600cc00c8061002500ce00780d91af500be004802f032602f40ba806b018a16ac6e792ef1b8d00be0078561000a067401781f502ee015407c8fbf00ce0df473f80e2805f003c2b08009000a06742968019005e2a8c5ec80ff00d607a402a803f03ca01940e28d8f02d207740d482bd044900be06280610b5605ec55793cf030d006600c8faf03d22abc0358dce803306a46e7844700d6422c0628aa28013003c5ef8bf902ce302457881e90b562f040ca8ab700d635ec06c8dce800b01c4002800f001206f49f789b500be002c8f392af028605044aa80ad003204046d886b50d82300455e804929d6196404781f08013001402f8009000a003c04493ef136a55d402f80ed0246067c06d80110fae000c019802f104231dc2fd81b912ee01ac0554033811203b40d2800d104205aa018d11f012d00be0b580a080131114223802f01820512002c05f006600240078031032a043c002806d00b202f40c8913f001e14b40af87031bda20ec01c90d5108e00442938619135202e202cc00900620014036800f032a043c296805903d217a4431883d00ea29f46f68a7a80eb003c29681e90bd2218486a8e5d01190166004803100da0164045807d17be047c03a408b801e065458c4059801200c4002806d001e0654087852d00b21e7203ec009006201b403e808a800b0024018800500db003c0ca814b1772043c296806c800b003c018819500660014046808b8012003c0188195021e022c05e8191015e02e6005812c815f003c296831b0e0e139c09b8ded122e20ec3fc81ed0682090c08a408b8012003c0188195021e022c03ac00f0062065405780750a8e00aa057c009001e00c40ca810f015e2f7c25b8bc8815f00cc01c812a8117003c0ca80b9011614b405740b980162c7a057c1e91ea21a0c06e884504c6053a045cb2d162601d42a340058e5616ac05e8bdf000a01f458986250cee03a4562407d84860e7c03e8010800b02f453e8005152100c60198009001600c455e872b011603a47b280af0046043c258887d1fda22ec80681eb03761fbc55140af806600240118420811700c4019800f046a0c9c6d887cf04e212c46e28f35029250147704031806600c407482348107025ca6f86c280630024019803118021af406a403184b2095c0618a0500623d1405c403380be003c019800902d20654041827b04de142c44e8257088a025c03c80c7002206e40f3825f0409020e004816927b100ce0388009006501f63e98db31ae60612036cb3528562f62019c561001d002602f806d001e040c019812500ba00246bc81ab03c101b60078103006604940d1805d00fa34f4041805d001e040c019807d024a068c03680890bea4f6203ecae104ce0e7c0e5403380660106007810303461082019c00f0346010404480970066440404585f1028e003c0d180972202022403e8dc5091e372203ec00f0be202240d180fb00fa07544d6408b872201742fd8135034e13240e880a680831aec06a403b82c2370a019c00f0206068ca94803301da017c2224033801e068c330400f80e2033c020800f006617cc06989b502c500ce01e800f0d82017c74680d3011600cc0628235007610847a285f91e66095c1538ab6806700f400786c102aa1b8c02f8e8d01a608d401d8f730065022e01e800f0d820554371805f1d1a034c844808b015e08d4019c033154502be007805f1d1a422c84481550dc6034c057851b0b663cdc9f7800c801f017c0448071001d022e01d81f3011500ee01d817c815f02bc067c15503320342057c0af03320552057c1b3181206cc55e80af019e030c0d98abd00e206040aa819d04ae35cc7a2803b1f49033e067825901a706740aa40cf83662af4057c011048606cc0aa819d1681024600880fd01ea186482e4041815e06cc02f8155001e1b8c0ce80890d6a1aec746803b0416281421093b31e8a26dc008817317ae18d40a28239132e06340208139031e300419b8297157a076c8454033817a06cc600944300660adc048818d158a0e7c57440af80be01c406880af0d6a033a068c0710d82033e0078088815f01c400780891d1a05f435d8155033a02bc0d9820b140a10849d982330f1605cc4008a82815f46546b98fa4801f003c05780d702b64222007c0cf001e03446e240cfa0fe03ec6e640af822604346e6408b9ee6022201dc03b1b8e03c483c403b81a60a5c6e2402d807600b406881131ba500ee6ea909b052e4282016cdd7021a427200dc02d006207bc00d803b00461094045402d81ce02c4018805f088607bc005803b084604bc07086b502f20e3c1c8816f02aa02bc0d5834703f100a601680290036) (ReplayFast.packedGroup 5 0x5c06081ff020a143c2798027007600540c1897b086e100c0dc4027801e0f1405f831f005e0d9402f824e803f00cc28784f3027e010200bc00b0066009c05480b3003e04fc00b804182e222b2008c05d006602b40588e43014e0154008850c805b0154019850d080e0292002c05f012a00440044001801e19fc3098051007a01c40008005046a00cc0658029005a055c07882971d820184800402d807a01440008071019600a433f8613000a08d433c8033009200e401d92c91b2210c43618743036e3672014c225154500060388000800b0c7c0164001807a0144000867f046a00cc0358d9b0c260c7c01680590449000633f80510cf200f40198613063e00b40008059000a018c30c8399005236aa016c679005e016c06686c30362110a000c069007a08d401980450d021a1434386fd000200b401c8031008218640888f27206e05240308ed2808308d4803903b008206ec483814d232e0f6411e879a8003015c02886790cfe00f411a8033008a1a1434386130e820e643a18001200e42f40dd83a304421f1c483903b288619ac2728d4c80030e6402b80330c2619fc30c80c5021a00a481f842d0d8206dc80f80011f3500a60149443007e080c3358d4d07221b9c4b5800714dd018e0028dd70c3200e46d5402d8066184c016909d1ffa1b0430c9065206246d4a21904e80c3004488e4059818a032c6f5405180e21a0455c8681007a01ac11a803315ea08b45f080cb1b3501266c486191b290116198800e800b065c0024043810e0012020c1d3000900fe13a800480770d2c0024039868e0012019c159000900c61a48004805f0674007401382d201bc0e04011800a068428490a90816026418f80448007000c0b6400f80a20012006cd751f1a03c47c54007800e017400694b7050204940388235001e03dc55e80eb0e5627dc2cf81df0022004c14582892735004e00281591d8900462cf81df07ba0484406400f850208d4038800d296e04940358d3712f629040ef80eb0ad247e2003c00d296e04940b4800700220a04115800e80230a0411a822d1d49001e1408235021e06e46308ea512f6001c806400f82d20a0411a81c91d4900360c994b7045a0cbc3f98843032202f4a4a818a801300140ac812e800b002c002800f0012068c0e6805f007200440188165012e0494a8e9529027a17bc35d86b509b201ec07480c70266066c0f180c9013a185c3a1800d007644bc01740118012003c0d18005039a00e4210800f0012001400881a3039a025c2fa80790962054c6e24011800a002400781a300be06740098e7f00620044a21835101de025c2f786bb0d6a136406480f3020e))) (q (q (ReplayFast.packedGroup 4 0x167c0ef80dc800b393c36686cf28c1000e038803300160034001800901ca001408c801303ee008a004c033001a000c00d80ad002a004491b80170012143401180e10dce13cc70792330071005e007800d00060054019801b002e0c7c0178509009e02dc4c5802c802b00cc0068003015a00bc28786e7004222b2006c03300e5000e0018053001a005400c86bb00110066007831f005e047200ac391001e0c7c019802f0a2a06b405b84bc801b000c02986710722003c18f800b006600bc0ec805f008600fc20c839900620f0c05a8025001a145405b8f45084a00f405d86790096007413f8abd03ae20246948130801b014c01986bb0009000e007831f005e005413d800300be07840b881bf038e4f32001c015001e0c7c0198003006200ec1bb8e7f222a473c1c594eb009e011c08280090d6a05fc065801900520032001c033003e009c02081c90005010600f8027002a09ec00b802d0dce13cc28488f11c1e48cc0238039801e1b0418f803300be00f435a86bb010205fc01c8203013d00b60198770804f002c01981c301360b0c02a802d0145007e00a827b001e0c7c01780bf078a0d9402f8254802b00cc00f8015038a39fc4564015801e007c1e280bf063e00bc00a805f038e093c1b2401580661454007831f003e0f14a758235056a) (ReplayFast.packedGroup 3 0x323a002c013000a1d1c03f88ba800b004c08b8399023616447b28004801f003c00881170022005419787f3108601c409d4015802a004400b8399045a0e4418f80850e7a037c57a401780021bf41548747117622f43f6886d022e0cac19786d326f9005600880010dfa00541cc81bb022e182a00ac1bb002200540ae8117065e1fcc42180131da2046a00ac01100021cac18d8243179605445ac87f505d5004600180010322005c0088014802f000c54b4015802a000c4e5401580060644000872b15ba2c6417a8391063e0aa403b8593006d004e03880ea8023090c1cf94e3067a22f4369861e801b064c1cf8a808013)) (q (ReplayFast.packedGroup 2 0x16000800500be2972002c003006a0014000800901250016000805f02cd000601e8003000200140038a72800b000c0008035000a280c0a880710013004c0358008800b000c003800180060004046800b15f200ac09381e3022e0bd402640018dfa0004008800f032629cc0028a81001a38fc5ad828b0b3a) (ReplayFast.packedGroup 1 0x7100be0004001800501d2000408b8ab715e608b419787f3108604ea001c0031781)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40646 : (runProg 6 (evenMask 217) (s40646,get4 s40646 0) p40646).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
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
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h38 h50 h64 h68 h76 h84 h90 h93 h102 h107 h110 h114 h116 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s40646 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3609,Z7539,(R u1 Z4 1)⟩,⟨(R Z807 u76 76),Z4927,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u1 Z1674 1),Z5848,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2507,Z6885,Z2507,Z2507⟩⟩,⟨⟨Z247,Z3822,(R Z7745 u28 28),Z247⟩,⟨Z1076,(R (R (R Z5096 u50 50) u84 84) u114 114),Z1076,Z1076⟩,⟨Z1911,(R Z6194 u28 28),Z1911,Z1911⟩,⟨Z2836,Z7018,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4154 u84 84) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1205 u56 56),Z5435,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2159 u58 58),Z6614,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u57 Z3031 57),Z7167,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z653,(R (R Z4567 u50 50) u114 114),Z653,Z653⟩,⟨(R u93 Z1490 93),(R (R Z5666 u50 50) u114 114),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2336,(R Z6787 u68 68),Z2336,Z2336⟩,⟨Z3373,Z7398,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3649,(R Z7588 u28 28),(R u65 Z25 65)⟩,⟨(R u65 Z853 65),Z4987,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1759 u102 102) u114 114),(R Z5963 u68 68),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨(R u116 Z2640 116),Z6903,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 Z314 7),Z3863,Z7787,(R u7 Z314 7)⟩,⟨Z1106,(R (R Z5158 u84 84) u107 107),Z1106,Z1106⟩,⟨(R u38 Z1948 38),Z6322,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u120 Z2860 120),Z7061,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4227,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u121 Z1276 121),(R Z5473 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2204,(R Z6719 u68 68),Z2204,Z2204⟩,⟨(R u116 Z3105 116),(R Z7217 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z692,(R Z4614 u107 107),Z692,Z692⟩,⟨Z1562,(R (R Z5697 u50 50) u114 114),Z1562,Z1562⟩,⟨(R u62 (R u38 Z2368 38) 62),(R (R Z6808 u28 28) u68 68),(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3433,Z7428,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3712,(R Z7633 u28 28),(R u1 Z41 1)⟩,⟨Z921,(R Z5022 u107 107),Z921,Z921⟩,⟨(R Z1813 u107 107),(R Z6018 u68 68),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6934,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨(R u71 Z331 71),Z3886,Z7843,(R u71 Z331 71)⟩,⟨Z1128,(R Z5192 u84 84),Z1128,Z1128⟩,⟨(R u71 Z2013 71),Z6422,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7088,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4347 u50 50) u114 114),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R Z1365 u28 28),(R (R Z5498 u50 50) u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u12 Z2252 12),(R Z6740 u68 68),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3211,(R Z7256 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4651 u50 50) u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1589,(R (R Z5774 u50 50) u114 114),Z1589,Z1589⟩,⟨Z2429,(R Z6835 u68 68),Z2429,Z2429⟩,⟨Z3495,Z7479,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3758,(R Z7693 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z976,(R (R Z5045 u50 50) u114 114),Z976,Z976⟩,⟨(R Z1844 u52 52),Z6111,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2758,(R Z6961 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z364 71),(R Z4087 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1167 71),(R Z5277 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u120 Z2076 120),Z6522,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z2955 121),(R Z7129 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z599,Z4486,Z599,Z599⟩,⟨Z1391,(R (R Z5626 u50 50) u114 114),Z1391,Z1391⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6761 u68 68),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3318,Z7300,Z3318,Z3318⟩⟩,⟨⟨(R u12 Z771 12),Z4702,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1635,(R (R (R Z5803 u50 50) u107 107) u114 114),Z1635,Z1635⟩,⟨Z2461,(R Z6859 u68 68),Z2461,Z2461⟩,⟨Z3545,Z7513,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3613,Z7549,(R u1 Z13 1)⟩,⟨Z811,Z4956,Z811,Z811⟩,⟨(R u65 Z1694 65),(R (R Z5856 u50 50) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2544 121),Z6889,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z287,Z3830,(R Z7750 u28 28),Z287⟩,⟨Z1088,(R Z5120 u84 84),Z1088,Z1088⟩,⟨(R Z1921 u102 102),Z6210,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R Z2848 u56 56),Z7039,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z436,(R Z4163 u84 84),Z436,Z436⟩,⟨Z1210,Z5442,Z1210,Z1210⟩,⟨Z2171,Z6642,Z2171,Z2171⟩,⟨(R u121 Z3045 121),(R Z7192 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z673 u30 30),Z4584,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5673 u107 107),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6793 u68 68),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3380,Z7402,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3663,(R Z7592 u28 28),(R u65 Z29 65)⟩,⟨Z864,Z4995,Z864,Z864⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z5978 u68 68),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u116 Z2645 116),Z6909,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z318 71),Z3873,Z7800,(R u71 Z318 71)⟩,⟨Z1110,(R Z5165 u84 84),Z1110,Z1110⟩,⟨(R u7 Z1984 7),Z6358,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2866,(R Z7072 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R Z491 u90 90),Z4318,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5477 u107 107),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2212,(R Z6724 u68 68),Z2212,Z2212⟩,⟨(R Z3120 u128 128),Z7224,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z702 u110 110),(R Z4619 u107 107),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1574 u29 29),(R (R (R Z5755 u50 50) u107 107) u114 114),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2406,(R Z6813 u68 68),Z2406,Z2406⟩,⟨Z3441,(R Z7446 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3718,(R Z7647 u28 28),(R u65 Z67 65)⟩,⟨Z940,(R Z5028 u107 107),Z940,Z940⟩,⟨(R Z1817 u107 107),Z6038,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2731,Z6942,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z335 7),Z3927,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1137 7),Z5215,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2021 71),Z6438,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2940 57),Z7096,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u12 Z548 12),Z4366,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1373,Z5609,Z1373,Z1373⟩,⟨Z2256,(R Z6744 u68 68),Z2256,Z2256⟩,⟨(R Z3234 u64 64),Z7267,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z739 71),Z4667,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u93 Z1594 93),Z5782,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2441,(R (R Z6842 u28 28) u68 68),Z2441,Z2441⟩,⟨Z3503,Z7494,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3763,Z7708,(R u12 Z159 12)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5058 u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u116 Z1850 116),Z6126,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R Z2767 u125 125),(R Z6982 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R Z386 u68 68),Z4114,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u71 Z1174 71),(R Z5284 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2089 57),(R Z6543 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2962 121),(R Z7134 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z625 u29 29),Z4500,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5636,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2294 u76 76),(R Z6767 u68 68),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3323,(R Z7322 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u12 Z777 12),(R Z4906 u84 84),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1643,(R (R Z5817 u50 50) u114 114),Z1643,Z1643⟩,⟨(R Z2477 u64 64),(R Z6864 u68 68),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3550,Z7518,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3617,Z7561,(R u1 Z17 1)⟩,⟨(R u1 Z825 1),(R (R Z4960 u50 50) u114 114),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1701 65),Z5864,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2556 u114 114),Z6893,(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨(R Z297 u102 102),Z3840,(R Z7759 u28 28),(R Z297 u102 102)⟩,⟨(R Z1097 u30 30),(R (R Z5148 u84 84) u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u38 Z1927 38),Z6222,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u120 Z2852 120),Z7045,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),(R Z4172 u84 84),(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨(R u120 Z1223 120),Z5453,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2186,Z6690,Z2186,Z2186⟩,⟨(R u121 Z3057 121),Z7199,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z677 u30 30),(R Z4594 u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5681 u50 50) u114 114),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u62 Z2354 62),(R Z6797 u68 68),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3386,Z7410,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3675,Z7601,(R u65 Z33 65)⟩,⟨(R Z887 u50 50),Z5013,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1771,(R (R Z5991 u28 28) u68 68),Z1771,Z1771⟩,⟨(R u116 Z2649 116),Z6918,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z322 71),Z3877,Z7811,(R u71 Z322 71)⟩,⟨Z1118,(R Z5173 u84 84),Z1118,Z1118⟩,⟨(R u7 Z1992 7),Z6374,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z7077,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u12 Z497 12),Z4331,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1341,(R (R Z5482 u50 50) u114 114),Z1341,Z1341⟩,⟨Z2244,(R Z6731 u68 68),Z2244,Z2244⟩,⟨(R u62 Z3181 62),Z7245,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4628 u50 50) u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u93 Z1580 93),(R (R Z5762 u50 50) u114 114),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2412,(R Z6821 u68 68),Z2412,Z2412⟩,⟨Z3447,(R Z7452 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,Z7660,(R u65 Z71 65)⟩,⟨Z956,Z5035,Z956,Z956⟩,⟨Z1822,Z6058,Z1822,Z1822⟩,⟨Z2741,(R Z6949 u28 28),Z2741,Z2741⟩⟩,⟨⟨(R u7 Z339 7),Z3971,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1145 7),(R (R Z5241 u50 50) u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u38 Z2041 38),Z6466,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u57 Z2945 57),Z7102,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z4446 u50 50) u114 114),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1381,Z5613,Z1381,Z1381⟩,⟨(R u12 Z2260 12),(R Z6750 u68 68),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3256,Z7273,Z3256,Z3256⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4677 u50 50) u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1604,(R (R (R Z5790 u50 50) u107 107) u114 114),Z1604,Z1604⟩,⟨(R Z2450 u107 107),(R (R Z6847 u28 28) u68 68),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3512,(R Z7502 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3801,Z7727,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1046,(R Z5066 u84 84),Z1046,Z1046⟩,⟨(R u116 Z1858 116),Z6142,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2772,(R Z6993 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u1 Z398 1),(R Z4122 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1183,Z5294,Z1183,Z1183⟩,⟨(R u121 Z2117 121),(R Z6558 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7146,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u93 Z631 93),(R Z4554 u107 107),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5641 u50 50) u114 114),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2310,(R Z6772 u68 68),Z2310,Z2310⟩,⟨Z3337,Z7336,Z3337,Z3337⟩⟩,⟨⟨Z788,(R (R Z4912 u84 84) u107 107),Z788,Z788⟩,⟨(R Z1654 u128 128),(R (R Z5826 u50 50) u114 114),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2487,(R Z6869 u68 68),Z2487,Z2487⟩,⟨Z3568,(R Z7525 u28 28),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R Z7578 u28 28),(R u65 Z21 65)⟩,⟨(R u65 Z845 65),Z4983,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u38 Z1723 38),(R Z5954 u68 68),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2632,Z6897,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z306 7),Z3859,(R Z7767 u28 28),(R u7 Z306 7)⟩,⟨(R Z1102 u30 30),(R Z5152 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u38 Z1937 38),Z6278,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u120 Z2856 120),Z7050,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u26 Z459 26),Z4195,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1235,(R (R Z5467 u50 50) u114 114),Z1235,Z1235⟩,⟨Z2194,(R Z6715 u68 68),Z2194,Z2194⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7205 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z683,(R (R (R Z4599 u50 50) u107 107) u114 114),Z683,Z683⟩,⟨Z1553,Z5691,Z1553,Z1553⟩,⟨(R u62 (R u38 Z2362 38) 62),(R Z6801 u68 68),(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3425,Z7417,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3696,Z7613,(R u1 Z37 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z5017,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1788,(R Z6003 u68 68),Z1788,Z1788⟩,⟨Z2665,Z6923,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z327 71),Z3881,Z7824,(R u71 Z327 71)⟩,⟨Z1124,(R (R (R Z5179 u50 50) u84 84) u114 114),Z1124,Z1124⟩,⟨(R u7 Z1997 7),Z6390,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 Z2914 120),Z7083,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z519,Z4339,Z519,Z519⟩,⟨Z1359,Z5490,Z1359,Z1359⟩,⟨Z2248,(R Z6735 u68 68),Z2248,Z2248⟩,⟨(R u126 Z3204 126),(R Z7251 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4643,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1584,(R (R Z5768 u50 50) u114 114),Z1584,Z1584⟩,⟨Z2418,(R Z6831 u68 68),Z2418,Z2418⟩,⟨Z3456,Z7465,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3741,Z7675,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z968 u84 84),Z5040,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1829,Z6082,Z1829,Z1829⟩,⟨Z2749,Z6954,Z2749,Z2749⟩⟩,⟨⟨(R u7 Z343 7),Z4074,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1158 71),(R (R Z5252 u50 50) u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u120 Z2064 120),Z6506,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z2949 121),(R Z7118 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u12 Z564 12),Z4466,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1387,(R Z5621 u107 107),Z1387,Z1387⟩,⟨Z2280,(R Z6756 u68 68),Z2280,Z2280⟩,⟨(R (R Z3260 u125 125) u128 128),Z7283,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z758,(R (R Z4686 u50 50) u114 114),Z758,Z758⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5796 u50 50) u107 107) u114 114),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2454,(R Z6853 u68 68),Z2454,Z2454⟩,⟨Z3525,Z7507,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3808,(R Z7741 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u93 Z1058 93),(R Z5072 u84 84),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u38 Z1873 38),Z6166,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z6997 u28 28),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4138 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1196,(R (R Z5302 u50 50) u114 114),Z1196,Z1196⟩,⟨(R Z2131 u107 107),Z6602,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3021 57),Z7154,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u93 Z641 93),Z4559,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1481 93),Z5649,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2319,(R Z6782 u68 68),Z2319,Z2319⟩,⟨Z3353,(R Z7355 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z800,(R Z4916 u84 84),Z800,Z800⟩,⟨(R Z1658 u128 128),(R (R Z5838 u50 50) u114 114),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z6877 u68 68),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3574,(R Z7530 u28 28),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3610,Z7541,(R u1 Z6 1)⟩,⟨Z808,(R (R Z4931 u50 50) u114 114),Z808,Z808⟩,⟨(R u1 Z1675 1),Z5849,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2518 57),Z6886,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u38 Z267 38),Z3823,(R Z7747 u28 28),(R u38 Z267 38)⟩,⟨Z1077,(R Z5097 u84 84),Z1077,Z1077⟩,⟨Z1914,(R Z6195 u28 28),Z1914,Z1914⟩,⟨Z2839,Z7027,Z2839,Z2839⟩⟩,⟨⟨(R u65 Z428 65),(R Z4158 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1206 u56 56),(R (R Z5437 u50 50) u114 114),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2162 u58 58),Z6626,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u57 Z3032 57),Z7176,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z654,Z4570,Z654,Z654⟩,⟨(R (R u93 Z1495 93) u125 125),Z5667,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2339,(R Z6788 u68 68),Z2339,Z2339⟩,⟨Z3375,Z7399,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3651,(R Z7589 u28 28),(R u65 Z26 65)⟩,⟨(R u65 Z854 65),Z4989,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1760 u102 102),(R Z5966 u68 68),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u116 Z2642 116),Z6905,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 Z315 7),Z3864,Z7797,(R u7 Z315 7)⟩,⟨Z1107,(R (R (R (R Z5159 u50 50) u84 84) u107 107) u114 114),Z1107,Z1107⟩,⟨(R u38 Z1949 38),Z6334,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨Z2863,Z7064,Z2863,Z2863⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4230 u50 50) u114 114),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u121 Z1277 121),(R Z5474 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2207,(R Z6720 u68 68),Z2207,Z2207⟩,⟨(R u116 Z3106 116),Z7219,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z695,(R Z4615 u107 107),Z695,Z695⟩,⟨Z1563,Z5703,Z1563,Z1563⟩,⟨Z2401,(R Z6810 u68 68),Z2401,Z2401⟩,⟨Z3434,Z7440,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3713,Z7637,(R u1 Z43 1)⟩,⟨Z926,(R (R (R Z5023 u50 50) u107 107) u114 114),Z926,Z926⟩,⟨Z1814,(R Z6026 u68 68),Z1814,Z1814⟩,⟨(R u116 (R (R Z2716 u84 84) u114 114) 116),(R Z6936 u28 28),(R u116 (R (R Z2716 u84 84) u114 114) 116),(R u116 (R (R Z2716 u84 84) u114 114) 116)⟩⟩,⟨⟨(R u71 Z332 71),Z3899,Z7845,(R u71 Z332 71)⟩,⟨Z1129,Z5210,Z1129,Z1129⟩,⟨(R u71 Z2016 71),Z6426,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u120 Z2928 120) u128 128),Z7090,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4350,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1369,Z5504,Z1369,Z1369⟩,⟨Z2253,(R Z6741 u68 68),Z2253,Z2253⟩,⟨Z3231,Z7261,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4652 u50 50) u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u93 Z1590 93),(R (R Z5775 u50 50) u114 114),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2430,(R (R Z6839 u28 28) u68 68),Z2430,Z2430⟩,⟨Z3498,Z7483,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3759,(R Z7696 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z982,(R (R Z5046 u50 50) u114 114),Z982,Z982⟩,⟨Z1846,Z6114,Z1846,Z1846⟩,⟨Z2761,Z6965,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z368 71),Z4090,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5279 u50 50) u107 107) u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2078 u102 102),(R Z6534 u28 28),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u121 Z2956 121),(R Z7130 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4490 u50 50) u114 114),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1392,Z5628,Z1392,Z1392⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6764 u68 68),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3319,Z7303,Z3319,Z3319⟩⟩,⟨⟨Z773,Z4706,Z773,Z773⟩,⟨Z1637,(R (R (R Z5805 u50 50) u107 107) u114 114),Z1637,Z1637⟩,⟨Z2463,(R Z6860 u68 68),Z2463,Z2463⟩,⟨Z3546,Z7515,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3614,Z7557,(R u1 Z14 1)⟩,⟨(R u1 Z814 1),(R Z4957 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1695 65),(R (R Z5858 u50 50) u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2547 121),Z6890,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z294,Z3833,(R Z7751 u28 28),Z294⟩,⟨Z1089,(R (R (R Z5121 u50 50) u84 84) u114 114),Z1089,Z1089⟩,⟨(R Z1922 u102 102),Z6214,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2849 u56 56),Z7040,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z440,(R (R (R Z4166 u50 50) u84 84) u114 114),Z440,Z440⟩,⟨(R u120 Z1212 120),(R (R Z5448 u50 50) u114 114),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2177,Z6658,Z2177,Z2177⟩,⟨(R u121 Z3046 121),Z7194,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z674,Z4586,Z674,Z674⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R (R Z5674 u50 50) u107 107) u114 114),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6794 u68 68),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3382,Z7403,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3666,(R Z7593 u28 28),(R u65 Z30 65)⟩,⟨(R u26 Z869 26),(R (R Z4996 u50 50) u114 114),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R (R Z1764 u102 102) u114 114),(R Z5982 u68 68),(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨(R u116 Z2646 116),Z6911,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z319 71),Z3874,Z7802,(R u71 Z319 71)⟩,⟨Z1112,(R (R (R Z5166 u50 50) u84 84) u114 114),Z1112,Z1112⟩,⟨(R u7 Z1986 7),(R Z6362 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2868,Z7073,Z2868,Z2868⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4322,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5479 u107 107),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2213,(R Z6725 u68 68),Z2213,Z2213⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7227,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z703 u110 110),Z4623,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1577 u29 29),(R Z5757 u107 107),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2407,(R Z6814 u68 68),Z2407,Z2407⟩,⟨Z3443,(R Z7448 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3719,(R Z7649 u28 28),(R u65 Z68 65)⟩,⟨Z941,Z5029,Z941,Z941⟩,⟨Z1818,Z6046,Z1818,Z1818⟩,⟨Z2735,Z6946,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z336 7),Z3935,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1139 7),(R (R Z5216 u50 50) u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2022 71),Z6450,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2941 57),(R Z7097 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u12 Z550 12),Z4422,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1375,Z5610,Z1375,Z1375⟩,⟨(R u12 Z2257 12),(R Z6745 u68 68),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z3235 u64 64),Z7268,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z740 71),Z4668,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u93 Z1595 93),Z5784,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2443,(R (R Z6843 u28 28) u68 68),Z2443,Z2443⟩,⟨Z3505,Z7496,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3764,Z7713,(R u12 Z161 12)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5060 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u116 Z1852 116),(R Z6130 u28 28),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R Z2769 u125 125),Z6983,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z387,Z4115,Z387,Z387⟩,⟨(R u71 Z1175 71),(R (R Z5286 u50 50) u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2095 57),(R Z6546 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2963 121),(R Z7136 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z626,Z4506,Z626,Z626⟩,⟨(R (R Z1442 u84 84) u90 90),Z5637,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2295,(R Z6768 u68 68),Z2295,Z2295⟩,⟨Z3326,Z7326,Z3326,Z3326⟩⟩,⟨⟨Z778,(R Z4908 u84 84),Z778,Z778⟩,⟨Z1644,Z5821,Z1644,Z1644⟩,⟨(R Z2479 u64 64),(R Z6865 u68 68),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3563,(R Z7522 u28 28),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3618,Z7563,(R u1 Z18 1)⟩,⟨(R u1 Z827 1),Z4962,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1703 65),Z5868,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,Z6894,Z2613,Z2613⟩⟩,⟨⟨(R Z298 u102 102),Z3841,(R Z7760 u28 28),(R Z298 u102 102)⟩,⟨(R Z1098 u30 30),(R Z5149 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u38 Z1928 38),Z6246,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u120 Z2853 120),Z7046,(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4176 u84 84),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u120 Z1224 120),(R Z5464 u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2187 u110 110),Z6698,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u121 Z3059 121),Z7202,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z678 u30 30),(R Z4595 u107 107),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u126 Z1541 126),Z5683,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z6798 u68 68),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3388,Z7412,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3677,Z7605,(R u65 Z34 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5014,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1773,(R Z5994 u68 68),Z1773,Z1773⟩,⟨Z2651,Z6919,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z324 71),Z3878,Z7818,(R u71 Z324 71)⟩,⟨Z1119,(R Z5176 u84 84),Z1119,Z1119⟩,⟨(R u7 Z1993 7),Z6378,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 Z2908 120),Z7078,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4334 u107 107),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1352,Z5483,Z1352,Z1352⟩,⟨Z2245,(R Z6732 u68 68),Z2245,Z2245⟩,⟨(R u62 Z3182 62),(R Z7248 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z710 7),Z4630,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u93 Z1581 93),Z5763,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2413,(R Z6822 u68 68),Z2413,Z2413⟩,⟨Z3449,Z7461,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3737,Z7661,(R Z87 u68 68)⟩,⟨(R Z964 u84 84),(R (R Z5036 u50 50) u114 114),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1823,(R Z6062 u28 28),Z1823,Z1823⟩,⟨Z2743,Z6950,Z2743,Z2743⟩⟩,⟨⟨(R u7 Z340 7),(R Z4050 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1146 7),Z5243,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2055 u56 56),Z6478,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2946 57),Z7103,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z557 12),(R (R Z4447 u50 50) u114 114),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1384,Z5615,Z1384,Z1384⟩,⟨(R u12 Z2261 12),(R Z6751 u68 68),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3257,Z7274,Z3257,Z3257⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4678 u50 50) u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1606,(R Z5791 u107 107),Z1606,Z1606⟩,⟨Z2451,(R Z6849 u68 68),Z2451,Z2451⟩,⟨Z3517,Z7504,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3803,(R Z7733 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1049 u29 29),(R (R (R Z5067 u50 50) u84 84) u114 114),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u116 Z1861 116),Z6154,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z6994 u28 28),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4124 u84 84),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1187,(R (R Z5298 u50 50) u114 114),Z1187,Z1187⟩,⟨(R u121 Z2119 121),(R Z6559 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3018,Z7147,Z3018,Z3018⟩⟩,⟨⟨Z632,(R Z4555 u107 107),Z632,Z632⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5642 u50 50) u114 114),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2313,(R Z6774 u68 68),Z2313,Z2313⟩,⟨Z3339,Z7337,Z3339,Z3339⟩⟩,⟨⟨Z794,(R Z4913 u84 84),Z794,Z794⟩,⟨(R Z1655 u128 128),(R (R Z5827 u50 50) u114 114),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2489,(R Z6870 u68 68),Z2489,Z2489⟩,⟨Z3569,(R Z7526 u28 28),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,Z7581,(R u65 Z22 65)⟩,⟨(R u65 Z847 65),Z4984,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u38 Z1725 38),(R Z5958 u68 68),(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨Z2633,Z6898,Z2633,Z2633⟩⟩,⟨⟨(R u7 Z309 7),Z3860,Z7777,(R u7 Z309 7)⟩,⟨Z1103,(R Z5155 u84 84),Z1103,Z1103⟩,⟨(R u38 Z1940 38),Z6294,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u120 Z2857 120),Z7055,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u26 Z460 26),Z4215,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5468,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2196,(R Z6716 u68 68),Z2196,Z2196⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7211,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z684,(R (R (R Z4600 u50 50) u107 107) u114 114),Z684,Z684⟩,⟨Z1558,(R (R Z5693 u50 50) u114 114),Z1558,Z1558⟩,⟨(R u62 Z2364 62),(R Z6802 u68 68),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3427,Z7419,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3707,Z7614,(R u1 Z38 1)⟩,⟨(R (R Z915 u90 90) u114 114),Z5019,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1790,(R Z6006 u68 68),Z1790,Z1790⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6925,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u71 Z328 71),Z3882,Z7826,(R u71 Z328 71)⟩,⟨Z1125,(R (R (R Z5181 u50 50) u84 84) u114 114),Z1125,Z1125⟩,⟨(R u71 Z2007 71),Z6406,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z7084,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨Z531,Z4342,Z531,Z531⟩,⟨Z1361,(R (R Z5494 u50 50) u114 114),Z1361,Z1361⟩,⟨(R u12 Z2249 12),(R Z6737 u68 68),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u126 Z3206 126),(R Z7252 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4646,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1585,Z5770,Z1585,Z1585⟩,⟨Z2423,(R Z6832 u68 68),Z2423,Z2423⟩,⟨Z3458,Z7469,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3754,(R Z7688 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z969,Z5041,Z969,Z969⟩,⟨Z1831,Z6086,Z1831,Z1831⟩,⟨Z2751,Z6955,Z2751,Z2751⟩⟩,⟨⟨(R u7 Z344 7),Z4082,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1161 71),(R Z5268 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u120 Z2073 120),Z6510,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z2951 121),Z7121,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4474,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1388,(R Z5623 u107 107),Z1388,Z1388⟩,⟨Z2282,(R Z6757 u68 68),Z2282,Z2282⟩,⟨(R (R Z3261 u125 125) u128 128),Z7287,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u12 Z759 12),(R (R Z4687 u50 50) u114 114),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5798 u107 107),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2456,(R Z6856 u68 68),Z2456,Z2456⟩,⟨Z3528,Z7508,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3809,(R Z7742 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u93 Z1064 93),(R Z5092 u84 84),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u38 Z1876 38),Z6178,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u126 Z2807 126),(R Z7000 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4142 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1199,Z5308,Z1199,Z1199⟩,⟨Z2136,Z6603,Z2136,Z2136⟩,⟨(R u57 Z3022 57),Z7155,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u93 Z644 93),Z4562,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1484 93),(R Z5663 u107 107),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2320,(R (R Z6783 u28 28) u68 68),Z2320,Z2320⟩,⟨Z3357,(R Z7357 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z804,(R Z4917 u84 84),Z804,Z804⟩,⟨Z1659,(R (R Z5839 u50 50) u114 114),Z1659,Z1659⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z6878 u68 68),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3575,Z7534,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3611,Z7547,(R u1 Z7 1)⟩,⟨(R Z809 u76 76),Z4933,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1689 65),(R (R Z5853 u50 50) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2524 57),Z6887,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z268,Z3824,(R Z7748 u28 28),Z268⟩,⟨Z1079,(R Z5098 u84 84),Z1079,Z1079⟩,⟨(R Z1919 u102 102),Z6198,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2842,Z7031,Z2842,Z2842⟩⟩,⟨⟨(R u65 Z430 65),(R Z4159 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1207 u56 56),Z5438,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2164,Z6634,Z2164,Z2164⟩,⟨(R u57 Z3033 57),Z7188,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z657,Z4582,Z657,Z657⟩,⟨(R (R u93 Z1496 93) u125 125),Z5668,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6789 u68 68),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3376,Z7400,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3656,(R Z7590 u28 28),(R u65 Z27 65)⟩,⟨(R u65 Z856 65),Z4990,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1761 u102 102) u114 114),(R Z5970 u68 68),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R u116 Z2643 116),Z6906,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u7 Z316 7),Z3866,Z7798,(R u7 Z316 7)⟩,⟨Z1108,(R (R Z5160 u84 84) u107 107),Z1108,Z1108⟩,⟨Z1977,Z6350,Z1977,Z1977⟩,⟨Z2864,Z7068,Z2864,Z2864⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4231 u50 50) u114 114),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R (R Z5475 u50 50) u107 107) u114 114),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2209,(R (R Z6721 u28 28) u68 68),Z2209,Z2209⟩,⟨Z3107,Z7220,Z3107,Z3107⟩⟩,⟨⟨(R Z700 u110 110),(R Z4616 u107 107),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1571,(R Z5753 u107 107),Z1571,Z1571⟩,⟨Z2402,(R Z6811 u68 68),Z2402,Z2402⟩,⟨Z3437,(R Z7444 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3715,Z7639,(R u1 Z45 1)⟩,⟨Z935,(R Z5025 u107 107),Z935,Z935⟩,⟨(R Z1815 u107 107),Z6030,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2719,Z6937,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z333 71),(R Z3903 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1132 7),(R Z5213 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),Z6430,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2938 57),Z7091,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z545 u107 107),Z4354,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1370,(R (R Z5592 u50 50) u114 114),Z1370,Z1370⟩,⟨Z2254,(R Z6742 u68 68),Z2254,Z2254⟩,⟨(R Z3232 u64 64),Z7265,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z733 71),Z4654,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u93 Z1591 93),(R (R Z5777 u50 50) u114 114),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2435,(R (R Z6840 u28 28) u68 68),Z2435,Z2435⟩,⟨Z3500,Z7485,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3760,Z7701,(R u12 Z155 12)⟩,⟨(R (R Z992 u28 28) u52 52),Z5052,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u116 Z1847 116),Z6115,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2764,(R Z6972 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z369 71),Z4095,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1171 71),(R Z5280 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,(R Z6538 u28 28),Z2083,Z2083⟩,⟨(R u121 Z2957 121),(R Z7132 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z621,(R (R Z4492 u50 50) u114 114),Z621,Z621⟩,⟨Z1393,(R (R Z5632 u50 50) u114 114),Z1393,Z1393⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6765 u68 68),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3321,Z7308,Z3321,Z3321⟩⟩,⟨⟨Z774,Z4715,Z774,Z774⟩,⟨Z1638,(R (R (R Z5806 u50 50) u107 107) u114 114),Z1638,Z1638⟩,⟨Z2472,(R Z6862 u68 68),Z2472,Z2472⟩,⟨Z3547,Z7516,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3615,Z7558,(R u1 Z15 1)⟩,⟨(R u1 Z817 1),Z4958,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1698 65),(R (R Z5859 u50 50) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2550 121),(R Z6891 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R Z295 u102 102),Z3835,(R Z7753 u28 28),(R Z295 u102 102)⟩,⟨Z1092,(R (R (R Z5132 u50 50) u84 84) u114 114),Z1092,Z1092⟩,⟨Z1923,Z6218,Z1923,Z1923⟩,⟨(R Z2850 u56 56),Z7042,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u26 (R u12 Z443 12) 26),(R (R (R Z4167 u50 50) u84 84) u114 114),(R u26 (R u12 Z443 12) 26),(R u26 (R u12 Z443 12) 26)⟩,⟨(R u120 Z1217 120),Z5449,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2183 u110 110),Z6674,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u121 Z3048 121),Z7195,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z675 u30 30),(R Z4590 u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5676 u107 107),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R Z2347 u125 125),(R Z6795 u68 68),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3384,Z7407,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3670,(R Z7594 u28 28),(R u65 Z31 65)⟩,⟨(R u26 Z875 26),Z5001,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1765,(R Z5986 u68 68),Z1765,Z1765⟩,⟨(R u116 Z2647 116),Z6912,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z320 71),Z3875,Z7808,(R u71 Z320 71)⟩,⟨Z1113,(R Z5167 u84 84),Z1113,Z1113⟩,⟨(R u7 Z1987 7),Z6366,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2869,Z7074,Z2869,Z2869⟩⟩,⟨⟨Z493,Z4323,Z493,Z493⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5480 u107 107),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2242,(R Z6726 u68 68),Z2242,Z2242⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7238 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z4626 u50 50) u114 114),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1578,(R Z5759 u107 107),Z1578,Z1578⟩,⟨Z2408,(R Z6815 u68 68),Z2408,Z2408⟩,⟨Z3445,(R Z7449 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3722,(R Z7651 u28 28),(R u65 Z69 65)⟩,⟨Z942,(R (R Z5030 u50 50) u114 114),Z942,Z942⟩,⟨Z1819,Z6047,Z1819,Z1819⟩,⟨Z2738,Z6947,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z337 7),(R Z3939 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1141 7),Z5218,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2023 71),(R Z6454 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2943 57),Z7100,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4434 u107 107),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1376,(R (R Z5611 u50 50) u114 114),Z1376,Z1376⟩,⟨(R u12 Z2258 12),(R Z6747 u68 68),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3254,Z7269,Z3254,Z3254⟩⟩,⟨⟨(R u71 Z742 71),Z4670,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1597,Z5785,Z1597,Z1597⟩,⟨(R Z2448 u107 107),(R (R Z6844 u28 28) u68 68),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3506,Z7497,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z164,Z3787,Z7714,Z164⟩,⟨Z1023,(R Z5061 u84 84),Z1023,Z1023⟩,⟨Z1855,(R Z6131 u28 28),Z1855,Z1855⟩,⟨(R Z2770 u125 125),Z6986,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u1 Z389 1),Z4118,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1177,Z5287,Z1177,Z1177⟩,⟨(R u57 Z2097 57),(R Z6550 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7141,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u93 Z628 93),Z4510,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5638 u50 50) u114 114),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2296,(R (R Z6769 u28 28) u68 68),Z2296,Z2296⟩,⟨Z3328,Z7332,Z3328,Z3328⟩⟩,⟨⟨Z782,(R Z4909 u84 84),Z782,Z782⟩,⟨Z1646,(R (R Z5823 u50 50) u114 114),Z1646,Z1646⟩,⟨(R Z2480 u64 64),(R Z6866 u68 68),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3564,(R Z7523 u28 28),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,Z7565,(R u65 Z19 65)⟩,⟨(R u65 Z840 65),Z4981,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1704 65),Z5871,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2626,Z6895,Z2626,Z2626⟩⟩,⟨⟨(R u7 Z302 7),Z3854,(R Z7763 u28 28),(R u7 Z302 7)⟩,⟨(R Z1100 u30 30),(R Z5150 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u38 Z1931 38),(R Z6254 u28 28),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u120 Z2854 120),Z7048,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u26 (R u12 Z454 12) 26),(R Z4182 u84 84),(R u26 (R u12 Z454 12) 26),(R u26 (R u12 Z454 12) 26)⟩,⟨(R u120 Z1228 120),Z5465,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2188 u110 110),(R Z6713 u68 68),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R Z3069 u107 107),Z7203,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z679,(R Z4596 u107 107),Z679,Z679⟩,⟨(R u126 Z1542 126),(R (R Z5687 u50 50) u114 114),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 Z2358 62),(R Z6799 u68 68),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3390,(R Z7413 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z35,Z3689,Z7607,Z35⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z5015 u50 50) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1779,(R Z5998 u68 68),Z1779,Z1779⟩,⟨Z2656,Z6920,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z325 71),Z3879,Z7819,(R u71 Z325 71)⟩,⟨Z1121,(R Z5177 u84 84),Z1121,Z1121⟩,⟨(R u7 Z1995 7),Z6382,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7079,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4335 u107 107),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1355,(R (R Z5488 u50 50) u114 114),Z1355,Z1355⟩,⟨(R u12 Z2246 12),(R Z6733 u68 68),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u62 Z3191 62),(R Z7249 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z713 7),Z4634,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u93 Z1582 93),Z5766,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2415,(R Z6823 u68 68),Z2415,Z2415⟩,⟨Z3452,Z7463,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z88,Z3738,Z7668,Z88⟩,⟨(R Z966 u84 84),Z5037,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1825,Z6070,Z1825,Z1825⟩,⟨Z2744,Z6952,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z341 7),Z4062,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1148 7),Z5248,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2061,(R Z6494 u28 28),Z2061,Z2061⟩,⟨(R u57 Z2947 57),Z7107,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u12 Z559 12),Z4450,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1385,(R Z5618 u107 107),Z1385,Z1385⟩,⟨(R u12 Z2262 12),(R Z6753 u68 68),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7275,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4679 u50 50) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1614,(R Z5794 u107 107),Z1614,Z1614⟩,⟨(R Z2452 u107 107),(R Z6851 u68 68),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3519,Z7505,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3805,(R Z7734 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u93 Z1051 93),(R Z5069 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z1866 u68 68),Z6155,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u62 Z2781 62),(R Z6995 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4130 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1193,(R (R Z5299 u50 50) u114 114),Z1193,Z1193⟩,⟨(R u121 Z2126 121),(R Z6566 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3019 57),Z7149,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u93 Z635 93),(R Z4556 u107 107),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1475 93),Z5646,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2316,(R Z6779 u68 68),Z2316,Z2316⟩,⟨Z3341,Z7338,Z3341,Z3341⟩⟩,⟨⟨Z798,(R Z4914 u84 84),Z798,Z798⟩,⟨(R Z1656 u128 128),Z5833,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2498,(R Z6874 u68 68),Z2498,Z2498⟩,⟨Z3570,(R Z7527 u28 28),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,Z7583,(R u65 Z23 65)⟩,⟨(R u65 Z849 65),(R (R Z4985 u50 50) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1740,(R Z5959 u68 68),Z1740,Z1740⟩,⟨(R Z2634 u52 52),Z6900,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z310 7),Z3861,Z7778,(R u7 Z310 7)⟩,⟨Z1104,(R Z5156 u84 84),Z1104,Z1104⟩,⟨(R u38 Z1943 38),(R Z6310 u28 28),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u120 Z2858 120),(R Z7058 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z473,(R Z4218 u107 107),Z473,Z473⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5469,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2198,(R Z6717 u68 68),Z2198,Z2198⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7212,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z689,(R Z4602 u107 107),Z689,Z689⟩,⟨Z1559,(R (R Z5694 u50 50) u114 114),Z1559,Z1559⟩,⟨(R u62 (R u38 Z2365 38) 62),(R Z6803 u68 68),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3428,Z7420,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3708,Z7623,(R u1 Z39 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z5020,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1791,(R Z6010 u68 68),Z1791,Z1791⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6928,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R u71 Z329 71),Z3883,Z7827,(R u71 Z329 71)⟩,⟨Z1126,(R (R (R Z5182 u50 50) u84 84) u114 114),Z1126,Z1126⟩,⟨(R u71 Z2010 71),(R Z6410 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z7085 u28 28),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R Z540 u76 76),Z4343,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1363 u28 28),(R (R Z5495 u50 50) u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2250,(R (R Z6738 u28 28) u68 68),Z2250,Z2250⟩,⟨(R u126 Z3208 126),(R Z7253 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4649 u50 50) u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1586,Z5772,Z1586,Z1586⟩,⟨Z2425,(R Z6833 u68 68),Z2425,Z2425⟩,⟨Z3469,Z7470,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3756,(R Z7690 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z971,(R (R Z5042 u50 50) u114 114),Z971,Z971⟩,⟨Z1833,Z6102,Z1833,Z1833⟩,⟨Z2755,Z6956,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z362 71),Z4083,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1163 71),(R (R Z5271 u50 50) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2074,Z6514,Z2074,Z2074⟩,⟨(R u121 Z2952 121),Z7124,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z4478 u107 107),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1389,(R Z5624 u107 107),Z1389,Z1389⟩,⟨Z2285,(R Z6759 u68 68),Z2285,Z2285⟩,⟨(R Z3263 u125 125),(R Z7297 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u12 Z765 12),(R (R Z4688 u50 50) u114 114),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5800 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2458,(R Z6857 u68 68),Z2458,Z2458⟩,⟨Z3531,Z7509,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3818,(R Z7743 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u93 Z1067 93),(R (R Z5093 u84 84) u107 107),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u38 Z1879 38),Z6182,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7009,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4150 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1203,Z5309,Z1203,Z1203⟩,⟨Z2140,Z6606,Z2140,Z2140⟩,⟨(R u57 Z3029 57),Z7158,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z647,Z4563,Z647,Z647⟩,⟨(R u93 Z1485 93),Z5664,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2332,(R Z6785 u68 68),Z2332,Z2332⟩,⟨Z3359,(R Z7358 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R Z805 u76 76),(R Z4919 u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u1 Z1663 1),(R (R Z5841 u50 50) u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2505 u128 128),(R Z6880 u68 68),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3579,Z7535,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3612,Z7548,(R u1 Z12 1)⟩,⟨(R Z810 u76 76),Z4953,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u65 Z1692 65),(R (R Z5855 u50 50) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2525 57),Z6888,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨Z284,Z3825,(R Z7749 u28 28),Z284⟩,⟨Z1082,(R Z5100 u84 84),Z1082,Z1082⟩,⟨(R Z1920 u102 102),Z6206,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2843,Z7038,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z431 65),(R Z4162 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1208 u56 56),Z5439,(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2166,Z6638,Z2166,Z2166⟩,⟨(R u57 Z3034 57),Z7189,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z663,Z4583,Z663,Z663⟩,⟨(R (R u93 Z1497 93) u125 125),Z5670,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6790 u68 68),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3378,(R Z7401 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3661,(R Z7591 u28 28),(R u65 Z28 65)⟩,⟨Z859,Z4992,Z859,Z859⟩,⟨(R Z1762 u114 114),(R Z5974 u68 68),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u116 Z2644 116),(R Z6907 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3868,Z7799,(R u7 Z317 7)⟩,⟨Z1109,(R (R Z5163 u84 84) u107 107),Z1109,Z1109⟩,⟨(R u7 Z1981 7),Z6354,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2865,Z7069,Z2865,Z2865⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4232 u50 50) u114 114),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5476 u107 107),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2210,(R Z6723 u68 68),Z2210,Z2210⟩,⟨(R u116 Z3117 116),Z7223,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R Z701 u110 110),(R Z4618 u107 107),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1572,(R Z5754 u107 107),Z1572,Z1572⟩,⟨Z2404,(R Z6812 u68 68),Z2404,Z2404⟩,⟨Z3439,(R Z7445 u28 28),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3716,(R Z7646 u28 28),(R u65 Z66 65)⟩,⟨Z938,(R Z5027 u107 107),Z938,Z938⟩,⟨(R Z1816 u107 107),Z6031,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2725,Z6939,Z2725,Z2725⟩⟩,⟨⟨Z334,Z3915,Z334,Z334⟩,⟨(R u7 Z1135 7),Z5214,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),Z6434,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2939 57),Z7094,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u12 Z547 12),Z4362,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1372,(R Z5608 u107 107),Z1372,Z1372⟩,⟨(R u12 Z2255 12),(R Z6743 u68 68),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z3233 u64 64),Z7266,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z736 71),Z4666,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u93 Z1592 93),(R (R Z5778 u50 50) u114 114),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2437,(R (R Z6841 u28 28) u68 68),Z2437,Z2437⟩,⟨Z3501,(R Z7491 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3762,Z7705,(R u12 Z156 12)⟩,⟨(R (R Z994 u28 28) u52 52),Z5053,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1849,Z6118,Z1849,Z1849⟩,⟨(R Z2766 u125 125),Z6978,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4099 u50 50) u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1172 71),(R Z5283 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2086 57),(R Z6542 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2961 121),(R Z7133 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z623 u29 29),Z4494,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1427,Z5633,Z1427,Z1427⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6766 u68 68),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3322,Z7314,Z3322,Z3322⟩⟩,⟨⟨(R u12 Z776 12),Z4730,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1640,(R Z5810 u107 107),Z1640,Z1640⟩,⟨(R Z2475 u64 64),(R Z6863 u68 68),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3548,Z7517,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3616,Z7560,(R u1 Z16 1)⟩,⟨(R u1 Z823 1),Z4959,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1700 65),(R (R Z5862 u50 50) u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2551 121),Z6892,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R Z296 u102 102),Z3837,(R Z7754 u28 28),(R Z296 u102 102)⟩,⟨Z1095,(R Z5134 u84 84),Z1095,Z1095⟩,⟨(R u38 Z1925 38),Z6219,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2851,(R Z7043 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R u26 Z450 26),(R (R (R Z4168 u50 50) u84 84) u114 114),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1222,Z5450,Z1222,Z1222⟩,⟨(R Z2185 u110 110),Z6686,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u121 Z3055 121),Z7198,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z676 u30 30),(R Z4591 u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5678 u107 107),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u62 Z2351 62),(R (R Z6796 u28 28) u68 68),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3385,Z7408,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3672,(R Z7596 u28 28),(R u65 Z32 65)⟩,⟨(R u26 Z881 26),(R Z5012 u107 107),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1770,(R (R Z5990 u28 28) u68 68),Z1770,Z1770⟩,⟨(R u116 Z2648 116),Z6913,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u71 Z321 71),Z3876,Z7809,(R u71 Z321 71)⟩,⟨Z1114,(R (R (R Z5172 u50 50) u84 84) u114 114),Z1114,Z1114⟩,⟨(R u7 Z1990 7),Z6370,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2877,Z7075,Z2877,Z2877⟩⟩,⟨⟨(R u12 Z496 12),Z4330,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5481,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2243,(R Z6727 u68 68),Z2243,Z2243⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7244,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z705,(R (R Z4627 u50 50) u114 114),Z705,Z705⟩,⟨(R Z1579 u29 29),Z5761,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2411,(R Z6818 u68 68),Z2411,Z2411⟩,⟨Z3446,(R Z7450 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,Z7656,(R u65 Z70 65)⟩,⟨Z943,Z5034,Z943,Z943⟩,⟨Z1820,Z6054,Z1820,Z1820⟩,⟨Z2740,Z6948,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z338 7),Z3967,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1143 7),Z5220,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2030,Z6462,Z2030,Z2030⟩,⟨(R u57 Z2944 57),Z7101,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u12 Z553 12),Z4438,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1379,Z5612,Z1379,Z1379⟩,⟨Z2259,(R Z6749 u68 68),Z2259,Z2259⟩,⟨Z3255,Z7271,Z3255,Z3255⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4675 u50 50) u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1598,(R Z5789 u107 107),Z1598,Z1598⟩,⟨(R Z2449 u107 107),(R (R Z6845 u28 28) u68 68),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3508,Z7498,Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z194,Z3789,Z7723,Z194⟩,⟨(R Z1044 u29 29),(R (R Z5064 u84 84) u107 107),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u116 Z1856 116),Z6134,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R Z2771 u125 125),Z6988,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u1 Z392 1),Z4119,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1182,(R (R Z5292 u50 50) u114 114),Z1182,Z1182⟩,⟨(R u121 Z2115 121),(R Z6554 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7145,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z629,Z4511,Z629,Z629⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5639 u50 50) u114 114),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2304,(R Z6771 u68 68),Z2304,Z2304⟩,⟨Z3333,Z7335,Z3333,Z3333⟩⟩,⟨⟨Z787,(R Z4911 u84 84),Z787,Z787⟩,⟨Z1649,(R (R Z5824 u50 50) u114 114),Z1649,Z1649⟩,⟨Z2485,(R Z6868 u68 68),Z2485,Z2485⟩,⟨Z3566,(R Z7524 u28 28),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R Z7568 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z843 65),(R Z4982 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,Z5939,Z1712,Z1712⟩,⟨Z2629,Z6896,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z304 7),Z3858,(R Z7765 u28 28),(R u7 Z304 7)⟩,⟨(R Z1101 u30 30),(R (R (R Z5151 u50 50) u84 84) u114 114),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u38 Z1935 38),Z6270,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u120 Z2855 120),Z7049,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),(R Z4186 u84 84),(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨(R Z1229 u84 84),Z5466,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2191,(R Z6714 u68 68),Z2191,Z2191⟩,⟨Z3071,Z7204,Z3071,Z3071⟩⟩,⟨⟨Z680,(R (R (R Z4598 u50 50) u107 107) u114 114),Z680,Z680⟩,⟨(R u126 Z1546 126),Z5689,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 Z2360 62),(R Z6800 u68 68),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3424,Z7416,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3691,Z7608,(R u1 Z36 1)⟩,⟨(R (R Z913 u84 84) u114 114),Z5016,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1787,(R Z6002 u68 68),Z1787,Z1787⟩,⟨Z2658,(R Z6922 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z326 71),Z3880,Z7823,(R u71 Z326 71)⟩,⟨Z1123,(R (R (R Z5178 u50 50) u84 84) u114 114),Z1123,Z1123⟩,⟨(R u7 Z1996 7),Z6386,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7082,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u12 Z503 12),Z4338,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1358,Z5489,Z1358,Z1358⟩,⟨Z2247,(R Z6734 u68 68),Z2247,Z2247⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z7250 u28 28),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),Z4642,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u93 Z1583 93),Z5767,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2417,(R (R Z6829 u28 28) u68 68),Z2417,Z2417⟩,⟨Z3454,Z7464,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3739,Z7673,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z967 u84 84),Z5038,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1827,Z6078,Z1827,Z1827⟩,⟨Z2745,Z6953,Z2745,Z2745⟩⟩,⟨⟨(R u7 Z342 7),Z4063,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1149 7),(R Z5249 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 Z2062 120),Z6502,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R (R u57 Z2948 57) u58 58),Z7112,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u12 Z561 12),Z4462,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1386,(R (R (R Z5619 u50 50) u107 107) u114 114),Z1386,Z1386⟩,⟨Z2279,(R (R Z6754 u28 28) u68 68),Z2279,Z2279⟩,⟨(R (R Z3259 u125 125) u128 128),Z7278,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4685 u50 50) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5795 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2453 u107 107),(R Z6852 u68 68),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3524,Z7506,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3806,(R Z7737 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u93 Z1054 93),(R Z5071 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1871,Z6158,Z1871,Z1871⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z6996 u28 28),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4131 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1194,(R (R Z5301 u50 50) u114 114),Z1194,Z1194⟩,⟨(R u121 Z2128 121),Z6586,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3020 57),Z7153,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u93 Z637 93),Z4558,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u93 Z1476 93),Z5648,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2318,(R Z6780 u68 68),Z2318,Z2318⟩,⟨Z3351,(R Z7354 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z799,(R (R (R Z4915 u50 50) u84 84) u114 114),Z799,Z799⟩,⟨(R Z1657 u128 128),Z5834,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z6875 u68 68),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3572,(R Z7528 u28 28),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3647,Z7584,(R u65 Z24 65)⟩,⟨(R u65 Z851 65),Z4986,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1753,(R Z5962 u68 68),Z1753,Z1753⟩,⟨(R Z2635 u52 52),Z6901,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z312 7),Z3862,Z7781,(R u7 Z312 7)⟩,⟨Z1105,(R (R Z5157 u84 84) u107 107),Z1105,Z1105⟩,⟨(R u38 Z1945 38),(R Z6311 u28 28),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u120 Z2859 120),Z7059,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨Z484,Z4223,Z484,Z484⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5472,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2200,(R Z6718 u68 68),Z2200,Z2200⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7216,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z690,(R Z4606 u107 107),Z690,Z690⟩,⟨Z1560,(R (R Z5696 u50 50) u114 114),Z1560,Z1560⟩,⟨(R u62 Z2367 62),(R Z6807 u68 68),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3430,(R Z7424 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3710,Z7627,(R u1 Z40 1)⟩,⟨Z917,(R Z5021 u107 107),Z917,Z917⟩,⟨Z1797,(R Z6014 u68 68),Z1797,Z1797⟩,⟨(R u116 Z2700 116),Z6931,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u71 Z330 71),Z3885,Z7831,(R u71 Z330 71)⟩,⟨Z1127,(R Z5186 u84 84),Z1127,Z1127⟩,⟨(R u71 Z2012 71),Z6418,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u120 Z2920 120),Z7087,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4346 u50 50) u114 114),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1364 u28 28),(R (R Z5497 u50 50) u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u12 Z2251 12),(R Z6739 u68 68),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R Z7254 u28 28),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4650 u50 50) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1588,Z5773,Z1588,Z1588⟩,⟨Z2427,(R Z6834 u68 68),Z2427,Z2427⟩,⟨Z3489,Z7471,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3757,(R Z7692 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z973,(R (R Z5043 u50 50) u114 114),Z973,Z973⟩,⟨Z1836,Z6110,Z1836,Z1836⟩,⟨Z2757,Z6958,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z363 71),(R Z4086 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1165 71),Z5275,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u120 Z2075 120),Z6518,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 Z2953 121),(R Z7128 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4483,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1390,Z5625,Z1390,Z1390⟩,⟨(R Z2289 u107 107),(R Z6760 u68 68),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3317,Z7298,Z3317,Z3317⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z4691 u50 50) u114 114),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1633,(R (R (R Z5802 u50 50) u107 107) u114 114),Z1633,Z1633⟩,⟨Z2459,(R Z6858 u68 68),Z2459,Z2459⟩,⟨Z3534,(R Z7512 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3821,(R Z7744 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1072,(R Z5094 u84 84),Z1072,Z1072⟩,⟨Z1897,Z6190,Z1897,Z1897⟩,⟨Z2825,Z7017,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z424 65),(R Z4151 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1204 u56 56),Z5433,(R Z1204 u56 56),(R Z1204 u56 56)⟩,⟨(R Z2157 u58 58),Z6610,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u57 Z3030 57),Z7163,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z652,Z4564,Z652,Z652⟩,⟨(R u93 Z1487 93),Z5665,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2334,(R Z6786 u68 68),Z2334,Z2334⟩,⟨Z3372,Z7392,Z3372,Z3372⟩⟩,⟨⟨(R Z806 u76 76),Z4925,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u1 Z1672 1),(R (R Z5842 u50 50) u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6884,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3608,Z7536,Z3608,Z3608⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40646 ok40646)
