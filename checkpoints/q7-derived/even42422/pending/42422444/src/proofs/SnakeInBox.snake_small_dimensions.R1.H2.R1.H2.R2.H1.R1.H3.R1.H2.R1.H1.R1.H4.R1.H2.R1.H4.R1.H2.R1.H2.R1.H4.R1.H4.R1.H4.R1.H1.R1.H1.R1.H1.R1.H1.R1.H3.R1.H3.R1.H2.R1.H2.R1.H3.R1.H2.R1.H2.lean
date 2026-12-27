import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s32220 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 125353386082328) (lf 548883) (lf 548883)) (node (lf 102815948431523) (lf 8412580088802280210486) (lf 102815948431523) (lf 102815948431523)) (node (lf 128107668906183) (lf 7453250292487068925960) (lf 128107668906183) (lf 128107668906183)) (node (lf 1007699) (lf 12349341776) (lf 1007699) (lf 1007699))) (node (node (lf 1400971) (lf 1116994970222805003) (lf 1400971) (lf 1400971)) (node (lf 11879702701) (lf 8412616123096857378880) (lf 11879702701) (lf 11879702701)) (node (lf 48933972254741) (lf 7969732107153134878732) (lf 48933972254741) (lf 48933972254741)) (node (lf 3318163) (lf 7453250308979743342630) (lf 3318163) (lf 3318163))) (node (node (lf 116558232961156) (lf 128652189450342) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015911211163) (lf 1053967664244621398) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610379350171) (lf 8560036929110215540756) (lf 122610379350171) (lf 122610379350171)) (node (lf 3522871) (lf 1044953873154637912) (lf 3522871) (lf 3522871))) (node (node (lf 2617548835) (lf 125351171489816) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 828739306377019400) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798918) (lf 8560199059796312801302) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3506533))) (node (node (node (lf 1597603) (lf 954857684640038923) (lf 1597603) (lf 1597603)) (node (lf 59926672416781) (lf 981884780365398070) (lf 59926672416781) (lf 59926672416781)) (node (lf 14698537163) (lf 8560145008904202862600) (lf 14698537163) (lf 14698537163)) (node (lf 1108019663920054450) (lf 1044946174962630730) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1433745) (lf 954873077803057163) (lf 1433745) (lf 1433745)) (node (lf 12550824099) (lf 981890278728876096) (lf 12550824099) (lf 12550824099)) (node (lf 9003002017000365523092) (lf 7453340366678639755276) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211535) (lf 7305793449980110340134) (lf 3211535) (lf 3211535))) (node (node (lf 13745439023113) (lf 864791188308672536) (lf 13745439023113) (lf 13745439023113)) (node (lf 96111964126363120197550110) (lf 1103473177297993736) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6376054863) (lf 882786896194338836) (lf 6376054863) (lf 6376054863)) (node (lf 3522881) (lf 8560262136579375169606) (lf 3522881) (lf 3522881))) (node (node (lf 368677) (lf 8633913990591875072044) (lf 368677) (lf 368677)) (node (lf 15369576645) (lf 6051207670890045292552) (lf 15369576645) (lf 15369576645)) (node (lf 16712016101) (lf 6272640667264605274138) (lf 16712016101) (lf 16712016101)) (lf 3359091))) (node (node (node (lf 11074117765) (lf 954863182198259723) (lf 11074117765) (lf 11074117765)) (node (lf 846773498580123812) (lf 8412580091001303466042) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14765555852) (lf 5534689831825006821388) (lf 14765555852) (lf 14765555852)) (node (lf 206716307161192) (lf 828755800930730020) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 3288473609) (lf 116557293076564) (lf 3288473609) (lf 3288473609)) (node (lf 135802505339063) (lf 1026930672914841672) (lf 135802505339063) (lf 135802505339063)) (node (lf 5973401673) (lf 738678309751390228) (lf 5973401673) (lf 5973401673)) (node (lf 3277083) (lf 7969786166841337839658) (lf 3277083) (lf 3277083))) (node (node (lf 981886983952621706) (lf 1053944574500093976) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1581121) (lf 1044917585177280534) (lf 1581121) (lf 1581121)) (node (lf 15772459235) (lf 765699907649880086) (lf 15772459235) (lf 15772459235)) (lf 3178833)) (node (node (lf 88859811120685952352403462) (lf 954857684774584364) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821735768226848774) (lf 7453178234893030866952) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 129207851638955) (lf 8191264180520473935898) (lf 129207851638955) (lf 129207851638955)) (lf 3391869))) (node (node (node (lf 1677860873) (lf 864793392096739386) (lf 1677860873) (lf 1677860873)) (node (lf 11879702699) (lf 1026922976333447226) (lf 11879702699) (lf 11879702699)) (node (lf 16040845519) (lf 8781316788803793485836) (lf 16040845519) (lf 16040845519)) (node (lf 2007229) (lf 1071957877390688292) (lf 2007229) (lf 2007229))) (node (node (lf 14161191059) (lf 136348502523990) (lf 14161191059) (lf 14161191059)) (node (lf 16644513974) (lf 1117009263874195540) (lf 16644513974) (lf 16644513974)) (node (lf 136903762026697) (lf 828752501322055700) (lf 136903762026697) (lf 136903762026697)) (node (lf 3326251) (lf 891817192172601406) (lf 3326251) (lf 3326251))) (node (node (lf 12819112095) (lf 1117002666804314136) (lf 12819112095) (lf 12819112095)) (node (lf 869299194305052832) (lf 134702523793446) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 128108474425541) (lf 747680006884605974) (lf 128108474425541) (lf 128108474425541)) (lf 3391835)) (node (node (lf 1333122667527847972) (lf 8634103141776224976940) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 57729259986953) (lf 7453223270889304653832) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943791) (lf 972868789715271718) (lf 16040943791) (lf 16040943791)) (lf 102263641554968)))) (node (node (node (node (lf 1204357) (lf 9328967704) (lf 1204357) (lf 1204357)) (node (lf 6862972516324592599178) (lf 900819986804178998) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 119310502109321) (lf 7969786148149640167432) (lf 119310502109321) (lf 119310502109321)) (node (lf 679987) (lf 130854233047150) (lf 679987) (lf 679987))) (node (node (lf 3020005381) (lf 954868679756480523) (lf 3020005381) (lf 3020005381)) (node (lf 11879686289) (lf 954868679890862144) (lf 11879686289) (lf 11879686289)) (node (lf 1531272257522401300) (lf 7010510422517748121612) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3547567) (lf 7969786164642314584102) (lf 3547567) (lf 3547567))) (node (node (lf 30238650343447) (lf 1117021359777448042) (lf 30238650343447) (lf 30238650343447)) (node (lf 855787295844155546) (lf 1117021358502264918) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610245066907) (lf 828759098391920660) (lf 122610245066907) (lf 122610245066907)) (node (lf 3473723) (lf 1071984267011932264) (lf 3473723) (lf 3473723))) (node (node (lf 11208532131) (lf 136347495743512) (lf 11208532131) (lf 11208532131)) (node (lf 55531042054213) (lf 6051198663690790535176) (lf 55531042054213) (lf 55531042054213)) (node (lf 1908841) (lf 738678310154043418) (lf 1908841) (lf 1908841)) (lf 3424615))) (node (node (node (lf 2483101701) (lf 94567060521004) (lf 2483101701) (lf 2483101701)) (node (lf 11068532857727317475340) (lf 1116992771199778870) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15772377291) (lf 8560172030501967134728) (lf 15772377291) (lf 15772377291)) (node (lf 2023543) (lf 1044953871544025176) (lf 2023543) (lf 2023543))) (node (node (lf 1695883) (lf 1026930672914726919) (lf 1695883) (lf 1695883)) (node (lf 20669939732) (lf 8634103152771341254720) (lf 20669939732) (lf 20669939732)) (node (lf 48934106488855) (lf 5682272796012252938260) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326223) (lf 7969885243834116915238) (lf 3326223) (lf 3326223))) (node (node (lf 1261056275853262868) (lf 981884780365135896) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12953575611) (lf 1103500665089097736) (lf 12953575611) (lf 12953575611)) (node (lf 14967070927) (lf 909808493958610964) (lf 14967070927) (lf 14967070927)) (lf 3227973)) (node (node (lf 125905692565667) (lf 864785692227010604) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369674949) (lf 828744803935240200) (lf 15369674949) (lf 15369674949)) (node (lf 136355080077512) (lf 828755800259641370) (lf 136355080077512) (lf 136355080077512)) (lf 3539315))) (node (node (node (lf 13221798021) (lf 100064886964278) (lf 13221798021) (lf 13221798021)) (node (lf 846773498580074636) (lf 8043681238323460374586) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6376005711) (lf 6124985642184786214924) (lf 6376005711) (lf 6376005711)) (node (lf 136905775456441) (lf 7010555471708161441828) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10805715085) (lf 1053958868151468043) (lf 10805715085) (lf 10805715085)) (node (lf 105015642742935) (lf 981894676775387208) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106505241) (lf 101165808386068) (lf 48934106505241) (lf 48934106505241)) (node (lf 3473693) (lf 8560199070791429079082) (lf 3473693) (lf 3473693))) (node (node (lf 19059130380) (lf 105558888153112) (lf 19059130380) (lf 19059130380)) (node (lf 106115691421881) (lf 134703731703882) (lf 106115691421881) (lf 106115691421881)) (node (lf 15772442787) (lf 972865490509299734) (lf 15772442787) (lf 15772442787)) (lf 3342673)) (node (node (lf 100067236438150) (lf 8634031084182186917932) (lf 100067236438150) (lf 100067236438150)) (node (lf 113263121064070) (lf 101165808287752) (lf 113263121064070) (lf 113263121064070)) (node (lf 129207784521898) (lf 792723705108496420) (lf 129207784521898) (lf 129207784521898)) (lf 3506557))) (node (node (node (lf 900799099506311300) (lf 954865381221548043) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745452199) (lf 8412697184591615311930) (lf 11745452199) (lf 11745452199)) (node (lf 6107603027) (lf 7453178237092054122508) (lf 6107603027) (lf 6107603027)) (node (lf 16577847487) (lf 7969876235535350530084) (lf 16577847487) (lf 16577847487))) (node (node (lf 12013756563) (lf 119853613269003) (lf 12013756563) (lf 12013756563)) (node (lf 34638576050203) (lf 9150566961834990714964) (lf 34638576050203) (lf 34638576050203)) (node (lf 136354006204616) (lf 738671708118220820) (lf 136354006204616) (lf 136354006204616)) (node (lf 3522861) (lf 107764488208452) (lf 3522861) (lf 3522861))) (node (node (lf 14966579355) (lf 116555078336536) (lf 14966579355) (lf 14966579355)) (node (lf 4765294659) (lf 1103500667773452336) (lf 4765294659) (lf 4765294659)) (node (lf 1099005867797004484) (lf 7453250300183650320406) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3211615)) (node (node (lf 32438747504683) (lf 9150638997438796218412) (lf 32438747504683) (lf 32438747504683)) (node (lf 57730333745221) (lf 6272640657369000624136) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943791) (lf 909820593955225642) (lf 16040943791) (lf 16040943791)) (lf 105557411430411)))) (node (node (node (node (lf 1204359) (lf 819749693805658123) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 8633977046484216512566) (lf 1417261) (lf 1417261)) (node (lf 972888033719779464) (lf 909828288926007304) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2007251) (lf 107762877595716) (lf 2007251) (lf 2007251))) (node (node (lf 11610988677) (lf 1026926277485690944) (lf 11610988677) (lf 11610988677)) (node (lf 450611) (lf 8634031095177303195712) (lf 450611) (lf 450611)) (node (lf 117112149942421) (lf 7453250294686092181516) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227913) (lf 891813892429758502) (lf 3227913) (lf 3227913))) (node (node (lf 84023517438318590189256710) (lf 954857684640038936) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12685107373) (lf 1053962166686498906) (lf 12685107373) (lf 12685107373)) (node (lf 999920078253801626) (lf 8560081965106489327636) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3277119) (lf 7969885260326791331908) (lf 3277119) (lf 3277119))) (node (node (lf 11476983971) (lf 7822239236948668891180) (lf 11476983971) (lf 11476983971)) (node (lf 11953940565910847266820) (lf 7010429355525432049672) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 66527500755017) (lf 882793498230161434) (lf 66527500755017) (lf 66527500755017)) (lf 3441003))) (node (node (node (lf 2483200005) (lf 1116987274916986924) (lf 2483200005) (lf 2483200005)) (node (lf 97318390292621) (lf 1026920777444524086) (lf 97318390292621) (lf 97318390292621)) (node (lf 13624713357) (lf 909801896888844296) (lf 13624713357) (lf 13624713357)) (node (lf 7986798679) (lf 828753601907441700) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433759) (lf 1053952273028038728) (lf 1433759) (lf 1433759)) (node (lf 34638307680279) (lf 9150639008433912496192) (lf 34638307680279) (lf 34638307680279)) (node (lf 103367511432038939215151174) (lf 828744804740546580) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3277079) (lf 8191264187117543702566) (lf 3277079) (lf 3277079))) (node (node (lf 3959644179) (lf 1116992771199516696) (lf 3959644179) (lf 3959644179)) (node (lf 105015911309487) (lf 1103472078591655956) (lf 105015911309487) (lf 105015911309487)) (node (lf 23623090264) (lf 1044916484390387732) (lf 23623090264) (lf 23623090264)) (lf 3260743)) (node (node (lf 1026915284114751620) (lf 8633941012189639344172) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670170696942895236) (lf 7969669054559328321544) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61030076604459) (lf 909828290133966874) (lf 61030076604459) (lf 61030076604459)) (lf 3424633))) (node (node (node (lf 319495) (lf 1026920779659116598) (lf 319495) (lf 319495)) (node (lf 4228259887) (lf 9150485882748046737466) (lf 4228259887) (lf 4228259887)) (node (lf 6375989319) (lf 7010429357724455305228) (lf 6375989319) (lf 6375989319)) (node (lf 1121531563521802424) (lf 7969786163542802956324) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 11879587985) (lf 119852807929867) (lf 11879587985) (lf 11879587985)) (node (lf 9076653869361651925142) (lf 8634103157169387765832) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385241) (lf 909815095591780372) (lf 5973385241) (lf 5973385241)) (node (lf 3309863) (lf 972878686393663536) (lf 3309863) (lf 3309863))) (node (node (lf 2080595991) (lf 1053947873035026456) (lf 2080595991) (lf 2080595991)) (node (lf 106115691389089) (lf 747687706351681572) (lf 106115691389089) (lf 106115691389089)) (node (lf 59930430971941) (lf 6493992586751244533782) (lf 59930430971941) (lf 59930430971941)) (lf 3473749)) (node (node (lf 7046750245) (lf 94564845797420) (lf 7046750245) (lf 7046750245)) (node (lf 48933166964805) (lf 972865489569775624) (lf 48933166964805) (lf 48933166964805)) (node (lf 1639370194860933164) (lf 90170691551268) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 109960223064075))) (node (node (node (lf 109960827576452) (lf 102263910219834) (lf 109960827576452) (lf 109960827576452)) (node (lf 16040452263) (lf 1026922976467779642) (lf 16040452263) (lf 16040452263)) (node (lf 14698586323) (lf 792721504743063564) (lf 14698586323) (lf 14698586323)) (node (lf 16510730430) (lf 909817290051633188) (lf 16510730430) (lf 16510730430))) (node (node (lf 204821) (lf 1117012563684425818) (lf 204821) (lf 204821)) (node (lf 11585104749883086422042) (lf 1053958868151615572) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 52232909840411) (lf 6272640663966070390804) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391797) (lf 999907981276201030) (lf 3391797) (lf 3391797))) (node (node (lf 8191210140627843104918) (lf 125351037157400) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 6644359235) (lf 134705745166440) (lf 6644359235) (lf 6644359235)) (node (lf 57731273482311) (lf 891813891356016662) (lf 57731273482311) (lf 57731273482311)) (lf 3440993)) (node (node (lf 58827831861283) (lf 8043618185729653817398) (lf 58827831861283) (lf 58827831861283)) (node (lf 48933703852041) (lf 7231871349203642138632) (lf 48933703852041) (lf 48933703852041)) (node (lf 1949872) (lf 909823892490108976) (lf 1949872) (lf 1949872)) (lf 116553869885451)))) (node (node (node (node (lf 1335435) (lf 864785690750451723) (lf 1335435) (lf 1335435)) (node (lf 59926403964965) (lf 8412670160794827784246) (lf 59926403964965) (lf 59926403964965)) (node (lf 1663051) (lf 1044936277747367944) (lf 1663051) (lf 1663051)) (node (lf 2023603) (lf 972886381901316166) (lf 2023603) (lf 2023603))) (node (node (lf 81605370723245044590002182) (lf 1116998269764829248) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959873587) (lf 105559962075200) (lf 3959873587) (lf 3959873587)) (node (lf 121510330671253) (lf 7969786150348663422988) (lf 121510330671253) (lf 121510330671253)) (node (lf 3244301) (lf 999900283486847014) (lf 3244301) (lf 3244301))) (node (node (lf 86871553228934) (lf 94564845453336) (lf 86871553228934) (lf 86871553228934)) (node (lf 35738356244535) (lf 9150639028225121796196) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810651) (lf 972878684514615316) (lf 1810651) (lf 1810651)) (node (lf 3408193) (lf 8560262135479863541828) (lf 3408193) (lf 3408193))) (node (node (lf 15235113123) (lf 8633895976193365557292) (lf 15235113123) (lf 15235113123)) (node (lf 14295802051) (lf 666607517010395144) (lf 14295802051) (lf 14295802051)) (node (lf 8121032805) (lf 972865490777735194) (lf 8121032805) (lf 8121032805)) (lf 3285391))) (node (node (node (lf 10000343173) (lf 864791193073483830) (lf 10000343173) (lf 10000343173)) (node (lf 103915728511141) (lf 9150639002936354357302) (lf 103915728511141) (lf 103915728511141)) (node (lf 120959836651660) (lf 1044909887320621064) (lf 120959836651660) (lf 120959836651660)) (node (lf 16712130743) (lf 7969741127546529169444) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187857) (lf 116557561380948) (lf 1187857) (lf 1187857)) (node (lf 11437512780695877238806) (lf 954873079011115080) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5973401685) (lf 675621313334919188) (lf 5973401685) (lf 5973401685)) (node (lf 3424537) (lf 1044926379995037734) (lf 3424537) (lf 3424537))) (node (node (lf 120409073901723) (lf 102260353220632) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325087) (lf 1103472078725873686) (lf 12819325087) (lf 12819325087)) (node (lf 1859683) (lf 828747003898052630) (lf 1859683) (lf 1859683)) (lf 3490121)) (node (node (lf 1368103) (lf 8412616112101741101100) (lf 1368103) (lf 1368103)) (node (lf 56630151012419) (lf 6051225685288554807304) (lf 56630151012419) (lf 56630151012419)) (node (lf 109412288176132714901618730) (lf 7453367395972985421850) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3539321))) (node (node (node (lf 1368199) (lf 100064887095350) (lf 1368199) (lf 1368199)) (node (lf 7449468971) (lf 954865382429720634) (lf 7449468971) (lf 7449468971)) (node (lf 14966972619) (lf 666609716033650700) (lf 14966972619) (lf 14966972619)) (node (lf 1007675) (lf 909828290805055524) (lf 1007675) (lf 1007675))) (node (node (lf 1812127763) (lf 9060532310) (lf 1812127763) (lf 1812127763)) (node (lf 136902151184567) (lf 9150639012831959007304) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120901705) (lf 1044923084413141012) (lf 8120901705) (lf 8120901705)) (node (lf 3195179) (lf 7969885249331675054128) (lf 3195179) (lf 3195179))) (node (node (lf 6375596055) (lf 981894675969933336) (lf 6375596055) (lf 6375596055)) (node (lf 106115557105825) (lf 1103486373316771876) (lf 106115557105825) (lf 106115557105825)) (node (lf 13134568226422340206628) (lf 6494001593950499291158) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3408215)) (node (node (lf 3288637449) (lf 981879283612598316) (lf 3288637449) (lf 3288637449)) (node (lf 57729796874311) (lf 6272631650169745866760) (lf 57729796874311) (lf 57729796874311)) (node (lf 1648378493627121710) (lf 101166211137574) (lf 1648378493627121710) (lf 1648378493627121710)) (lf 94567328481304))) (node (node (node (lf 352267) (lf 102261426962443) (lf 352267) (lf 352267)) (node (lf 4362477613) (lf 9150639005135377612858) (lf 4362477613) (lf 4362477613)) (node (lf 14698569875) (lf 909815095054909452) (lf 14698569875) (lf 14698569875)) (node (lf 3187075) (lf 1044925280483409956) (lf 3187075) (lf 3187075))) (node (node (lf 10000416900) (lf 1117018059967332359) (lf 10000416900) (lf 10000416900)) (node (lf 103916399648939) (lf 119853613269078) (lf 103916399648939) (lf 103916399648939)) (node (lf 12765696389844702937114) (lf 7305658332095684329492) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3522869) (lf 1044946176573243466) (lf 3522869) (lf 3522869))) (node (node (lf 105563922088080) (lf 1026940568519524376) (lf 105563922088080) (lf 105563922088080)) (node (lf 15235326147) (lf 5460866824533992112136) (lf 15235326147) (lf 15235326147)) (node (lf 61029808365639) (lf 882787995705966614) (lf 61029808365639) (lf 61029808365639)) (lf 3375461)) (node (node (lf 90068884532267569981440010) (lf 7379562420672666271798) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99135754527527676485861384) (lf 7969741112153366380552) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 974947) (lf 104465953980478) (lf 974947) (lf 974947)) (lf 9328836632))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 125351036649483) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129205167038635) (lf 8633941017687197483062) (lf 129205167038635) (lf 129205167038635)) (node (lf 119310502125705) (lf 828759097586614280) (lf 119310502125705) (lf 119310502125705)) (node (lf 1007667) (lf 118759605141592) (lf 1007667) (lf 1007667))) (node (node (lf 1663115) (lf 1116994971498381370) (lf 1663115) (lf 1663115)) (node (lf 12953460911) (lf 900825485436059712) (lf 12953460911) (lf 12953460911)) (node (lf 1531272257522516036) (lf 6272640659568023879692) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3350935) (lf 828759099599880230) (lf 3350935) (lf 3350935))) (node (node (lf 14228299908) (lf 136348502524006) (lf 14228299908) (lf 14228299908)) (node (lf 102816351084699) (lf 1117018059967332438) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733439131) (lf 828755799856988180) (lf 121510733439131) (lf 121510733439131)) (node (lf 3359035) (lf 1071975470918910040) (lf 3359035) (lf 3359035))) (node (node (lf 2885984291) (lf 1053967664244621336) (lf 2885984291) (lf 2885984291)) (node (lf 15235375299) (lf 7453115184498247565320) (lf 15235375299) (lf 15235375299)) (node (lf 108203214782563847118798886) (lf 8781559988681230073878) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3539301))) (node (node (node (lf 7158066364012550996100) (lf 954857688331354156) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403915789) (lf 1026920777310191670) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772278987) (lf 7305793433487435923464) (lf 15772278987) (lf 15772278987)) (node (lf 2040053) (lf 1071967772726902858) (lf 2040053) (lf 2040053))) (node (node (lf 1695889) (lf 109960223178824) (lf 1695889) (lf 1695889)) (node (lf 12550824083) (lf 8634058116775067467840) (lf 12550824083) (lf 12550824083)) (node (lf 9003002018649834291348) (lf 909804095912099852) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3244303) (lf 882796791798988838) (lf 3244303) (lf 3244303))) (node (node (lf 48929945346069) (lf 900819985864507416) (lf 48929945346069) (lf 48929945346069)) (node (lf 11732417495893935505438) (lf 1103478674856214536) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6376054815) (lf 891794095449096212) (lf 6376054815) (lf 6376054815)) (node (lf 3547567) (lf 999917870841004112) (lf 3547567) (lf 3547567))) (node (node (lf 6778363941) (lf 9150422824656682041388) (lf 6778363941) (lf 6778363941)) (node (lf 13490495621) (lf 6124994647185017716744) (lf 13490495621) (lf 13490495621)) (node (lf 15638241481) (lf 828753601236353050) (lf 15638241481) (lf 15638241481)) (lf 3391859))) (node (node (node (lf 13221601413) (lf 954863185889493046) (lf 13221601413) (lf 13221601413)) (node (lf 792728653582860428) (lf 8633941019886220738618) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1695823) (lf 5682263784414951669772) (lf 1695823) (lf 1695823)) (node (lf 206716307161176) (lf 7453250307880231714852) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5435957257) (lf 116555078336523) (lf 5435957257) (lf 5435957257)) (node (lf 101717107859607) (lf 109958008586312) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901719) (lf 747685509006147604) (lf 8120901719) (lf 8120901719)) (node (lf 3375389) (lf 909828291207708714) (lf 3375389) (lf 3375389))) (node (node (lf 8043618172539877081226) (lf 1116994970222805016) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 175926223028272) (lf 134702523695130) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789635) (lf 101165808402454) (lf 15369789635) (lf 15369789635)) (lf 3211601)) (node (node (lf 819750800901554310) (lf 8043735273822407524396) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217821735768159698950) (lf 738678308946083848) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130857656139978) (lf 8560199061995336056858) (lf 130857656139978) (lf 130857656139978)) (lf 3416479))) (node (node (node (lf 4899151881) (lf 864793387331960843) (lf 4899151881) (lf 4899151881)) (node (lf 11879702695) (lf 102261427191866) (lf 11879702695) (lf 11879702695)) (node (lf 1513254010252492816) (lf 720658413146783756) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1810621) (lf 7453340379872779288612) (lf 1810621) (lf 1810621))) (node (node (lf 10403111059) (lf 136347495612427) (lf 10403111059) (lf 10403111059)) (node (lf 136352328261814) (lf 8412697198885266473044) (lf 136352328261814) (lf 136352328261814)) (node (lf 136354006204616) (lf 7231862348601457147924) (lf 136354006204616) (lf 136354006204616)) (node (lf 3375405) (lf 909831590682116158) (lf 3375405) (lf 3375405))) (node (node (lf 14966595743) (lf 116554004594712) (lf 14966595743) (lf 14966595743)) (node (lf 869299194036617376) (lf 101166210834470) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 128108474425509) (lf 7969741119849947774998) (lf 128108474425509) (lf 128108474425509)) (lf 3440987)) (node (node (lf 1333122666856742920) (lf 9150611975841031946284) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 48933703852101) (lf 738665111048454152) (lf 48933703852101) (lf 48933703852101)) (node (lf 1958095) (lf 999890387479543846) (lf 1958095) (lf 1958095)) (lf 102258473893899)))) (node (node (node (node (lf 1335429) (lf 128652189450264) (lf 1335429) (lf 1335429)) (node (lf 8633859947400709554314) (lf 8043681236124437119030) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595131529) (lf 8560081958509419560968) (lf 128106595131529) (lf 128106595131529)) (node (lf 13651140118577370775602) (lf 891817190561988670) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 9887652990688889487364) (lf 954868683447631936) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12953460881) (lf 8043735284817523802176) (lf 12953460881) (lf 12953460881)) (node (lf 121510599237843) (lf 7305658327697637818380) (lf 121510599237843) (lf 121510599237843)) (node (lf 3383707) (lf 8560081975002093977638) (lf 3383707) (lf 3383707))) (node (node (lf 47830836387863) (lf 819749693805658136) (lf 47830836387863) (lf 47830836387863)) (node (lf 846779546229620890) (lf 1026940568653824090) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610245001371) (lf 7453277320681902964756) (lf 122610245001371) (lf 122610245001371)) (node (lf 3506491) (lf 909831583702794302) (lf 3506491) (lf 3506491))) (node (node (lf 11476967587) (lf 1117021358502264856) (lf 11476967587) (lf 11476967587)) (node (lf 55531042021381) (lf 6124985639985762959368) (lf 55531042021381) (lf 55531042021381)) (node (lf 66527500755045) (lf 747685509408800794) (lf 66527500755045) (lf 66527500755045)) (lf 3457383))) (node (node (node (lf 4630585349) (lf 94564845453323) (lf 4630585349) (lf 4630585349)) (node (lf 11068532859376786243596) (lf 8412697182392592056374) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 129207314800843) (lf 891787498379329544) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121147495) (lf 1044957170078908510) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302663) (lf 1026930675263766600) (lf 1302663) (lf 1302663)) (node (lf 169328146415636) (lf 9150611986836148224064) (lf 169328146415636) (lf 169328146415636)) (node (lf 52232641470535) (lf 720658413683654676) (lf 52232641470535) (lf 52232641470535)) (node (lf 3162391) (lf 8560181054193896308774) (lf 3162391) (lf 3162391))) (node (node (lf 1261056275853246472) (lf 1026920777309929496) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12953575607) (lf 134702523580428) (lf 12953575607) (lf 12953575607)) (node (lf 14967070879) (lf 8191264177221939052564) (lf 14967070879) (lf 14967070879)) (lf 3162439)) (node (node (lf 125905692565637) (lf 8043645201829859950636) (lf 125905692565637) (lf 125905692565637)) (node (lf 14295801989) (lf 7231799291609604079624) (lf 14295801989) (lf 14295801989)) (node (lf 1925227) (lf 7453250302382673575962) (lf 1925227) (lf 1925227)) (lf 3252619))) (node (node (node (lf 1105927) (lf 981884783385329718) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 8412616119798322495546) (lf 1433647) (lf 1433647)) (node (lf 7449747535) (lf 6272559594774731063308) (lf 7449747535) (lf 7449747535)) (node (lf 136904835801273) (lf 7305703376888051138596) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11879456909) (lf 1053958870366240852) (lf 11879456909) (lf 11879456909)) (node (lf 135802505322663) (lf 8634058121173113978952) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526426882073) (lf 855771900063236116) (lf 66526426882073) (lf 66526426882073)) (node (lf 3490077) (lf 891813893100847152) (lf 3490077) (lf 3490077))) (node (node (lf 156132396138508) (lf 981890277923356696) (lf 156132396138508) (lf 156132396138508)) (node (lf 106115691421873) (lf 134704671227992) (lf 106115691421873) (lf 106115691421873)) (node (lf 1053967672365564066) (lf 999887088273571862) (lf 1053967672365564066) (lf 1053967672365564066)) (lf 3375445)) (node (node (lf 819750800901554310) (lf 9150539918246993887276) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 113263053914246) (lf 891800696276959240) (lf 113263053914246) (lf 113263053914246)) (node (lf 7315742821) (lf 101166076919844) (lf 7315742821) (lf 7315742821)) (lf 3539325))) (node (node (node (lf 900799099506311300) (lf 954865384912748602) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12819226795) (lf 981886980193992762) (lf 12819226795) (lf 12819226795)) (node (lf 6107619411) (lf 738678309214519308) (lf 6107619411) (lf 6107619411)) (node (lf 16577716415) (lf 891802891542118436) (lf 16577716415) (lf 16577716415))) (node (node (lf 14161240211) (lf 1053962166686400523) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957909034) (lf 1026937270118940756) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16644776136) (lf 7969732111551181389844) (lf 16644776136) (lf 16644776136)) (node (lf 3211569) (lf 999906881764573252) (lf 3211569) (lf 3211569))) (node (node (lf 12819095703) (lf 1053958868151468056) (lf 12819095703) (lf 12819095703)) (node (lf 5033730115) (lf 134702926594110) (lf 5033730115) (lf 5033730115)) (node (lf 1099005867797004452) (lf 7453277321781414592534) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3318163)) (node (node (lf 32438613270563) (lf 7084387493895012302902) (lf 32438613270563) (lf 32438613270563)) (node (lf 48933166948361) (lf 6494001586253917896712) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040927409) (lf 101166882226224) (lf 16040927409) (lf 16040927409)) (lf 109960223064088)))) (node (node (node (node (lf 1335431) (lf 819749699509993516) (lf 1335431) (lf 1335431)) (node (lf 26941055131685) (lf 9150485880549023481910) (lf 26941055131685) (lf 26941055131685)) (node (lf 1044945627757707400) (lf 101164197216264) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2007219) (lf 972885282389688388) (lf 2007219) (lf 2007219))) (node (node (lf 774698310208405636) (lf 105559961894923) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 483379) (lf 9150539929242110165056) (lf 483379) (lf 483379)) (node (lf 121510599237829) (lf 7969759128750899150860) (lf 121510599237829) (lf 121510599237829)) (node (lf 3326217) (lf 909828290939273254) (lf 3326217) (lf 3326217))) (node (node (lf 84023517546408279781031942) (lf 94563771711512) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953559213) (lf 1117012562409209946) (lf 12953559213) (lf 12953559213)) (node (lf 990912328639266970) (lf 891813891221798932) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3309887) (lf 8560181070686570725444) (lf 3309887) (lf 3309887))) (node (node (lf 12013854883) (lf 819749695953223724) (lf 12013854883) (lf 12013854883)) (node (lf 13490495683) (lf 7231790284410349322248) (lf 13490495683) (lf 13490495683)) (node (lf 8121032807) (lf 891800697484918810) (lf 8121032807) (lf 8121032807)) (lf 3457387))) (node (node (node (lf 4630683653) (lf 837769595309211702) (lf 4630683653) (lf 4630683653)) (node (lf 103915460059301) (lf 8634103147273783115830) (lf 103915460059301) (lf 103915460059301)) (node (lf 14832722061) (lf 8191264170624869285896) (lf 14832722061) (lf 14832722061)) (node (lf 7986798647) (lf 7305658340891777351716) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695903) (lf 1117002667811340360) (lf 1695903) (lf 1695903)) (node (lf 34638307581975) (lf 954873077937373256) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151126) (lf 7231799298206673846292) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293463) (lf 8560199068592405823526) (lf 3293463) (lf 3293463))) (node (node (lf 6107389979) (lf 864793387331960856) (lf 6107389979) (lf 6107389979)) (node (lf 105015911309471) (lf 134702523645972) (lf 105015911309471) (lf 105015911309471)) (node (lf 23623090256) (lf 1071938082557263892) (lf 23623090256) (lf 23623090256)) (lf 3293511)) (node (node (lf 125355399856260) (lf 7822320301741961707564) (lf 125355399856260) (lf 125355399856260)) (node (lf 1630279) (lf 8559964864919107715080) (lf 1630279) (lf 1630279)) (node (lf 109412288176133265261609034) (lf 101165405175834) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3449251))) (node (node (node (lf 581639) (lf 1026920779927552054) (lf 581639) (lf 581639)) (node (lf 7449485359) (lf 954865381355978810) (lf 7449485359) (lf 7449485359)) (node (lf 7449731143) (lf 7231790286609372577804) (lf 7449731143) (lf 7449731143)) (node (lf 1121530463204868280) (lf 8560081973902582349860) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 792721505079361672) (lf 119856096297046) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 9076626847213796245654) (lf 9150611991234194735176) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426865737) (lf 87970862989332) (lf 66526426865737) (lf 66526426865737)) (node (lf 3408169) (lf 1044936280431722544) (lf 3408169) (lf 3408169))) (node (node (lf 4228112411) (lf 1116998268757737496) (lf 4228112411) (lf 4228112411)) (node (lf 106115691323553) (lf 1103475378200330276) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731139018789) (lf 828752501456273430) (lf 57731139018789) (lf 57731139018789)) (lf 3490133)) (node (node (lf 3288653833) (lf 1053936877918928940) (lf 3288653833) (lf 3288653833)) (node (lf 57729259987013) (lf 999887087334047752) (lf 57729259987013) (lf 57729259987013)) (node (lf 1957999) (lf 972867690203643940) (lf 1957999) (lf 1957999)) (lf 119856096296967))) (node (node (node (lf 1138699) (lf 981886982408585274) (lf 1138699) (lf 1138699)) (node (lf 16040583343) (lf 8634103149472806371386) (lf 16040583343) (lf 16040583343)) (node (lf 14295916739) (lf 101165808320524) (lf 14295916739) (lf 14295916739)) (node (lf 16510599358) (lf 8560199067492894195748) (lf 16510599358) (lf 16510599358))) (node (node (lf 5704458261) (lf 125351171489803) (lf 5704458261) (lf 5704458261)) (node (lf 105016045559987) (lf 1117009263874326612) (lf 105016045559987) (lf 105016045559987)) (node (lf 50033349713947) (lf 6494001592850987663380) (lf 50033349713947) (lf 50033349713947)) (node (lf 3424565) (lf 1044943977549987910) (lf 3424565) (lf 3424565))) (node (node (lf 105563922088080) (lf 6845808664) (lf 105563922088080) (lf 105563922088080)) (node (lf 13356277955) (lf 1103500669249847366) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616135) (lf 909828289865531414) (lf 61029942616135) (lf 61029942616135)) (lf 3490145)) (node (node (lf 90067113590792198824411146) (lf 8412553067204515938358) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729796874249) (lf 7305658325498614562824) (lf 57729796874249) (lf 57729796874249)) (node (lf 15973810352) (lf 96767761317936) (lf 15973810352) (lf 15973810352)) (lf 116557561364504)))) (node (node (node (node (lf 1597579) (lf 900814492534374444) (lf 1597579) (lf 1597579)) (node (lf 59926403964941) (lf 954863183406465078) (lf 59926403964941) (lf 59926403964941)) (node (lf 12175256455500754599946) (lf 1071957875511640072) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1859795) (lf 1044943975939375174) (lf 1859795) (lf 1859795))) (node (node (lf 1187979) (lf 1116998270033264704) (lf 1187979) (lf 1187979)) (node (lf 12550856883) (lf 1053947873035206720) (lf 12550856883) (lf 12550856883)) (node (lf 9003002018649834406084) (lf 891813890684928012) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3293453) (lf 1044936279760633894) (lf 3293453) (lf 3293453))) (node (node (lf 100065692762246) (lf 1053936877918584856) (lf 100065692762246) (lf 100065692762246)) (node (lf 35738356244511) (lf 1117021358502264934) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810645) (lf 7453340371076686266388) (lf 1810645) (lf 1810645)) (node (lf 3440961) (lf 972886377069412422) (lf 3440961) (lf 3440961))) (node (node (lf 8338730055520019054755) (lf 9150404810258172526636) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15369543875) (lf 7969660047360073564168) (lf 15369543875) (lf 15369543875)) (node (lf 7047258185) (lf 1044923084815794202) (lf 7047258185) (lf 7047258185)) (lf 3309935))) (node (node (node (lf 11074084997) (lf 900819990092513334) (lf 11074084997) (lf 11074084997)) (node (lf 97318390243469) (lf 7379562422871689527354) (lf 97318390243469) (lf 97318390243469)) (node (lf 13557596300) (lf 8191327221019652587528) (lf 13557596300) (lf 13557596300)) (node (lf 2023607) (lf 8560036937906308562980) (lf 2023607) (lf 2023607))) (node (node (lf 1140957193) (lf 981901276328181844) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091763) (lf 8634031099575349706824) (lf 105015777091763) (lf 105015777091763)) (node (lf 48934106603593) (lf 7969669061156398088212) (lf 48934106603593) (lf 48934106603593)) (node (lf 3490073) (lf 8560262118987189125158) (lf 3490073) (lf 3490073))) (node (node (lf 120409073868947) (lf 981886979388424216) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819292335) (lf 747680009770287126) (lf 12819292335) (lf 12819292335)) (node (lf 6913040483) (lf 7453178242589612261398) (lf 6913040483) (lf 6913040483)) (lf 3162443)) (node (node (lf 6912532515) (lf 900814490319781932) (lf 6912532515) (lf 6912532515)) (node (lf 56630687883331) (lf 6125012661583527231496) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407411962059) (lf 7453376403172240179226) (lf 131407411962059) (lf 131407411962059)) (lf 3187075))) (node (node (node (lf 1630343) (lf 1053942377691824182) (lf 1630343) (lf 1630343)) (node (lf 4228243495) (lf 8634031091878768312378) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 7969660049559096819724) (lf 16040714443) (lf 16040714443)) (node (lf 1007725) (lf 101166076264484) (lf 1007725) (lf 1007725))) (node (node (lf 10134659219) (lf 6845808651) (lf 10134659219) (lf 10134659219)) (node (lf 12886417590) (lf 1026937269984608340) (lf 12886417590) (lf 12886417590)) (node (lf 5973286937) (lf 1071944682177413140) (lf 5973286937) (lf 5973286937)) (node (lf 3244331) (lf 8560181059691454447664) (lf 3244331) (lf 3244331))) (node (node (lf 6375858207) (lf 1026930672914726936) (lf 6375858207) (lf 6375858207)) (node (lf 106115288670369) (lf 1103490771363348516) (lf 106115288670369) (lf 106115288670369)) (node (lf 13134550210374361710628) (lf 828753600967917590) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3424599)) (node (node (lf 7046832165) (lf 8634058105779951190060) (lf 7046832165) (lf 7046832165)) (node (lf 44535120453641) (lf 6493992579054663139336) (lf 44535120453641) (lf 44535120453641)) (node (lf 13503516619794991923246) (lf 891803996422455334) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 100064618266648))) (node (node (node (lf 614411) (lf 102263910350906) (lf 614411) (lf 614411)) (node (lf 3288702993) (lf 7822320312737077985344) (lf 3288702993) (lf 3288702993)) (node (lf 981901281160872082) (lf 87970326118412) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3195139) (lf 8560262117887677497380) (lf 3195139) (lf 3195139))) (node (node (lf 116558232961156) (lf 1117018059967332363) (lf 116558232961156) (lf 116558232961156)) (node (lf 103916399583387) (lf 1053962166686400598) (lf 103916399583387) (lf 103916399583387)) (node (lf 12765696388194831515674) (lf 7453232284685629177876) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3359031) (lf 1071967774337515594) (lf 3359031) (lf 3359031))) (node (node (lf 105563922088080) (lf 119853613269016) (lf 105563922088080) (lf 105563922088080)) (node (lf 13624729795) (lf 5534653800828964536328) (lf 13624729795) (lf 13624729795)) (node (lf 56631493189671) (lf 909809593470238742) (lf 56631493189671) (lf 56631493189671)) (lf 3391845)) (node (node (lf 96218878664867) (lf 7822284278442500816950) (lf 96218878664867) (lf 96218878664867)) (node (lf 119310502125765) (lf 8191102041038283653128) (lf 119310502125765) (lf 119310502125765)) (node (lf 974931) (lf 107764488863812) (lf 974931) (lf 974931)) (lf 119855827861528))))) (node (node (node (node (node (lf 1106053) (lf 125353654517784) (lf 1106053) (lf 1106053)) (node (lf 129205167055019) (lf 9150449851752004452406) (lf 129205167055019) (lf 129205167055019)) (node (lf 128106595147913) (lf 7305703361494888349704) (lf 128106595147913) (lf 128106595147913)) (node (lf 811091) (lf 122058140024926) (lf 811091) (lf 811091))) (node (node (lf 1155085) (lf 900825487650652224) (lf 1155085) (lf 1155085)) (node (lf 106114751766673) (lf 8633977051981774651456) (lf 106114751766673) (lf 106114751766673)) (node (lf 1531272257522515988) (lf 6494001588452941152268) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3449251) (lf 7305703377987562766374) (lf 3449251) (lf 3449251))) (node (node (lf 17044108140563) (lf 136347495743499) (lf 17044108140563) (lf 17044108140563)) (node (lf 855787295844221098) (lf 128649974825046) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 121510733373595) (lf 7453250299084138692628) (lf 121510733373595) (lf 121510733373595)) (node (lf 3391803) (lf 1044957171689521246) (lf 3391803) (lf 3391803))) (node (node (lf 3422855203) (lf 1117018059967332376) (lf 3422855203) (lf 3422855203)) (node (lf 8338874188302428700867) (lf 5534689829625983565832) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214755541699262988326) (lf 1044917583902015510) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3359079))) (node (node (node (lf 872488965) (lf 94567328825388) (lf 872488965) (lf 872488965)) (node (lf 11068262641749675245580) (lf 100062403936310) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14698504387) (lf 882780299124572168) (lf 14698504387) (lf 14698504387)) (node (lf 2007269) (lf 118757993939024) (lf 2007269) (lf 2007269))) (node (node (lf 1302667) (lf 109960491614280) (lf 1302667) (lf 1302667)) (node (lf 837769598262853778) (lf 9150566950839874437184) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 52232775721031) (lf 8560199054298754662412) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260687) (lf 7969876236634862157862) (lf 3260687) (lf 3260687))) (node (node (lf 48929945346057) (lf 954863182198259736) (lf 48929945346057) (lf 48929945346057)) (node (lf 11732412989545260630046) (lf 134702523547656) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 52232909938767) (lf 7969885233938512265236) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178821) (lf 1044953867785797712) (lf 3178821) (lf 3178821))) (node (node (lf 827429) (lf 7379562415175108132908) (lf 827429) (lf 827429)) (node (lf 125908377215173) (lf 6272568599774962565128) (lf 125908377215173) (lf 125908377215173)) (node (lf 136904835899593) (lf 7305658335394219212826) (lf 136904835899593) (lf 136904835899593)) (lf 3424627))) (node (node (node (lf 11074183301) (lf 100064618528822) (lf 11074183301) (lf 11074183301)) (node (lf 846773498580123788) (lf 7822320309438543102010) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5436465227) (lf 720657313635139596) (lf 5436465227) (lf 5436465227)) (node (lf 206716307046488) (lf 7969759141945038684196) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 5436219409) (lf 116557561512020) (lf 5436219409) (lf 5436219409)) (node (lf 135802102669479) (lf 1053952271081717832) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401625) (lf 765699907515662356) (lf 5973401625) (lf 5973401625)) (node (lf 3391773) (lf 909820588586516522) (lf 3391773) (lf 3391773))) (node (node (lf 1812111373) (lf 900825483422728216) (lf 1812111373) (lf 1812111373)) (node (lf 21475369022) (lf 16443179168) (lf 21475369022) (lf 21475369022)) (node (lf 15369789603) (lf 891800697216483350) (lf 15369789603) (lf 15369789603)) (lf 3244369)) (node (node (lf 95668720124038) (lf 8412670155297269645356) (lf 95668720124038) (lf 95668720124038)) (node (lf 927851487757353094) (lf 747685508200841224) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 130857656139946) (lf 8781559990880253329434) (lf 130857656139946) (lf 130857656139946)) (lf 3441021))) (node (node (node (lf 79791760533807327459983364) (lf 900822189115768890) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12819243183) (lf 1053944574500323386) (lf 12819243183) (lf 12819243183)) (node (lf 1728595) (lf 7453160222693544607756) (lf 1728595) (lf 1728595)) (node (lf 16376365244) (lf 7305793448880598712356) (lf 16376365244) (lf 16376365244))) (node (node (lf 12013723795) (lf 136348770959446) (lf 12013723795) (lf 12013723795)) (node (lf 16644571321) (lf 981901273845153876) (lf 16644571321) (lf 16644571321)) (node (lf 14564360392) (lf 7305649324896429572116) (lf 14564360392) (lf 14564360392)) (node (lf 3440941) (lf 972881985465417790) (lf 3440941) (lf 3440941))) (node (node (lf 10671579287) (lf 981901273039798296) (lf 10671579287) (lf 10671579287)) (node (lf 869298094524989600) (lf 1103500667102363686) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 125909316706469) (lf 8560036930209727168534) (lf 125909316706469) (lf 125909316706469)) (lf 3490139)) (node (node (lf 1333122667527831560) (lf 1053936877919060012) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 57729796874309) (lf 7969732104954111623176) (lf 57729796874309) (lf 57729796874309)) (node (lf 1958063) (lf 1044926383753330726) (lf 1958063) (lf 1958063)) (lf 102263909990424)))) (node (node (node (node (lf 1597573) (lf 136348502523928) (lf 1597573) (lf 1597573)) (node (lf 8633913991695816810634) (lf 8412616117599299239990) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 128107668906121) (lf 882806691161735176) (lf 128107668906121) (lf 128107668906121)) (node (lf 2023669) (lf 909831589071503422) (lf 2023669) (lf 2023669))) (node (node (lf 9731940485) (lf 105558888153099) (lf 9731940485) (lf 9731940485)) (node (lf 864788446912544912) (lf 8412670166292385923136) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 119311307530437) (lf 7453232280287582666764) (lf 119311307530437) (lf 119311307530437)) (node (lf 3178761) (lf 855785095410728998) (lf 3178761) (lf 3178761))) (node (node (lf 47832447000599) (lf 837764092583575576) (lf 47832447000599) (lf 47832447000599)) (node (lf 855786745484361882) (lf 8634103167064992415834) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999920078253867210) (lf 792714903646765076) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3522875) (lf 8191264200311683235902) (lf 3522875) (lf 3522875))) (node (node (lf 12013838499) (lf 7084369473998944649260) (lf 12013838499) (lf 12013838499)) (node (lf 11953868501719538221060) (lf 6493920521460625080328) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 57731273498697) (lf 765699907918315546) (lf 57731273498697) (lf 57731273498697)) (lf 3309929))) (node (node (node (lf 2483134469) (lf 1116987274648551468) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292645) (lf 8634058111277509328950) (lf 97318390292645) (lf 97318390292645)) (node (lf 8634058124478159274122) (lf 7969885227341442498568) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121147479) (lf 6272640672762163413028) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433735) (lf 1026930672914726923) (lf 1433735) (lf 1433735)) (node (lf 20669825044) (lf 1053947873035337792) (lf 20669825044) (lf 20669825044)) (node (lf 47834326425623) (lf 6124994653782087483412) (lf 47834326425623) (lf 47834326425623)) (node (lf 3211543) (lf 909818389563260966) (lf 3211543) (lf 3211543))) (node (node (lf 1269787) (lf 100062403674136) (lf 1269787) (lf 1269787)) (node (lf 12953575599) (lf 134700913033236) (lf 12953575599) (lf 12953575599)) (node (lf 122610177917086) (lf 8781559987581718446100) (lf 122610177917086) (lf 122610177917086)) (lf 3211591)) (node (node (lf 94569074278532) (lf 8412580083304722071596) (lf 94569074278532) (lf 94569074278532)) (node (lf 15369543813) (lf 7453160220494521352200) (lf 15369543813) (lf 15369543813)) (node (lf 61030211084363) (lf 7453277323980437848090) (lf 61030211084363) (lf 61030211084363)) (lf 3375481))) (node (node (node (lf 73735) (lf 981884780365135883) (lf 73735) (lf 73735)) (node (lf 3288719403) (lf 900822186901176378) (lf 3288719403) (lf 3288719403)) (node (lf 5302214727) (lf 6493920523659648335884) (lf 5302214727) (lf 5302214727)) (node (lf 1121531563521933528) (lf 7453277329477995986980) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10805715081) (lf 1117009264881107028) (lf 10805715081) (lf 10805715081)) (node (lf 7010591510958326464662) (lf 9150566955237920948296) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973385289) (lf 882793497827508244) (lf 5973385289) (lf 5973385289)) (node (lf 3522845) (lf 909828291610361904) (lf 3522845) (lf 3522845))) (node (node (lf 19059081228) (lf 1026926274868150296) (lf 19059081228) (lf 19059081228)) (node (lf 106115691421857) (lf 118757994225752) (lf 106115691421857) (lf 106115691421857)) (node (lf 1876069) (lf 1044923084547358742) (lf 1876069) (lf 1876069)) (lf 3391829)) (node (node (lf 3288653861) (lf 981879282807259180) (lf 3288653861) (lf 3288653861)) (node (lf 1646665) (lf 909815094786473992) (lf 1646665) (lf 1646665)) (node (lf 7315742765) (lf 891802896910827556) (lf 7315742765) (lf 7315742765)) (lf 3383707))) (node (node (node (lf 109960357789828) (lf 102263641784378) (lf 109960357789828) (lf 109960357789828)) (node (lf 16040452267) (lf 8634058113476532584506) (lf 16040452267) (lf 16040452267)) (node (lf 5839151171) (lf 747685508469276684) (lf 5839151171) (lf 5839151171)) (node (lf 16040845503) (lf 7969885242734605287460) (lf 16040845503) (lf 16040845503))) (node (node (lf 7748434236364146507923) (lf 1053962168901124186) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957909018) (lf 8634103163766457532500) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 136354006204616) (lf 8191093040436098662420) (lf 136354006204616) (lf 136354006204616)) (node (lf 3309873) (lf 108863999836230) (lf 3309873) (lf 3309873))) (node (node (lf 14966579351) (lf 1117009263874179096) (lf 14966579351) (lf 14966579351)) (node (lf 5033746499) (lf 16443179088) (lf 5033746499) (lf 5033746499)) (node (lf 1099004218327990436) (lf 7969786155846221561878) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3375457)) (node (node (lf 58827831877675) (lf 7379535399074901999670) (lf 58827831877675) (lf 58827831877675)) (node (lf 57729259970569) (lf 828753600028393480) (lf 57729259970569) (lf 57729259970569)) (node (lf 1949928) (lf 882802294725836848) (lf 1949928) (lf 1949928)) (lf 109960491499544)))) (node (node (node (node (lf 1597575) (lf 837764092583575563) (lf 1597575) (lf 1597575)) (node (lf 26941055131661) (lf 954863182332723254) (lf 26941055131661) (lf 26941055131661)) (node (lf 1044953874296258696) (lf 972878683709308936) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 2023651) (lf 999906880153960516) (lf 2023651) (lf 2023651))) (node (node (lf 385041) (lf 105562445234240) (lf 385041) (lf 385041)) (node (lf 417827) (lf 981890277923536960) (lf 417827) (lf 417827)) (node (lf 121510599237781) (lf 828759097855049740) (lf 121510599237781) (lf 121510599237781)) (node (lf 3178765) (lf 101166210482214) (lf 3178765) (lf 3178765))) (node (node (lf 100615985488019) (lf 981879282806915096) (lf 100615985488019) (lf 100615985488019)) (node (lf 105565801365676) (lf 9150639022727563657306) (lf 105565801365676) (lf 105565801365676)) (node (lf 999919527894007962) (lf 909828289731313684) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3350935) (lf 972885277557784644) (lf 3350935) (lf 3350935))) (node (node (lf 15235080355) (lf 8412535047308448284716) (lf 15235080355) (lf 15235080355)) (node (lf 117111478853827) (lf 7305577260705321746440) (lf 117111478853827) (lf 117111478853827)) (node (lf 7047274569) (lf 909815095994433562) (lf 7047274569) (lf 7047274569)) (lf 3539307))) (node (node (node (lf 4630814725) (lf 837769590141796363) (lf 4630814725) (lf 4630814725)) (node (lf 95119232770189) (lf 9150611981338590085174) (lf 95119232770189) (lf 95119232770189)) (node (lf 14832672909) (lf 8560199052099731406856) (lf 14832672909) (lf 14832672909)) (node (lf 7986667575) (lf 7453232293481722200100) (lf 7986667575) (lf 7986667575))) (node (node (lf 1695919) (lf 1117002668079775816) (lf 1695919) (lf 1695919)) (node (lf 11437512784544503578662) (lf 8043735289215570313288) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103367511405016791359471638) (lf 7305586274501646270484) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326231) (lf 8781559997477323096102) (lf 3326231) (lf 3326231))) (node (node (lf 85232590957989897410068490) (lf 900822184887795736) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819325111) (lf 1103500665894404116) (lf 12819325111) (lf 12819325111)) (node (lf 193520355442768) (lf 8560262109091584475156) (lf 193520355442768) (lf 193520355442768)) (lf 3342663)) (node (node (lf 1026915284114751620) (lf 900814489246040108) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 43435608825923) (lf 8781325793804024987656) (lf 43435608825923) (lf 43435608825923)) (node (lf 109412288176133265261609002) (lf 999900282681540634) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3473785))) (node (node (node (lf 1122439) (lf 100064618659894) (lf 1122439) (lf 1122439)) (node (lf 3154468903) (lf 8043735281518988918842) (lf 3154468903) (lf 3154468903)) (node (lf 7449862223) (lf 7305577262904345001996) (lf 7449862223) (lf 7449862223)) (node (lf 1007723) (lf 855785095276511268) (lf 1007723) (lf 1007723))) (node (node (lf 1543675923) (lf 125353386082390) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 1053952271081848904) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48933972287513) (lf 972865490375082004) (lf 48933972287513) (lf 48933972287513)) (node (lf 3457321) (lf 7453340386469849055280) (lf 3457321) (lf 3457321))) (node (node (lf 6375596059) (lf 954873077803057176) (lf 6375596059) (lf 6375596059)) (node (lf 106115557171377) (lf 1103478676735262756) (lf 106115557171377) (lf 106115557171377)) (node (lf 59930162274341) (lf 7453223278585886048278) (lf 59930162274341) (lf 59930162274341)) (lf 3539285)) (node (node (lf 7046832167) (lf 1116987273641639980) (lf 7046832167) (lf 7046832167)) (node (lf 40136939708425) (lf 1044923083607834632) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076833871) (lf 1044925284241702948) (lf 61030076833871) (lf 61030076833871)) (lf 94567060045848))) (node (node (node (lf 106507) (lf 981886979388424203) (lf 106507) (lf 106507)) (node (lf 1450033) (lf 9150611983537613340730) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 882793497290637324) (lf 14295916691) (lf 14295916691)) (node (lf 15973728446) (lf 8781559996377811468324) (lf 15973728446) (lf 15973728446))) (node (node (lf 5704458261) (lf 125353654534244) (lf 5704458261) (lf 5704458261)) (node (lf 105016045559979) (lf 9150639019429028773972) (lf 105016045559979) (lf 105016045559979)) (node (lf 12765696389844703002698) (lf 828753600833699860) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3473717) (lf 1071965575314260038) (lf 3473717) (lf 3473717))) (node (node (lf 10805821584) (lf 128649974693912) (lf 10805821584) (lf 10805821584)) (node (lf 13624713411) (lf 134704670638160) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616103) (lf 972878684648833046) (lf 61029942616103) (lf 61029942616103)) (lf 3514795)) (node (node (lf 90068884478223274941366282) (lf 837769593094619190) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57730333745161) (lf 7453232278088559411208) (lf 57730333745161) (lf 57730333745161)) (node (lf 1900720) (lf 972874287273410608) (lf 1900720) (lf 1900720)) (lf 9060401176)))) (node (node (node (node (lf 1335443) (lf 900814488306286603) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 8634031089679745056822) (lf 26941055082509) (lf 26941055082509)) (node (lf 12175328513094792527882) (lf 7453340364479616499720) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1859763) (lf 111061412479050) (lf 1859763) (lf 1859763))) (node (node (lf 1187975) (lf 954873077803057159) (lf 1187975) (lf 1187975)) (node (lf 12282388643) (lf 1116998268757917760) (lf 12282388643) (lf 12282388643)) (node (lf 9003002018649834406036) (lf 909828289194442764) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3326221) (lf 1071957877524906022) (lf 3326221) (lf 3326221))) (node (node (lf 100066162565254) (lf 1116987273641295896) (lf 100066162565254) (lf 100066162565254)) (node (lf 34638576148527) (lf 675614719150833672) (lf 34638576148527) (lf 34638576148527)) (node (lf 1826911) (lf 7969849205141493235732) (lf 1826911) (lf 1826911)) (node (lf 3473729) (lf 1044943972181082182) (lf 3473729) (lf 3473729))) (node (node (lf 1351717) (lf 7822257251347178405932) (lf 1351717) (lf 1351717)) (node (lf 125908377182403) (lf 8559955857719852957704) (lf 125908377182403) (lf 125908377182403)) (node (lf 8121032777) (lf 6493992588950267789338) (lf 8121032777) (lf 8121032777)) (lf 3342703))) (node (node (node (lf 13221568645) (lf 900819990360948790) (lf 13221568645) (lf 13221568645)) (node (lf 103915728511117) (lf 7822284280641524072506) (lf 103915728511117) (lf 103915728511117)) (node (lf 14765605004) (lf 8560262102494514708488) (lf 14765605004) (lf 14765605004)) (node (lf 2039929) (lf 8781397866791225835556) (lf 2039929) (lf 2039929))) (node (node (lf 3288473613) (lf 1026937272333533268) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091751) (lf 9150539933640156676168) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426882133) (lf 6125012668180596998164) (lf 66526426882133) (lf 66526426882133)) (node (lf 3522841) (lf 828759099868315690) (lf 3522841) (lf 3522841))) (node (node (lf 837756402512576650) (lf 1026922976333217816) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12819292319) (lf 134702523662358) (lf 12819292319) (lf 12819292319)) (node (lf 7181475939) (lf 738678309885607958) (lf 7181475939) (lf 7181475939)) (lf 3195211)) (node (node (lf 6912598055) (lf 8633977040986658373676) (lf 6912598055) (lf 6912598055)) (node (lf 98530627489893313900199942) (lf 828747002958528520) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407411962027) (lf 909811792493494298) (lf 131407411962027) (lf 131407411962027)) (lf 3219847))) (node (node (node (lf 1122313) (lf 1116992772206690358) (lf 1122313) (lf 1122313)) (node (lf 7449468967) (lf 9150539925943575281722) (lf 7449468967) (lf 7449468967)) (node (lf 14966972615) (lf 8191020978444014092300) (lf 14966972615) (lf 14966972615)) (node (lf 25502367852) (lf 972878685588357156) (lf 25502367852) (lf 25502367852))) (node (node (lf 10403094675) (lf 9328967766) (lf 10403094675) (lf 10403094675)) (node (lf 136352328261814) (lf 116555078352980) (lf 136352328261814) (lf 136352328261814)) (node (lf 8120901657) (lf 6125057704176870785044) (lf 8120901657) (lf 8120901657)) (node (lf 3260715) (lf 8560199074089963962416) (lf 3260715) (lf 3260715))) (node (node (lf 10805829787) (lf 109958008471576) (lf 10805829787) (lf 10805829787)) (node (lf 869299194305118384) (lf 134701180911652) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13134568224772871192612) (lf 7305658333195195957270) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3490135)) (node (node (lf 7046733833) (lf 9150566939844758159404) (lf 7046733833) (lf 7046733833)) (node (lf 57730333745223) (lf 828752500516749320) (lf 57730333745223) (lf 57730333745223)) (node (lf 1958123) (lf 909818394931970086) (lf 1958123) (lf 1958123)) (lf 100059182202891))) (node (node (node (lf 1155211) (lf 1053944576715079738) (lf 1155211) (lf 1155211)) (node (lf 11215908654132681342992) (lf 900825484362317888) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1744981) (lf 972865489838211084) (lf 1744981) (lf 1744981)) (node (lf 3227907) (lf 8781695104366632828964) (lf 3227907) (lf 3227907))) (node (node (lf 14228299922) (lf 1117018061242564708) (lf 14228299922) (lf 14228299922)) (node (lf 105015911276715) (lf 1117012562409111638) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610379350227) (lf 747678907372978196) (lf 122610379350227) (lf 122610379350227)) (node (lf 3408183) (lf 118759604551760) (lf 3408183) (lf 3408183))) (node (node (lf 12886220944) (lf 1053962166686400536) (lf 12886220944) (lf 12886220944)) (node (lf 14161600707) (lf 720652915320127496) (lf 14161600707) (lf 14161600707)) (node (lf 65428391780423) (lf 7969903249436533407766) (lf 65428391780423) (lf 65428391780423)) (lf 3424613)) (node (node (lf 102816082665643) (lf 864791189785149494) (lf 102816082665643) (lf 102816082665643)) (node (lf 128106595147973) (lf 8560036922513145774088) (lf 128106595147973) (lf 128106595147973)) (node (lf 974899) (lf 108864000491590) (lf 974899) (lf 974899)) (lf 119852807421963))))) (node (node (node (node (node (lf 1138821) (lf 9060532248) (lf 1138821) (lf 1138821)) (node (lf 129205167022243) (lf 7822320307239519846454) (lf 129205167022243) (lf 129205167022243)) (node (lf 128107668906181) (lf 7453277314084833198088) (lf 128107668906181) (lf 128107668906181)) (node (lf 811059) (lf 127555698163816) (lf 811059) (lf 811059))) (node (node (lf 3020038157) (lf 900825483422728203) (lf 3020038157) (lf 3020038157)) (node (lf 12953460909) (lf 9150485886046581620800) (lf 12953460909) (lf 12953460909)) (node (lf 1531270608053633044) (lf 828753600296828940) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3514795) (lf 7453277330577507614758) (lf 3514795) (lf 3514795))) (node (node (lf 47830433718291) (lf 136348770959462) (lf 47830433718291) (lf 47830433718291)) (node (lf 855787295844221082) (lf 136347495743574) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610245066955) (lf 7969759133148945661972) (lf 122610245066955) (lf 122610245066955)) (node (lf 3440955) (lf 1071978769453793374) (lf 3440955) (lf 3440955))) (node (node (lf 2886000675) (lf 128649974824984) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 720657313366704136) (lf 1613893) (lf 1613893)) (node (lf 108203214782563297027211302) (lf 8560262110191096102934) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3408231))) (node (node (node (lf 1409359877) (lf 981879286095626284) (lf 1409359877) (lf 1409359877)) (node (lf 11068532859376786292772) (lf 1053942375477067830) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 15772246211) (lf 7969876220142187741192) (lf 15772246211) (lf 15772246211)) (node (lf 2007253) (lf 127554087092304) (lf 2007253) (lf 2007253))) (node (node (lf 1433739) (lf 981894679258415176) (lf 1433739) (lf 1433739)) (node (lf 20669939748) (lf 1026926275002662976) (lf 20669939748) (lf 20669939748)) (node (lf 52232775720983) (lf 8781559983183671934988) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293455) (lf 891803991053746214) (lf 3293455) (lf 3293455))) (node (node (lf 48929945329673) (lf 100061329932312) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115691405495) (lf 1103492968507588616) (lf 106115691405495) (lf 106115691405495)) (node (lf 12913148743045081579550) (lf 8560181044298291658772) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3195205)) (node (node (lf 6778363941) (lf 7822284272944942678060) (lf 6778363941) (lf 6778363941)) (node (lf 125907571875973) (lf 6493929528659879837704) (lf 125907571875973) (lf 125907571875973)) (node (lf 16712016073) (lf 7453232287984164061210) (lf 16712016073) (lf 16712016073)) (lf 3506547))) (node (node (node (lf 13221666949) (lf 100061329932299) (lf 13221666949) (lf 13221666949)) (node (lf 846771849111306380) (lf 900822185827434554) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436465223) (lf 6051198665889813790732) (lf 5436465223) (lf 5436465223)) (node (lf 136905775456473) (lf 828759099465662500) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 9731940489) (lf 1053958870097805396) (lf 9731940489) (lf 9731940489)) (node (lf 135802102669463) (lf 1117002666804428872) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426882121) (lf 792721505279934484) (lf 66526426882121) (lf 66526426882121)) (node (lf 3440925) (lf 7969903260431649685546) (lf 3440925) (lf 3440925))) (node (node (lf 19059130388) (lf 954868679756480536) (lf 19059130388) (lf 19059130388)) (node (lf 21475369008) (lf 134703463268422) (lf 21475369008) (lf 21475369008)) (node (lf 15772442819) (lf 909815095725998102) (lf 15772442819) (lf 15772442819)) (lf 3293521)) (node (node (lf 100066766635142) (lf 954857685848326188) (lf 100066766635142) (lf 100066766635142)) (node (lf 109964519030918) (lf 792721504474628104) (lf 109964519030918) (lf 109964519030918)) (node (lf 130857655943338) (lf 747687708834709540) (lf 130857655943338) (lf 130857655943338)) (lf 3473789))) (node (node (node (lf 79174032212100) (lf 900822189384204346) (lf 79174032212100) (lf 79174032212100)) (node (lf 16040468655) (lf 1116994970223034426) (lf 16040468655) (lf 16040468655)) (node (lf 5839167571) (lf 6125012663782550487052) (lf 5839167571) (lf 5839167571)) (node (lf 16577847519) (lf 882795692287361060) (lf 16577847519) (lf 16577847519))) (node (node (lf 14161207443) (lf 119855827959898) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 8634058127770183745620) (lf 1531963) (lf 1531963)) (node (lf 16644776148) (lf 7453223277486374420500) (lf 16644776148) (lf 16644776148)) (node (lf 3457325) (lf 891820490707484740) (lf 3457325) (lf 3457325))) (node (node (lf 12819095707) (lf 1026937269984591896) (lf 12819095707) (lf 12819095707)) (node (lf 1597507) (lf 1103492971191943216) (lf 1597507) (lf 1597507)) (node (lf 128108474179749) (lf 828755799991205910) (lf 128108474179749) (lf 128108474179749)) (lf 3539291)) (node (node (lf 1400875) (lf 1116987273641771052) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 8560027915313891016712) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943823) (lf 891806195445710890) (lf 16040943823) (lf 16040943823)) (lf 105562176487448)))) (node (node (node (node (lf 1138823) (lf 136347495104523) (lf 1138823) (lf 1138823)) (node (lf 8633913991695749628042) (lf 900819987877920822) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1044953874296258756) (lf 891813890416492552) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 2007267) (lf 891820489096872004) (lf 2007267) (lf 2007267))) (node (node (lf 11611021453) (lf 1026926274868150283) (lf 11611021453) (lf 11611021453)) (node (lf 1466419) (lf 954868680964603968) (lf 1466419) (lf 1466419)) (node (lf 119311307530389) (lf 828755799320117260) (lf 119311307530389) (lf 119311307530389)) (node (lf 3211529) (lf 882806693175001126) (lf 3211529) (lf 3211529))) (node (node (lf 84022336846697872777953286) (lf 900814488306286616) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953559227) (lf 9150612001129799385178) (lf 12953559227) (lf 12953559227)) (node (lf 999920078253867162) (lf 7969786154746709934100) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211583) (lf 891820483728162884) (lf 3211583) (lf 3211583))) (node (node (lf 15235063971) (lf 7379517379178834346028) (lf 15235063971) (lf 15235063971)) (node (lf 11953940559313576148996) (lf 828743704423596040) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047274597) (lf 101165808435226) (lf 7047274597) (lf 7047274597)) (lf 3359083))) (node (node (node (lf 4630618117) (lf 1116987273641295883) (lf 4630618117) (lf 4630618117)) (node (lf 103915728511147) (lf 9150566945342316298294) (lf 103915728511147) (lf 103915728511147)) (node (lf 14832722117) (lf 8560181037701221892104) (lf 14832722117) (lf 14832722117)) (node (lf 8121147447) (lf 6494001601647080685604) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695879) (lf 109960223309896) (lf 1695879) (lf 1695879)) (node (lf 1499191) (lf 1116998268758048832) (lf 1499191) (lf 1499191)) (node (lf 52232641372183) (lf 6272568606372032331796) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227927) (lf 7969903258232626429990) (lf 3227927) (lf 3227927))) (node (node (lf 3959676955) (lf 1053942375476805656) (lf 3959676955) (lf 3959676955)) (node (lf 12953575583) (lf 87970863341588) (lf 12953575583) (lf 12953575583)) (node (lf 6376071249) (lf 972858889278717972) (lf 6376071249) (lf 6376071249)) (lf 3227975)) (node (node (lf 125355869642914) (lf 864785693300752428) (lf 125355869642914) (lf 125355869642914)) (node (lf 125908377182341) (lf 675614716265152520) (lf 125908377182341) (lf 125908377182341)) (node (lf 59930564976683) (lf 891813891624452122) (lf 59930564976683) (lf 59930564976683)) (lf 3408249))) (node (node (node (lf 188423) (lf 981884783653765174) (lf 188423) (lf 188423)) (node (lf 3288719399) (lf 8633977048683239768122) (lf 3288719399) (lf 3288719399)) (node (lf 6375989323) (lf 828743704692031500) (lf 6375989323) (lf 6375989323)) (node (lf 1121531563521933496) (lf 792723699739787300) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 11879456905) (lf 1117009263874179083) (lf 11879456905) (lf 11879456905)) (node (lf 9076653869361651925158) (lf 1026930673049174088) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901717) (lf 891800697082265620) (lf 8120901717) (lf 8120901717)) (node (lf 3227943) (lf 101166881570864) (lf 3227943) (lf 3227943))) (node (node (lf 1302559) (lf 105559961894936) (lf 1302559) (lf 1302559)) (node (lf 106115691389105) (lf 1103473179177041956) (lf 106115691389105) (lf 106115691389105)) (node (lf 59930430971973) (lf 6125057705276382412822) (lf 59930430971973) (lf 59930430971973)) (lf 3424597)) (node (node (lf 2617548809) (lf 1026915279752052780) (lf 2617548809) (lf 2617548809)) (node (lf 44535120453701) (lf 87970057682952) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693613) (lf 909817295420342308) (lf 7315693613) (lf 7315693613)) (lf 100064618266635))) (node (node (node (lf 109960827576454) (lf 102260353220619) (lf 109960827576454) (lf 109960827576454)) (node (lf 12819226791) (lf 9150566947541339553850) (lf 12819226791) (lf 12819226791)) (node (lf 5839151123) (lf 765699906978791436) (lf 5839151123) (lf 5839151123)) (node (lf 16510730462) (lf 8560181053094384680996) (lf 16510730462) (lf 16510730462))) (node (node (lf 1220629) (lf 1117012562409111563) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957843482) (lf 9150611997831264501844) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1794139) (lf 8560027921910960783380) (lf 1794139) (lf 1794139)) (node (lf 3375413) (lf 972886383511928902) (lf 3375413) (lf 3375413))) (node (node (lf 14966841503) (lf 119852807929880) (lf 14966841503) (lf 14966841503)) (node (lf 5570617411) (lf 134704671424600) (lf 5570617411) (lf 5570617411)) (node (lf 1099005867796758692) (lf 8560081966206000955414) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3408225)) (node (node (lf 58827831894059) (lf 7822257256844736544822) (lf 58827831894059) (lf 58827831894059)) (node (lf 57730333810761) (lf 7010510420318724866056) (lf 57730333810761) (lf 57730333810761)) (node (lf 15973810352) (lf 891809493980594224) (lf 15973810352) (lf 15973810352)) (lf 116557292929048)))) (node (node (node (node (lf 1204363) (lf 837764098019508268) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 8043735279319965663286) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044953874296242312) (lf 999900281473581064) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 2023635) (lf 108862389223494) (lf 2023635) (lf 2023635))) (node (node (lf 647199) (lf 1053947873035026443) (lf 647199) (lf 647199)) (node (lf 417811) (lf 1026926274868330560) (lf 417811) (lf 417811)) (node (lf 119311307415701) (lf 7453277316283856453644) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195149) (lf 972878685722574886) (lf 3195149) (lf 3195149))) (node (node (lf 819742003734659206) (lf 1026915279751708696) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564735) (lf 1117018059967348836) (lf 1564735) (lf 1564735)) (node (lf 14832853205) (lf 101165002522644) (lf 14832853205) (lf 14832853205)) (node (lf 3375425) (lf 1044942872669454404) (lf 3375425) (lf 3375425))) (node (node (lf 12013887651) (lf 819749697026965548) (lf 12013887651) (lf 12013887651)) (node (lf 125907571876035) (lf 7453151213295266594824) (lf 125907571876035) (lf 125907571876035)) (node (lf 66527500738633) (lf 87971265642522) (lf 66527500738633) (lf 66527500738633)) (lf 3342701))) (node (node (node (lf 9463472261) (lf 837769595577647158) (lf 9463472261) (lf 9463472261)) (node (lf 103915460059277) (lf 1116992771199909942) (lf 103915460059277) (lf 103915460059277)) (node (lf 14765605060) (lf 972852292208951304) (lf 14765605060) (lf 14765605060)) (node (lf 2040055) (lf 747687703466000420) (lf 2040055) (lf 2040055))) (node (node (lf 7600842271574581133446) (lf 116557292945492) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512784544503578646) (lf 8412670170690432434248) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1777753) (lf 7453160227091591118868) (lf 1777753) (lf 1777753)) (node (lf 3408153) (lf 972868784883367974) (lf 3408153) (lf 3408153))) (node (node (lf 120407194820755) (lf 954865381221548056) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819325103) (lf 972858891627593748) (lf 12819325103) (lf 12819325103)) (node (lf 23623041104) (lf 6125012669280108625942) (lf 23623041104) (lf 23623041104)) (lf 3457353)) (node (node (lf 125355869642884) (lf 8043681230626878980140) (lf 125355869642884) (lf 125355869642884)) (node (lf 56630687899719) (lf 720660611901636616) (lf 56630687899719) (lf 56630687899719)) (node (lf 109412288167125515646877738) (lf 7453340374375221149722) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3506553))) (node (node (node (lf 1237127) (lf 100062403674123) (lf 1237127) (lf 1237127)) (node (lf 4228243499) (lf 8412670162993851039802) (lf 4228243499) (lf 4228243499)) (node (lf 13893198023) (lf 7453151215494289850380) (lf 13893198023) (lf 13893198023)) (node (lf 1007707) (lf 891813892295540772) (lf 1007707) (lf 1007707))) (node (node (lf 5570207763) (lf 125353654517846) (lf 5570207763) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 1117002666804559944) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426865689) (lf 999887088139354132) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162411) (lf 7453376415266868084784) (lf 3162411) (lf 3162411))) (node (node (lf 4228112407) (lf 109956934729752) (lf 4228112407) (lf 4228112407)) (node (lf 106115557171361) (lf 134702523777060) (lf 106115557171361) (lf 106115557171361)) (node (lf 13134568226422340206660) (lf 738672807629848598) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3359063)) (node (node (lf 7046750217) (lf 8412697176895033917484) (lf 7046750217) (lf 7046750217)) (node (lf 48933703852103) (lf 6125057697579801018376) (lf 48933703852103) (lf 48933703852103)) (node (lf 61030076833839) (lf 792724804620124198) (lf 61030076833839) (lf 61030076833839)) (lf 94560952975371))) (node (node (node (lf 221195) (lf 1026922978950807610) (lf 221195) (lf 221195)) (node (lf 3288719405) (lf 1116994970223165498) (lf 3288719405) (lf 3288719405)) (node (lf 14698569923) (lf 891800696545394700) (lf 14698569923) (lf 14698569923)) (node (lf 3162371) (lf 972867685371740196) (lf 3162371) (lf 3162371))) (node (node (lf 696341) (lf 1053967666459263076) (lf 696341) (lf 696341)) (node (lf 105016045559963) (lf 1026940568519524438) (lf 105016045559963) (lf 105016045559963)) (node (lf 12765696389844703002650) (lf 7231871355800711905300) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3506485) (lf 111063023091786) (lf 3506485) (lf 3506485))) (node (node (lf 12886220958) (lf 136347495612440) (lf 12886220958) (lf 12886220958)) (node (lf 14161584323) (lf 1044953869060997208) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 999900282413105174) (lf 57731273252903) (lf 57731273252903)) (lf 3539297)) (node (node (lf 90068884532267570048622602) (lf 9150422830154240180278) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99135754527523827993837576) (lf 747672310303211528) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1007735) (lf 1044931881311469616) (lf 1007735) (lf 1007735)) (lf 5771558923)))) (node (node (node (node (lf 1597587) (lf 900814492802809900) (lf 1597587) (lf 1597587)) (node (lf 59926672416805) (lf 9150539923744552026166) (lf 59926672416805) (lf 59926672416805)) (node (lf 13893198019) (lf 7969849198544423469064) (lf 13893198019) (lf 13893198019)) (node (lf 1728691) (lf 999910178688843850) (lf 1728691) (lf 1728691))) (node (node (lf 1302673) (lf 954873081225707592) (lf 1302673) (lf 1302673)) (node (lf 12282388627) (lf 8412697187890150195264) (lf 12282388627) (lf 12282388627)) (node (lf 9002984002601856041108) (lf 101164465651724) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162383) (lf 7453340380972290916390) (lf 3162383) (lf 3162383))) (node (node (lf 819742003734659206) (lf 837769590141796376) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638576148511) (lf 1103472077786349576) (lf 34638576148511) (lf 34638576148511)) (node (lf 6376087639) (lf 7305793440084505690132) (lf 6376087639) (lf 6376087639)) (node (lf 3506497) (lf 8191327255104513048646) (lf 3506497) (lf 3506497))) (node (node (lf 303139) (lf 8043618180232095678508) (lf 303139) (lf 303139)) (node (lf 14295834821) (lf 720658412878348296) (lf 14295834821) (lf 14295834821)) (node (lf 13282196222757368004680) (lf 7453223280784909303834) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3482023))) (node (node (node (lf 10000375941) (lf 954863185621057590) (lf 10000375941) (lf 10000375941)) (node (lf 103915460010125) (lf 8043645209526441345082) (lf 103915460010125) (lf 103915460010125)) (node (lf 120959836651660) (lf 8781623031379431981064) (lf 120959836651660) (lf 120959836651660)) (node (lf 1693419988264484952) (lf 6494019616045590200356) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 5435957261) (lf 1026937272601968724) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091735) (lf 981894675970048072) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106603545) (lf 7453178241490100633620) (lf 48934106603545) (lf 48934106603545)) (node (lf 3244315) (lf 7453277332776530870314) (lf 3244315) (lf 3244315))) (node (node (lf 981871590588432522) (lf 102261426962456) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 7084410014100092207262) (lf 972859991139221526) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 7181492323) (lf 747685509140365334) (lf 7181492323) (lf 7181492323)) (lf 3244363)) (node (node (lf 6912663591) (lf 9150485875051465343020) (lf 6912663591) (lf 6912663591)) (node (lf 98531217785703672605851654) (lf 7010456377123196321800) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407411765419) (lf 7969903251635556663322) (lf 131407411765419) (lf 131407411765419)) (lf 3375485))) (node (node (node (lf 1677795333) (lf 1116992772475125814) (lf 1677795333) (lf 1677795333)) (node (lf 7449600047) (lf 981886979388653626) (lf 7449600047) (lf 7449600047)) (node (lf 16040714439) (lf 8559955859918876213260) (lf 16040714439) (lf 16040714439)) (node (lf 2007261) (lf 1044936279626416164) (lf 2007261) (lf 2007261))) (node (node (lf 12013707411) (lf 128652189450326) (lf 12013707411) (lf 12013707411)) (node (lf 136352328261814) (lf 1053958868151484500) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426767385) (lf 6493992585651732906004) (lf 66526426767385) (lf 66526426767385)) (node (lf 3309867) (lf 972874282441506864) (lf 3309867) (lf 3309867))) (node (node (lf 10805829783) (lf 1053952271081603096) (lf 10805829783) (lf 10805829783)) (node (lf 869299194305118368) (lf 1103478676869480486) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13134568226422339960868) (lf 7453232285785140805654) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3359067)) (node (node (lf 7046832137) (lf 1026915279886385196) (lf 7046832137) (lf 7046832137)) (node (lf 48933166964745) (lf 7305649318299359805448) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943823) (lf 91270203179046) (lf 16040943823) (lf 16040943823)) (lf 100064886702104))) (node (node (node (lf 1269899) (lf 1116994971229945914) (lf 1269899) (lf 1269899)) (node (lf 106114751783085) (lf 8043681241621995257920) (lf 106114751783085) (lf 106114751783085)) (node (lf 46734814781461) (lf 828752500785184780) (lf 46734814781461) (lf 46734814781461)) (node (lf 3260675) (lf 828755801064947750) (lf 3260675) (lf 3260675))) (node (node (lf 116558232961156) (lf 128649974824971) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015911276699) (lf 125351171489878) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610379350219) (lf 7969741118750436147220) (lf 122610379350219) (lf 122610379350219)) (node (lf 3424567) (lf 127555697705040) (lf 3424567) (lf 3424567))) (node (node (lf 1335331) (lf 1117012562409111576) (lf 1335331) (lf 1335331)) (node (lf 15235342531) (lf 6124949611188743929864) (lf 15235342531) (lf 15235342531)) (node (lf 61029808136231) (lf 8191264178321450680342) (lf 61029808136231) (lf 61029808136231)) (lf 3457381)) (node (node (lf 129204361732267) (lf 8043645207327418089526) (lf 129204361732267) (lf 129204361732267)) (node (lf 110514274869385) (lf 8781397851398063046664) (lf 110514274869385) (lf 110514274869385)) (node (lf 1007715) (lf 111063023747146) (lf 1007715) (lf 1007715)) (lf 119856096296984))))))
set_option maxRecDepth 524288 in
private def p32220 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15401d806aa19f13cc7a250cd818a112404c46a58d4a0262865c0371eb9432601b8055200d431e01d8f5c9f2300ec7c840678026002c033501da03a022a862c11700123fc2038c03d00e1430e395868ca1831e8c3c350bf80fa020c21e473d8f7a1cf285ec08104c202da85dc0cb016d42e614480b6a16f03440ba50b5a0a610f2859c35b02e5405e04c9017022110b6041842ca053054c03b80d9056640a2858c3db08c542be13285f0a15b009404550ab84c617c2854c2610be11a7e34886da8cf3026433c869ea14f125c27650a58d221d12851c69f0131427684e80988f471f0c3d1860aa1430a1c1b0509f85d20c8284ec6a50e231e64388509b84220a32805c0030132402c33d46df8ed61b7a806c0812019426606d9092a12f01147c4509580ae046a849c05702da0462844c05701b64222394c7ab0e5142460d781b3211f062c122508d81b63ffa845c0572113057c08c47358e2a1cd2843cf8905ad407680e8098a10b010411a9083831606b2840c6a1013141fe1ad82e4a0fb099c2f6507ba0a20d1a83cc0cb051941de13885eea0eb0a1c12250738c7a0b82838c18920df098c0e2c059038941b63488698a0d7036408741f385d207ca834c46b0a3e13da833c07903e5419613c83468e0b1f0c382506380aa418601c8ff0a0bf0a4c7f24f8f80aa00e47c7505d850e06b282dc7490e2a1a7282cc04501f1415e0b18178a0ab032c11d828ca0a701f4065823b200941463d8871aa09f03c407b896a8387098c0e1504d8c82412e32e87af0f861f02824c6f50dab1e7c36a5047813e02ac80d504580ae036c08d46878d0e1d4a821cf9f0a61410613985f08ec31f0c3b04fdba0321b6a381cfdb0e051ec63d987b08d4f1a9c04c474d8f861d3281fc29305511a2e1a1868b0e0540f614982a6a07714ec81cc58b1e7d40de0649012a06b0a4c17687030f9a1eb432046a9818e1aa27fdc09f014a3fea7ffc05702d63ffa813c293204d40ce13a85f0a06307d4817c09920161b6236bc7bb0dad40b60b08351019a05ca815c2bf02391a463d58690823b015c08e5029809e026480b8112a04f0a9c7ea82eca04b1f343815023854e40867f186408d2f1ef434b4f458c1619747a287a0a03f1ef436c501d8d3e1eec34a46a980fa00dc04946838e6a026434186a88d471a8c04c472f8f561cba80dc03900cd1bb63768098a0331eac35750178d5e1eac35146ed8d4a1ac4087468181321a9c13e86810dd9405602081aca02701f47fd46ab8f761aaa7fec0991ffa1a32808c7990d81403e0a8810ea01b062c107472b8f761caa805c7bd0d41402604f828ca00f031c03350058082024a801c0db022d06de04081b69ee3020c7b846d18d021b42800c03700cd3ffe15f8116836f09ac10641af835e002c0db414180fe0502204c40900d93ff63dd869e9ff700fc049406d80aa01b27fcc49701fd3fde02c826f031207127fac05b06e60f1a7f9c00d004206b23dfc7bf0cb93fc60668066828701fc0a14fef8b1217b2380c627073e146c24d46898d121c027eacfd50e053fb60c981950c413fae24287530c861a1e34387b69fd318ac2c8863e9fcf04cc0a34fe585523f8e3d786f18f861bc2342c7b10d0a1c6c1a1474184ea0d0a33cc6790e82118a7f0c631076e12c27efc6390c460b643284fdd831e008a345c68b0e2d3f6e345871706891bee3e686fa9fb3169c2f64fd78e9a1f0c3b746f38de60d14342871a9fab1f343774fd385523dd632e8f750de53f4628c86649f9f043415b4fcd85223f2e0df82b48f4b1e943054fc98d8e1d3e3d9874e8ebf1d7c3e686c29f8f18dc33846bb8d0e1aea7e2c06309922ec27e1c34f0be51d963b287750e153f063a58fbf8f9a1d7a7dec0d105193eee31185a70c993ee627b860b0ec61ecc3d247578f9a1d5a7dbc30706120a841054fb59f5a18827d9c6c71f631ecc3794faf85160a0c05b4fad803a007c2a54fab833209b41054fa98c6a131408684b29f4f09ac1044fa584d2082a7d1c51b075210da7d0c519085210da7cfc7b10f661dc22b4c6250ad13e7625d8f9b88ce120a7ccc18d03160c2a7cbc18b046608227cac45d1ec53e4e19483069f2301547c7c0cf00cd3e3606f80f89f17020c22b837b08593e2606d80f89f0f3e1c61b83d918593e1e7bc8c3907ba30aa7c2c0f9003a06ca7c1c31106153e0604f80a30a593dfe0b6852c9efb0c4c3324f7b814602cc0ba4f7987de0f5c61743c580b60f12034c055019a01a2358c7990d613dde32e877d1eeb1ecc3e2418f831a063c3104f7380b6115c1e24f7188b210b27b7c64b09d93db60668f6b82be05ca7b4c5ed0bea099c7b3c461016d3d96070847a9ec7058c2964f6193aa0c445334f5f819a057c0ba4f5d819a3d6e02a80669eb3033402a840900d105f604e80ab02f105de0be809f02ed194e31186529eaf188c31b86509eab02c40bc4f5380aa033c0354f5180aa102c0354f4f82c605d27a6c65d06861f043e187189e9718bc26e86429e9313d47a3c65d0ebe3d163e687be9e8709b41064f418322082279fc6410ab21ebc3bdc7c30ef53cf631684cb0c853cee075813e9e73167426c86449e6f18bc3214f3588e611d40114f338c863cc62fe82a69e5f064413481ca9e5b195c28f846b09e93cae26184d914f93ca626184d914113c9e54e84c1150d) (ReplayFast.packedGroup 6 0x300236cc0db02311b0620083c88a4b044c16a8099055e149436081cd03a6367c8638bc08d83061c12786af0dba1c440e681d30db21b0460e46d983a6073480783411eda2f8484b8b968a4b044c16a8099055e1b646db8d3b0a4a405236cc187049e1abc36e871103a61f2c36c8c1c8f97093c174815306491abe0fc81f505d2085465042d58226026435782af1daa36b40a98ebf05d2095c0c382d48d5f432408986af21dd1f261e684ea8d5f044c86486af01311c3e0fc86cfa03e1c3a357d0eb055e061c12781d317820ba40a982d5a1e207e2166c2cd0c320b52089c099055e369c74f8e811d0e0ba412b8113191a08540fb86dd0e221b3c80741139d3e3a047438099055e43245fa8ddd1b4e044c6af815f02a60ba4064825702e61abc1a086dd0e220c823e3c07520391f1631790348f87031485841f380f207ca3dec25b20511eee2c48f868f6701147c247ab9e563c9a3d4c07521591e9632c90268f3f0fc47bc4065809a01922dcc6550b7116de32a85b68b6b19542da45b38caa16ca27cc65709f113d632b84f4811701d404541f580f207d209ac07702690efe02983be883b01ec20e43bd80a60ef21e1c05307850f0602983c0838301440e04111809e0442087c04f021d106e03d841a83f301e40fc42eb8cb20baa27dc65709f513de32b84f685e3196417842ef8cb20bba176c65905d907de03c81f68f3b015c80d47938f661e923c4c7b30f111d6e3d9875a8dff1ecc37f46b98f661ae23bec7b30ef91dd63e187a88d8b1f0c362467d8f5619f239dc7bb214519de3dd86768e471eec39d47218e461c82386c7230e191be639186f88dd31c8c37446cd8e461b3235ec7230d791dce3ba87728ebb1dd43ae47538eea1d4a39cc7750e711b2e3ba86ca8f1f1e7c3c9478b8f3e1e2a39bc79f0e6d1dfe3cf877e8cff1f3433f47858f9a1e3a38ac7cd0f09174638a85d08f371c543ce47498e2a1d223b5c76b0f351e363b5878c8cf71ef433d47278f7a1c9a32ec7cb0cb91f063e4865c8f531f0432e47a78f8e19723d0c7c50cb9182e3d4860a8f2f1e9c305467f8f42182a2e8c7970ba1000e33f80028cfb19f4001467b8cf6000a33bc6770005403e174815304ae0c827f8c26b0bba0ca41074fab81b2013c80741c380b2070a7d3c65720d13e960408faa9f2f02047d24f8d81023e9a7b9c0451f193d660408f968ad718942b541cb80b2072a0e3c059038d072602c81c8841f0204107420981020822105c08104150836040820c9e8302047a0464d8c46193224ec6270939047e02b811e80df0154037409380fa024a08cc057023115be312856e8adb18942b644a38c4e128a24fc627093d126e313849a8943189c250406b80aa01aa327c6230c9d194631186509e7701fc79d413f80fe04fa09ec07f02790f1e02d83c68793016c1e44f2f86f63dca35fc03b1ea50ee601e8f5882370164797411780ae1afa04cc09907723fc408d81171b59046e76b811b202a369a08dc0571ad6046a5cbcb97028a2e0a830cc8d208f051467d500382be015c8014ff181323fc46f886eb82be1baa803c54700451b9e3cf86e69fe30ee47f890071bb940560e98bc0a00f074c5e65005862609027f8c0991daf057c08e46eb819205d208bcc970dd637c402b815f022d1bae06d81451a150ee604c86eb077236546b58057022e411c3cc4d6b81b61e6663c814519a11bae02b815f21890ee601b8057200d026604c83b91d3e3b5470686d9839a1b068638e628d7f00dc7f843b9877236b47438ebf1ad601dc0a982e904b6061c15990f2877343241dc86bf039a390c8638de88d7f1afc6a390c7039a355235fc5251b2a0acc0ab818700f2094417481f90db21ef4387909f06820b6c6ff45258a4a0734350cf5d0076367a292c2b302ae061c03c825105d243ca1dcc0551b4e32340a28ddd20c233ea13ec15300a20acc8354099a1da09f41dc8e871d022fd46d38d5f00f20ba40a980d90a4a04d46ee84ef0182013403c825101921abc36c87bd0d421afc04c8eb108863d8a35fc6d90f7a1a8476b46af80f201f40fc81f7030608448028e348a4b0ba403c82510d821e6436e81f903ee05fc0c18211202a38d2089c0d902a6030402682e900f20944357813502263ac46ee80c91e9d044e29281130d661c4c19245258a4a427419246af809a01e435f86c10f561e6435786dd20d607dc09082111bba40dc67d43b9a1be439c12d807702a60ee4174818703f21b643de870f213e436c1a082da877343bc75f427da1da0ee486f8e871d022fd46d38c8d04a201e417480c1042a07dc36c87bd0dd6377413e834102ed09f6128827c9daf013412890cd1d590ee687490ed00ee054c1dc8e871d02323412882e9042a07dc36c87bd0e1e427c367c34102ee37721dcc15300ee014412d90f5180e3afc6b58c9705d2061c06c80bb004a07e436d86d90f561ef433e86cf0d42000c0e0809906ce0ee42218ed70797016c1e550f584b6054c03b90ef05d2061c879c1f921e31b643de870f064943be0e98c00a1db3a7c76a90eb83a63072874cda721cf2f040e98daca1cb192c27550e386220c22870c5dd0ce9437e1598d6b03a62eb2389c76b0e254376331835ca1b73b340e98c10a1b33a4c86bc2b31ae5435613881c4a1a7057c05b5001819e4002817d02f03f13d0e0408f42a1a3)) (q (ReplayFast.packedGroup 6 0x36ec6dc83730092159c1d8849308791cee00e80f8876b36dc6d881d71b86073c6cf8c69004a095403c8051196e0ed4032868d0e7617ac6de844b1b8932de1ad86ae876b36c40688c69004a32fc65b83cd04aa061c03c80510566035408786ad0d6219ec3528367076a110c1e28dba9cc70d543324d1b839e414c6cf4cb79a2a34ea350c27f03ee026435080cb01a2383412a818705d207e436d9019039e09f484b46a184fe07dc0e780990d4232dc7318ee3194238341ad81451a361abe17286af05b532de04c81f704fe073c3508255030e0ba40fc86db203209f465b90978f32351c84b8dce996f07dc12a818705d207e436d901904fa1b743888691013209fc0e786a1196e400c7b58d7d83ae36046b98c65004a0b94032864b1afa0fc46bd4cb7996e41ac68ac15f216532de6328145196d1a8635090531cc51a8612a818705d207e436d901904fa1a8468a90531b9d34560af905321663962350d0531aa909fe0fb809904fe1a8468a8bc0a1b7179c33750d9889236f268acd95205a36c2350c6a11a2a4002818d01f08964202800cc11179a0d3c1274f6d9eda420275aceb50519345668a9031200141a62a08568a00302148005031a05a418c8344d159a2a40c2869c16b04ca0d3c15f833ea13b17742e35031a192400629287989fff05446a34d159a2a045c64e8f5d00123ffa68ac16104ca40b46b98255030e01440a88d1519393db6146901f1d6b08440fa4d1580aa01e403e86a9016e0844221903084ff026413f86a1819e03445e6427f83ee026413f8db7178236548658c690d4234ec7b6879d86b636c2350c2b302ae1a848318cbe8d4309540c380d5021e1ab480f81f5042e1a8213fc1f7013209fc5c1808504aa061c3cc8bcd1c1a0ba40fc86db203209f43ce8d469707021412a8187028a2e0c60e8b9705d207e436d86dd20321c4413e90031ed62eb25c1cb8320c6346a5c1c255030e0ba40fc86db0dba4064388827d17063db41ad90031a292e0e8318cb684ff02640fb8255030e01e4028827f1d6a43348008c1d17060ba403e81f90db6407c80c908104fa110c5d68057016e05b461984491861400612a8187058242746504eb584fe07dc12a818700f2014475a8c1d17060ba40a9807d03f21b6c80f9019210209f42218bad1ecf015c8694eb583ee09540c3807900a2026402a90cb19420ba40a981f90db6407c80c908104fa110c632815f1eda02dc3f28359061109fe0fb809904ce09fc75a8c1d17060ba47b3823d20013ad61338255030e014486c8eb51945436614086a8a19b054c706509d8f320ba43ce81f918ca1b6c830d01904f93d9e3548bcc84ff02647aa827f06b632743548c109d6b01e46508ca705d2054c225902e83ef02640fb8ddd01a23b320fbcda71d3e3a0417482571be22fd47b38c8d017602640a28ddd19f6034475a9061051a084480a81f6a0c302646ee835b1d253ad60688e9f009a02c475a900302e53ad674f815304ae01dc3888eb50d49405636f869b0f51400e1a0835b201e0abc80190d89d6b099c75a844b1d59400618485c712813d9e6ee8df117ea02647498e810196369c1ad8ead01863d9c1278e9e9ecf414c71a818300ee095c174815303f2407c065804d21023ab42248f4f1d613b760b7833e9d9b0d4c1274e8781863ab2726c23d0cc937c66d38df11bba418c8304df185820262603c16f180d36b61b483bc8bbf177c05b42c180aa400204cc0991d9a02641608ec29a173afc1d84c9788ba0f2a603c2731ecd2d9e22e83c88f9715042e442c181320b046d842d588ba0f1204cc09905aa1f2c7438df11b5a325c8168c07028a342c5b381cf03ae393484e8edc986b0a4c17547cb8f96026461a8d95205a405261ac7cb01320b046f4902d21dd1f2e6d387cb1d010b5604c8c3505aa37c2862c021036542c615386f1215b1c641a150a387fa0f12001c6b1000530d68648c3521de3a0284fc1612055411e11f86649f0b40943df479b8f36176261acc352192074c1608bc09ef3188c3324c358f96369a5f0c70d0c152d263b585d8964f3e1419f42c18f9602640e681d303aa3de45938b49179a373c6ff8e2100760b043cc4b2783aa074c0e6904720c62c9c5f090db186a427602282c0a10f0dcc1e55047a08e41ae64e9069828a3452823d02d172d3de60e98f7905aa432c86d50358a361992814ce1d08961124711866d1c3d409e22f901d86e60f123e6c0c107e21f3280dc67f0ddd3e1e01d8f5a9f0b09cc3374f79a1922f323e5c7cb1bb93c9e2b383b08ebb1d743cb4eb382d60472160c7b31ee603e42b180e10c420b0432482e09d5f0afc16d47cb81321f2c6468215017a3c9c5fa81df1d263acc1a88c8d004a41848468d5f05b60b94157864b1d5e04947d586ad0d2e022a793d063208d3b5632e872106893afe1bc83770c411f2e3e58e928f9b112c23147cb81320b561a880c9049f05840b941138df61bba04cc09902260b541278dad1d7e325c6f88ed5030e0514685825705d20abc0a981f90dba1c44190834120c6436c60381cf1c9a0b94357c639008a3dcc843452580723d6a127c5251bd214946ca811301320abc0c3824f05aa1abc0ea81d3039a1b743888525179a37fc706900f06821e647108dcf00721ecc17285a500d91abe0fa86af042a31a2292c1130a4a07340e98e43218e) (ReplayFast.packedGroup 6 0xca443c4c9184060c1263ccb830d9a146447486570cb931a61948c3098cb0a1c2f84c33862e30c62ee8670983b0a4c1784c1189c23eea600c18b04152f360d1822897831ec43c848dba096190a42bc8db0c6e2414261863b10ae3cdc3d78b978d8a2e0e03b807502911e7623386430f5e1d3407b84848f371ec4321470f8a7a16da375c46909f51b8603e80c9016d1b7e00481ac8dbb198c21b46d78a32144a353c37307f60f1234fd0c10b050c9617483248d2f01140d945d98d2e1cb21dac62503650b1e01583d5077e430c032427f82ca038c09e41f78a123cea08bc0cf021f00f47a840998c42063c0118543036902560ab82b3021d018605f802f0115014604c809500a23a046f48ec304fe30041ad806103ae3b2484482e51ad2192c0928ec680c309fc6008d0502420ed46b44051812a014403080510132045c0288099058e30448648ef7017e327208bcbcd05821b5a028c69f1b2a1a7c0fb8117012a014404c41f982d6046204bc549200d014612a818700a2025c0fc809f029e05bc13280790f3a37fc353834f170507e604b86e10bb21b647ff826504aa061c02880790f3a37fc353834f0dbe07e40eb82e71c420cfc2f586ae8bb31b8484c80971ffe40a412a807900a21a9c3b5866d0bb2388a04bc6e1219a1bac36e816d012e3832375c6d90db9025e0c380510f3a025a36ece0d219a061c12a82e903f21b7438886eb1a8d1b86028818704aa1e6c6ff86e11d5e1b848668e0d012e1c3c0b6879d9c3a112470f470f88861b8402b870f028a387463c844b00fa032c7118267016d1c3e22186e100ae34a4387844b1a5a424c1338017217635aa3cdcdff069e0d048668e0d05d207e436e871106451c3e3cd8d288dc3351c0908cd08d3f045c04c869f0f3a248406880b102c2057c0b18db71a76370486c8255030e014403c81571ed91a7e04c8095022e07dc37080d11d9a1a7a36dc54b0c411a7e36d80d104aa061c0288079124202c40a7815f02c61c3c785869f1e192e0e36f8eb48e1f09540c3805105d2025c0fc86dd0e221c3c375c2b306491b6e12a818706b61b6c77146e181a23b34163906b058e3b8c06886eb20a61b82490c0d102e51bae0c3825505d207e436e871102a60d0419086eb21ad1e6e2248d2a8dc3061c0288153012e1b840b9815f02c61c3e6bd84491afd1b8609081cf19cd07de0fb8bcd01323e3c6ca90c90f311abe31d866e83ef0264068811704aa061c02886af20c62f0461881f702e60d4c60e86db85d21c3c80146af81320b1c6088099058e36c404c82c7219241aa34fc4491ed907de0a7816102c630740fb8c32858f0d6c0bb4117822e3772127c37f06fa188208bcdf117ea3a1c7498ead1be22fd404c80951b4e013408b8cfb06b60344127835b01a23a7c16386af1c690b1e0a98183012e11240b981631d6107de2248096822f03440908e931a2a357a04bc07904ae0ba48174095812e025408b8c0101863b1208bc095022e37a20facbe105d5045e04a80972196324405f8ec4812b025c08b80c31b7a025c08b8099012a030c34f8e1c812b025c08b80c31c3a025c08b80c3012a02e40fb81f5013109f61ac866483eb061c78582e903f21b6c80c827d1af6345477b4117812e026408b8bc1058231a405f8dbc822f025c05c8099022e07d47c7900083eb07d45cb82c70d3e37fa36bcc79017e387234fc16106a602e40b942c7a05a1e620fac0b92192400208bc099022e07d47c78bcc83eb045c04c81f7012e07d48318c1083eb025405c8f8f1a2a1a7a08bc1f7012e025405c8099022e1e641608bcc822f2e0c16381f5193a045c60841f5830e07d434f42c7830e345434f90cb19420b1c632469f830e30745d682c785d209f47ed81f883eb3274354821103ea1b6c77190611ae5025e04c8097058e1a7c76146a38bc619ba34fc34f1bd21a6e068824e858f025c761809703ee0b1c04c81cf1c861a7c34d8de906b60b947b982db0c720b5a34fce4320a632446d581451a091a6e6f483b581a2345218dc40300d50b1e04b8099180209fe6d58f8f1a0a0b040a28c90812f07dc04c818704aa09fc1638265012e0c6c0e781d71b3e370c6d8834f1b2a31a401280d1051a084465b81f50d3e019218dc09704ca073c6cf8db1069e415204bc31b029e025c6ff80d106a605e204bc31b02aa025c12a8187076a3ffc70f90d305ce19b40fc8e230f361b821dac34f063605440e783b5029e0994068828d042240ac0c3825503ea1b6c3488d7c876b0ed41a7826520aa355484f8dce863709540c380510636075c34d8ef90d4603446ff46a384ca01e435186a70dbe07d4108828d06a637fa351c5eb1dee112c77d469b8d36027c36b834f04ca01e435386a30dbe1dac80c81f905ce434c19f82af1f5617646c085eb1b051b5e0688e211c3a112c2f58e228d370d3c1328079051a08440fa901f0dbe420434d87a9194a17ac651844b194d1a860659012863709940e7831b069e0ed68298e588637032c12a818700f201440eb9055051a39cc10885eb03ea39c48188e74858f09fc0fb8255030e02643508db71a360ed40ab8d951a7603446dc868d0dae07e40fa831b063e08446d8835b051a248413382c70ce136e66348025039e01946cf81d7196e370a1dac27f0d4202640fb8d1b076a365265bcdbd079a0fc41ed83e71b7e))) (q (q (ReplayFast.packedGroup 6 0x2a40528083010214b433986150b910c7e32c831d0b9e1efc7df82990c5e0c7c65e853311da418c7d388de8a6719642e787bf0f0a0a6405480a503da14f480185b5062e174c227c52d0ce90c7e32c85cf0f7e020c03f88cb03da14f47c2867f0266119436b88ba863b18bc32c808300fa01cc040807f11ee1f043ba87730f5e3d2c32184c3063a237c3e588d6863b0a640f690031b52359c6478ec3063e0c740438e75088a113c29948f7810601f404085cd11ee1f2c465851b075210fa47bd05511ed208e3ec87df099e208c3a9847d0cb201f400b800701ee040424285fb0c86313c11187aea1eb174c18b8670904719643db87c11e6e214a3ecd0a31026208c40987df214632f4413807f0fb204cc69c810d104932a60ba8d8e90471f6414c8017000e020403f882301fe03d415486ef0df632a441250f3855243c637c87b90c8543be2e98670a1db01f40038081003206cc12350eb80fa020412250e98ab2439e3bf86f4a0d70c4c83550df852203c415450d985220aa2438cf37098621c286bc083010217342e7887d0f9621da869cfb1207943360d38f3ea1733dd481e4d8d8c4a19923efc7df05c133160f68f84995f14f42ac4c6f810236346378145198931be03e808118dd2efe268883d88d212123efc0a70032072c8518caf107a2efc07887de977f32f4003809b1eb6029407887e50ffe04cc8668bbf217205d484f50cd80fe34dc0df8808a1730acc0e787a4977f01fc5dd82b3177e0d445db4ca9853232a265ec08300fe145c85c483d907a005c00380f9014e00640e5809b1eb6428c0528175197920f66578017000e03e441b87df05260aa437b86bb0d9643340a3812b0266018c427883d09c2367a866c4b71b3e051c099884e995f3f3c65788370fbe210c14982a90dee1d4c86588489f9f03c407b87f2995f32bc00b800701f2428c040807f0fe621ac14c82a90dde1bec45c8ca98c6a043465482b6997b330c5c38cab0566074c665834f198d32be657829105521bdc3a98df110e132be00b800701f2029c00c81cb214643348698299010201fc15486ef1f9e32a408682b311a604cc65e4ca9995e0ba46544fcf85321bec81282ed0266234c31a8fcea1a70a6403f87ff055204cc3778ca9197a409415982eca19b020c03f85190a26119414c82a90dee1d4c6f8848509a21fe2865c467097e1212861c48521830aa485dc6f90ea942e62388512a167001c00c81aca14b01f40408246a147029400b811ea13f01fc6c54f858cb23e1417850978f1e1c226c6c08100fe363283ac007003206ca415c82b0b6941b642d8640a0d701f40409074a0c704cc47650618cb21dd282ac08301024272801c659200540be317902ea0631c1437e502f856e190c42dc6890f71214e04180810b9a173c429885aa05b0a4c7e9502b804a019483687a890a71f2c42950298d0e1212682cd050f41407e6d58482a033198c1b250178bba17c263ec14518f9404e13481910389401e2fc86050961088e378877504460ab2801c5cd03da1efc800d02505d53ffe0cb81990c413fae79684c31fb7147c7d5c7611f1f1dbc2984f6d831207127acc37321450f062bf83c09ceb036473a4e1583be3a6a060c0c10186393a709ce130a5e38527a8c167060204f2799c0d102c202da786c0d102c602da785c45f07913bee130822d1df3062c1044ef78e321c6c37887b11e653b8e29e855c9d9b3a7c05b807f06153b2662d812518813b1e16d86509d8b011407f4eb584ca0cfa758c26505193abe85284629d5b1dcc3e04e9f810209ac05b4e8784de072a740c0d501b2310a73ac04f202d39ce2b381b2850b0a141898e71811e0912721c4530ae60efa711c16501c6047a70fc167060209ac19f4e1d9f621c6a706c32705360c126ffc53b0ab137c623384b90909040e31c85a10c9d03f6081800901f937a63b386cd11853776362876e9b9f0e7c2514dc58c3615a26e1c4710e013706238849a9b7f09b47ac4dbd8b4219326ddc77d0f2136e603a8079179936de32686150ad536c614886f9054d36ae3a987c09b3f145c238849c9b0711c42504d818b4615a26bfc471075212826bec7a70f1e16da371c7850dc535ee1d4856c9ae71c1c7d8903e9ad718241544d6984063e0a6afc51d0a1d355625e8fea9a7715042e14d2d8a3210a42864d2b8d961f02694c3a50ad1346e2a280229a2b01dc03d86eb08d21d8c682c74f0909339e2a2854300453346238850c994f0a0485c4ca186221992482c5e5016d23a68288344918703dc0a542298dd208a2449c2f70cc921e625e88da90571e3c3d342ef90f20bbc4498b830d961c7c3618fbf1056215e18b8344905720ac42b807700f619cc28e88e885df20ac42b807700f60bbc339851d11861b0c7df88e989f2146447448c380ee01d40a580f70a36230a43cc70b0d962e0a415c82b10f223fe03b807905262e0c17888f3a04a1b0a415c90510ae328447986250cca0c4441585cd11fe15042ee85c505ea19c2650c9050b96173c47f882b0bba0c4410186650c1e171263cc2030b89241663c8ca110f2329c33286270c46230c48284cf17061b1c36687b1196f19742fb8642994f01d403c8b8306221b2441586e7034208a2652c5410ad5328632c807700f23282651c65919431efc149902505e13276825863e85df01dc03c831705de) (ReplayFast.packedGroup 6 0x37866f08ecf8c6e19326f0c5a11e3e3b3c88e8059000a004c7ab81b3225e37848938e38a25f073c0e98dd306b639427dcc0f509113c7e78f82db1ead3c7e767911d0c721934055809d02f600140098de1039e3ee46e94ecf9e3e4474055809d00aa3d5c31b864d1d9e05ec5e84ecf9fbe016402a8bf900ae2ec400280131d9e06cc5f281cd18120d3c60f82b3034a214278fc055223a235402c800500263d5c31b864d1e3e44bc5fc85a103662f940e68c0922670d3c2f58fc6a25f3f7c02d805907b63aa4031910a9e3f016c02c800500263c7c1ed912f1d513c7e055809d02f601545e84c3b80b6015461d83db1e3d44c602d83db1c3144be2d081cf036639b2858c291216144b62d083b0a25712a46a742c786d20b1a892c05b00b201545f990f79c6607647424ecf8b4a43da71bc1cd039e30226ded0e7054d30fe02d8055187e15fc61648d59c6e235488e863700aa30dc00280131b7a073c3268fb91ced36f66de912491ab18dc71b8dbd1d9e02ac04e817b1c6e015400280130366235488e8dd3039e30da894c31705ad448e0e9812719bd447e5d381231719447631b8fbb224523566f084c511a9378602c8de09d9f18dc7678e3700b2015400280130c9a447488f8bf90b4206cc71c8de1224f0d6c0ec8e88a24b01640028013036620040d28e38a23f016c02c8057000a004c89185a5036623542628801034a353c2548e3291ab001400981b300b2015c02a87f511aa06945eb81251a9d447676782d9223e447488d5123a246131426d88a2a2471fac26087f4a24323040df883ea23f38dc02a8c371d9e38dc0e98edf06b6389288ec4c52217442c3ed511b91b206fc422511980ae445c02a8bc8a22f33240908d42a22b004400280fea22701545e95111815602740ba4c0b839a302a887c5771715443608688a2a21706fc403510980b601641f081d71d4d441e18b8fc69c6f3b3c3258e36a20b2f140ea8bc6a207075c0ef8dd69c57378c5e981d71c554406194830f06c121c60788870a1ff016402a8cd91986075c5c34d119a222e340eb8cf2a1fb42ec81f505d80b2015c19a829b05ad38de055809d1c6e0b640bd805900aa2f3c6ef81d71c4d38de71b85f51d730014009905d05b538de02c80551d7243f471b81d717c543f602c805503a207745fb4eb980b2015461c8eb9039e39e2767c6370c9e1684055809d1d9e05ec70050fb900e1fac1db87f49d9f015460980591d2a001400981d3039e3b3c72d8287036143e60e981cf1c8d43de41d90d7837e22ba861c05b00b216541db8eaa915706740d2856f1155428e02d8055181e073c72b5063800a004c0d9475d8c621d747f04fb98b4206ca7c2c05900ae0cac1664f4b881a01ba7a3cf5b0016072a0cdc61b0c3e066a761c29b1d5b0c441834e0d82ca04626fbc36907a20ef2647c037191d102601e84089b7f003400a801b00423cd424f4db5888a106c1c687290e7d36a622f83c49aef37dc0e98de49acf02cc051817a9a8f18ec3384d418a12050a69cc0c9012533161c186209953002c07c4c8f818e01aa631c3af008a15b247bc8e90c8923c63a7871a91bf1e9c3c785b291a71e14377487d861e383243bc0f101ee259a438c0f70fdd214e3d7877b0aad1d7e32b829902663ee20a4c4f70ebe0522427c30f0cc920de315863e904f00e4036482589c21c0240bc53d0aad17ee2fd85fd21851ffe31d832b0ce51f7e0b08e9e88ff181423f855c8fb315043e58dbf0b851f4e214843e874f14fc2d94397872e0e9c01147978b9e068c13c822a887339fc74985b11d390c76835805083d31e847d882a680a301440f48883106e205c86b88710f5e1dd432a905510f907ae26c88da83d3014440b88370fbe001c00c88df0c6e193c43d85a110ee06c40d181bf1c61055607990ca81f718cc29f8f4480a30c7402888310fb2020c03e843d0a3223c4099879720aa2422044c21d191d021e0d1855e80a3014404387df011232f407d408980a2021c3ef808901f702a4052807f11a614b442940898fbe10e2028c08300fe147402885190a21014604387df0112234c46f808300fe020402884f1014a026c03f8ca88113234c412808100fe07b40998da8810f18dc05480a5109e14b43ec87df2146026c00d807f0ca203ec27083c502ea23dc3ff810d1a720554041807d00e602040998131104e1f4c2908d4118c6351c6a281e903d6021c044836d20151ffe28f87fe91ef01fc6da88f702661ffa47bc10d1aed214e0998db481f71f7c427885301f6193c041807d0036001c2d083b10875237e05388d78032072a429c0a9014a14b403f88270266147c6da484f8fbe32f421cc6370c9e194428c843881f7193c00b8007003216940d880fb1f9e06846704439810601f442784070871213e041807d0036001c2d083b1087d21262d3864e90270a9431047d98cb2204c42987d9109e32f442187c10ea6212445dc0f71be122e675685309047169c27247d98266204c429865910923d1c7d3479785321734662431f8ea61e5a18ec7d90cb2208c18e885310861efc65e8fbf109e04cc7d38848863b208c3ec86590fbe428c18e85cf0eea1ebc18f8f37098622e218fd0a30fbe1f644118659063a173c3ba87af0cba1c3414c8cbd063e0bb40998f370986234a299c52d21c10c7e18b8cbd21461f7c3ec8823063e)) (q (ReplayFast.packedGroup 6 0x15489687bb225e0f5c61c512d87be44b2897c05b00aa1eec61e512d87b60f84792455f8b9e069c15690e70abd449e13a81d32249447600a80050c4e18941d8505d8c764172803d0070b0143c6878903ea22b38041ed8dfca217383c1ed8e109fd3125c88a4df99bf20fc41f98f209bf33c6c1fa8f1c9a4f12a43fa4d2197360f5c5cc468380aa1a0c02f910b17621f245cd4c3f87a63092605c53d0b961562403c80d1fd2201a39ccc0b17f91a5e39c87b68d071a0c6fc83df07aa349c6908c3f00b2004c78a910d0ace1a5a886ce77039e3ada6fcc05f1bf230fc88e50a787aa3c5a693cd21079a016c693910d07ea0fb485391111c31429e02f805b214e4444707511d80b63c6a886c3cd00be37e402d805f09d63c82693c3cd00be0f541f083df1a4e13ac78c4d2787be017c1e68d21214e0f8461f8f249a4330fc6908d2707c234c2831c6f10559349e690805b00b233e40eb8d269a4330fc690805b1a45348661f83d51a4244341d4911d20c633a288ec059039e33f2886c3cd07aa348402c8cfd1e4e073c674510b80be37e2861ceed1dd30f547744f27802a001479350a38ace418a6c9cd93028a31da61fc0ab013a05d461f505f8c1217f42584c3f987e0fc41e6805f09d644c2773c05b00ae35140908cce9d7310d47264e758852170a704c23d051930fe02f8c3f1bf3136426088e0987f016c0de80550d0630b261dc35102f506f602f81bd00aa0f641ed83d70f9230f23e7c66d0bd906f61e783db07ae0f3402a87cf037a309a5dbc36d08351f3e1e6805f176e138c3e74c1f82a239d23e7c015000a0f345db83b10ace0f6c1ec83d700be015461d8be500aa01645fc87cf183e19b461f89031ae3410c3224c1f80b201545fc86710bd607346044bb787ae02bc0558683187614b46cf8bb18022001407c47cf80b201545fc8057176218ec333866b187e1f3c60f4b858f5e2df637882a691ab069481e48afa0be1912455c6270cca02ac04e80550022001442783570626024c09e8823970e1f465be8145176d1a0e1e681bd80be13aa084c0ab013a05ec88c405f8156027402a88d51bc2017c411864b02120f340de817b0d060f6c1e78c0d092e446487d46838c96016c02c8e910b42418c85141bd879a016c02a8015000a06f45c28c0e837b0f3402a8015000a0f6c1e781bc8c8f041c60741099046169c3f58de11046191c325805f0156027402c8057002200140bd911901de042416682d301fe0c5c14d84e110ca22141e0c6f3207d042641185a70156017c04e817b1bc2208c32588d500b6016402b805500961f4441d8dfd1bb22f246a18e05088e0acc0618109021a37e43368e0904ba1a0c1e048238156017c04e882302f6378402c8d71115e3ae40908ee709c2221487f849711560ab43788719068e09d40ef8d769dcf3ae441188af024202ac02f809d02f6004400280ff21fd3ae645780ab00be02740bd805900ae35340eb8d3e915f35c4055805f013a208c0bd8de100aa2f5402d8bcb00b22f142bb8011000a22bc27088c101fe03d487f4d7180be208c46a80ab013a05ec0318d6f80b601545ea83d91795208e6f08823079a017c31180ad013a016c02a85f5100e1fd427290fb0a3619941468595218608e461781cf1cdd353e14885cd01f5208e6f084b700b601543f584e108261fd43f7838708ce120c3a68f8e80bf378425b805b00aa017c411864b05b21f6c1488d4f0fd6138420987f50fde0e1c23384830eaa1be41d08801034a0a9a6a7c82300be0b646f0864b11aa188c02a8011000a17d41aa8eb9050e1f5433281a10a3603fc4388b8907e633ba411c05f1bc2016c00280131046138478f85a121f620040d981a51cad208e4118f1e972700ac032838f0e4e1a3a043c5cf010d2e46189828706c9208e411805f11aa169c02d8015000a1fac5c2c3db07ce16841d88ee69047017c02c805517da3e1488541bda25a30320ddc05b03760f6c1f38d1e8377016c02a8b95079e2e4a02fcde100be192c7c28de100be192c46a81bb037a208c1ed83e700b6015c6b88ee70242125c68948239bc206ec270805f0c9620ec451810d0156027402b81751a8506f66f0805f0c96016402a8bed1bc206ec270805f104620ec0de88a29047378402f864b00b6015488d81bd10aa0edc60741bd821a3784325805700aa2ea20ddc05f10463782083c3db07ce3b9a02fcde111aa016402b8011000a435c6a784e11e3e03fc08381bb037a077c02f8d64837b016402b81bd1ab20d6c69f41bd80b2048487f835b19e506ee02c80550022001407f80f11715041e86b8de11a9e138446a8f1f020e06ec0ea8011000a03fc02d8055037a03c45c68b95069e15dc5c887cf856621520dec011000a03fc02b805501e22e120ddc05700aa017c5d9410780ae075c0e9805f1ade0d6c6a6405f8022001407f805b00aa041c02f8d27024230ba083c05900aa34040908bfc80bf111c008800501fe0154025911b021a042c08387cf107e215407a81bd03760eec5ce80c300be402a86bc63905b2193a6a7c8d51a9e3c7c02a90d707b201641ed8bfd221a06fc1db8844a21b015c02a8bb300b22ff442a82b30bea0d3c61050d780b6016402a806317e630bc0e881d517be3ae46024f1f8c6e193a6a7c83b00ae0154886805921ae356c6b28ba303be07746ac8eb91a9d) (q (ReplayFast.packedGroup 6 0x4f213fd0fb2096146422090a304fe04b421080831ea2405431283a10cca0c4c117823321563e9488186730c2a18ec2b584e30b120b7403590f71af225b449b89470f8a2492881c6370ce543ee06e8100a187133426784b9158d426e26684b912ad405604184211ea2412c28c8441214609fc21283b1202a0c4c11782332156430c33a86730c6e09b4314863b041e00742fa8101080e102c16e90f719aa35e4827887712da195484d50f79ade25b4872c4c312c5430e2108fa581063d4485586750ce609b431d820f023600740808fa48f8b0c643e250ab82ba05e2851c51906220c047c9509b8b96236a825c5190842023c8255097a12e16e2833c1fd027202da825c237202b020c7a88f939f2619927a8c26b1ea2059c00880b69fd319542e58fe89ff335ac2424fe98a7a35f27d2c0f7198e330c0e68cc09f2f412c3224f938c1a19ca709c26d0be1384625b8e110a5e384c2408cd69c2338442408cd28f8b19643e246838b161a0a6fcc0cd00dd36d61b58db49aef440c6bb432584ae0c923e1c44b0f85347e30e8df8805b00b468f4f4784c63d1a5ccc3e117311f4e28c87d29e67099479941f384ae07ca6e6c1691b993b8e2e58ee29c1b038c70647a981761ea27b7c30f1f2503ae0b480ea9e8b05a40fb45bd8b7a3e927a0c2691e813c9e1ba84a09e4701dc03c8c1c9dff118413680b68f2b1864182422984521e52773c29b059d39ce1958d469c9b163c0d185cf1bfd383e13181c89c13007400481b29bf30c1c18683111f49377e0658e089b33072413890aa9b0b06240e34c7d98fa36626bcd117182935be88b8bc89a830f6c19047bb9a821eea3cfcd4118721e7c61e4d6181ee2ada6a0d12d1bf103ae0758d408363062c0d84d5788e2143a693c1911f2d348e87b81d31a4534860668f4a997300d41f28553071d1abe357833e9757151c21385c29157080c12048538086024a403c3e3005e111c1b484c51bee1cb439384d107191f267be81728e6f01bc03680a3001a0f12341c62b0a76214c32041bb899e130c45b418785223d12009d11100ae01540c38013173e015c02c83db07c206ec6c28d612146073c6ab41bb80ae2eac1ea83db1af1061e4558013030e06ec09083cd0e6d0fe628d84a0830f0fe4455818700261f2402a86828e6f32e427546838c961a0a1fcc8ab030e348432581bb1ade44446ef8589070e12dc69383f90e6e1ed44034d27802644446934ddf80aa04845e74d219ade22ac0c380130376377c1e6911d0242383c249866500aa34845e74e0f80b201547078e4d0aee2fda726c0f51181383e02a8c389c171d343b785369bcf0d3c2fa4cb99972017a6efc013079a43ea6b7c01307b60f344558187222243946b74dd18d0a19126e6c50b027d34c60d6856c9a4f0f541ed83e100b601648858ddf1c4e428c0e78dd098ef11ec31048ab802622ac1ed83df07aa3c5402c8eb7225e06ec07783cd015e02ac63b84af1e4614b46cf8f27039e39da63bc1bb115604843fa48ab837622ac00981231a4d2d1e3b9871e915701548888bd0837b185c30f82d6830f061c07881ba830f01540c380571752004c65c818700aa004c0de8c12830f004c1f083db00b601648618e951dfe073c8518e5a812b056425781108027016c45580950026041c77640139156016c04a80131de60fcc77640ad909e04f2009c05b012a22ac02c8e91000a004c0e78e731cad02564558095015a061c5a390a31a612d1e056805b00b22d1c75581d31db52d1e1f99108830f22ac02d832111560f3402d90e5030d0c8619083e707da3c72190cf0f07e63c4a0c3c18707e20fac78741879e220f9c78d40ad86b605f204ac8ab0376016c6fe8f6f1bde025402d8b471c9a10d470783e71c2d025602d8c7700ae351406a80591bb603bc77380ad015602740088d93027a0b9c7f48e0b02ae096c15980950d66073c3898dcd06420d041468211045a061c6f34fe9802202ac09e82e7015a027402d834f1ea2379c84d818780b2016c6ed818704aa02ec80a90669edf22ac02d805903a6376a699c519087934c6893805b224a348e0e78e4a9a430d5c0be4c3f8ad21a5e30d84a087ef18fc34b83f69157015402d911117951a0e5cc8c29079e30e20ddc68311562ec40dd4bab80ae01545d583cf175d2e661ec8c3e837701540dd8b989a1b03e466746839a1a0f9c341805b1762348a68fc21d0115343634188ab00b62ec468f4cb38f6a1912341c0630d0622ac1ea8cb3197312bc3fa4cb380ae2ec465948ab9a4200440028ff911561a0c7f48451226e0f3488e8d2100b2015c89d83e11a6232e467e81591a66316421a8e4d03a63432726c0ad013a398c726828c9a670f3488e8025017644f46868f6f1cc6016467e80ad013a012c14685eb042234cc12e87c69edf124c7b7513d80b2074c67e513b80aa2e62455cfe9226e34841e6805507b60f645ce88ab07523dba89cc7b90c8922ae6908015000a0f341d88493226e3fa402a83db015602745c388ab02f53fa602d8fe92222333a7f4cfe91a41345e37c82ac9a272e3c68983db1a2d44de69091371fd2345a89bd13700aa34841ed8fe9171d44de690805b1fd2344a89ac62d0c853f967f286409a432ec402d8d21226a34941f88d22a26b0f7c1ed8d2e9a43016c02a8d2117293bf61ed8efca2630fc4776512f80b6) (ReplayFast.packedGroup 6 0x9028bcc1a522ef1954820c53d0b9637a67bb8558970b0a445c24cdb994e41044794b2d994e008c0488244917b0c4428c8421006a020c20c8cdb1f260cdc65083290c221834287866f0ba623cc00290fb02fa37a47388b2d117939c632a853d0b96237a6f4c17d165a231a479cca71ce202da475c8f31e45232603b807511d623246f486ea92cb25947eac4e31fa945a604f91689f933f246f851758f5e1d847965173a07e0aa414889f2a2e33774321516f9fc61912793c083004603e4793516d89ba256a7cfc5311f3e18fa8b5c15d02f245a609f80a3003e10b28b3c3131ef1459606e80f8a2c7146c1cf915f01ba12828b0c51b0c4e3282459c0131165221600988849163004c458515f8a3645761cf80f90941419e09d82010a36419c011808f075611027e0c0f71f812d1e5a38346a2a703bc1544015802a454a8adc275068d41ee83d86428e1f172c387515989722c0a8abc2e516ad455600f800d01fd454e057842c8d5f0e0c21641f5994e17c201ac1f5006a1aba7f4c6550a7e18ac3d18fe8a05b196481646afa29619d4135820f004210b40598c650d5d452e22d826d22954546216838306ea15a2825c2612095453e0cc818b0ad545361308e12a297083c010842ca28f0a4480d90d8a2870594071813ea283190c7fcc7af0de21d347fc50f7a17612127e0cf2d1f8237c284dcb850c893fa63d786409f8b450426788e90c851eee37782a68f3704347e243f789a2426a01ac1f508320fdc01a845b0f7610bc2f885ed045a1624478879a9bbb418c3d74c1d8e420d1a3cdc27503ce1a8c33a86150c5218ec18b856d0f3637747f48c1d21ee119c07b8d551ea228d287bca2320a303dc7a84ddd9bba43da3cdc79b20a20d0c38d87b10c824502828cab11536119c8a148f18c6e1a8a3ddc31102e11e7e3dd879e82e32f84351403583ea020c2168015006a05c4653833911e13d4686c8e119c3a0d1a6eecfe9153e280454b80f721b240047964171806a07d42168383070205c431285f11bba18643348eac82e308040fa842d001a06cc0b84ddd8c420bf43394cdb86723e4a0b8c1f5085a005401a8311049210cc04181fd011e02dc1888249011e05c43ef8f9282e3336c19c81709af3031433c4cdb862205ac7c9403583ea10b400f837507060e041fb8f8b083208440968303060204fc0a7815d1af208c411691030ada079c220865f0c42336c01a8fe9183b2b8c5778feb15b500d6314801f001a040401a8c1c99b718a413a801f001a04048a38af515222bb42cc8ccb868e414432040358bd603dc7088ddd1ea231146678cd719b6332c66080bf006a014c228825f0f8d451e31486750bd6307670880f71ea2051c6608cd90aa6307287bca911fd22a327eace111f4935e60fa842d003e04fc0ae8165013e0c0c006810106ea0e0c1c083f704020c4420c8fd50492451c31285690b42168c310806b0c760b74271901512cb43dc6bc896d12c63fac4b24a6588ce29923d5c4eb0f5635e47d28946a28f3fc421650979f7e1db2800cfb10ec53fc600681b29fab0c0418884331f25307636386c30f623efc3758b0f1c22190a5f0c60d0cc90fde1008311050e09fc216801f07ee17c47f888f19d5a186433943f7860204fc0ae836084ff116c2f84233983a3f5481e41f58a3209fc28784650c22185c30d914703ea1464210842508323df413481e70cca19cc33783cb045e08cc18b85d311e23fa4800856d0ad60e1c1d085890b42425c5f083f70e0630d252cc71906890fde52c8a4514ba18c426c83b71a460fda5f0c655147a2a4c5478293186a18b45f050978caa294c5708add052630d43158be18a7e2f82800c65514ae425c8008aea91e3296c56f8af10cb20a4c61a86310e0e1e6c3c9853b15da120e2d0856a83eb09fc24181f48ea3062c2b64483a28e1464287861b0c2e18442328419090516e68618fa489073df40f386650ce619bc11983170ba623c42b6856b070e16242d0914b0972120c3a8874b0ea61e3c81287b70b7230d42fc853f0c7e29da8a5d14b01ee121a8a5c7510e961e3c81285b9186a14fc53148f19fd2452c478909794c22bfc61a853f212d452e32a8a9714822a9c800c293186a14fc3188be09f3b0e247ce4f398b4e17d20fac27f228e14640fa850e9c1712e407b8e0b1be107d630d86170c2211940fa4a6581ee35520fac5191efa079c332867304660c5c0fa856d0ad60e842d0838714ca03dc6aa848714f21d2c149900094cb2a6c5628b0911d23ce20fac1f511e22c0453280f70cb20a4c17587070e1a3ec43a7865d0556155424341f594862a6c5548aad0cb20a4c318853b03e945261d0856ca28f14642878611194135563168d54a28b0e8c220479b95222bd456f83450c5a130c3cd871aa287133c07b84850eaa1c8437c834521b2280a8a0cab1161223c607b834511e237c289fc7550df2436289ec3ad227706ac2b651378b460e84209512f9f620aa2896c7930f21449e0ae80b6a24b3ec486c511d833a0ab288bc1a51dc5444638682f09afb19546be510b81ee442624490a3a1760ab244fc013113d3d4607b81471f92122213fd0a30f8a3d4413f4ddd81ee3772825c26d0bdd377629b8ddd028d2cb607b8b2c84d30644134820ea02b03dc6644fa581ee33527a8c00b0012083c058813c8f8b028404f820f003a))))) (q (q (q (ReplayFast.packedGroup 6 0xa5e2e781a70f4233a46728ce319da3ec43a7844900a60e2c1558609052e0a54242867b094a1cb46fb503b834e45da7a3cd310b4210b46c9c45b0bd92bc6698917d0859231e4e48aed15e2287457a81a70c6640ea44fc5891bfd16460678f468a0b430424442f3853621f4193863905b2349c167422b8c720b641674099810600d421284210a3237443d585052376174c179822b0132227c4e488c715222bc450e8abb15be0a442c890b115e916462c884c70342426a44fc7ab0832464c44f89a7151e29ec54485cd0a7e18cc87b489f8f56464c32a8f2f0106227c6c985cd237e470c858c5a12206346c2fa8317033a09d485851c395722bcc31781eaa37f173420c853f0b661e448d9cfb1234306848c44d93913e189433289c7138226cc29f8633076e22f44e585a12206346c2fa82f71e663b148298ccf9b26333a45ec3b70b22131c45e51938832264450d8a15140e173429f863121ef0edc2d987910f1216542c0422b85e61eac01a822b13922bb45788a1d034e46246aad1b30de908ae28c91bb0ba61eac20c86551aaa440c7bc82f70a1e119487b8291234217341158aeb0a7e464a8d0c655138a271c2e5853d232718cc8df50f7883226441158a189aab106446f88f29a9f04e419c850f1783185c33948df8b9a08ac46f8aea8457173429e81a70b6636ec11548df8caa14fc46f48f3938a272c4e385cb0a7a23cc5e085b293a7287c4c88a191436162c2e6853d034e18ac79f42f38a32374401a808305e602644e987ab1a9e03dc8bd8a3915b22c2425d90f6917b22f432149d38a3246ec2e987ab0832353c4e985cd01ee195432e87a10f4e1be43a7878f21b216cc302853f090a289425e8a369a9f03dc31286650b42440c76782f7096e143c30d856b0ad206741c3910893a703dc4e990d90dee1be43a987b91a9e119c6aa8485097626fa6a7c9d5232626d24e9c0f71336263c2698fd4917b1ed43c5858085e700d420c850505e603dc28c87ab1a9e22f431e89d323422a6c0d391c093a7440c18b80f713a6069c8e191c584f242c28e1ca272383469415649d381ee266489f89d2a34b1bdc3a98df093cb27944cc91478a7640e631991469afb18ac81c48bd81ee14646be85cf034e45ec58d8a3921b21bd437b86f9117a1dfc3a9865d070e0e246ff860115b2162424284b7234935f687d89e89a9f03dc3d5917b155228cc58c90d922061bc452cc31714b10bce28c91bb0ba61eac8ca91031ef20bcc17b850f08ca35f46a751bfa25a16ca6a7c6551ce226b45538d4f140135f63d580f71ce235f48c6c655231a277c4ca86ef0a7e46f614886330cfd46567389194a37719d433786170c1a224c28751958caa03dc8bd89e3232a28d260ecc1d0cb9346e2b7856b075a346a8dcc3170e8146ae8d58782a36f16242fa51b5834a15628d9c77f1c9946c62e791afa35619728d6c4c3138141f683e85f48133146404c51ab8e42419289fd13f1be143de23390f721b1456e390915aa353168431c91a789ca193204cc3a10b4611042b486a90c3a44dc02d8098a34b11043548416813318941d085a3088215a42b7861b0c2a010404c51a381a23d541464b85834e1b8e5c28f36845714f42e58ee30ab20e1c2c484410bda17d404285d304ea16cc371822aa34327a48c289b0a33f43040aa519d8f423ec48cdc0f7034a0ab28ccc7a11f6206841564d7d8caa173432e86cd0f423ec407b82ad0552181c6be81e7042e084c4618f4d025a0c5c1865197855a0aa430485fd090e154c3205195a1b217347ba519389a63cda8c8c6370cdd463e32a8e710f42174c7d8866f0c6e287c8c589caa31b43644ca4505861e1412479c62b11e5462e0d3918985220a9a662c3811989345e68b865ca30f16842f65185861e3de2698c021001a34c28bec0b5014645f28c1c6110cc936c66d8865ca2ff1be4155470f861e0a6c1938306845308a4387517d851a09fa698c38306ea34c28bdc4cf22d703dc7ea4f9385223e4a8a0c4c315bd43ee2678fd4906f162c41b4fd58bf64502794c0f7099e17ec7944f93833a0a9a794c4cf20f5374623c813b0a1d36ae0d28dfe8a0b0ca47c986730a0a336e30c8f6e92cb021412448f38b16190245ec6f70df21d4c32e8601090d1a0e3418aac8f570cd42dcc63b0ce5107e6b5848684e736ac244417188ce34120b2c40f007a105201ac311006a22f48bd918302e210cc2178245048e09d40ce81ab02ca0c5c13980b322fa45fc0b5842d003e0e0c08085690b1216842d182dd0d7e1eac7ea90b111e6287a139c035062222f48bd918302e210bc2198245048e06ac0b281a9033a0a2413a80150106336c1398179083e17b401185890b42168c15186bf1f0643ec0718317066a0b7427187ab216223cc2dc8a1e91e73ca46e8416588320c14184861d05360a8c8b590fb0ad204fc2d085a302ca0b7427186bf12c909ce041845b04e623ca8c1c035117a0054188808302e210cc1238e0906221e5419c8cdb027e1a8c30c830a8f2b1e5433951818b961dd28bfc15d02c20c228bec29b06660c120b8c171062200d48be816722fd45f6188917d060905c6188803502e245fe185917d8c2632820b8c311117a04fc00f8171085945ee18882870482091413f8433208e10b4309801f1f060c140b3813e917b146445e862519412cb66538b2d0352) (ReplayFast.packedGroup 6 0x186433851cd81ea258246dc5e30a5917f665b86f9054e180c2fe88daa397164c2ce8ab8a393133450951c7852218bc15a51c584f20d0a8ddc2a10609430e861915312da1314570519581ea34628c7c1190599463622c845b232145f6183830901020a828bac91d098a27528b4c07f01020c228b1c4611ec5454e26e84c309b2255a150c2a10546008a833c309060e020430c906699b7336c7e0512f86520d7a88bc6570caa2c5287bc6570caa2a8a65bc7b9196d4336130820aa0cf0ca47db830904da19c27f5c0b50a593f1618285bd0c413f0619486729ad735ac27b4f3788ca182479b4f8b851e0a9a7a8c617091a19327a3c1a1054d3cfe07790f29e6f454c2504f2b831e06b2794c6f323113c9e14d8335060d377614d833506092df638c834696030e2c0a64af18d52104a554c21d055922c6258875b0ec5224e58085f70c0643ca164c2c906191a0e79f87af0c0e2df20f5c5fd1b7900d66ee8644802b00d400a8af103d50e9e25b8d9e87171b1c3668fb10cba180c15441eb806a145c238850f027207ac313808308422a6c1c588b10f5646ec4498ca10bca18a405b83a708e2145c287838b1e4e0e1c5548dd10d052aa658c89e915b22c6c51c81a70b9e16348c489b1a1ce37fa341c6430f721c847948aa91362173c3414f29868e09d47384f278882032c738c5a90be90e9e1d484a1093603bc25b83a7156227a451c82791ea1374626184d915890bce0d2918883d700d40f58015802a189c28d82f3085a008400f800d07023c9a0f5c1eb15e300d431384710a2e143c31b889285e7213c650917c83d700d417981eb22c22a6c20c8e710ba62bc4239842d016a028c14685f095e3106473885d30b9619543d0877d15e20e1c88b4af18a36128422086a10be107ae01a9161006a2a6c0f582f30caa10645788b0f13c617343df8fbf1e5a2c0a6d8c063025533b66938304961b0c2c183826b041507ae01a81eb1537189c28d884e83d700d428d81eb05e6189c65084191ce2174c54d41eb85e600d4313851b194207aa4ebc3ef07d20f7478748c78c3a0c120f5c0351f16106457888c70a3619543d087b103d60e7c22086a9082610442c484b70c8907ae32a87a70f1e275c2e985b30bf214fc0f58ace93af197439086750cde0c5c31483451e56236a463c5cd13ae3fac4e7482d81de4362179c03508e2145c287838b0842109446382f31ba2020c41688b3161920b628b83a908e2128407784250a1e04b46e886550c4e020c0a386c70d9a3ec432e90d90b9a266c416829b088200fc0118545165b18ec3104b0d82720c448338b2c9603236c3d085fd225d231e01a84710a2e143c17983a9094203bc24d84b70c4e0e9c449c8930ce50e9e30a86291af6190c0ce8ddc85e700d4580803505e6231c20c89e30b9a145c32a87bf0f0a46ec58b85d3074d22f629f88bc918f0bcc01a84710a2e143c1c588c69603145c20c8b0c918f145c20c88c716022c3673885d323752c0632a87a10f6211c428b850f025a2c04077849d096e236c79b862b0f5628c2580c65511bf1f043658146918f145c2e585cd137246ec4ef85d30a7e18ac45e89ce87170e7c8b184a1070700fc22042f3a2c200d20c3c51708e2012404cc045094100d61c58099231a061c46f809915ce195c57688c7006a27240d385cf07060bcc580438395ce195c8be842d07020e0c52c8b00918f061c46f8aed006a27242e787ab118d2c066d88a1c91bf026446f80351e8e0e2c01a88df030e026420c8a9b0ba6440c18b86551ce22a344e28aad8b9a09e47a64a9ba2fa43da52cc623053618e431048df8716237a3a8c751041528b62e6877493a7172c67648f388d6270246fc1870132237c549918d030e1eac4fd8a8f0a7e18bc54685cb0b1600d486689a691bf02648c68187013200d43d5841911be2bbc2e5918e91bf1eac4e984190c5e28b42e9845b0bca23cc21685cd0042082c46f86550cc61e543ba8a58945b19d487b831708b609fc2f682750b121a16342864093cb174c81948c985360c321b3c4c315b90a5e2358ae0830f02641c5918d22ea0e2c3d580991f1610640c3910311e20c5c2168021003e00341b38375006a23240da8101155a0a5c5518fc115350a5e516865708d203dc14b89e4945b276c51681a723892ab65868fc11601061e01a9175071602640c38ab113622aa45568aa3099e173c315865711b5061e04c87ab22ea00d48ca8f29163628e458a89e90a7618cc32b84690b9e061a794c099071645d401a91690cc63ca421690f7004217941058795062e471c7e2516981320e2c8ba803522d2471e315862d1609470e2e78774a2d33ca4216837521ee1794010820b001a110404991691f8a0c5c33991bf8c320c32794c27f04ea3ca28cad17b1631464e2338afca2eb02648ba838b231b00d4578438b813200d41c551758f56106401a91750c6e19bc2e98e710caa03dc8c685cd0f7e19743c286f90b66436429f8a30a31b03dc4e78467231945d604c8035071645f43d5841921ee174c8ca50f7885a0dd40108015010619d433783370672186410580b722d217c418580cb0cc611021c5c30f065219d43ca845b0bca0e2c21650b1a2ea18fa7bbcf77102d1dae3b58732a13703d424247518a8a1d42676c53d236933a602483b099cb18ac46d4ce381ea3f521c5c0210415)) (q (ReplayFast.packedGroup 6 0x130c0dd44b599b604fc28c8828815b4a9425a80ac908b03dc86c48298c1a213a0ddc0131146185c0dd44b5896a130c26e87f4896b18ec31486170c861ebc378874d096a20a442287db1aba0dc2422c0050022043400987eb21b2457c4384829908a1fd41488370896b18ec31486190156004409f8f6f096a0a4c41483710fe920a628f884b0a47147c08687fa896b21b428f887289570a4c176437189ba4a320ddc4b70e0206ea056d2a50c5218ec056884511b20a4488d859320da0ae2056c63b0a3a4a9431484c30a46147c29084ab10aa239c1489135205e1ebc3d686f10df60ae41b88467015a23021b8c34110a2096c3ab801300ae015425a867f06e20efc3988711064640f492b81cf039a20a41438ba690a3015c02a8b1c8957147c95284c30c5212ac32187ad0df6214414881bf0571214631484c30c76190c3d68757096a0edc3d7874d0de2212c41d8d5d10a218a4890485180b2015c59d867f0ae214ec6b285a310a1448602b80550af619fc58ecb1d039e0a9a6aec63b0c1a0a4c419830f0cca145c45d883e8957147c31d851d00b6016402b84670956357495580ad22414aae02d805700b2357431d81bf109502b6306861701594aa614c82b4a54f05d488c52a58c6e4a8a056c517015a143a951c05900ae238495192a51ab618ec42e810d10194a9631d885d037e240a951c63b05c14a8640680ab013a015c008800501f205d40788caaa53f0e946c040ad81560044056529d8cb20a4c33f529b97da15fc6074407880e1282814d0290c7d4a6614385f4a52f177469d5231850e17ba648c31119211a5e34b856c864b054c192521f8b9648c2900c5cb2401452e28d921e915716fc8a548178b96205a05ec311115500b605e802ca0af032482b4dc18a2e370207dc65501f51bb602786eca247073c891529587ce00ac0324c1f80ee307a708c03b1fb92aa61108aa88447384481f42218cb608841118b7c95531dd43d087191f622aa41a350c182aa0a4c86052939fce4a467d9903e91d323a4320528f85264a3607890f2920b178c482528b88421432944c35d250f099c7865285865e0cb405b512f861e44ba941cd19182a04846ba528180fa020c21f527f80fe020c289527d9e5e10da1cec543073a15a292dc61d0c2a0b428e4d25b239149ee2a281a90ad5453e8a7820e9eab02847aa414382ba050a75dc247049215b414085450a82083a73dce7b187a073c75d5279848e0924140820e994707b4651422783da089a935c5931505234e2c98ac28b6b07b492b88d30b693b061d484409d7b0e7423984a09c8301fc040830a81133af40448e409c8b020c9354c9982de0c1a649c2e51e0132066408ec11932085c7284c819902084c10e8c929903320410a8e44a4ef026c053828ca4df02d4937426184c2099c2e2527584c20822939c03d00d949c60248568a01302c4804526f81460a32936cd31085947a630e818d23d11b7e00e86dea4d70dd40115269a41e3352933c0d5022149961438248a4c704845e852618546047a92fc26b041d07e616981f9059d496e26c925a8de71bcc15343858c3e18741c2525d84de07128c9c425086d445688a8bc8852f0a5c8c98ae8a4b7281c2678a129807300c91752598342078292bc1a120794956169925381ce1882928c5c90bc20822925c29d24a1300e9258c02a4a30a7c011524f899e13744aa524d9d2e39740e78c14a49707640e68beca4933064769ced303a63a6a8e4d1c9143d47761fb91dc98073a0c87c8c02a48f0a9475f5245808e03fa921c0df01c21882920c0e705ad48fe14f82cea46f48dc74181d7180548f6379903ca477058c370523988f2143a8c7c2e5231d48de0ea81df17d946b63348620929327344db84c91229137e26f84bd09be135c4a45141899e450226fca890996251a269c4d309be258a489d1ad097a135c489523587123dda0b2c41502ca3d6a919c1a713cd0e161c282a09cb3390473085b11cb148c629e85b2a45f2f74718922d83a6391a915c46908ce2a52914c2db0c9d489e19b85e50ce123ce23488f2852f11a414b52238986488a912d0431e79488e26e8970a4433ebc1b241eb83d6156290fc39f086d48761cc84a0a43713742618912996732cc2ac4ced866a18ec6765219821a350a90bc5cf0b9627a290ac0c508c517f60d385fc99671dfc65952138b9e172c4e44797810a1e5a908c7570f59483e5e881211a91483685d8486a3bf477c3774ced853633b4773520ba20647dc296520989ca3b3a903c2db1e3d481614886350f25480e270864c9f5713147d58f2c9adb04846b652018a7a16d2657c1a5195d3dde32a8f76995f46248738cae9b7b36f465751ff868a387415451fd855a47ee37886b6a3f306fc2c151f79f8e118488151f588b214b222dc45b198a10b20f4c1a703d147ce2c68dfea3e3147442b9102a07740ec4d351ef8bea3e4420951ed849e0f2a860c0f5218147ae01f80fea3d315a402481aca3bb477455984c512a9479e2d28ecea3cb174c28e9190a3c702d4136844ea3c3039c84a51078ba6441a8efcfbf09ed477626084db12c5476e235851f1f512efe07a90c1177d476615e8304a3af0074010847aa33f03d48cf50678652419a8eac0f5177d474e2f185ec99c70a447e9472589ae338a33bc6770e4a0e3a43cc62d10f1474628e8672a39f) (ReplayFast.packedGroup 6 0x6844ca486180763caa42ec8d7016d212e0e481c5058a3fb2088c0d9022120fe92180f890773ffc10448399ffe3e32419c34b0cc92036012806490030a6417647fb82d204f23fac16d02391fbe010801f248d1fae01c80fe8b0f0024035437b88ae0dec1e540038572161c02780028fcf10a436b468384e207222fcc68303d717e40f546838d0619023f0c51f0a611f5622284628ecb01240da467f822646222c3c2b50572055c088457b8a36110229ac3132141148e0248e4489ef1d9427b44a79d9e12dc3ba88b90e3247c20ddc05d246e3b4a084c57f0aea3bca057cfed038d02b6226836d077902ae10682090332170a04ec34d0cc9017e2a085c480b7161c33f82b880b317742f7405790da1c62025c5dd0b89004e28b8d56800b004c00287f5015602745d892a6802700143fa801311c2012c02c805700b6017c05682d7051e23643158370815b004c170405f86560b8202dc2e50027001400988a30fea012c02f851d0ce637846a284e1116e03d402d8f1f015a43fa02dc0590c9604247c28cd6800b012c02d8057015e001402f8f570a3a19cc05684a7015a221402f40ad8156027461d40058376001405680af055e02ac04e817b107506ee00280ad0376043440680af00b2148c425832912060ade74b82b31dc902b626180ac837702bc00282af00ae0b846ba40af800a02bc0dd810d0096017c28e8673062e18d414882b70dfa12ce37890de8377004c3f584e103750b1e8d2903e83771fbc438913e815f12dc0028635055e139c27581bb101a0a4489a87af0de212cc16f87e723121f5428d90f301de44d43d687570f5e1d8437880af0156016402a8f37094211c429687fb0cae147c79687a30a6a3bac2588c171d3211342bd82c68fab0e940d28800896712dc0dd880d09d6139c00286350966148c28b87d50fc1148e00291350f6e1dcc29185308fab12dc3ea47e18c4e352c42787e0896712dc0dd880d226a1eb43ab87af0de2001414884e709d618d402580af015640bc18b86730a3a14b425985171e6e1f5631383a510022e147be87d48fb70c5c8e841bb800a06ec08692a086a3147429841bb800a0a44273810d09d612dc02580af01563cf481787af0f5a0c5c37887570ce614742968fa90a2e0e7c79b4005815e02ac04e805506a21474296805f106605ec00284b703761f6c16f883910ba446431680ef179241ec0ec91708fb706ec05580af06a214b428e805f106602740bd800509ce11c428b84eb20ba1f6c44c8d5d10c11f6e055805900221f6c43f8293073e128407788c123fd1f6e79e87b90e4223041a241bb815602bc1a8852d0a3a017c419809d02f6001427385170fb641746b287e0800b00143ed905d1095001602b805500220014262920f24d203fc238883b20ba06ec26280131e7e1c04432483b85be380a419c3510a3a017c05580af0a5a004c419887910761f6c42e8f3d0f5e1d340aa8dc3107d21e602f905d1096012c02c805706560b5c147887910fe18b41b84879a0ba212c86088791166370c4664879898a02ac04e805700aa3cfc0ba920e9097203443c87e0906702ac05783510a5a147402f84e708e2145c2758011000a45721a8c01300962c7428f8de306a2239c7e087ff1076212c4198d0d09c2430441f4d0d802620ec273885d0a2e3572473cb1d013a02ac0bd8de300b60154008800511ce12bc5e581211a19239e58e809d015605ec4738de306a2015c02a8d43173e075c172864b1a99239e02d805900ae34fc2578dda86a30d4402588e71f821ffc41948e7898a02ac04e805700aa0044002817b01f249a2442c05b00ae35221a8c4c511ce012c055809d00b6015c442835102f635266a484af1c313cfe31690f086a3015c02a87ff0ce621741a8862d241e43c2442c0130096440c18b8f3f110a3f7c7dd883a910b3eec4424f3f852602ac04e805700aa0d048ff817b241d378e58e851f0026012c3ed87eb0ff641743f08de310f23eec406487985261964261862d226a43c43d780ef0de21d346cf903d0fde067423388791f361e8c2aa83870a7215b44004de38fb641743f08b1d0a3e1fec6f184e70a2e35926f1d05d0fc21ffc3f380130fd6440c2708317068a1c643788871207d359600987eb101a139c6aec62d073e352e25b863d21e2139c0778d82963b017c58e880d09862f4e8219134963b017c055809d00b201546a5885d0ffe417444c817b163a21fc077822317a6074c6f14d4b898a489233fc4ad0cfd3516008800509c203fa66bd11b19e92c76055809d00ae05ec8898cd70242352a481c2af05c1129e25384a51a8906ee38088b282fb3ecc0a3404b8c6e012c0dd92a2815b1314406404b815a012c0be805f163a18ec42e80ab013a015c4814b1d809605f402f88e082fb012c0be863711c1240e406817b05be48620bec637009618ec056890305ba217402d8b1d02fa37f258ec05900ae12bc0df8d5a91cf016c02b8eef095e35d2414cf011dde15dc74b404b815a012c3f3863d0c5218ec41c82df05223cfc084404b905218a432187b90e420d1c3db87730a6e0314025834504a2056c22487af0d8a2e0c00986788a6b1ee439087b70ee614d4062834688df035423784b291830c5c8c74873873e13aa436c705095502b695281bb015a20a242ac5190a1d21460998fa6905318a482186428377))) (q (q (ReplayFast.packedGroup 6 0x198c21e40d983ae077c679405186260c3c028405d8b120f84190400f81b2029400b8007001e04140eb81bb044e43ac49080f905d201747e78cc280bb075c0f786390b1204140dd822721d602944908007002e03e43268019010201f412381b305d2427c2d8805d0ed601fc65e84e1199e04cc1f088a685d3029c00c81c4844f041411341bb83ba077c0f78639020a029c04d80070102006403f85890c9e154c348828d035a06ec6ce8e3f057a0ba472446918c72029404d81730d2208e40ee81df207a1bdc3a98007002e03e42c4864d00fa01fc66783e10d9e03c46634691814a026c0b986908dcb31ac6c4814519811a460ee903d0dee1d4c003801701f21624326807d00fe333c1f086910d9f1fb427087f91f9e37c43f9469181e233022a9c1dd03be029404d8017000e089c36787e501f205cc0788cc704723302113c0a7003207140dd41f18152029465e852c83df07bc08282da8377029c04d800700320a340dd41ef8b123c7a082c58921ae041418e41bb835a022e0eb81df03ba38ba007c0d903ba077c0eb80a70136001c040801900fe022c4418105001e2324367828d035a38bc15e8e46801f03640458883020a02a405380a5001e026c2c4885d05ba06ec2a9828c820b0ca48c7408b820a242406c81dd03be075c0538019038a022a098c5cd044e434c3724105a18a23f42c7890681170414098808b00fa005c040807f1b42320c716814520b233c2098c08300fa005c03f8e35191a369c0a2905919f5041603e801700fe322c6d28e33028a416467c408b8b5e03643b4807d00fe0f840458c8518ce0ba4644834f182e226a045c36d089a07c40f681ef009a0294039801700fe02ec01281310f8e022c34c86910cfa203408281191a6d04c6097813120151da6026808300fa01cc040807f1d26321c6d18e911cfe02ec012812f026211341b681ef03e2402a06cc0d9236d16c614d8e4081b316c40528017000e162406c90d704aa248407c8769101203c45c34769800e005c07c8019014e07143b4476b90f6165489b88668d9f020403f829b1f05036606c80a7120e165445a8019038a1b3c89b476980fa01fc3e8910f199d1b3e04d807d000e01fc7ae8525199e15dc84f8cc30cff051463645dba09240f22d8d1b701b216242d880a70136001c040801900fe0a348d2831d06960c2c0d6861d0ad516c62d8831d0652438a2d8c5530c6e1624914455380fa020442f890705ba18cc0df85530522438c1888317048e0ad40ce867e8aa7029c052833f0032072c42f889b1106241c18c88988a4f029c0528051067d0afe623855318a5036606c82558136001c7ad4135810201fc0f940d9810201fc06c813503e70cd4464413581b2457409a91710ae615dc15780a700fa001c040801900fe162478f81c503662f5c5f48bbb16fe2ffc0c1821704aa2fbc19286cf03e5095615f866d1746149c5fd4135814e001c040801900fe162447a890710f6435c44a81c50366069481e8bb917b22f5c37882e903aa42b206cd15d014e00640e580830102036409a8bf523a22ffc2b9909d120104d60528083002e02042bb88f510b204d408f859b101204345d28bad176a0954226836d0b62176c3b58e42826b15dc46e40d981b215dc47a88dd0aee2164052808300fa005c08f859b101204345bd8bad089a0db41df872f0e8a2ebc05f846281b3005c05280a70032072c06c811f1745036605380190396020c5fa844d00fa2dfc03f8bbb01022fa402980a9014a01cc06c81510a4e2fec3368bef04ae0ba429684ef026a404435280bf17ed149e03f8bbb02a2020c5fa836d089a12bc27885271aca1da28e8cbe90b622ffa8e6c4970761469618e918f810201fc8c750e3810201fc871518f861e0c228b8c58f11f945760538007003207145f981d103662f7a6e7c4e11b9d44ee33183a10b4611042b790530be94486797843ca237008400f82a48d2f146c1d48696995f172c6575119803e11dc3fdc6d70ff61432473c59911cd444e25b8879073e454a87fc023027645f2862c08101061f2a850c3af227541762a281a91af5410e313902f81ee24927d4c4230b852dce1ed8b729f0b142c7b14f77888e118a7a6c1a515dd3cfe317902123113cf602490c50761181e30382a69dd706843128627034a27122fcc5cf0bf136460788d909dcb023c1244ee182ae499a769c0c325293a2e8e68abc9c8b00542864de38b963dda6f0c1a71309376e07b8af29b9b235c2f64d918c4e363e07b89629acb1cf420d4d5da4fe14b26abc29303da0bc26a6c7ff11ae39ca6a5c51b1ef1352631991f89a8b17742f64d3f8d06383c2f74d0d82ba42da66bc16302ba336a61dc32923ee440c7e3830f187532661818f451f8931d61488633037e3d1c2c187150ddd30ee944912e982f19647a643818702141c2164bb181de2ec25f1c2cf05a605ac92a8118976340fc25b916e970b0ca41ae4b1d862e0baa2fcc1a70bf1240e5f183df1cd5239e0d285f891c303340ba48d98a360ea424d48d788c24a1a466c169193123060df92a88e73230439c8be6918323040e981cf1ca5230671d81d91d1522de31385170cc922ce33182449147080c18483050c3a03a46e685c890db21b463948999dc215dc746488584da083a43fd2850ce521e628d84a290e336440a28c7490db05146c74865834a) (ReplayFast.packedGroup 6 0x7120eecead1a4e0c320e0c66f0c2a170a0c0c1811889019e62c8067089231740b18c4480cf311462c81dd00ce31240a781c102be05740b08b791882310c7408c5100ee096c15986ed03a6075c12e8c4d077a317a0eec0c303b9097e1e78dac84b33ffc10741dd988a06045bc40678162019c5bc825904ba31847b681dc80cf027c0588067038909660a780b116f23db480981c9188e077462582af08a6318403c82591882316462286d10186057474086ec83bb311c0ee81d90d35097612e8ec902be311212ecc451196097462f815f02ba058c0b08c4118863174628825f18920b1405987bd095e1b0462a425d989e02c40eb8c4904be3104161825c84bf3114027825f058b030c62c425f82c2314412f816318ba11540ae8c4300ee053c05886a50e22072480982af064a312a15fc5c5070109760e5801d2129076e0688f6683a311141b5841c8303074462a818118be431c62382bf18b107460e0818118be033462790c700de311c20181db189a16441ad82c51f760b920e0cc490302317c12e88951899060644c8c55038231240c081d118c122662028df883a322640e681d10d371a6c6264899a18e311a399c8a71891039607292528da311142238c5706f6315234dc5eb18bd167e02a80cf016d114e0e78c4f058631221dec5eb18c1097686381cd188d07060c08c6104e207140058f5c8303174c1de8c41030222646264181822e314c229859f1a42316c6fb87330da203347c88f5b188e002c8378c4904ba15fc0c081c1189e0acc1ad869b18a12266066810f18a6167c2298d2100de316c1e68df7113231621decc5902be0ef462689210f1b0d6c62743bd98c2114c2cf80cd021e314c1b4891111320ef22cfc59f1ebe31022cfc0cd095e3d3c62e4069801201a215fc1dd03b62de46268c4f164a316c1dc8c531f22311c15f8055001e235c62e83691222111c1ad892102be310425783bd0e5a1c9c65c42bf964a316c1dc8c5306d2244463088c50ae6390c62687331f221e3415f859f0c7a41fc6274b258b1203341d984b7164a103c0374b25807a3d72488c3db07ae0f3c5bc8c5b0772314a480c459070123d61ff8070914f073462381d3114e2de2465c44b18b123160ef81db16f2311c453d0c7188922663978745242922560e88f91188d224e6b984aa90db471470e8f4690d724142f8485d90ba309c1ed8f1490bb0f3c1ea8c3688c71954231484389b2493a405c86d199120167018bc9024a350a3f9c125024e32aa3ccc3110f311fae07b8a928d3b03c407b891088c7195c32c8a6c888716a42f64029a1921102008c01100520a1c23187f28023004414384430c4e1fac34e47e588be435401083ca8d3b188c1728f9110862dbc4058b5688c7197c86484090881110e01482870fe500a6311828705ca00a2076cb7316e900a607680290022189c14391eb1086202c5b786230c4e139a076c6230c4e0a2414382e501da03f442140ed965605145a290ab168500a640280ed0fca2014143885d10d62014076862520ea00a4008865f05120a0414382110882030c311862720561ea434e82e5248a210c3a4812108c62cf42218f6690d70a1c435487b817640aa435c62305ca2db242ec62305ca2caa3a1c4630e861cf420e47e5879a197c3f284408053188c143802881db0a1c0764805850e08ec076c62322ad00a61728b448023004431380fc8023004400b801d0c1a184c311861105120a0414382e5108621ac43d80ed167a00a405b816705a22dac0e5904305662d82014c86b100a0a1c31182e50c4a38245ab8b6d018600a442e81dd16e121ee311828705ca2d140af8287051205ca435c805050e188c17288430512048459e8f6b1689217631286230b5100a6402802908860f3442cceaf00c9210e31182e51665202e4058d90900b002414482871009202e31286230c4e12e42618f4c9013117c1e548059eb61fca3fcd05b08c51fce31182e516491f9632f86250c4e012421e83750761000600083bc8fa31f1c72f8e9b039e30623e3c7c703ae07445ee47c79c6207745f647999f06059c182476ba46e49223b4c1690a02050239ccd77220a2f52367d1e9035d1a463488dc703ae2f0a348c1dd03a22f1206ccd1101b22e740e98d008ba303a409e40d981b207545c5408b8e721a4404585d10e721a440458bda8d231ce40ed81dd03a22faa2e8c1d517ad16c65a385308b5f0f6c1e78c288b2f033c038455387ca3c6a2a8c0cf00dd0c8607b919685d3020c040807f06120c34331861f0a25086e07b8fd283df31f466a400f801e020c17481ef044e452c40285970fd907be078800f05d2001c00b80f903de0c84637809b00fa154c4498c45043615442e8869d0f523d6c5c34551800e00642a68551036633022a9c0f10aa6003a190d113001d0ba6190800f0b5e0ba42c5880909ae23122d7c1ef000e005c07f8fcf19aa003c31e84e6864316c400781ef000e005c07f90c51f9e162419088cb09ae202a190c32118de19542d787c11fa61e843a9860905260a447d882ad033a15bc1c3848710d604d442145b1801e07bc7e790c50b623f5446545b1800e005c07f8fcf0aa70c8463785af11250c86041807d00fe1e6465f42e9900a135c45f42278a360ea494041ef814a026c0ba401b85262efa007c00f0152006c1e541bb810601f41d0843a820b)) (q (ReplayFast.packedGroup 6 0x4a4a787d0bb10793bb62ee9190968f198c5a34ec982d205026ebc70b0d963162381c3190e06375a757c0f1207e47ec6d8c4db1b613a063178fe49cbf2dac2f84e558ce61dcc1a84e49819a4342721c0f1128938fe31585930c8138d63b78719068a1f6c2984b4588822d1421e405780ae0d12717c2e51c0538b607889349c2b38542b44e1d96de3f926d0c13301ee368270acce7035615ba400c13323be40fa27bc4f7100135ae0a386c70d863ec47df8d6a9c2343f441e4df781ee0e2c62c4de581e203dc4b64dd7863220026eac61d1899373e2e88fb50279373614981a519f537264ad85cb12bd371e2e58aba9b7b259c2e5896a9b4f198c6d2cc8f24e611026d0d29118b136768b589fa9b2303dc07889369b1344943634d7785ca31326b9d0bb0555357e0968d5e9ae31864309861f04b112c6316846b0a3e18fc90884b09aaf45a47db45e1853e17822d7c3d90b5d354e212911891470c444514d4f88964852678c0b119e134de0e98e14976f11345db4ba98c1e2ea212fc44704bd34ae28d921c901b146c6e740bb81762032688c2872009334628b8cd080ab01547084cfb8b9636f25e6c5cf179933c619691e2998f048c9314cc18a32464a65cc31324c932d61879066996314ac6a74cab811a45121bec37306fa1282459c1af0366062c45948cb8a16232a654c0451fb9323607c80fd008e3702088c1510221322e2858f70912b09b42df8c0090bb225442e83df07ae0f446124895912a322c1f583e31855322e78783f11845225644a8f108c8f191c7764ba98c2a18745d4426f84de0722644c4dd1ae1321641286171821142630f86171f8214247b74c838c66230263ec5a121ad31be2d185f498db10046d4458b8c56162c2e78c9c98d714a43514417850e42449324415882e421c20a4c67a3563932630c3170b712e4694c864b1721317e37d874a98bb010c69c45818a7616342c04895912a3c6a44cc3131131316e3a690ca98b303dc0a34c578ab2439c18f4c558a3210941cd843e98a714ac0e04c51816e14a42f381c0989f14a486d4beb8c7607e2269c3a11b01131e26384d2937737342fa49b98a36126a4d2c35702ed215e24b8bea905b011c8e646518dbe3b122a4d11b049d040e081898f0522152437a86ef0f161bec32885890b4226e44dd853b037e18cc6a49107056919462a486ef0df6040c4c78291121e19443268629137626d440fc1bf021a0ae2328c103131e12dc48789b5025304340944549820620b44c7431f85260aaa0f0c31f1be1040e08180ef137618e42a4856b137206942c781e08a9318e42c485a1137206940f0c2ad0dea1bc43bf8719181626f45dd8c3110ae2692081c63901de040c328864d1fbe16242d089a51372069415686f50de21dfc60589bd03c242346184495889635e20f0c5490e3218740f0834504ea0c5c16b90d50be1040e081864b092a26e42b7881b892e03f224ac0ef034a0ab437a877f1376163c6058d4513790e0e24a80fc8207187430d86390c46193c08189b9189a036c1c18d4b01f90e0e0d285890a7203bc40f881b0cc62db415683870dea1dfc60589bd0a8e15241c18022989b0b44169826f0d35312e0bb8d6e86bf0d7c3394c498c5e4132623c32906be3f020f0c6d30e3207841a181b9225131160d28606970b0c3c5c247a38cb20a643d146078f4e19743bf86f90c0d310e2e781a70ef61bc4303c6070ab1310626191349833025c2e44c179c6239541598d5297ff2d0c2a58fad19512fee29d86310c152fd62e5923497df0e842b747578b1618ac81147158c621d5c38a900686bf0d7c1ae88d70ce12d1622c8b4497d7011c8aa83b097b7021410a808897b3011c685496981ee03c44b44bd7885239d47d08d330c3a010c6854bc788821464216843a978b15a40249082977717747394bb98b463292593cb270ce52ed604d80a502f1155e3d085ff0aad2ebe18988b6975b34ac7f3412981e204a48fd90d89753093c1e34ba582ee380a27ac531212e13d25b6c1a516da0ab25bfc6370b512dee214909c96f32de45bd8bc7039e375a5bdc1d9039a2f125bccdc91786074c6e340eb860203aa5bac03b00d92dce1018311048d1a463488dd517aa073c6f24b71865247da2f0c70f10fa0c9c071901305ad177e2f085de844703c41114b6f8c5a18ac57c4b6da1ce156a5b5c2430492198c18888ab08792d1e220843d168b0dd42164b43803e003407c4b2589ba2c921b3c4cf06cd2cf628f8faa9657013c0298cb4964b13142688ae09223057447048a7914e25b425c8976919705a48fa48c5a50623146588127175123160928123171d229e26790e491330a1c1ae489590ba0f9c6164855861e04f23dec6390f1b383416847338526172c0d38d5703da2f340a282aa8e230a44946448981ee43f424446ed873e21e2368cf7523411a9610185c888a7008c2a48207077b10a42e443818c3a1854167432581ba04fa18dc0390635060628c844080cf0e046248067014206045bc83bd064a31321dec3bd00cd0e06033818116f23114068838080cf019c399806708a609c4819445380ce06045bc83259eda07646234067989a114c03383248d373fb40e24591807a3d6a22ac5410ad9114e3c68c44888b11647c243bd81a231121c0c1d318990c960bd8c44858b2154216425d841e3ab4105425b803a) (q (ReplayFast.packedGroup 6 0x27b42728fde8f77069429d8291237a1eea3d2c21b0c6e323455a8a45156e2ae40998293034a163c67d87a518662aea646c21b191a368407b82c7157d323631b8a4b147603dc634ca4d034a163c15691770de2293c628c719220930fe29d82990c6606fc2c7875f23ca1a7a5fdc8d50df22fea5a0cd5511a92cfe2e788e68d130a1c80b421b8436430c55e8ab700b21c9455d85cb19ca2ae210dc689137a430c10d85cb0e4a219a508c20f110a09ac338421b80b20a4c10d49bda2f62b4a463c5cf0b9626f2433d16b15b11c962ee84428d13294439289348bef248c8608a088bd3256c8608ac08aaf11ac55943038c4a155c30b83028aaf001421485410b92081c3f384531f420bec1d6839b21fd114e00287e7027634b421483011832171c603808d1a650ef610188c70d490ebe28c8ca080b3016432a83af1576180c562919f12bd0ebe4338b3f0c6e188c2f4810d8bba0432181c005218a15047e883031f410de62ee8e7486070ef41d6820705f241ba086c6ff186101662f4851708e22d0425083ab000a17a423885171682128465e862710ce195408680591d7a0a841818ad90c6e30fc1bac5610c410c0e02c865512be17a45a08d9f096e180c2fb865b196e190c34483af0c762844562881f15a9016632a895f0bd22d046cf84b70aae18dc0788058821b219c2f4862708e232f428b8b410942367c650845306ea0de428984eb0c6e0434181909c88a700143f3813b08a5313e28b8d7e969b0d1429883170a3a43822fec54100950ebe28b8cbd08e20ebc61f45578caa2b4456c85e90a2e2d046cf84b70c4e219c32d8ca10bfa26f21d7c0050f5e1dec3d884a1070e189c43386550cb616242ab8ad11d7a0ebc2b082a10c412d062f48b3f0c6e03bc5a084b7092e2d3401f87d300b12d362f48b3f168212dc433863701de11c407c813b0fce016602c86550c06443c5424b418bd2145c238886700b22d042148513027632325a0c1770caa257c56284c516992cfe275850900b205dc5a64097800a025a37fc5190852171c17a8664885710ac62845e98bd21bfc38d903316811bfe59f85890cae17a443386030bee1ec437f8641159a3f1c18b833515923f2c5054b418cae01641a38a7e967f17b42f4c6570caa1774565410d866e17a433840598cae016432a8acb189e219c08686190c2a199c7b78b3b9196170a086c65700b219545658c6910cd01664338329021a0162284cfd51f5504362ee91131861016602c8c4f0a56147432a85f7021a2b646e88f9e821b001432a8ac510ce0ca48c78c3b12be131416c865512be2b14508811d021a2cfc3258b4080b3162462788670a12195402c86230c6e435c05787f519b62b1456a8a1112be06fc0868b3a99b716246a24059800a1624627852b0a52219c194918f0caa336c56c8faf00b1336e0028589189e14ac294851d10ce0ca48c78faf00b219545628dd117a5313e43387ab19b6388c1948675220619542ee8ac515b2374450884eb12be043459f4867800a195c32c8a491dda28ec32a8a4f21fa294431b8c4f10ce1774618928522330a2c2f851138c2a39d2776c6591dda291487e8a510c6e180c49a80f509a2443e7a682a89ddb196449a8eed0cb243f452886371c6a13145234eed8cae196452486030de20aa40778d9f096e196487e8a510caa293c887851d1dd9443e32c90fd14a218dc32a8a4f0a621ddc390910598660d1287ec6570cb2292430185f70c7a45ec522893509ba43cc07784eb1b3d3d2632b8f48a1d7001403e91eb00463cd41ccc3991371176625785d881cb039408c50e786d20e3207fc47d01fd3f960778fe4a05317dc3009028a1cb15fc78150e389ba1c463178710a1b703dc89f4cf385c20d8a66fc0f11fc92e366798b8d039e337a869c5a71e3d432e19582d69b07145c6c14d6d9ada343a863cba3039a2e826acc1cf1ab13a06148919e9aeb0a4474040fb8b9a03ea15bc2b71ae939867308e56a177395c7188e618afe3982856c1d917f11cce3bc8783204a1ba437c8732907711c479d43038c420c0c41d4c47861e0ca48b48c46a14f429c58b859b15ad429e2ca858f15a516be2d78c39214e3c726b8c5c30b9209b441d4d4184d635c22d7cd410b5e30ba855d0131dcd36ee723864b1ca134a63fa8eb3220530fe1d4851b187d334e2d2920291831854694411382260ae20c4c545031215aa42dc3191182216c71f4817902e36ec90f4c7b98f60514669509f80fe449a63fc09b00d50ffe1ff8ff48aa7084c63f43d387a6154a84bcf191e420f3c792508d86220c12592cf350941229e59288a6a0ff11ac545506f8c42419e23c8477004517ce83790d50be53d962488f649d8b3b14922856ca0b706948bf8bfaa093132c45750438622080c122502b81ee345a2ecc25f0bb2018277fc0811dfd0bfe0b382ff0ba1156e29d81a50ab5408e2d38d44a023189c81a500b86520c3c1825007a1260b5a668c01519a13f9e4da890f0252263a74dcf0902123a6a7eec67111ae19ca1c9c39319813f568a984c512c138562d18e1524f60e5a7dbc20300bd3eae8a9897709b62b1a429c43d10a610da7c2d21713c6173458c49b1834a23542c789b09eeb17ac02f4f6b847217d27b3c47501f1156e2c7855a9ebf236430d8d7a8ebb1304235851f0eb93d762ee866e9e9b1bc471a4f1b81e2) (ReplayFast.packedGroup 6 0x6bc76384b711423f9c0bb82db0346372a450ca0d12b604a4560475f89ee4584062460b8a3e22e227bc0c502e218dc31384f70c1611c43cb875f03ea373c009851d00b2069446a86f70ee614c485c85cb1b92131456247978a56440c0b380128c1718dc3af860b00b229f453f8a831c8611ac149905a8c17182c4ac8abf11aa13147a6460b80b20a4c78d895d0c16255a3afca3b1c5a31a22acc55913d91ba62968b268c1711ac5fd455980b2291c5248a4d08d61eea27bc1710c6e2a045258ac112b603c4262877887ef0ca4187863b0ffe1ba473942998bba30c487086190c2a2cec18341718f2e031454d83f715a61e5c52888ad137e173c0b8829915b214f439990a70ab10a665288bbb03ea284c5668133158e147c2358299062e13da14ccad70a760a6431a805908d61d7c305851d21c22b62374cc9910f90fde3cb83f7061e22821fbc3f7118e22b437448c791ce0fda305c53d03da182a456c0c50f2e22a6189901087ef292c560862d0526256c1fb928c9143404406241e18986078244ec3150cc920de2c98ace8f2f05dc28484eb1c5d1de67a6903e8c17444430546ff89d6380a374c725118d04a626281288d0f1de43c292008bc3282428f8a0a8aaf3fac19f45379786374c0928d3c8a4f0d4c672452192b6248c657895e897f0cac2938c3e88ff19cc8b1867087ef45b456942738eea38d2128c49d093603bc08183870abd086e2618ac282e3069c4df40c582e20314194918f043618dc61d82d91862094455b8a07157217a455d4251818a05c41878329231e086c7e3910316e218dc6188c3b05b2489c3118251035e32d40b48c9910ce0d8437083f709ca32047f34251861e0ca48818b710c6e30c4913853502c61b8465c8417001a01245e3421b82e203141288cd7043644ba128c171018a0ca48c7821b170a44bc7bd886684370ca4170863b053621f43ff85e12026401a0adc32908563f020a9c1550d0e3102086cf45027e0a8c7e240c582e2031455b8a7b021a12dc0a98ecf0b122ae40d2917718ce2aec3d289b282a7430c086c0c514f62adc0b8810d0c462ae40ad8589034a319c8bb89b315760c447e8815282b701646a28dc7094d04360628a7b156e22744508abd021a1edc3dc87730e4214c41a283470a6e11240ad82511af1043641b8ab8818b043431b8623018a2a040b88059150606942c79177150a177461886ff066a29fc4fc84690f750436062917b150d03168ee82730c4605c431b80c504361464650847f021a231a23fc51900b21e8432e874f0dd2155c23f83870f2e110210dc1530436172c5628acb01ee12fc6f8421b81ee086a0a9c6370bba41543d28c3123220ce459240c5915222b45608d611c1637c43aa874d0e421b343b78347068a316429880c504a2054c2908678964b14b4051926f10d500160028b249a9b001477f4d1b800a427a682c00520dd339e0029066988f00146234ca9800a32a2672c0051fb932de0028e149877001461d435f800a0d7a4ddc005137530660028c188bbf00142ef4523800a148a435c00510d5329e00290fe991b00146734c57800a353243fc00510fd314e00291ba987f00149424905800a241246bc00511ad0e160028384980f00149254bd7800a4882150c00505412f4e002917c95ab001468d4397800a0e5a3efc0050fbd2b4600290bc94cb00147864a4f800a3a7a4dec0051d99236e0028f329197001465346e1800a1b8245dc005180d219e0028fae86bb00147b440b7800a02da011c00500450c860028f34843701643d088df1f6204b486c821a84e705c44de827322f62b1a139d0c308ce09cc7458df106ba1d3428e8f8e84e709cc2e785cb10ce0c843d2c5dd18f2080c30e8615213a3e0c465866e897f3f5c3f0442b91b619c21aec0590f562b5c8a38a12864329944da427380b21dd43d087af1f621d3c190421b80b21f04365814d010a1d4c45c82731a0a20f428e838708ca1eac21d8a0b0852108421282c483c3147c5e9417186ba146410d81e102e22adc25f842b0b9e459c4d9442b93622ae20b8c171085517a62c78cae885717a425f41e183c22adc25f835d00b207d455d85cb0f423ec446a41e183c205c625f842b02e22b1456185f78b1e45e20b8c17108ce01642e58ad5052603dc82d417180b212e40b8442b83ea0d720f0cac1159e12fc318842b15a214fc0f0442b843610ac567863106ba12fc2ee919109fe170c29c81e088572b0425f842b15a22b3c29f863103c3119c02c8d6105260782215c35d0972119c2fb851d0a621dbc3a68d61090907d600285dd20aa10a4215826b18a607d2135c5dd08522dec73a80ab0c2a09ac618442b800a02d405180b3085517de2ee90e10cde185c30a863b0a1e387c025447f8b9e01643d0901f04e61df40d3847e878303c41e04557917626d20b8c0f702e112fe5258a4d0b1e292c25f835d149a14ec31186370aae172c52785dd17ad155e02c87a70efe46d225fca5122f629121aec05904361e941ae85f7097e2ad455b8a071572155c61f44bf8bee086c3d2835d097e17a22fbcc8d14890d760028bbb21ae0b6419587ff1ce647dc2f285eb06ba0d8c91d8b46897f12fc5058ac9034a03dc29d858f18ae32bc2e78acb0d1226da25fc46900b217dc3dd80f71c22257425f8ac2991b086c3d28059149629242348a4d0f76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35c1b784ad21be000a70ac19d0d2d384607b80f1128d382e0e3800b00d938163788dd3a312231c86c40038fee000a6e8c34704ea0734120811b1bb137262758f5e9ac3168c5f74d53833a3cfa4e9c63d05c6054c4e9862f0c7e1ebc37891890f721c8431e81771c0e380c1a384eb081a07645e449d382a618bc31f87af0de2274c86f894c93a7054c317863f0f5e1dec4e948c7833a03bc34b44b1876e12c2199c333118d12fe19484be906f20dc853485b8c56216a258c4c309610afe22c82be98e7168c6394491892235821dec311077923062d288c086ef0ddc7b24d418a32354a569c54315a534ae17e8d40994f11cc6954c9986023262415c65510551ef616c87bc975b19645d6449584a612525edc27517b50ba61748ca698a7196485c4a53a2d2314a507c5cb141d135e078892a897b294c25e84d71271294e49b84cb14a5361e4538f009a8704846c349bd86720cdc4de4a89a0fe2a22507cf97209a18b431784dd124d1e3626784c31429054e0a98a0f0b12146c1cf914b08820dec3c64c73874a15ba2ecce051c0231cc6fd8dfd0bb2350a1cac0f900460e54002416b82da05ac3394d8b8c5e18ac51841398272362c288861f1199362e09c851299870054288467f998619fc6c541538b12283c0a98dc7a3a62fbc1d084d30bea414c6bbc543178d32c628c8cb0964b18ac5924af18a360e7c8a5844106f62bc2651c4cf143528ce51989950b962662519c5cd0b9e28ca615d213138a17345764c238f5e1bc48d04b258c5a18bc5124a0f8b3a2c948718a0e973303dc2824ab988d203ea507c1ad0b26283a086c1690219017602e8b9918460f946154a818b9a328a3afc16910cd06b60d68a8115721d7a6b5c0b11fd52ae61d285891fde15bc1ce880923dd1d7e0d6863b1502189431e800f0b1235ac3af927b03560e746038023064218842f985651aee036c6c18ab88ebf35ac54081ad0c76162436f91e90ebe2ae654081ad0b120e7431e84eb22a62ae45d2c2e517492ae67f785e30c760cac3ff8f7f157137161d4856e8ebf145c52585650ebd35ae0d68a81075235aa6bcc809192e19ba569c39b0ad1234e047843c84a318ec80387fe835b2a0446983a115a62a040d6825091a72a046bc8ad284a3003c54088d3033a18ec312863d0b1235e42b280491fea0e6c60386211b8a0c5c2fa82750d7e138c3cf825124d5371666d863b0b12351c33989011b8a11ec00e85f32481371600785890a5624142fa80cb1a6535e666d85890ad2150c8e98d78835b336c31d855906561ffc00785891b8a01241cd9299180e06b436f90069b8b16242b485431af12b4e540858917de2b4a6bfc16d05ad2b4e31e84e3150235fc2c488d3239615ac5698dc501b62c9417291949b8b18f454085890a8a17cc30e861b0c4a35da6bfc589001e15ac2a285f30c3a18ec2ac832b0ffe0b5c8038115149935de31d90cb1aed35e62c485f520a62f1a19dc33b0bca351a6b9c3a90ad135ae2c4856e9ac30384922439780420e5a1c0c6150c3a186c3128c4d01b60464058816b07010e5e00f800d072d0d261a486649a7b1504269475f8b120e74312800f0ad2186c30a875e91a7472c2ce84bd11a532a6825820a872f003c2c48397191a15a2634cc5902c90e062a281c50701316640485ec98af44dc0208bff86f610ea55cc00f0b122ae42b48049180e06b416b4ab98c3a2ae255fc61d157d2fee5ba92730add2c962c9859d12b92b561d48dc511b106b60c490d5246206b255cc54515720b5a569c00f0b122b3e2b7839b15a92afe8f4856a9577162494c4ab9a1aa41c42f7484b84c6212a27bc4f7099e2b6a542c4cf15b92a0655c8599150a164c55385890bea09d483d862d15012ae62cc84dd15052ade8098f6d04812a162c492991fde178c0a988370b322a14541422b8cb208aa542c7ff0c4e003c2c4839f0bea146c2208c5710ce398c7fd86a902da35ba541c5931301054e2cc859302a52a062c98afe82a72bfc4c0815315d520fe5ff883e906f16642ce8836815702ac2e34a4d90ce17d220bc313082d292e31384710c4128ee0078589141b232c2fa49ed867602da4adc331066602da3c6d0c90825077614d8ee70f1a0772450c01120111d7e65484a08bc310648a545598ffe118473944f7899612f44b343ab9c1a0b5a128cef7068508ae32a8a7283e3119c07b8d73090905c628d8f7c818b031431381710c6e13dc1288bbb05b20cac3ff8e7321ae311c8fb81f10bca17ac1b190dd02c63d8c37084711aa62f1c1d58c070d3608aa128c0c502e213dc128830f116e18dc5b88521865230c47e0815b1ec605a429a8cb484a303140b884f70c6e189c18e875f035e14842388c6b0f2e219c6a580af04a2369c6014251818a05c427b852111421d7c31b831d18d61e5c43384710a2e06bc2fa85890c960942290c95b02e222842ac85e1141a3c7c2c489ed0a412836062817109ee1d7c6a581af06aa0d241ab8fc724161a0c04f806f16f127b665781291589256e0b884f7018a0c7431b895998620cbc2ee86270a364464419886a8ebf05c406284f70626352a2f0ca0b1246178407881331ad513de0b88637018a13dc913875f066a1eac61888c705360cd431b8627241611c452c8fad02320b5c42582d0918f0a6c0b6816903ba0b5a456d14305ad1d7e3af81710c6e) (ReplayFast.packedGroup 6 0x3fae233929c966f03f432a904f166d3fa62ee8d469bab186c6ea4ec5a4863b127f3d23f21260b321afc32b0c760d7a2fdc0f70bf63fe431f4fe381ee48344224fdd819e09227ebc30f06520a62768d1a11fc638fa72ec53f2035305672e8c1503b23b427ead16f1089263e422898e915b22b47564fcba02647627d7c26120f13eae2c48ca502a53dd693a8f749f1f168c2b741158c7604527bfc05d082603127b7cebf0db53da68eb8fec9ecb09e44ee4029881200a279bc8cb202d3cd611d808f10d512ce25986dc9e673e043374f25a43645d24f6c33d13d900a63318028822b0cf408a82d6984343247c8824485670acc6104ef79a462fcc0e68c048d0f1a1c6054a5d8f3204fa36dc18f0db512e652e84b914cd20ae0f6900321ea20aa6decef7163123ce4e289c3138e23cc6de4f199e323e5a78ecfff14213c66651904c9e2f10643e54f1581de308a789d15915dd27f626e84c3127127ae4fe885113d5313e6278a290c6228da627c6330c6a2c1a611cc4f18453c4658484b915e93c3625c8a1e9e13071c08d819500953bfe6cf8013096e0d42299ceb10a65371e2d18dc68fb310a43ec4efd80ce0d8277bc58f16353bd62c4906902a53bb632b86591275364e1018d92826f14ac09b92389dd337c457e496584ea259276fcae115e60edc55e4e9f8bba3a7c6184ed9960637c45774a0394062c62666c63b05a2424c339487190e23332766c55d1dc614ec58d4a2d83963a1c5164ebd8cb2195453c4eb79e8606dc3384ea78fea19ca752c14102ce05a43394ea392860c644984e9f9dba19ba357c441007e024c21b80a30d5d31de75f8c769b0f139c6c34e8b8106026c4294e278816126a70dc62d0c562bfa2c1c53b0b0537ee2598436994718ac3178ca29b7b14ec3d14b0d961a350c1924d9386163304192457b873e15ea6a1c0b10416330618281670615312605a81ca98733c2c2f645159e5e33040108514940729d40f689e287ab2f241ea8dfa93af312450145158a8e30e21e9c3d313ae145478b83d71e250f4e84b83d31e2a0f64788451587c60f4478e42c58a2a364c16243d587aa37f2660c3c51b523cbc05a80aa987b33045e44c39a4a2170a61bc6570cb229ba2e4c4270b91191e32383e49853409c3cf4c25819210ea5fbc5670b5119fe5fb8dbc8c8f191c1d843f59a6a350c61e43ef8cfe208a1f4ce2707b6386a1f2cc2907ca0fd41f483ef18492e265c481cd171530a61f28c2907d60f8c61c4c2998520fc478b4c27803e0ec21f6cc091dbe0f6c76c43e5984e0fb41f283e718790fb661b83ed1e4938be22f866e97fb15142b6467f8dca073c33f42b397660acc5fe4cdf99be38ba72dc11b0d06017a716ce2d17d9142672d85089d1326e411383209cb7454c6954e518a3610fa721ce97024a356a5f8cbf307a22fc271bce370aea15dc77a4e379d2215cc74e4bf79c6e2fdc1f58ea29c6f0fc41f18bf09c5f3bbc77e8c149c5b3a441ed8e94812f17142e38083012d309e78c8f1507e6309a70fc1c31d0e0d82702ce051c6e2f940e98e509c0b3a248568e389c032f9473b83db1cd935b688681cf07ce39a26b1cd6303a635b26b1ccff0242358a6decdbd17f1374672b83db1cb536f675283e71d6d33066608e009b3b36745fb83d717e536761ef83f11d4d16be2d78bf89abf2fe475483db1d6d304e5928c9c8c8f0dcc3cf45af9d4a0f547544067814202c40ba4025804e0094033405d80ba16ba083c647020e3ba46094d2b89b613044bb4cdf99be304c1eb8c0e99bf0f7c8984c0d96ce3c2c8c84107820e0f3c6064cc187ce37ea659c0ef10e51b4e77a8e9d0aee3c22169d25d05a5079636981e498471a5c11383a90a363af42208041000a417404980a3085a3e8a544c62b0c5a2a62439cd9f10e6360a45ec62d117928b61388670941f40f44f84a03899e2862302c0f71391121e302848693a71a5c1d4905d03560012442c619110a34ac3384951991e045c124492d8a62357c0a344cb8f161612259c37b08210b8e9158a88833f1954516411f8012047a001c003033e0b8c49784cb144d0b8e0cf82e30006130c4ba419f833e12cc00184c3124d210e1c38de28967137400142df8c5e308c320419f85c618f416f862f0006054c0bb86410f5e1bc40cf8843108a19540a98e071892168c6de419f8a36067a171c62f02a60a4466f419f8c5e19043d786f10caa12dc86c80ef0946454c50783a52445000e0a98003033e24bc4e98a02833f000c0a9862f0c7e1ebc37884b3033e468448d419f800612cc4a881530c5e18fc3d686fb0f5e1bc417189410632067a171c31102a618bc31f87af0de218f41718003096625448c4819d0f721c840bb8dd08967054c317863f09661eba1b7c39b19810ae637882f28007054c32a800306de0ae448589258b9a3e5a15cc15300060dbc32287af0de20ae4495862522d6249428d83a91e6e24b47f482931942247a1b7c15313a60dba3dac0f10f6a0ab21b7c36f0006054c4c680f1034200d21b7c15306de274e32287b90e421edc35d834701e200d43dac1d902550dbe00181531b3a03c4457916113d50ae629e85cb034a32ca0cfc62f23121a140e691c68007274c0a9800281af3dc400a40038c5e18fc3d686fb0f6a1e2c3d786f10caa0a448c490d90062067c70289690a7e06fc8de82b90b0a)) (q (ReplayFast.packedGroup 6 0x255c078852d11be292c0968d1e9ab32c7456285cd198e2b041a0805900062b1c2d084a6975340fc5234b1d8bba331c560805f03ce2b0c8c38ac71752291c1498e3f10b61ebc5048705163a351a5d4ccc71582461c563805f15863edc10389b517523b445044d5185360eae7e583aa9a4716842fa4cc78a9a0312656c1a50de52f7e0d081309207380448183f107ae2f7a63fc00718fd327e066810e97ab0b6c31c82e4804b009403243e987d22f52425c6150c3a212c92d4c2f85420c32602c3150d9e0c325f9cefb0bdd07566028c9f185e07545f94c9f83be074c7554c059db630140eb8e8498e3168c62c856d022e17c262cc6bf0be1303e32585f4935b06940d089ac9813102c9394bf983422712021c049008649e25d9cb13037e28ba5d3cc5908251bae26190b0863f03dc099831f20021baa3ccc663174e28dc509859514520edc18982dd1de616a43318799047236142b38ecb1d22244c0e98c0e8f3344ec5098a2906260b743318a370b2a0edc3cc8ba79e5e3fd421b47999cae3bcc3cc8d991d211e660e781cd181e3b2c08b891288e70c4431283bd0a823edc101913d08e6294c1508d690f323cec8d64ba3923a07b44a1472b82da0392355c0c7087511461e78f7680031aac39584af08a2000404a4ba1a3ae063a5cfcba7173e2e840e68ef709522e8a5d0cbdf09522e825cfcd2303b2074c8954b8782c2058c8814125824e448c0928cac8fe749a43f98b87198e2e7a5c3c7f3170d093e1278d78974f327c2548d511ab22e9a403cdf318e237b44038dee87eb03641fa8bb30246049c5d381d517452ece6b18bf903aa30221fac3f50246049c5d94fdd8236383c1214c278012309a19fc0a1013e0cfc9054db3a1923f740374daf84ca3f1a64fcef71c95326e13786831f8d208e4118c7b07b6333a1bec37d078d2ef65de8db307b636ba5c0cc9b17020f6c64f4fb596ce3c2c33742c985363834164429f853e3ed2713c63b06563f9c3ff440d881a389a6f0cde112392dce30b8b7286ef123c1bb8410880f101c24e4d9790e2333c1e78c7b98f6365a819d25d21aa3f1a7fbc663047e10fa7c6d27b004606ac5674c8d8c3642841904c578a32459a22dc45b0cdd12ee56b84bb15e52dde5bb8c9c80ab168c31283a11ac2134c56986df0c361854646805518ad07c60d081f08c17195c30548398c4a18ec2ee8c310bfa19bc69d833d066a20e422c85070a591fee28c84290ff52ea631d8c310bfa0cd47c649af8c4a15044d747658a8239d20dacba91fea15a204cc1b50eca02627f8c1c523ae1a6a7edc39b075a301a7d9c3111e4d24b625b892c9f5319847a28fec9ecf3ecc0a64f3781ee2bd2773cfdb1f4d3a2607b89ca81a7023c0694dd786260d7a0fcc1f91fee3db416880b102312d0e0e98cdc86fb2d0c1be4d93803a0a746664d7181ca3eb408c47bd85360c9c3de870e99832d0c6534ca38ab214b43ff4be38cb219544a04b738c36187c5f149eb834e3a224dec6e1048926be2148d70935304cc6eb84aa91e718ec479499d8622364a4ccc29b066a32424c9c51b086d26460468440931b0a7400e863b1fda09424acc4230155077631d833503b9244e64784408437136410d481788320e1c40b48f3866a3b9a451c3271dcd1c063808f670dd91e3623886478a524a2a2fcc4ed0c8d177e0108ff08b33177c7d445338d5212ca229c3130f1905c62cc817083d70c441018b730122023c239807d0542294c66089bd0bbe108c2e3417182e2000c0f5905508a60c4410188a3213a0ce42118f3688a714cc0b88003164a114a299c171000607d459286410f5e1d8437882f313d627fa229c6410f721c841a38275202d07ae0b8800303ea114c2fc853311e607ac32045338bba452c2bd85f10846032c804853291e7153406284d90f721c843db877302e2000c0fa8b4d131a26ac4d789a9052214ec3ae445391e617e43d786f112260bcc4c841f5a0aa17740fa8e750c3618542298c3091a718f42d441718b3205c20f5c62d0c5e07ac4c941fd9a2207f465c417182e2162e2e588e682e3234c31381710b15234e47988d30f5d23ce3228ca30c81234e2c586890de20bcc833478d8a3210a47e886110c1e143436b8e7502d2234c2ef458b8b161e342fc903313311e3654d863d0a9a07d44ac85dd0c2e18542e28cf10412002c00e915f088507ae0d385cf03d5162e2c58fd70f19162e2c5878d8bf245ec4e4458b8a9a162c31781f50bf2244c2fd863f133a23cc3d7458b83ea413432b878d0bf626442c58a1aa0cf0c4c8bd90111439416e18b86a585c222621dec4290d4a0ef430d8452932317ec4c8504da2f6285a824c01f027d3a263998c0a98c31474630455589862d3205ecc91237202f220fc0f7055a155420f4cd3866a3fa2442c0f120910c0e86283028b930ea47444547832e221208ac29f02290afe30d82be88e7151c2e4439988e60e62460c8c119a5326617d8c98a09700fc875475d8cae1d72128c32b04a10fde1fb870e92b341544ac484b90960b5a4ebc9d71f2d40ce0d28f3e9147080c451879483fb0ca40fe853519ae1b84813c5e318c9407e8368c8289bb130c26e8974832b06542e24cc5a2363312288c07f0106144280dcf811a990eae14d83ab060d400e7c089049ff709e46654ff98c760c4419a90ab1bb93fbe32c865514b5) (ReplayFast.packedGroup 6 0x2846ec8a651d06279c5f6841b1d2e1a9c74a80bb10f61a343498211043a085439187491c6239fc3e68c011d3a16ac2df81d11d2506c604d80a304a602846ec8a651d06279c5f686a70db221ec108821d042a38c473f80490362159c69b47439c86049c4c446d993ce2fb420d8e971c86049c67a809f0db1106e4f386c1190e106c74882530146028404d8bed1bb229946018dd91d2a111c35380b90ff2026c05180a114ca3a0c3d48211042a39fc0bb8b851df11b060648dd88837106c74180d11bb11a563ea8e928837094c20d827516ce100c3b5441b88022d9a129ce9501463a642978dd91d2e03340688bed1d06094c74886c11a6d094e74c841b1d26027c05080a31d2a37643708c87019a2fb40688e8308921a54108821d042a38c473f889518023a742d582530f862d243a34695813e02840518e951bb21b8464380cd17da112435380b90ff21ea220dce951bb20344741809f0142028c3708c87019a2fb422486a706da1d0c3d486990d2a1cbc39180ad0a3e106a3a1ce950d4e02e40508211043a08547188e7f180216ac3a146a79d2a028c1e686a71d2e0f8c1eb8e8f203a3a42353ca37014629dc3538e8e94ef3a541f389e717d928de71689e7819a37624c4c6d919e9259631b91911dba19c2483c2751e711c967f986df08f516d631d9007220505ee5c3817a8a7b03dc07889548a7333bc5ce81cf1a01066e0cd8ce689132b842448a6688a710b421b426980062ac451c831914f106de29c845304d229dc0db8203840617f20dbc4bb1bb606dc55784530a722bcc1348a77062214f40ce81ab055a1bdc37886cb0e3205340a38347068a02140968275062e09147618ead17a6404c16e861d22aa405467a84d31c92074c5c7453d8976376c0db8aaf08a614e4579826914ee0c446b08ad7099a14f43aa8777107a12142988b1308ca147428c8e448a7b1c84366834712ca053229ccb1709762bcc22981b7155e09a453b8ddb0a722c6c4cc8a37108a414437b82750d96410c042814c8a7312ec6ed81b7155e2bcc229826914ee19542e58ed519c637dc18b8a37025a3b0a25dc45304d2458453b4453836e2abc4f38279068e279c0d087190de2114c15643a785ca2dca134c1b7155e09a451b83190e060d1409681330e321c7c58986f10ee640fc0778eff1bb509a61348b1b074e172c58b8dc70b6a2b5a1d3c2930cb2114c7e942699fd20c5c31d81b7155e1774337851d068a015c38c871f02661bc43b98b13207e14c407783a71bb506de25d8a77065209a40db86a489f714646c644bb84d20c4c25d901115e512ee07b82c7160d09a64f38269153629dc25d80850af613ec58b8539163620dc4f5453984d213ec25d80850af61c9227dc4bb010a09a428d8ec0897706dc51b8989090f03c47b390de88a703c44c443278ea6121a141d1b30e0d09a658381b7146e2bcc7408988836f0c9c53b8269062606dc58990111b422bca0dbc269036e241c229426984d22c5c4f392330b9e0c9c6298a7684d306dc1938a77160e09a41c383a107522bcc25d848884d311547d0819d162640f4099846b0dde08cc7df81e71e2e13ea0dbc1b713ce09a458d832714ee2b0c56b82df0a7214f42698b16836f06dc189832714ee0a1c6888245033a2624042903d01e23d9a134cb1b0ba609a463289e684d30c9c53b85cd0342314a0dbcb1b064e29dc0f38269062e06dc61a87070e1231947d8878f0ba640fc90080ef1bb6308c58b42698c7609a41418e1295870c9c53b85b59d5e2622134c32704d216d243ec269067616d62a385590ffe284475b82d702da062c29a86e119710c9e31d887d064e404c2da4ac1898a3b9a53ec0f52211291e43b81711bc9282661483e484e309c47b649b581ee2ad239dc0f7143d0fce5cf8e0487d3002c39d43d987b20fa21f0c3e107e62f3c1eb8bd087e70f6c1ef8e2487c3385c5e583f11c310f661f983e107b22f3a1f9ce1707e62f2a4abcd9d1abd228e024843a8b6b16d445148df834a1d32452c4eb253e139a3a6c1a113c5070e0e190770395044e14881bf02264682268c0f509a238d4378874d1ab1107e3a686f1083e1dd20f6c8df14fa331c56081ed141231f456381ad158618ac3ff851d22a63e7a2dac30f1aa10b7e2e685b483db07b456388a5136a3b4456141ed998e2b0445289b505be291c1578ac3230e16842e985dd0bca1a0c8a78ac5037e14fc0f68bdf17f631d40ef8be8914b237c53e868911be29f44ab8ac705be291c1578ac302a61a943198317203d1b561438d2285bf331c56086d50b12168456388a505be26d2452ccc715821b542d08ac70b12237c53e8d5303f91b5646f8a7d2532331c56088df14fa0ca456188a5136a06fc8d086f50daa17d413a828b24b2164c563918722063514482816919692ace078814692af237c53e8cc715820a1c63e85a11a7e255c5fd80f101b2459c28d80fc91bf0d046638ac1114a2c7446f89b51ad22acc5d48ac70b420e747c692070e73168493d91870bc60cec5fd8177038a1ce408a88ca9753331c5608ac31c7e1ebc378901118460c440778ba89bdb18dc2d092289ad3331c560847d22f62b1c6b1c5a12411356615486092135237e58e8ac511be291c525c27917bd237e6ac8b1d158a173402c88df1566068481548df963a18ec3d58333066a351c230829b00b2))) (q (q (ReplayFast.packedGroup 6 0x4435485190c46020442980cb019202342fa8127040e056401141279a4e2de2008c5190622053c09381390cca00440ae82490482023c6a685f082bb049c28c83110cca36340a7815d046a34ca0aec0110c260c448768245211a023c45d85f082b30e4c2d4415185961a6a093c14f06221464285842102a21994188861300222334756830b149e023c0934151829e1094210850b01060c4400e800905460ba4466830b149e232c04782490a323634704414f8a3214441de80150a320c448c1850c8287229c68c41278622091412484410402148a090c19d0d0d04467598ea6821707d4517410991ee191418b8e550f6d03ae01f916481c708f435040dd837e009a06ac5f51f2236048f7837f174d030e937900915a102fe8a08f10815b4a6c60d40958236383c120406985b218e44244065850e0c4c19585590ffe18ec19d8bbb0a6a058c43e89bc80c3388c3fa91e10a1d014e1f88e4e809f068448b40379012446c8f6403191be069427b402f99c234240ec8b8e805b06dc4b483671a3100ae08486d2804f00b40178bed004a0f340158cf5004e3a5406180650d261d240008694804b3a540008e93004a3a3c1b5802f17da00b406183e7198e2e4a012cff5004900be0128151005e3a5c74a802500023a4c0158cf51d1e00cc1f184811b6a13bc030402f804a06c406e40259bb200940af81b102e900967488dd90362356c01284af1e9e3a62012c0251ab600047498e91009e02b401786ad0e7a2edc27780311d3213c46d18dd902ba0f34034813e80633a440008e9306da11346ad804f078600bc356873d083a14fc5db84ef0d661c4c0128dd90362058c0188d4d1cfe02fc3368e8d006e368c09f8ec90012007c1878a52806f0d042e98dd900023a4c0158cf516c613cc80781450c660ac4643869f006e2aec69c40319d220004749836d089a356c02783c3005e1ab439e841d0a7e2edc3598713015a0f34012802b19ea0354029807b03622d8c74e84390bae15f42d690d11c6200c433d8185012a433c6d140bf9bb2058c0d88178812b014c0008e9300f600ac67a80d506da00c433d817f1bb2058c226873d083a16ac5db84ef079a06c404a8e8d02ae05e41a0832305ce161c0a140958602497a017c0011d263a446ad804f015a0f341b6844d004a00ac67a80d500a6376403d802d0362499c04a81111dc2053c74c8da31d1a43447188031005e107439f867d030639fc3ef83010a520502017c1b100fe22ec0008b610b5600ba027c02b19ea03540008e9306da113401681b116c21cb4398873d0d62107404a81111dc216ac74c8da31d1a01fc45d802f887203ac180866b1e3900965f68e2d005633d401380011d263a44226802d1d2a030c42c40019bb23a54000837b1d21000601680011d1e00945f68ed30d261d24061800108a23a3a012c6a7005633d420d812101c6356c2228e9902b200ac67a80d5009e01d40008e8f005a06c474a80bf004a112474884571e5e346c1e684030802092c7fe802e804b0f3c2238095095e1ad439a8dac800304840158cf5005a10c4643810b1d223a5405f81451bb2368c1dc8bed1c5a009434680e31ab600040b040e381c6422a090c12702423a62093c127190e074421981b116c237640b187c883a3049c64384311d1e06c474a8093005633d474b848100660f8c016803700822fb47188ed30d1e1c9c0d28390824f049c6ec4161888a3a620a8c1b111e9049e74b802b19ea3a540a28da3088a14bc74c41219d2e14bc74a410b87f63cba06ec40300dd00be5f6802d005d02ee23080b6805f02ec0178c86805703f406e8e9102420dcc74a802b1d2e042c29782d51d31048674a802b1d2e03747488dc100c103760158e971d2a0f5c08580dd03d9042e015839f1b823a5c74a810b00c23a42085c39f00563a5c74a83b3082214bc6ec8e9901ff058c47040f986f6452a06ec4a509523a6484c8d5a80c314bc6ec8f951d3100ae74a847d0362125c747802b0a4a2fb2015c061005a00ac769868f0e4e439c1c68e9106d6094a030c1b1079e0f9c748831b17d900b60168e94807303f407c80e1093500b601690c91bb206c40ba815f1ab605840bb802d17da048467a8899206d00be3b590530fa100b601c802f1ab600b47478bed1c86048440d8cf4807300b474781b10b2100be6ec908919ea321c706841a805b06c401683cd07ce01bc5f6402d990e0e1c01c802d005e376422580bf01ba08443fc806081bb37648d1835916c22fb485b8d0d02be368c721814519ea0e0c332402f810610ea016c03917da321c741802d0e5200e45f68e83190e00bc016c6990e7e1d143d4802d1a9e084410a8e311d3a39fc0c5889504da082c74985ab03a100be7418bed005e01d46ec872f1a6e077c601812719ea011406e80ff1d2242240268d5b1c86100408584951e163a72085c10b03d903fe67a80ff21cd037667a804d003e036c06e8d5b1c86368c0a884951d3a31b47488369088e0efc873825f071e18c42c18c5b0f0d049e6ec812702423a5c6ad86c11d221004845801f078d1b061b4838f0a9a38248454039990e1b0401c8cf51bb205144888da28897112c2248e9d11ae3a62360c1b11eb51a9e8648c8684bb3ffc12e441b828a368a129c37b1d2506c60d886c1190d06c64f38bed08363a5c04f874303623a3c04d80a304a6) (ReplayFast.packedGroup 6 0xa8686f8a2e84bf476c7d3813313ed097629f85e10b65049e093899a84a7437c0fc424b814a328c18e42298f560ccc801867084030c4c835835f0c760cac6a8806483f313840f9897703f20804125822912fe147c23585e11e9108a63138228849713840f9819d18e606944c242298a2e32846298942840307e427081f312ee08044c28de10452262c1cf914b032610644bf8f2d0ec61df425d889f15e108a62d584e103e608046f08985123a07e42bd914b1982021420c80d7174608a2100c5a315e107e60f984e103f208044c241f989c207cc4bb84b70b96262c1cf914b032610644bf846b0a3e13d20f9c1f3035a07740b88a8283e7080425b86450f5e07cc0fc824b153624f2125c9710ec21bc44288979175e495c48b41f983e612dc0fc894d042b19143db87730a62318447b41f983e612dc0fc80030c8a077c3db87b9129a1dcc3908b4c83f307cc0fc820112e107e60f984e1096e07e4100c5a318e60e9406a41f98c5a18fc3d7892b15361d84378893d10a225e465990d883e705c427084b703e6452c66080d717c607e443980ef115e25042e58f9683f33dc4216863b0d45035e00080d683e72eec313851b0af6334c3329017047a0c520efc541253d07761d28ef483a3117471741b1896e06620d1c49b0072186c631419995aa3d7c1d485630946318c01c40e794b20cd414d81bd01ce16d20cbc5e3120a14ac43f41938fa611c46c180eb0fcd061617281dc83072eec0b841759dae3acc1b041618f56000c88083290bd619d20afcad9076e2c220aec6170c3e11d40fc41598a7a25a41db8d8e82a317ec4aa4145a4e215aa09dc29b115902be6988f70814f286c8d089c6810328548d089c080bf294456c89bf007b14fc16f403197022ef40a28d1280572fcc02f402587520e7c2d440119c6e3a6a000c0110a3200940d78d8d0606000400a8cc30a1a0bdc5e040018a32009400881af1b1a000436e8567216a17d2000c519004a00440d78d8d0c4a213c1818ff31916240401585630b42000414d8b2c8003000c6c282dd036e02040df8000805700ac3e78c048057062c654402580620c0c28c80310c4a213c008803d005604ec001807f159e16840db82dd1ac202040df8d99004902060018a051472266c13c819f16f900ae28c80310c4a213c01e80031ac2330c04082dd036e00ac053861b0c2a150c0a880af05aa057401340a78a3218944278003198602040db82dd1ac215ac2b6839b075a0b540ac815d004a046c0e4826f014e30ba0aec1cf1cc1056634185eb21f2009a015c031007a1464312884f0006330c04081b705ba3584008802b217e0dbc4dd82d51b3205642b683ad193e317415080ad1a662404333862082b305442b08913015902062418151230d00ae28c8cc300621894427803d05ba02045e4803118aa1464312884f007a0b74015856b0ada0eb4638866d0bca199c85f8d33185e0a84480825c8057358428c91210c4a213c00181b70c3618540a880af004e00ac2b0844082a319b468f408180221aa45e4403d8a3200c4312884f1ac200f404083a911e6047e8d482e4810300c41b78519217e363400886dd0ada2ff421080151916185419980810142082c0f9408192b602dc68f90a9119100f60188011202600f40f987ab0a3218947a280810142214a040c63b0d3500f680986251a6200546458901023d00c60188b7b02b2109400a8c8b1202020401e8d99023f23241988150807b14640188b7b02b200542128c8b010219944278011007a05d400188df0c6e0dec08f8ec70006237c31b82db1092139208fcc85018a05dc6d382db222900f60188b7b02b2109400a8c8b03e6047c28c803116f6056400a842519160204427801102ba11040b0866d185e011c01e815f13761b920afc5eb02bd058628c811f088200c45bd8159002a10946458081109e32c4210801102ba17c42f6811702c203447ac8dcb05ba3f643258903018905fe8e7830c82c302dc75891bf244d047e658803116f6056400a8425191600440ba816102fe17c4065811f012505fe3369261061905d60ac803116f600542128c8b03e50586008803116f61aa40ac8cb10a3200542128c8b0102213c0ae816101963ac4350835d061a1624147817305b6305c6b7892f19f624aa0b0c01100622dec35481590a3200542128c8b0102213c0afc2db1805057628c8e8a809f069402741598062004428c8853014205646cc81c50326377419a863b0b723ea418641598022146421e88530192032c3548b78829f07340ec8b208273074c5a74127834628d2040c6610c260c2a018c031061e0bd417c8661024e10a40a78015120204e40088d27010205640ae90cd16fe3ffa0aec4291202349c0ac85f10b7a2dfc31041598a3215ec2d38407081a426417286a1059a48bc00188de8103049c21480150a5600c41878661024e10a40a78015120200442128421229a0204105800b003a3ffc3338101016e14642f88a65019611041d88fd90c760b744054031824e10a428c814f027216240088f79202219945f08cb51e4e0b740188b56829f142c00a41398022049c2148ca90332065c00a89010bda19b433383070cc21882093cd330a32004442981270a32199417d86d708f2004435484770102032c064808d004606445bc403191be26b40188108824f34cc30886d70276)) (q (ReplayFast.packedGroup 6 0x40f437a86ef0efe3efc08e808710a225e2043c7bb010e246208ec92b010e242a050c9051f8d00e67368e69079e39da00fc03923ce00e400f8367035d007e01c801f0b4e3ce40678454803f3f7c7ab8039003e0284091835b0256321408e412b9c4641141f740a18d063f6200fc0391fbe479c00f811b038e36140e48e0f001602848028092803f007c82981239e7200e200fd0c90072007c08e86ed007e1c0208ecf571fbe03f408e892712e625c44b181bf034a03dc66e411d8fe60d6c091401fa1923f7c3119095023a002400f809f0166024c1e5831302ea3ae420840399fbe07b401c837d124e06fc64d812b0e6e3fd433f412b9fbe0df44938039037e0e9464d81ed03620fac413812a83630df47ef8927074a436437a877f007206fc1c3855b12e2326c93981ed07ba06c45c583df19f106c607e849903610f7667f83a901f90e9601c8fdf06fa249c0df81ed01de03dc4b183a507ba0f1c7fa8dbe87bb3f7c0f68c9b12ad0e969398c8f00de1cdc24f809f019a20ec6cb437d81e207b40318f571fbe0df41d283e9038e136c6d88bd10d6e0d6c378911d1c090e9603184db17350df60f6855124e6323c037882716ea1cdc05080cd0392108409581cd09b633aa095ccfd19fe0f8c67b40399eae3f7c51281ed12e6018c09590df0dea1dfc07886230a360df422d83dd090200e40228f5f22ce0e9433289a51785120628d897301e20e1c1d48aff0b36157c8b389d087bb146c43c8b9b172a0e1c1d483dd22ce2bfc04389d088b749cc41384a2825725cc86f86f70d7603c40f68add09aa04aa091c1231c090e960d283a487cb1e7c7fa83e488af43247c3824888ab3d6c0068c6888a3092401d88b287d716bc5f883eb07be3a821e4c3c707920084624444d81e240ba225c0f52145112646d8ce488730c4c0bb442589b203121d2c1a1139d08a611484252446454c1d284b71ebe03562d180d48453137431e81710872054c31d84491e4a27ac4fe8335026a08a2224c4451b9a27f2222c63b06223c9c19a8ddd0f5605a480d8670887312dc31e84251b861422212c63d114d01560dd8054824b241405b90af0ce1048e2148125084a048c8634429971a2e240ec8b42884b049488f426784ce36ba210c8071be9107631b86e8883717ac7e3826512c910361c48a7c88072b4c2ef44018c9a2f5432941a38752068c61143bf880205dc0f0840312820efc2069179127910368c385a11b8e178c5698bfb015a0f141ec440183c224fc20189410a7e0efc8bc893d230e371c2e984008807078431b81f52046177461880ad23220c5c0b7851d08061a2419689590a59100e49983450e3e1dcc29884c112710efe1df893d03c2100c16680ac8807165449f43bf8b1e24fa169c1ad0c8107864a184031272078449e840b12863d7c0ce83bf188107864a18403081624e462087af0806078449d8d9f01de0b4a205c1f909d5100e49c862d126e12f43ce440198fa247c49f80ad0daa165463a890c85e714ec17981a50b1e43a21fdccc10752035c4c943f18072128a1f3c54d034a06bc737432781ee0b7e0d282ad16da0c9c37b40ad87e20f9c4b081ad05be257c0628541015a35ec8618150815b2dd41fd83e705ca25840d68945018a0b7c4af85dd0bfa351c69d901312ba0c5c7978027015a18ac0e9868487f70fc416f8bbb12bd0fc61f380c505be257c49182e11cb603744ae43e785be257c06285a11a890f0e2c7860685bf031416f85d3230e0f0a16fc0c507861fb416f890f0daa168478f82db0e720be216fc3c30c6e1fb44ae853f230e178c2d085ab04220f9c4a282df126a17d47e0875f19690f9e2e683c30b42016425343c38b5625840a9895d0c5619043d783c305ca05dc28486fe878745ec0cf89551152243a1dfc7af0de20ab407783a910f207cc27543bd8b420ee62a08d7287670b348d4439b9e1e43621cbc62d0dd50e4e6c28fdc86ff18541bf4391872e177a135c00104d50b362d282cc85d3089c174438f8a321e321c6c5190c8d0e2e5928c4e837306e46b6410d821a3b221c1c07d1e690e06205895086ff183c6ea437382a636f210fc0f708d204cc40087db1125087610e821f16010db631e85a925310dae38d8740805700ac65243698b464a621b3c2871e710d7e16c8dd6859b0b345f743318c2a134a08accb7022a2832191c5f11a8e0cf4465431b8b4a481a186cdd117b90c1e2ee85fd1b1a34ec21790171df611520fbc33505363f140fb8f26860703740db43018b12474c51d42fb8c4a3df217ccad31f190bde31c8c1085eb0b941c042e98a36274a169c1a520c507960d2827918860792166c5a107420352165c99b1fc6272a158c2e505a50a860d28b0e84bb240422d4253852627da0a3c4e103f212dc129825d15fa04a40788a2f0c7608041c58aa5028e38d409690611f6629ba12ec4e103f2094c25b86570f423ec43e086cb0eea1dbc0788bad028e437c12e812d06223c9c3f08a2884bb1f84533425384ba094c12fc3152021094e27081f904ba094c57e89dd154a03c4094838b145e053466991171551094e27084b70cae1e8445c8fb10a3a147c3d5825284bb2a6c27081f9096e30dc3ba87bf0f421d643b78fbf0f0a3ec425d825d05422eec12f42a196121f8458a425d9f6213840fc825d0ba639cc12fc2a104be1384129c2531451) (q (ReplayFast.packedGroup 6 0x65672681b6817b0b8406e9013032a071a03ac0bd131601d44c285cb03c225fc32b8225034603bc0a585090c1625da0d1c1a51a2d01d605e834105de0d040bb851b03460ea461181f9104e02b493e80748507163c6d540bd817a177414183bf052607844bf81330be209d434582ec85070c5c6a38ea2817b02f44b6851b0c4e07844bf86571942247414189851bc2173c3038d1701de052c41b42838a360d042a083a909a649f4056891302ee01d205ec1e112fe195c23480f7017a26140db853b2072334c49840bd817a11f42a084d3218502f607b81e112fe0e6c41e89310eaa0a6c39086f9055a067405e81a11239078614181e085df0b940c6428385062614177847108162362177c96d1bca0b1c4bb4283844a00041df8659052621cc0778fd30b9607d44c54225868225b445384e702ee03f47d241e1800207820c6c0fd02ee063206acd61074203520a5c1f90dd903ce8728eee80e72e5c3d7807280f73cc4169407984520422039c0731c7e0bba03bcd3101ad01d617283d480e701cc03c87e901e201e403980f311121fa403d8819050601dc03a814b0d8e1b2435c86e7044a36e444788c11b62221a112c07900e603cc444807b10320a0c2e685cf112e0ef444740f380e601e43f4807700ea03cc0a586c70e9e0554446407980f201ec141807517061b1c3658fb10d721c7c3eb80f1090e0d1c40886390f6a36c425b8fbb103901e60d0827900ea01e411286e70e3a41920a4c51f1e5a11ac31883b7098222c203dc3c900ea01ec5c186c3204a3c8c43a8445109a121c3fe407b80e601dc03a807b111a147c235814880f70a0c03b807b17061b0c3658fbf0e3e47c427c42a9866a0aa21e4c8ff00e601dc03a83c90796218c18888b71112230c07b8d8887970a0c1e488ff0c4601cc03b807b17061b1c36686cb1f621ddc38f90d9231221141a3834501de067413a83172206147429884b71b3e21a41888ca10492140427f90571b290f26141863711fe188c03983c90a2e3284437886317061b141df84c51c690f2647f83c910d22e0c07b86c70e9e37c443743c98506188c1888ca1074a21045c180f70d8e1d3c6f88846874b3c9c28087aa850701dc5c186c31f7e0a0c1d288ee85070a0c5c143a59f4e238a154c6391aa101ce03982a9101e01cc15488ef00f62cf447142a980ee0aa41e483a50fe21fdc7d387670e1a3c8c54d87e2874b01ec03b83cb09f2147479680750ffe0e921e5c0770ece1b3455943c9803e12dc07b8d14855323443fe807707920aa443a43c98ffa1ef4094884c874b121c423435f8bd60d8a141c6c3204a3c8c000888080e701dc03a80730506220479187090e161b9c36588c30296233c0778d8306be189c28b8f7d105d0d7e03a8079179a0ea447d4283861e238c03b8075116e233c07b8fc9118501ce31b807700f601cc108828306be0e9407e83c90f7a3f048c2844d0a0213fc65f43c980f220d46c882d91c4e3d0468143a58c4611c428b884f106a39cc16c8e27131a43521afc073050601dc03a80791e461c2438586e70d962f34559880318fa1f72141c075090e0d7c3f182831e450d7e31b807700f60c3c7e09185116e140427f80fd0fe203dc65f407380ee01cc28b9167230a1f5c40a82a991d62aca039c07700ea0aa40a580730d8d0aa607880f70fe101ce3a78fb1003e12dc03990d905521824242884106be20821ccc5191ef90df6197828710d50d9e4028cdf01590d3e52990490611075e847824883ab08b492f8efd041d074606e885e839b2b340568f1b14a106c6419884a831b37946644175838a3db45fe412387da240c0ec81a1024505961eb81ee80bf017c0db412b82e213da08ec879073e49ca081cb330cc902ee0b180ba81b318d4148881e810f3c8475481d7185900de0c6818b14ba3e6200fc01f006e169c7ec828b02ca31a422f800d1eb6105201bcf39003f00dc0818087003e3f7c8ee80d9023a04ac675844d12d214f41db81bf1cda0f2471c412b83421a7468781d9039a2e6c7058cfe823b047476741238d3a2e6a08ed1331ead03667ab8fdf035e1b7c5ba909501b20d6c3f980ad0b420f9206ccff3035e0f1c7ef8d8516ea1b7c84a85a101b100de08180871fbe0c4c8b38037023a0d9c0918403078e3614143817501b3075406c83f502b1048e2d0803722ce315c31180871eae19245d08367023a177c67481b30082048c2ef8ce910ba031208ec31321922dd47c891e708a100de01b90c9197100de18990a518ae040c0438fdf0c4600dc3fa86371f023d3c08e8287003e0d841f981d1187d04767b48e1e806f3d5c01b8db70c92169400f8f571fbe04448818c0d19360d3c1f94037803e3d5c7ef8623023a18dc0888fc1220646441a78c9b0bce00dc1f9411d8c6e3d5c7ef864d0b12440c8c8834f0d0610a443b844d195e413a081c0fd010f021c1f481030b9201147af4103810e0fa400f8fdf208a146c642845b07321ecc095811d22ce14dc0d088650f36040a08ec0870f66321408e88a9009d04ae00f8f571fbe0d6c0338f7b03960f141f9411d815a0fa428d845b023a11d4248904b1206048e797843a823b3d5c28d845b003e3f7c822862313723fd473181c707e5021e54d851b094612747a8858922ce0ea41c3801f1fbe3d5c8f084651b3e321422d901106ae1fcc1df8eed009e) (ReplayFast.packedGroup 6 0x69419887830df2075415680f11295075606981a500ea014c2c6854d035e394c1e68c0d1cde0edc13c89cc80a7075405080d300ea153455089d9034e06bc0f282791ca6014c6dd41d58b3601d2084c5cf034e43a48c440a181a601d41e686370a9a06bc0d2859b0142029404f80b3170e0cbc43f8fc716ce083c1e685eb1cde029e73c855107b62f9a050c0750b36034c0d28ca31936075405080b50bc646348fb8b71021208940eb834b01560cc43c087830ea61be47ce9011014e037450b41d781a6328c0ea80a123ee04240eb832706c907560ea81d70146026c1938bd68663302c5888e4d13b50c9e06981a50a9a06bc00f8075079a3034014830d00e9083e00f8c0f06c5028625f91a50141075e31b80d30a9a06bc00f8ca31936075478f8c471a420c742938c0283ab042490540d38c6e1534107801f050e0c4c83586890be2178c2f2832701a617d443586e10c960a1465c81d7188e0752193cb87065e14d2107c6370662083c19385dd186205bc8c84327879e0cc41078b87013e01d41e68623064e3fd475c85f500e2445432583e0864f0cc4193851b041e02cc6608452864f01d41ef83890b360c9a1efc3f300e90f3e198820f07be2e1c0598075079e0fac1f6887107120fce5738ae50b1a45e21f6c3eb22aa2f1a1f5ce51198210b21e7c331041e0f7c5c3809f00ea0f342a68ff5079e4044613924500e2208a1efc16702d2440a1e7c331041e02cc5a343318a9a01f4041800f20aa43b44768663108610fa107c54d00ea0f3410785e30bda028c4358d6711e211748c683310876043c0828075079a15348088c27248a04fc4114331879a188c6478eb910ba09663258106841f232c1078259202e034a12cc637244e0cec20e40d3919602dc06985f1011e2dac5a3803b2121083e4658f550dc2405c5a390110492177c6748bc682ab09648eb820e8213007c3258de680eb04240aa8075018a408c5879023034a0cc455283cf0c76334c537903d0de231421e7cf09079d0cc681181a5036e1a245dd8fd713ba35541f54155821201d406280d90b12169c58a9179161d03660848075018a03640aa8b0e85c7335c88041f3983a2a920aac1b7162a172c88b87a70efe0a0a06cd1d30c6e30440f980690a42118c171815501b22b8c57285e9142d036623380d912f625e43dd892882ab288457b85e915f10366860815518be0362171cafb15ce25f48608a6c83e718dc60883ed03e6172c54f897909a22b8a0f9c63718220fb432a84a715422a544a58a8b05c614fc0aa90c10e9628fc8de81b913fd01d60f9807500b22b3453f91870b4235142f18acb22a20cc425385cd136e40446e283a91fed0cc631b8ab509a202b203ac33103760f7c1668aa507e601d21fac5cd052620aa1f9c5a309a22bc457443ed95462b9c268897c87bf168c1b48d3f240e0f3e0db82dd01ba28ba1b8c5e5050217ba1b4c5a324f6474c2f9811483e707cc1b48054856b06dc57e8a6f15d20a5c31880f7253a1d2c77441f38c4a2b3431b91871592174c2ee86d5159626dc01e8a4906520c3c65a810d1f81042631e8109079e2b2431581f31c7e1eb437d820114160a440df905b056907ce0f98ac90c5618944db83710b1219043d781a10de23cfc81e8a0b07ee29221b8c1f306e237141ef437183e62b243158625033a0dc450581ad17760fdc1f2437185220dc405643cf821203540f9c0c5081607cc0b8863b06560cec5dd83cf06260a1c0328ab702750f3e59f917913b507ce205917b15c640441cf857b15360c4c3548af714d212cc44281f284ff01940d741dd83ba1902015c5dd005504261f683f3018a102c1e7914b02122a7c5348af7188209fc8ad87b8821340448a5857b08162cfc0848a3f135608f413f410982e20cec808914b0af6102c0848ddf04ff405c13f8229085a22bc0778ca6821305c431d8a5f098604221e7c40b07ea29a4535862b034a0f3a1fac293081610441fa81a50eae2b92208cae307eb03dc70e43f387da0fd406a8a49052645ec5648ab50c56164c7f282e887db104418883ed01aa40441ef43ed88220fcc1f68002882318f41fa83f3030a000a1f9c63d19a63c240b882dd07e5102e2c48d4502a50fd606a89b714fe45ec5648ab50c560ea477a8ffa87e728ac06e8b0a87db18f41728ff887d7462450743e9a2f62b9a1f2c6410f5e1bc41e78f1505590f3e32087af0de240f41e78a5487bf2ad44da90fa81b327c406c8a6a85b30cac16c83dd8c6e19cc6c990331fcd0f3e07b82ad16de40821e5c5bf0875085e0448bdb042e391a0a1c4e702850f260d28b18869f04fc42a834e877b14a42958866869f18347e84303836e2ecc28f82ed81ba28a2112caf901ba28820f0cf050aee3bc20dcc639066a1eac66983332415068e7e0815b061e23320a0c141027e00241a7419980ea254c0d1851b0c4e3df448e81e113162a6c1df8199130a37843998c0b0b1206dc57882248333146c2058198834707844c581a3123a17346f286552331068e6f2896d03c2262c32a807512a60c4c0d1819d055a1bdc37c87530cba172c4c2862501aa19948618519107a25fa0d1cde503c2262c32a81b9130a172c0d141b980ea254c18980fd1bca36346b08d11197202b427690c31b6610d4809867f03722e6a112c58d0159078603a895317763c2449882e10605))))) (q (q (q (ReplayFast.packedGroup 6 0xa6c31c8ff9066a0eaa125ca8f037a2a442c7903a837b2a3c0de89a71c9a1e0c37c925719a628f20deccd3031306244a341b58a76165431982b90dfa1e1c7e691071a91062651e829303122a4c26f8a8f0c5638448794189947a06247578a7a8313222c547902321a62a4416d83690bee2a32091c5a100bd03ee2d08f1f00be1b5416d40e5852214fc07d83f508d229ba043c29110d9017e102805f00aa482202fc05500b1016e7868a2880b30814072805f0312011402381b503da430c271808700b20b84780405980b2054c0db89bf142615dc2b885730342016a072c045040a011c1e692092186138c1708f0102a616540db40ada3a602dc48285ef04ca19c204dc1bf00b718c414891890dea1bbc3c586fb00b5017e04d85690c2a017a04dc5f500aa165a02fc6250ade15a430d8860808b011410283b2808b0c9c102863b0c4a026c02f80450ac618847f986df08f60cec7b68251065a0c1a022c33b040a0154861809b037a092c022805f008e18ec1968eb71f6a189415f83310ffe0cac65180fd06c2158431080e509fa0b446c683570fe6048c056436182ea3812198c0450676081402a90c3013606f4125863b00be011c1968eb7057e18941988ff11c090cc63128307862a3f4215fc15101460cec31d80470c4a17ac43390790cde14b41b78d33178e0afc1ba424b8032005c85981c504a249dc70241bd80aa31fc0de8055191e01140238151014635dc0228151014606f402a8c8f008e15b47f98bc6837b0154939409b80aa18ec312861f0c3a06f443080710ada026c7ed41bd80aa18ec02f824b0ace189430f8f2b00823fcc022820521860cb419d869b037a05440518047178d092e102805521860cb430f861d0c4a18ec19d869b066206f603f808321661b5c702824b24ed054619d80b710d61564937404580be1624196863b00aa3ed410290c30676011c31280a5013e0cf46a385b90a56058c0b68ff105ae06f430e807106c2159c022885d060e1fcc0a843618c3a0cc67ed856c80e34344038856c80bf18ec0c48abf00be022e19e8d7f0b71017e02a808b23a60cec02f859f0be9017e02a832d0bda174c0c482052186011c19886df1412017c0a98e7a866301541988189040a0b945f58d870d9e1f1a198d1d3149a022e0c48007002e026c859806b011615aa196c63b008e04d43d583350666351c48280011f0106260c485f2864f081402a84e281171874128808a860f174c42e805e85571afc2cb856e840b02bc02383a92022264c03b8314802318dc0db863b05ba361400880270cce046e18181e0815f0ea405740f38ce211fc07940af815e370406a811b030f1684275411b8c4a02bc6c184711ae615bc30a8045808a3caa057c047015e178c9368fa281e717ac1b040af8be202bc33a834b202102be02380af1325011e2a085fd008e03cc7eb811b0ada420c77c818719e1046e1d4804681e7011c1d480470bfa15042b69083030e0aac28d820513220a3480b40478a82011c193856c808f0cb42ee91870bfa20e418380f30236011c84185411772329416e90c318e24932196cfd70056405c7ba800b003a040407943278ca203ce18385dd0bfa15040798fd7064e15b477c876519e10c9e2ee9187060e4a5c0798fd70056168c861854118e217f441c811b0c4a2fdc80b842f1cc64932183c5dd230e34f427140f3907217748c382dd0bfa046c013929706f60c1c0db80110b46430c07943078bba461c2fe8541060e430c8a485a317890c1e2fe883902364a5c1bd85dd0c7a0b740138eef1e0615fc01642d39382271c4d984b1138502d605880b5065a179422742ab8bfa0c1c77c8cf10629077e5ba92730ad901ee03d81ad0c8a2eec114407b85a618ac31681ad0c8a2a140d6864522a60b4c31481ad0c8a08a4618831703be386c5449017034a0dac7d887b100f508963128ec480e701cc33b421f80e619e20ebc073210107560398680823b35bc0cc408ba4ee022a053c3111b1a0e9422240958c4a40d2012c9d5004a299c7b08001036e047422282dd05da361404a402593aa009457e80a725250096312802507322a72012c02507820662012c317063228a401281b6814f03c40cc40258c76351c2dc8c310ba62c240128b03034a163c2e58cfb0d0e26c414781e7211a299a012c5e311ca029c2958905119631bc00085190bea023c2208387004a430c24440a78c76239457e844514ce0da410f81ed014e2b8208ecafd01a60c5c19583291452299c0998c83206212aa069c2010d49029e2ca821120223d84949813301de1c0c02b82e914520c5c581863b22f230c458440a181ee3c3c15540538a9a034c0d781a500a602840699277201249bc03a859b0c6e04740538125019e0c32053c637014e192c09280cf1205029e1e680a707cd047603a83cd1819014e06981a500a601d408e854d035e02841e68c0d03aa16340eb84c900c6079454a41d7929625bc13c83b71c95075603a83cd01a607540d28053023a30342a681af014236ec11281d71cd90896069854d03aa06bc0d28dbb00ea0f34029811d181a02843258e5703af0edc13c8a94823b0754069811d122a192c06981a50a9a06bc03a806317ba34846e5411d81a6075c0d2854d035e01d41e6891500c610345f289c3104e04720ebc075079a25220eacd4500ea014c2c680a101a6) (ReplayFast.packedGroup 6 0x45693d856f086a49e207dc02501f615ac30a86630c36474c2fa8289047a04542958b46822b474c6ae80ac81f700947b540bd81f602f206fc0250c3a15ac7b581df004a18642f6866d24f618741b881c500fe151c0a2856b01a618940e58c21022a037c6038fe7073a047a06fc61d00060b6c15280fb0332037c45288c4822b009493d8371038a474c0698115240e32dc506800305ba037c0b1811c83bf00948e98625014a3f4429641cb8c3a186439540bd85ba138c8618829036d01fe1888025017a01fc30e86151c82474c0e58673067228320e5c31103c501fe05e80d3014e000c01281df0672036400a807e81b3474c296407f804a15a406980a7000602f40ef91d3210e0ce41b8927b039617d41808289119601fc0dd82ab02f2366c71583d91c4213c406c41df804a15a42b580d303be19d433985e3210e00420efc31122d200940a2856b1f02061c2018bd2830f05a41ae40bd8c4a0eba050c4c11fc100960508025017a159c0c3822d046a07361e585f0830f009405e85630c4a17143e585eb0cca10cc12240a1817a159c3318029847e1102012c029017a159c2b18625004a028431d833b02ea061c28c8d4118d6411c5e3418780f61ebc378819d1f1618ec310808b0706097421d408b8c76022a050c0a70051009601480a70b4202f40db80290ace158c0d481ab0b46162431282110142220c5288a790a7e18ec0128095076e061c1478d0514de1f8428f81490c161db42d68714830f29443ae818714dd02862d0802901a602f42b38563035206ac0ce8211207a1bbc7df80a10c4a00944288187154902862d080bd033a40f437b8773052600a40d481ab0b461bcc18b80a0830f14646a09281180e18ec68240a1812a14c428e85b8812b12dc2e490c28053168406980bd033a168c3128d8505ba009c04a8029000606dc0df879913ee0a4c7e8901101422eca014c095030e034c01480bc830f034c2d180bd035606a404a81870b4206742c4862b0c821ebc0e685671e7e077c28d84eb07e1077e378903d0bf627ba0e6c4b7099e13642e48189140e216c5224187817a159c7d080d3012a36142d082dd004e06742d181b71766061c050829104a5061e06985a1017a0b742b38fa1012a158c2d1851b02ee077c0e6927d07a902561018187051e000418880bd1b0a168406982dd004e06742d18003036e2ecc04a80a181ba47240508a1e830f0c442d080d30c4a39042398003030d078e466852c830f40d417740cd85123b9205ec5a30b4202f486184eb01a62e9205ec5a30b423722016c201017a01f401640bd8b42061c7af85a30402430c06982dd0726493405e80cd1c0502f62d185a101a6080416e81871ebe430c1c9924d03c6198c0878440805b16840c38f5f0b46430c06982dd011e323c01680b103924932016c2dd120a0bbc07e8143005a000c05e844c830f168c0c342018b46168427585a30402198c6d282010cc6086c2d085a31ebe430c12542518a5616e2125c63b18d642fc19185eb1c0a305480982bd048616e4047852b10d5086e33185a10b463d7c861833b0c7618947f88e050bd608bc11e866f0bfa2d12100c5a10b463d7c861863b0676034c3128fd103c63fc4172924c83c70e046478eba81eb13642668ae881a718941cc88a90c4a1a2405a828720d64a642f885a10bc6034c61f83290cd205541424029833a00a407a89f5207a1be43dc8c4103c503d6014819d01ea078e6f681b681eb462437c87b9188100a610d80f51532078c57f81dd11ba4174646851b11b212dc10086f90f72092c53182511b8a25cc2c482230c8a363413a81b7087200a48198b7884a3078c57f81dd0a361894823851b03c63b0457f424ba2c20772100c1dd03c62bfc17480ef0a36189481f8ca114c5078e0f18201036e01ec3d786f103ba239c46a85cb14c6266458242018402086e07a82b9153108060f1897303ba080410d8a6306220aa210dc1e305ee3abc0f6420181ea2a640d281e303ba3fe41ee8a63062e48f20f1c171036e188c07a8a99144a0a440ee82b90a3632845318319195907764e880f5153209e45be81dd15fe27443788f470c06470a0eec9d1024609440db41118dee1aec0788db081eb03d408840f781ee0e6a0d6c5db03c504460db811115fe06b41008a250716374c37c87b90c86077410d420182222bfc0dac201008906b612581b6822306dc0b8807b0f5e1dec0d681a518162eec58240f592e603d40f681b515fe18dc00f88dd0b36018c16c8a251936044415f8a6318760ca432582b30aa237e488042bf9d5e25ca07ac63701e906d616c80fa81eb007c25b84e112e60b6456e80f5144a0a44282801f05b228942708add12e603d425b8387060e0e6c57c82bf15fe169483481b4860f007c2708add12e603d48168a6316e2000429042b995ba0ae431b84d112e50afe15c86370b9e172c4e88b0503ea30c43d28af9062e26a453142b9a2f606da128c24b04220812125d17b15b906f632b87a0836b18941cc89d1160a173432a86d0831306d45468189037a0c6c6b141bd831227ec0da8a8d151e2a4c16e80031cb603720c4c1b5151a01140da8a8d014e06220dac1a5151e163c0de89fb02e22a4c8bb8a91151e408c0da8a7a837b2a3c29d81bd1522172c1258d7d1525092e0de8a910b962a3c14187830df240f451e824b0622)) (q (ReplayFast.packedGroup 6 0x18042c781a50a76185405c8467195e026c57a85d31ce902e631b81b70b1e18546578379161102263dd865b05e5020631b863b1452069402dca1f0e764702028c637218618ec028822902e234f427b40518c6e18ec02d81b70c2a185c04080bf00963c240f380dd05ba01447eb8f130972069432c82330f7604b43f38296810318dc861863b0b5602042d180a500bd020632a8637036e3c4c0d2858f2081017612c805c80cf022410b8553192901460698046805f01440698051008a014401780c7010202e407d8b2502a608a423180550c7e3e5c3d786f122f6019c16940b99af6146c34b83a90d5d020606380510dbe020482c8c22810303ec02880810c4a00bc07f80b90ac6017a07fc1b500a103ee063805101021894017830f06523f0465a810d0ce1031e023805081731b7c5d08725102502d6059859881030144023802f016a18640288081061e32d4805805f041600741a78cd7119a0582040c62902a608a431f87af0ec21bc402882050c76185401784631e32134c8bd82d301021734573885114b5018633984610ce101460288bbb017101460b880b900c200bc02883cd00ea102c2ee80b51b161a2491180ab08320e5c530928f12e102e60a98061005e01441e680750cae02e403d87ff00ca1ebc28e877522f6322461581f9018d02e601780b502a6018402883cd00ea18f40b88d8b01f622a48a582e1039202e420c8865072e03740ee40fb82e218f40958a470c7e1ebc3789172818f0144808857b073e14ca05cc153045218fc3d786f101fd018605c8329061e00bc7eb8cb500c2050409f801d19e2082a030c02f01723f5c1148cb502a60c3c02883cd00ea195c0b487ff2022018205cc329005e0a1c63281fd0a6a0b8c2f18f6302b6382425a405186da02e40b884251b16031432187af0de21ec42ce8051005e05c451581bd14663f5c43280fe80a302e40b8805111a63cfc8bd8bf91dd6146c13e8e631c0d02e6469863d017200340628cc100da17e205cc0c511a6156431e83c5017249cc27583d2817303144698559078a18f4275879e80a3234c2fa4035998a10b2017c63d005e031c2958035197a0ef402885dd0cce24142fa85a90a2e11c43138407195620fa028c0c7006a32f41de85f0806b031c2958529000200bc28c81f502a608a401a811500a239cc030c1711b1603ec64e4051823619840638519005e0004294852b03ea045474583bd1a820d0433389050cda3d0c05c8c9702a608a401a863d01fa139c0288d711a0e32ec6878d1d1a5e2cac692825702ae111c0ea821300c1046e0638519005e0004294852b03ea04540a98229006a18f47e880fd09ce014459a4115862643b45f080df120a1794142900d0199037e06f867081ff40f437189f281bf446461f40c7818e3d7406386171a59031e00080c70a323df428886110c1a0e342878673187e1f1414240c78a32031c06f85d30cea19bc88c8617071a12fa063c0010ffe05c4017822b02a6004c2878229018e03ee0a98a331faa30aa06fc7ff000205c4017812d0452362c0a9863f0f5e1c1406f8a331e7e17ec6ba82910e2230ac077814b018a03ec2e6821905e229ca07dc9e1139e22f44ef40df82a608a41158c12818f11c44eb40678b9a468450e40358caa3fbc8279028805f037c31e84e701be00bc0ce86250c7a14647be8fd1114e213c3ec8153166e014401a406182a600d2028c1530d3a2494827402f81be189431e8fab0a323df445380fd018e0e84276802f194a34d44b4904f0d3a18ac2e68b76805f031c1d686251fa214647be802f0c2e01140288d39069a19cc2838d3280a3037c28c86251fa218f445380c7074213b401786170c3e11e402880ff0692380a028c355069633343398051077900be063856101be18f41d084ed075a03f428c88a70c4a3f441c6901d005e18ec030806706aa0d647a988050286056477740678c7a189406f8fd10a32229c06383a109da158401780fb0c760eb442780fd1efa03fc1ab8d3900ce0454640869d02850456104820d003a1fea07fc63d19e503ee1c685191efa19a488c84be805f037c31e80c7074213b43128fd101fa229c310802f069a0bfc36b843103dd00be06f863d018e0e84276851924fe0eb4312884f1a82301c0308f7d135e151c1c6901d114e3f44339852b0ba21b5c21882e1005e0d647a98366805f03f41b18c8101fe1a7401740c78c4a146406f863d114e15b430d86150a8a0e3427380c70ce603ec0da87f481f703ec0da907281f715b430a854501fa18f492d8a2d056e11340a140c79efa0cac1a488331d0e12fc60180c70881037e28b82fb015d0366272801e8053048c01480d9004a185416691a681b30b3401280d3080235cc27240bd8c623faa014c0251a960ea42b7851b00510256012927b01a62ed40dd80bd001e001c04a8e28817b089c27140a5804a49ec0e180d305ba009c0528003002200940db80bd06063c140f0857518723c1c1c88808817b034c00181b70c4a06fc06a87991fa10296069807f05ba000c008802524f615ac0db81c70c3618542a180270ce62c9c6bc8167058a046a008c011004a036407d84fa8023009403f927b0be603ec6c680df01a60294059852b011645440018115023e00442b2843a8023009493d85f301a618942b490870022188464680d50179047e012823b0be9) (ReplayFast.packedGroup 6 0x164001807b0f5e00ac072846314da460453440e580b20312015c29301ca067481e86f70ee600ac3798075062e0c6451785b90a3a34ac298402ba07a1be43dc82e700b201ec001802b01e903961498059020640f437c87b901ca01ec00180f517723eac07980fe81cb040c149810b18a62c3c37985cb062e0c6458a80e51861040e08182a102170b9c0db8089162a14fc15a802d840a00b46e24103820603cc03c410381ea040c26c8074820701ec3dc87210f6e1dcc2988c61068903d602c80c102e228aa079cfab1ebe2ec434b40e58c7628ba02cc059005e0392076c02914d1016616c805881cb03b4072806500b103b607280590e1e04b40698b0f03320694078817d0559039601d805907ee016453780e5036a2c3a072c1b71682277202cc05901ca03b40798a2f161e2ba4148807501ea0e245cc40f381da01640b8917b15c503b6017805901ca2c3c45480e513ba03cc5174059805e034c10280e501a6022406a8b1500b206dc29f82b481cb039402980ed005225e2076c053025200a451540e581ca029c510896f0222437a072c3cd00e9031631e80c519a60612062c0c102e2000c50080c503d6336c4ca82791b16332a062c03b00f2146c65081ae81830abc0018d4500f20abc001863d19b635d407785a9009b00ec28d86651a8a15ec20390170c3609846ef403b809a189433080c1007606bc1da818b18410306060811b0c46189c6f240c18c4e03f406286610182092408d86250c460392060d0c9009b031402686230c4e229c2738b2916ca074c5b4404d820603b41e680c50cc217c41388d99202609040858b1f16ba2d545ad80c116a62d5c0268447049a0b0c15e8b3916b2055c10f410b8c4a188c3138118820703142f8862510121f942ef810a81db045406285f10c46189c7858103014e188c31384e901d9046e3138078823301e446f41158c46189c453410b8216053c09c8b1e821703145918b55039e2d7a081c4e916510316062865f217d034627b8f12818b1834309810b01a2040c1ad8353018a0b3c168826304b60462068c0d1114205ca085c6270c46139c4538b4a820702cc058860d0c260d6c1a981db05a2031632f86250cc2188c31380fd0189039646f8b30818b291c08140a7814e00a406240a7822a031402280a7021603140a980030682039431786410f5e1bc48d0898f2312436446389b2822b0314012811509d62b5208ac079014d039601789f8814f046c06280e5014e045208dc11f022b045406240f38522046c7a34059861e0814194805101e6016208ac0e5013626fc08a8acd1426022410281b715b22af41488ab881cb03944df8123018a04ae04480a4824703944df8a51022a2b3406280d3150e04cc02b8317011200442dc40e5842204540918a13018a022410281b715b201440728abc8247084408fc04501890456000811f1426031408a86ef21b221148c480ef1c2a2af208aca51018a0454135820515b206dc55e81ed0a7e02f208fc0c5022a011208dc6f50efe065208ac8b5021614640628025014a0be431d813718d62832085c089018901a6034807902162bba034c07915de04540c4801f00d2139208ac33b00f22bbc31188bf00a2045452b83350f56334c8fb83330236328418888cb156e0e9409d411b95da19544e28c2b235d04564b3807915de3abc11189070189042e085802912ce04a450c410b80522b6a042c085021601e479b81151611021608580bf003e12dc82782d902360e6c02988450dee1d4c242808508ce25d2042c29117320e1c24380850301046e5138115834a4702085c0bf00f22bd44b58adf05b204a450e40bf817e062403c8af50a9a0144827896b034a0ab437b86f10d7638d46d884b71f76031205fc10b017e15341b9410d8002445a085c0bf0b123b3c0bb904f01fa2cbc25b81a52216153c81540bf8216196c03c8051021a2ac420f87190ede0d1418b86730a3a02fc298410da09e153408680c507120b7a086c5a701fa05dc66c410ba3361bd437c877f0cba17fc8da409580b618f40228025002202548e985b9067a283203cc0790216054c11485fa80f300bc085815300a201e40c4410b805e0144044810b22f6062457585930c5630cc474410b805e45ec0c4817100f61ee43908051220903fe31e82a71e7e1be48e4913881ef179c4ac40b989d2324a02dc02f0005014631d862900a2016c017800302e203fc32187b70ee602e456d80f70fc22b8a07fd17b00b502e602d863b005e000c02380b90055031e30a8619018d03ee29d853f163103de30a86171cea199c69640c7992219a463c408194722c2479b913e80c7042c51c405b8102016c03180898bba011c7db802a80c718dc0db863b143e06fc31480a515ea272c02f853f234216242d186f51dbe132a02dc0810c6e06dc028863b0c52016c01580a500be16242d18089037e031c53381ed13aa2c240d0811317be2a0401e81ad04ee09ec2ea8063183d031e1488ebd08ce031c4d18a791cba4682063c467037e031c4df89e9076e14fc3d187870b09031e14881f0811328a404489f68057011c012802a811328e4052853f133602f4377925680b7020431d8637017202244cd8a290342016a05cc63b0c6e026e3d280a4811318dc028800121b603dc57e40818c6e18ec0408a351606436c5774081810218dc0db8089052e))) (q (q (ReplayFast.packedGroup 6 0xbe017805b0a82134c02d804b004a016c02580d3014e1674017805b0772131c31e80b880b700bc31e80d100f100be04a8079009608a402d807b0f5e1d840178153019218f419d80c5042a22445208a9710a2000c002838f01fe044e4f68251016d03fe1448e70809701e41028079005e146c02540c980f218f406482e501fe146c6608da5078e029c2758cde819303fc064854d06d903fe002807881a31774002844281932cfc2c580c902e201ec3d786f101a2069481e906313422a6c30240d18306032603c825f0a9a0312060c0a71b520f4a05ec0b322060aec15e833d05b2192c6a283cd0c6e3ed40148c0f124215447bf848d026e1a42059c3cd0c96481c31b8fb50c9600a42fa83550aa201542498f7e814347dc2f18fc28097031407f40339606012c31d819901e200cc55584c501421de453a40a1829e012c0cc80f100662aac32b80b3158201cc14d8335025a3ab44f1404b80960662039c14d15522c02019c073177628d401989e30e9a06bc58182911e8e1bbc37d85dd0c6a06dc78481bf1f9a044c5a88e3d062e30c430a85c306f638cc2568579237901ce0198b191f0a2c0c0a58a75140606dc318853f0526278c47c8f4717be00f454086f50dde09dc13d85d5025e04cc3c7929d03ae16dc2368d648067030414380330652440428c8a9b00a211fa019c68900ca28d453a80c111fa2c6458181b70a7e00cc5778051017a01cc3778f9280672c0c28b80030a3e00ca039cd1103ce32e414986591422042c0fd8465240a1c1c17583170a6a19c433980c9017500ce581846b02aa01cc581875b0142029c01983bb20be001406840739606055432b87631f4e04b41488293146a29d47d98f850f4100ce581863111f21d3c3ad80a1014e001457780d11db23e6c2378033052a01ca0aacb030c6211ac07d86570f261d743b880a7000a03443f0414d8442053436386cb1f621c7c156821d068d053e000800282970ca40008a9b00a20184290414598f6059466740398072051473383d11cd505161eb83e31cc9050e0058009001a0394152847b007d050600081b8807700140534035807600d209dc03b1fa104e601d8154826f00ec7b7412980761522091c03b03ed047e01d824e823700ec14f4119807635c208ac03b0d35044601d8ff0821700ec78e410380761b6a07cc03b18ed03d601d8dce81e700ec5ec40ed80761fba075c03b1931027601d809c81c700ec68540e18076398a06dc03b1fd9035601d9046818700ec75f40c180763df204bc03b031d00fe01d8620800b321406a8005007e05c4026802f012e030426b403f8332001401f8003229610640db82e11b322cf417640b3a52629d204bc1710182362c4f98a23098643c2026ccc101da00fc1cf851b012e128430b861f0346013204bc03f012e07ac7b9899c812f15ec3509016809728d40948b02807f00fc1cf8192807f15ec025839f1b06168c01d803f0a3603ac0098665107e199c07185f0809711c41cf8d830a3615ec864841306f603ac289400580760e7c28d804b250215ec66080f3219237ec07c841309c2024421b8025012e0c8400283950366036c05982e50c763132059c03b175e319442788ab1a21025e025857b21920e7c28d8dfb09c2024400e915f1152432428d82e502ee057402a823d01e9015601d8664809701541cf8f8f0096360c2bd8fa1007600fc31d883e8097012c2bd914b198210b405180b300fa0542025c51b073e025c06184a10c36012a04bc03b0af64324061810b0206146c01f8111012e171407080db036217c2088c03b0af643241cf851b250210dc213837b0b7603cc1bb8b2c82170e7c28d8437084e20340858824820700ec061839f0a3615ec864825f020612840a582e516e60b24625410381860e7c28d8437084e15ec86481030217186c1bb88090b89040e01d857b206e00fc1cf851b250210dc21380f32192040c2dd8faf0c4201545ea80f48207025c2e280db05ca0dfa02ac055035d03fe01d889c81eb372c5e481d91bd5030e07a8bbb0a360e7c250880d086e16fc94080ff000a32ac06185f081ff00ec0c883a681eb00ec1cf851b086e17042df92810af6109c07980f50c421a8401f809320264324842911917aa300a07ac57b073e146c864848f1bf503ce30f8c07007e0fe2076c0d722950396005800d0a9501d62e781e880b300ec6504053814e00ae07881a523fa36c2001c003005600a4029807512f2136c0788db11d5e1af4076877706a21eaa015c02b000600a4029863700ea25e451584db1e9a437a015c059000600a40298a9e800701640158aa50006022454f80f500f61ebc37880e511aa28fa001c05922f606240018aa321ee054c03d87af0eea067c2e589ab153e00941fd8dc5151206741f2402b81fe022407f80f3005629bc02c9117162a01fc4ee85cd020503fe0798b0f01fe445c58a85cb02164674574410b81e6016407f9117161e2c542e581f3005629bc8b08f6481ff03cc587802b14de03fc3d289dc81ff03cc02c85cf01fe040e13c81f281ff069c2e7860300ea0a9c37a81b70efe47ca079c02b01e603fc07280f500f61ee439087b70ee6155452f40ff811203ce01580f301fe01fc03b83fb07d20164001807b0f5e45ec0cf8fa3138503fe02c800300f61ebc536917b033e29544cf83a91846009417a856881e7) (ReplayFast.packedGroup 6 0x3fc896920080c70ce40588d5702d21e5202dc6170936014201ac13f1e7603a402d4033825a45da018d05500fe0c44876400d801e04bc009802f00f602fc29f8108800b00d40028637001a00c4014808d0066050c19f85a7014e30340358063008d00d60028637006a193a027c0a70052192c7a5804f020d02360068031000a18dc046847f170e155c593408d800a00c4006833f006618dc01a864f1eae3d2c00286370c9e023464d8f57006200a460181af0126123c2458ea501aa202a049c5df1c12040c04b82a4811b003420d80048067003401880050c6e00ca01ac2db001b001431b801f001a304405380350166193a01ac0050c6e00346088c0d1a520c74018808d01260cbc433852d1eba00d404a834d1a95025600f864b00522e4480c8437009f06bc0538857181235bc027830c8127007c32586371f8e11fc1af408d803e192c31b8c11181a029c01480a323ee3d2c1be8107035e124c42b830d009e02746b7406381da0ec2006c005001a169c06c400d800a007c31b864f1a8a00c4050803500c60c747528c9b005217d494c844905160384272808d086a024c0068ba6811b06bc07e83ee80eb06bc3484063a192102421d405b9f5a00fa01ec0db145900c628c805b007a07d4002863718d600a485f80750be2179464d81af01be065c04f80310dc20234107819b0cda03d4287403180ea17c400286370a3242fc06f8197013e17d400f864b012a35040148063014e07d4220882d01ee03d4287866d041e37e401840f788e2139206fc05b062a04ea03ac519217e001431b8c6b04ce01d42f580df12c901d600285190c6e01d432740958a32001479c90d300eb038416d405b800a01d4002851922ce18dc01e81f518d600a485f805b0bca03dc04a80b7164e023c21e84410486240470480970a45025628c91670f2e025207bc519217e18dc63588cb0bd61e5c8d3409585b613947ab40758b4e4a649034063825236a202dc00518ca17c41408964808f017442e403d83ea001431b810b08e23adc508800b08ee00a428c813b045e08dc79c83b1088100ce74f8d6b1eb900166cc803d02560014097803d00660b74013802f008e16240df8075012a37346d08062808f00f401982dd025e05340028051005e17d48e984490b1e381a002c03d00660b74013812f000a40440df811a807b04bc01e80470bba06bc096805b0c2a01442e180051e5e20dc2d48e6f1c7615fc73e405ba0aa17747ae8c3102de405c1328eb501ee037a01ec12f002614fc01e8005040a20dc017812d01a243a4090403d80a200f402d8081026644fc01d403d825e14fc0d085cd021a01d401e89e502610436097863323420bcc37a86ef005e1e2c37d805f1f9a162418b90ef1a910376028812f012a06fc7da810d09c6430c75440a58112029409782dd0342037402d4121995e40f403a40f18b1e04ba064c0f1029d02ee0288672809306bc09682dd217500de8b0804880470c4403f90ed000238242ef803701ae008c04888a2809300cc0aa40419daa0622019c033050e034c7384033809200cc00980bb008207fc1898287156e115c00280fd019210a2024c2870066004c0208235024201240e64121808208d40698416808300cc009831300aa41ac14380d3048a090402084331c12306205dc2870be200cc00980d3050a023c09083ca8067034c0178313050e17d42f885890ba602ec1428033019902ee81380ba82430e8c20b40bb850e17c4002906b187e14d4090826d0176014443f412181a60c4c143906b187e226468882450082177c529827f05c100ce0f38120805f00bc01940fb805e03ea031c02f00c5055601782ee823b00bc08e4153805e06320a7c02f0331053601781d0824f00bc0934147805e051a09bc02f059504ce0178e88825f00bc0db412d805e237a08dc02f0f3104360178ede81ff00bc14b40ef805e3b32068c02f1f0903260178de4818b00bc3f540bf805e217a05cc02f11c902be017889a813700bc5144095805e287a040c02f139501ee017883080f300bc4d14075805e27da039c02f1105016e017899a807700bc4ea4013805e00ec0098ab100b6034c057405b805e016c0408af480b700bc01d8013036a2ac201dc02f079200cc0098ab1010a00ec02d8a79207a1bd43bf8283036d016e017801315362ac201dc02f11523e12009c02f002600ec0db805713d20114633803280af18ec19a85b906660a6c1888ead00fe01647a283a5023604fa01dc02f00763cdc009805713d204340394057805e00ec1a080bf0066026c009403b805e28e40099161005e0a444f48205006600ec03a8517222d00ee017829100663e1403a81a7231617fc88b86f50dee11c43bf86cb0ee615741c38d831b8203bc4964013805e29e40098af51e6e0b1c5844013805e3af4009803b13d20d04484802d805a02940088025035206ac2018c230c7616e46038f89056100ee017821100e6081479b4013805e29e41498ebd0066004c03a89e8802700bc584803b005e00cc1a080bf14f228e41348703068a04b4099871f000600143b98013014e14742608530807700bc0198341017e29e4484803b062e015c096813300060e3c009866d064500ee017863b161216e433881b70a3a174c02d84c10075016e0178b090c6200cc2988771000a1e24053815f0b01012e01780451f09)) (q (ReplayFast.packedGroup 6 0x3402280070b1200242d3801780260046019802e8017032415640098cc6003431d80091a8e19bc19e813b0a5a3e0405481508013003431d800f0cc6002400380450b52192c6768eb7035e3ed405385eb09ca0b640bb83dd09260cf4336805d02321aa403385d8801318ec7da800f001a01140038011014e16a400f817707c21aa4037806d104e027c005800901ca4354073813d02890046007800d008a001c2c48d471ce60c5c28d80a723ba005c0088084802f03f40bb887719a9004632a85cb17ea0102007c00d008a0cec31d80070b12177482a8cd3177630c47ae80ab062a05bc20c845900aa02dc21784ff0006405c80880cf001e169c0538515008d003e32b812f005e04b429d8de90b9e01e418f8080801b0034008801700aa003c7ae90550bba405c191822f08b2427200bc00d00222eec669800f1eba30c40b790550bba001c01286630ed207d480b8bab20223e0429689211af2108c05a85c70c3a08c421d8117002e169c0aa4017814e03cc4114011801a1e94002400f8c76031c002400d801a18ec31b8037000900360068005006201641888007004a0004808800f0ce219bc19c8037006a169c2f8802306723ed4296918d00223e0c118843b184e038c07280f880230c4417e8017048e02441c2400f800e0094006800506224044000803100b2174c2f580230482397c06681e7086a0244219809d070a0a3c7da85a700f500360068011003231ac0038025005e015c0108519000e16240078323011e174c220881708790066008800d0006001c012802f0b12016a008c0570022003200bc663086a3cf4123401180ca05dc00385a7014e00942c48fb500220efc6e68981002e25c2008c0070b4e029c01280651f6a136c0bb8eaf0032006c0088a708037001c2d38052803300ac530400d80ae019400380250026169c053800d1f6a05dc015801880230edc00840198026261c4ba8017876e1304008cdfd0c963862006ca731d5e260a003c5f51a8a005c001800d000a09d40038029008a004406991d3025e004c14485b90a7e0c5c4f680af00e602e41a1846b0c624a7438b40079a8a005c001800d000a18ec00c8007007a435c32684b7008601a400d805f077e245c525894c80bf2efc26882931481006e539801b1305010e02f81a50cae010c4d091b11485010e149903d0dea1dfc02189c9177e246a021c5cf1c9a010c4c3405f834a172c32b804321720efa021c65704e6062422591d4807b001c6a280170006195c0068005025e00bc025812d0785001e6a2801700be0034002863b23a600646a28017067604e400382c11f222d1c1234007801a0014144863b23a6001c00b801906760444465808b053a1934272806502f61a446a2800d047206cc2ef8043174d001e00b8019001a001431d833b022241d412a80068033351400c800d000a18ec8e98065007a005c02f82f7014e3ed42a883d880bf000c097802f0026163c02dc5cb0cae311200cc019007f00bc009802d825a45dc078802e8033005c00680050c76435c326864f05ee402493780a70a5a02f200bc00d000a0cec31d8c6b003211c465e8d45001e027c00b85f50892167c4338289022a025417282f7014e3ed41ec4017997a0014014804501a600b2007c63b18d60cec0894007800e005c080800f1f9e14e2010c00f00e6004c6e6802e80330034002863b1a8a0cec2fa803f00b614ac05680cb0032045448084fd0879006600680050c7635142fa82750032011401f8c6b00b614ac19d859f0bda008425b80ad01960ef4336851d02320b5c147805f1efe0e1c03085b11359018602282a70dee1d4c03080691f363ee44b84061854e1bd43bf8ee30109017e8438bfe80b70034002863b18d617d401f84490032011419d85b9067a167c02f82bd00b5017e0d7864f025a372a02dc00d000a011403a40198bea00340028019007f01f40418d3280330a2431d8c6b13da0944465400d801a016401885ed0bea178c46583390032145c29580ba8033003401885ed0bc617d4465844506720a242e98d4500fe0c4494c801900a2027404982db051e061c32783090026079c0354019a2c200366a2801900a218dc10280d1001a00fc0a384ea807f00640288d4519a2199c2f6400d801a17b4010c5e3011900366a28061003218dc0288205001a41f42f685f50bc6167c010830f2011008600c86690ba600fc6a28051040a18dc068802f002618646a183050042079c90087910efa016c1c3812d01dd016e20780c0807f006402886190c2e35141ff805b1b82127c3318b0d0bda0084404403d976a112200cd22723a617d401f92772012167c03080190c3e00f401f805f012d00fe2fa8d45065232d47e0828b231e061a00cc11f244e351400c8ca9201617d414680cf20f2017c7bf80c301ae152c01f810500c5027604988cd1209024e33786730672241200cc019244e01840e4805f01263f043518673067217d42cf809785b602560d787d081271f3c33880930042002c18280eb17a5024e2fa92271a8a008406b8663061e41e421e40619a8a18ec19a87ab1a8e0ccc09186630bea024c09a833b0c760cd40308d450f560ccc05b80cb0042035c21e40938c760cd46a2833b0536071465482d71c1a2322046c4151412029a031c05500c60c2c281803480f7004c035c0030cae04bc01780fb0716) (q (ReplayFast.packedGroup 5 0x56015894e80270034004800b001e0c5c00180290022006400385890026192c64d8027035e079400a90f8803328c44ef8087154d005e7948996802b001c0018637001e002c00685eb1e663ac2008c0070006169c31b8fb500060024002800f002217743368015000e169c006800b0026192c00b80a702ee49cc88a40178c96029c08386a90875004e00186370012002c7634011800618dc337851d005200240078317001a002c00889ad068a1c7c3b98531096e3b1a008c0030c6e001c2d38fb5000618dc33780070b4e003401481af0012326c85d864b014e001c7c0801c80070024002800f066e002c0068007000619b40088017011201dc2d180190ea205d400980a7014a39647f98c5905aa041a00bc0070b52003c001866d025e0024002833700160034003826f025a0b740d78049004e10145ee8dcb1f7a48b2008c00f000619b4097800b001200340038011002e0ff41378048802f003c00180070cda16a4008c12f0016002400385a30032159c1378ff5014a42ea001c00f062e000c32b800b001200340038011070e005c04482050b4600642b08567002609bc06e8051044a02942348ce1026e2ab4062401780220e1c0038589005e005c6f18012802f04bc0058009001a177400d4011825e002c004800d002e19bc02882050022006e78481c106f6012200bc009000a177400a85dd000e003c33485e3025e00240028339002e00bc2d18683003205340538125184a1aac61e401780261534006802c8023004c00680070b120814008400f801a001c2c4800f21c219cc881801700a1003e007800b0012001c00d86370c963b1a00ec039021e240a00dc00b00120b72007c00f00060024002800d003a02242ee8c311e120a640bf8fc70c2e18540288663040e04bc2e1809908321164296816d00360134053401b805e14ec00d8c170292026a00ec00d000e162400e80510c6e005e1028016803b003c0048005000e19c468f842b013e05ac0b18021003e00742d1822500e2047200fc007001a007a010c007001a081400e801f8b4e30340278f56803b003401f401b805e049c0d382910eba00ea007c00b001a05a400d800f003a00d4014820502a5007600d800f001200140b4813f054600741928f452286002c006800700a218dc3338d6b1f02082c0bc8305023a198c2f881170941006e2ee8c310c2a2cea007c01902d200d4333800e8033002c004802905b9003e004800b1f8e0b72005c00902960012004c00d000e0114005800905b216a2004c00700120154005800d008a0c540a085a88017003c00385a70b120034022802f025a04bc0258dff0f061be40054009801e) (ReplayFast.packedGroup 1 0x4800500020034004800b001e0c5c00180290022006400385a7014e069400a8013002d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32220 : (runProg 6 (evenMask 217) (s32220,get4 s32220 0) p32220).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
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
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h14 h16 h20 h26 h28 h30 h48 h64 h76 h78 h84 h90 h102 h104 h107 h112 h115 h120 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u46 := (R u62 (R u48 (R u14 Z2364 14) 48) 62)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s32220 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4026 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1054,Z5437,Z1054,Z1054⟩,⟨Z1852,Z6823,Z1852,Z1852⟩,⟨(R u57 Z2943 57),(R (R (R Z7448 u16 16) u28 28) u104 104),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4415,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u120 Z1212 120),Z5592,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2151,Z6955,Z2151,Z2151⟩,⟨Z3326,Z7572,Z3326,Z3326⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4696 u115 115),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1487,(R Z5803 u107 107),Z1487,Z1487⟩,⟨Z2325,Z7105,Z2325,Z2325⟩,⟨Z3579,(R Z7764 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4889 u76 76) u115 115),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),(R Z6721 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2634,Z7281,Z2634,Z2634⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4215,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1092,(R Z5473 u107 107),Z1092,Z1092⟩,⟨(R u102 Z1899 102),Z6854,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7477 u16 16),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),Z4475,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1279 121),(R Z5627 u115 115),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2187,Z7003,Z2187,Z2187⟩,⟨Z3384,Z7605,Z3384,Z3384⟩⟩,⟨⟨Z548,(R Z4800 u76 76),Z548,Z548⟩,⟨Z1574,Z5978,Z1574,Z1574⟩,⟨(R u48 Z2406 48),(R Z7147 u104 104),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3619,Z7828,Z3619,Z3619⟩⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z5231,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R u102 Z1750 102),Z6750,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u120 Z2703 120),Z7320,(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4331,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1124 u118 118),Z5515,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z6884,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7502 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4570 u115 115),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1374,(R Z5674 u107 107),Z1374,Z1374⟩,⟨(R u48 Z2247 48),(R Z7068 u16 16),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3446,Z7639,Z3446,Z3446⟩⟩,⟨⟨(R Z649 u78 78),(R Z4822 u76 76),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1606,Z6227,Z1606,Z1606⟩,⟨(R u121 Z2538 121),(R Z7190 u16 16),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3689⟩,⟨⟨Z943,(R Z5268 u107 107),Z943,Z943⟩,⟨Z1790,Z6773,Z1790,Z1790⟩,⟨Z2764,Z7385,Z2764,Z2764⟩,Z3874⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4370,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u71 Z1158 71),(R Z5553 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2023 71),Z6900,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3206 126),(R Z7530 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4614 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5759 u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2282,(R Z7085 u28 28),Z2282,Z2282⟩,⟨Z3525,(R Z7734 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u71 Z739 71),(R Z4847 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1656 u128 128),(R Z6410 u28 28),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2589,(R Z7222 u104 104),Z2589,Z2589⟩,Z3735⟩,⟨⟨(R (R u20 Z992 20) u28 28),Z5299,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1828,Z6800,Z1828,Z1828⟩,⟨(R u120 Z2855 120),(R Z7419 u16 16),(R u120 Z2855 120),(R u120 Z2855 120)⟩,(R Z3994 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4032 u76 76) u115 115),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1070,(R Z5445 u107 107),Z1070,Z1070⟩,⟨Z1859,Z6835,Z1859,Z1859⟩,⟨(R u57 Z2947 57),(R (R Z7452 u16 16) u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u14 Z264 14),Z4431,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u120 Z1224 120),(R Z5608 u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6962,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3339,Z7584,Z3339,Z3339⟩⟩,⟨⟨Z499,Z4716,Z499,Z499⟩,⟨(R Z1497 u125 125),(R Z5812 u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2334,(R Z7118 u28 28),Z2334,Z2334⟩,⟨Z3594,(R Z7768 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4896 u76 76) u115 115),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1726,Z6734,Z1726,Z1726⟩,⟨Z2666,(R Z7293 u16 16),Z2666,Z2666⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4234 u115 115),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1101 u30 30),(R Z5479 u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u102 Z1905 102),Z6861,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z3018,(R Z7484 u16 16),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z326 71),Z4489,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5639,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2198,Z7037,Z2198,Z2198⟩,⟨Z3390,Z7614,Z3390,Z3390⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4805 u76 76),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u127 Z1583 127),Z6014,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u127 Z2441 127),(R Z7158 u104 104),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3635⟩,⟨⟨Z897,(R Z5238 u107 107),Z897,Z897⟩,⟨(R u102 Z1755 102),(R Z6754 u28 28),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R (R Z2716 u84 84) u115 115),(R Z7333 u28 28),(R (R Z2716 u84 84) u115 115),(R (R Z2716 u84 84) u115 115)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4336 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1128 u118 118),Z5524,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1986 7),Z6888,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3106,Z7513,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z362 71),Z4575,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1384,(R Z5682 u115 115),Z1384,Z1384⟩,⟨Z2251,(R (R Z7072 u16 16) u28 28),Z2251,Z2251⟩,⟨Z3455,Z7676,Z3455,Z3455⟩⟩,⟨⟨(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),(R (R Z4829 u76 76) u107 107),(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46)⟩,⟨Z1633,(R Z6326 u16 16),Z1633,Z1633⟩,⟨(R u121 Z2551 121),(R Z7198 u16 16),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3696⟩,⟨⟨(R (R Z968 u84 84) u115 115),Z5273,(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨(R (R Z1816 u107 107) u115 115),(R (R Z6783 u16 16) u28 28),(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7400 u16 16),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3878⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4383,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1167 71),Z5560,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2089 57),Z6926,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 Z3255 127),Z7542,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4631 u115 115),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1461,Z5766,Z1461,Z1461⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z7090 u104 104),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3534,(R (R Z7743 u28 28) u104 104),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4863 u76 76) u115 115),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1663 1),Z6518,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2607 u118 118),Z7232,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3752⟩,⟨⟨Z1025,Z5308,Z1025,Z1025⟩,⟨Z1832,Z6806,Z1832,Z1832⟩,⟨(R u127 Z2866 127),(R Z7428 u16 16),(R u127 Z2866 127),(R u127 Z2866 127)⟩,(R Z3999 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4195,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1076,Z5450,Z1076,Z1076⟩,⟨(R Z1866 u104 104),(R Z6842 u28 28),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u121 Z2952 121),(R (R Z7463 u16 16) u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u102 Z292 102),Z4448,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5613,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2171,Z6976,Z2171,Z2171⟩,⟨Z3353,(R Z7590 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z515,(R Z4774 u76 76),Z515,Z515⟩,⟨(R u126 Z1535 126),(R Z5828 u115 115),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2345 u125 125),Z7126,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3610,Z7799,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z849 65),Z5212,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1738 u38 38),Z6739,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2674,(R Z7299 u16 16),Z2674,Z2674⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4248,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1105,(R Z5494 u115 115),Z1105,Z1105⟩,⟨(R u102 Z1957 102),(R Z6869 u104 104),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z3032 57),(R Z7491 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4498,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1353,Z5648,Z1353,Z1353⟩,⟨Z2210,(R Z7043 u28 28),Z2210,Z2210⟩,⟨Z3427,Z7620,Z3427,Z3427⟩⟩,⟨⟨(R u14 Z605 14),(R Z4811 u76 76),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1590,Z6114,Z1590,Z1590⟩,⟨(R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64),(R Z7165 u104 104),(R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64),(R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64)⟩,Z3647⟩,⟨⟨(R Z913 u84 84),Z5243,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1762,Z6760,Z1762,Z1762⟩,⟨Z2735,(R Z7356 u28 28),Z2735,Z2735⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4346,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1137 7),Z5530,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1995 7),Z6892,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3120 u128 128),Z7518,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4591 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1390,Z5694,Z1390,Z1390⟩,⟨(R u48 Z2255 48),(R Z7076 u16 16),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3505,(R Z7693 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z716 7),(R Z4834 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1638,Z6351,Z1638,Z1638⟩,⟨Z2573,Z7204,Z2573,Z2573⟩,Z3712⟩,⟨⟨(R u20 Z974 20),(R (R Z5280 u107 107) u115 115),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1820,(R Z6789 u16 16),Z1820,Z1820⟩,⟨(R (R Z2795 u38 38) u56 56),(R (R Z7406 u16 16) u104 104),(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩,Z3927⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4388 u107 107),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u71 Z1174 71),(R Z5572 u115 115),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2115 121),(R Z6935 u16 16),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7552 u104 104),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),Z4644,(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨(R Z1472 u30 30),(R Z5779 u115 115),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2310,Z7095,Z2310,Z2310⟩,⟨Z3564,(R Z7751 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z754,(R (R Z4870 u76 76) u107 107),Z754,Z754⟩,⟨(R u1 Z1675 1),(R Z6562 u28 28),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2616,(R Z7250 u28 28),Z2616,Z2616⟩,Z3760⟩,⟨⟨Z1041,Z5423,Z1041,Z1041⟩,⟨Z1836,Z6810,Z1836,Z1836⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R Z7438 u16 16),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩,(R Z4011 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4203,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1083,Z5467,Z1083,Z1083⟩,⟨Z1871,(R Z6846 u28 28),Z1871,Z1871⟩,⟨(R u121 Z2957 121),(R Z7470 u16 16),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4462,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1248 57),(R (R Z5620 u107 107) u115 115),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2180,Z6988,Z2180,Z2180⟩,⟨Z3375,(R Z7594 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4779 u76 76) u115 115),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1554,Z5858,Z1554,Z1554⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z7133 u28 28),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3615,Z7813,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z856 65),Z5218,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1743 102),(R Z6743 u104 104),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u20 Z2681 20),(R Z7303 u16 16),(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4318,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1113,Z5504,Z1113,Z1113⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z6876 u104 104),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u121 Z3048 121),Z7497,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z334,(R Z4556 u107 107),Z334,Z334⟩,⟨(R Z1365 u28 28),(R Z5667 u115 115),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u48 Z2243 48),(R Z7048 u104 104),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3434,(R Z7625 u104 104),Z3434,Z3434⟩⟩,⟨⟨Z641,(R (R Z4817 u76 76) u107 107),Z641,Z641⟩,⟨(R u127 Z1595 127),Z6178,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2507,(R Z7178 u28 28),Z2507,Z2507⟩,Z3658⟩,⟨⟨Z917,Z5252,Z917,Z917⟩,⟨Z1777,Z6765,Z1777,Z1777⟩,⟨Z2745,Z7371,Z2745,Z2745⟩,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4352 u115 115),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5546 u115 115),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2018 71),(R Z6896 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7525 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4602 u107 107) u115 115),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1427,Z5703,Z1427,Z1427⟩,⟨(R u48 Z2259 48),(R Z7080 u16 16),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3519,Z7714,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z723 7),(R Z4841 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1646,Z6366,Z1646,Z1646⟩,⟨(R Z2582 u58 58),Z7216,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3718⟩,⟨⟨(R u20 Z982 20),(R Z5287 u115 115),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1824,Z6794,Z1824,Z1824⟩,⟨(R (R Z2849 u56 56) u63 63),(R (R Z7413 u16 16) u28 28),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩,(R Z3984 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4403 u115 115),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z1193 20),Z5582,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u121 Z2128 121),(R Z6940 u16 16),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3318,(R Z7559 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),Z4685,(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1478,(R (R Z5791 u107 107) u115 115),Z1478,Z1478⟩,⟨(R Z2319 u46 46),Z7100,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3570,(R Z7757 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R (R Z808 u78 78) u112 112),(R Z4877 u76 76),(R (R Z808 u78 78) u112 112),(R (R Z808 u78 78) u112 112)⟩,⟨(R u65 Z1695 65),Z6713,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2625,(R Z7267 u104 104),Z2625,Z2625⟩,Z3775⟩,⟨⟨Z1049,Z5431,Z1049,Z1049⟩,⟨Z1844,Z6814,Z1844,Z1844⟩,⟨(R u57 Z2939 57),(R (R Z7444 u16 16) u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4016 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4027 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1058,Z5439,Z1058,Z1058⟩,⟨Z1853,(R Z6829 u28 28),Z1853,Z1853⟩,⟨(R u57 Z2944 57),(R (R Z7449 u16 16) u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4416,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u120 Z1217 120),(R Z5593 u115 115),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6959,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3328,(R Z7578 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z4702 u115 115),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1490,(R Z5805 u107 107),Z1490,Z1490⟩,⟨Z2328,(R Z7108 u28 28),Z2328,Z2328⟩,⟨Z3589,(R Z7765 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u1 Z817 1),(R Z4890 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1704 65),Z6725,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2635,Z7282,Z2635,Z2635⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4216,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1095,(R Z5475 u107 107),Z1095,Z1095⟩,⟨(R u102 Z1900 102),Z6856,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7478 u16 16),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4478 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1280 121),Z5628,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2188,(R Z7022 u104 104),Z2188,Z2188⟩,⟨Z3385,(R Z7607 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z550,(R Z4801 u76 76),Z550,Z550⟩,⟨(R Z1577 u63 63),Z5986,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u48 Z2408 48),(R Z7153 u104 104),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3620,(R Z7843 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u20 Z877 20),Z5233,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u102 Z1751 102),Z6751,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u120 Z2704 120),(R Z7322 u28 28),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4332,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1125 u118 118),Z5517,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1977,Z6885,Z1977,Z1977⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7506,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4571 u115 115),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1375,(R (R Z5675 u107 107) u115 115),Z1375,Z1375⟩,⟨(R u48 Z2248 48),(R Z7069 u16 16),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3451,(R Z7646 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z651,(R Z4824 u76 76),Z651,Z651⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6254 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),(R (R Z7192 u16 16) u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3690⟩,⟨⟨(R Z964 u84 84),Z5269,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1791,(R Z6779 u16 16),Z1791,Z1791⟩,⟨(R (R Z2766 u118 118) u125 125),Z7386,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3875⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4371,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u71 Z1161 71),(R (R Z5554 u107 107) u115 115),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z6902 u16 16),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u126 Z3209 126),Z7533,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4615 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5762,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2289 u107 107) u112 112),Z7087,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3527,(R Z7735 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4859 u76 76) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1657 u128 128),(R Z6411 u28 28),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2590,Z7223,Z2590,Z2590⟩,Z3737⟩,⟨⟨(R (R u20 Z994 20) u28 28),Z5301,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1829,(R Z6801 u104 104),Z1829,Z1829⟩,⟨(R u127 (R u120 Z2859 120) 127),(R Z7420 u16 16),(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩,(R Z3995 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4036 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1072,Z5446,Z1072,Z1072⟩,⟨Z1860,Z6837,Z1860,Z1860⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7454 u16 16),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R Z270 u38 38),Z4432,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u120 Z1228 120),Z5609,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2163,Z6964,Z2163,Z2163⟩,⟨Z3341,Z7586,Z3341,Z3341⟩⟩,⟨⟨Z500,(R Z4769 u76 76),Z500,Z500⟩,⟨(R Z1498 u125 125),(R Z5823 u115 115),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2336,Z7122,Z2336,Z2336⟩,⟨Z3595,(R Z7782 u104 104),Z3595,Z3595⟩⟩,⟨⟨(R u65 Z843 65),(R Z4899 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1732,Z6735,Z1732,Z1732⟩,⟨Z2668,(R Z7294 u16 16),Z2668,Z2668⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4235 u115 115),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1102 u30 30),Z5482,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1911,(R Z6864 u104 104),Z1911,Z1911⟩,⟨(R u57 Z3020 57),(R Z7486 u16 16),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4490,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5641,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2200,(R Z7038 u16 16),Z2200,Z2200⟩,⟨Z3422,Z7616,Z3422,Z3422⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4807 u76 76),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u127 Z1586 127),(R Z6062 u28 28),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u127 Z2443 127),Z7160,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3642⟩,⟨⟨Z909,Z5239,Z909,Z909⟩,⟨(R u102 Z1756 102),Z6756,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2719,Z7337,Z2719,Z2719⟩,Z3854⟩⟩,⟨⟨⟨Z88,Z4338,Z88,Z88⟩,⟨Z1129,Z5526,Z1129,Z1129⟩,⟨(R u7 Z1987 7),Z6889,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3117,Z7515,Z3117,Z3117⟩⟩,⟨⟨(R u71 Z363 71),Z4576,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1385,Z5683,Z1385,Z1385⟩,⟨Z2252,(R Z7073 u16 16),Z2252,Z2252⟩,⟨Z3456,(R Z7690 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R Z4830 u76 76),(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨Z1634,(R Z6334 u16 16),Z1634,Z1634⟩,⟨(R Z2556 u115 115),(R Z7199 u16 16),(R Z2556 u115 115),(R Z2556 u115 115)⟩,Z3707⟩,⟨⟨(R Z969 u115 115),Z5275,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R (R Z1817 u107 107) u115 115),(R Z6786 u16 16),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨(R u62 Z2777 62),(R (R Z7401 u16 16) u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3879⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4384,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1169 71),(R Z5561 u115 115),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2095 57),(R Z6932 u16 16),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 Z3256 127),(R Z7547 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z431 65),Z4635,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1469 u30 30),(R Z5774 u115 115),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z7091,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3546,(R Z7745 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z748 71),(R Z4864 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1666 1),(R Z6534 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2608 u118 118),Z7242,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3756⟩,⟨⟨Z1028,Z5418,Z1028,Z1028⟩,⟨Z1833,Z6807,Z1833,Z1833⟩,⟨(R u120 Z2911 120),(R (R Z7434 u16 16) u28 28),(R u120 Z2911 120),(R u120 Z2911 120)⟩,(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4196,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1077,Z5452,Z1077,Z1077⟩,⟨(R Z1867 u104 104),(R (R Z6843 u28 28) u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u121 Z2953 121),(R Z7464 u16 16),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4451 u115 115),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5615,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2173,Z6978,Z2173,Z2173⟩,⟨Z3359,(R Z7591 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z519,(R (R Z4775 u76 76) u107 107),Z519,Z519⟩,⟨(R u126 Z1541 126),(R Z5830 u115 115),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2346 u125 125),(R Z7130 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3611,Z7801,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z851 65),(R Z5213 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1739 102),Z6740,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u20 Z2675 20),(R Z7300 u16 16),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4314,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1107,Z5495,Z1107,Z1107⟩,⟨(R u102 Z1959 102),Z6871,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u57 Z3033 57),Z7494,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4506,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1358,(R Z5663 u107 107),Z1358,Z1358⟩,⟨Z2212,Z7045,Z2212,Z2212⟩,⟨Z3428,Z7621,Z3428,Z3428⟩⟩,⟨⟨(R u14 Z609 14),(R Z4813 u76 76),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1591,(R Z6130 u28 28),Z1591,Z1591⟩,⟨(R (R u48 (R (R Z2478 u16 16) u46 46) 48) u64 64),(R Z7166 u104 104),(R (R u48 (R (R Z2478 u16 16) u46 46) 48) u64 64),(R (R u48 (R (R Z2478 u16 16) u46 46) 48) u64 64)⟩,Z3649⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5248,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1765,Z6762,Z1765,Z1765⟩,⟨Z2740,(R (R Z7357 u28 28) u104 104),Z2740,Z2740⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4348,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5542 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1996 7),Z6893,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3123 u128 128),Z7520,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4592 u107 107),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1391,Z5696,Z1391,Z1391⟩,⟨Z2256,(R (R Z7077 u16 16) u104 104),Z2256,Z2256⟩,⟨Z3509,(R Z7695 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u7 Z719 7),(R Z4836 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1640,Z6354,Z1640,Z1640⟩,⟨Z2576,(R Z7205 u28 28),Z2576,Z2576⟩,Z3713⟩,⟨⟨(R u20 Z976 20),(R Z5281 u107 107),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1821,(R Z6790 u16 16),Z1821,Z1821⟩,⟨Z2825,(R Z7407 u16 16),Z2825,Z2825⟩,Z3942⟩⟩,⟨⟨⟨Z194,Z4390,Z194,Z194⟩,⟨(R u71 Z1175 71),Z5573,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2117 121),(R (R Z6936 u16 16) u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7555,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4675 u115 115),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1474,(R Z5781 u115 115),Z1474,Z1474⟩,⟨Z2313,Z7096,Z2313,Z2313⟩,⟨Z3566,(R Z7752 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R (R (R Z4871 u76 76) u107 107) u115 115),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨(R u65 Z1689 65),Z6638,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2619,(R Z7251 u28 28),Z2619,Z2619⟩,Z3762⟩,⟨⟨Z1044,Z5425,Z1044,Z1044⟩,⟨Z1837,Z6811,Z1837,Z1837⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R Z7439 u16 16) u104 104),(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩,(R Z4012 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4206,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1086,(R Z5468 u115 115),Z1086,Z1086⟩,⟨(R Z1893 u38 38),(R Z6847 u28 28),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2961 121),(R Z7472 u16 16),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4464,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1274 121),(R Z5621 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2183,(R Z6994 u28 28),Z2183,Z2183⟩,⟨Z3378,(R Z7595 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4780 u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1556,(R Z5864 u115 115),Z1556,Z1556⟩,⟨(R u126 (R u102 Z2391 102) 126),Z7139,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3616,(R Z7823 u104 104),Z3616,Z3616⟩⟩,⟨⟨Z859,Z5220,Z859,Z859⟩,⟨(R u102 Z1744 102),Z6744,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u20 Z2682 20),(R Z7305 u16 16),(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4322,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1114,Z5509,Z1114,Z1114⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z6878,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7499,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u7 Z335 7),Z4560,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1368,Z5668,Z1368,Z1368⟩,⟨Z2244,Z7049,Z2244,Z2244⟩,⟨Z3437,Z7628,Z3437,Z3437⟩⟩,⟨⟨Z644,(R Z4818 u76 76),Z644,Z644⟩,⟨(R u127 Z1597 127),Z6183,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u57 Z2509 57),Z7182,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3661⟩,⟨⟨(R u20 Z921 20),(R Z5253 u115 115),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1779,Z6766,Z1779,Z1779⟩,⟨Z2757,Z7377,Z2757,Z2757⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4356,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1146 7),Z5547,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),Z6897,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z3181 62),(R (R Z7526 u28 28) u104 104),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4603 u107 107) u115 115),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5755 u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u48 Z2260 48),(R Z7081 u16 16),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3521,Z7716,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z725 7),(R Z4843 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1649,Z6374,Z1649,Z1649⟩,⟨(R Z2584 u58 58),(R Z7217 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3719⟩,⟨⟨(R u20 Z983 20),Z5288,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1825,Z6795,Z1825,Z1825⟩,⟨(R Z2851 u63 63),(R Z7416 u16 16),(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R Z3990 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4404 u115 115),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z1194 20),Z5588,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R Z2131 u107 107),(R (R Z6941 u16 16) u104 104),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3319,Z7562,Z3319,Z3319⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z4687,(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1481,(R Z5792 u107 107),Z1481,Z1481⟩,⟨(R Z2320 u46 46),Z7101,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3572,(R Z7758 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R (R Z4878 u76 76) u115 115),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨(R u65 Z1698 65),Z6714,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2629,(R Z7278 u104 104),Z2629,Z2629⟩,Z3776⟩,⟨⟨Z1050,Z5433,Z1050,Z1050⟩,⟨Z1846,Z6815,Z1846,Z1846⟩,⟨(R u57 Z2940 57),(R (R Z7445 u16 16) u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4018 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4028 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1064,Z5441,Z1064,Z1064⟩,⟨Z1854,Z6832,Z1854,Z1854⟩,⟨(R u57 Z2945 57),(R (R Z7450 u16 16) u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z247,Z4422,Z247,Z247⟩,⟨Z1222,Z5594,Z1222,Z1222⟩,⟨(R (R Z2159 u46 46) u58 58),Z6960,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3333,Z7581,Z3333,Z3333⟩⟩,⟨⟨Z494,(R Z4703 u115 115),Z494,Z494⟩,⟨(R Z1495 u125 125),(R (R Z5807 u107 107) u115 115),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2330,Z7112,Z2330,Z2330⟩,⟨Z3591,(R Z7766 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u1 Z819 1),(R Z4892 u76 76),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1706,Z6731,Z1706,Z1706⟩,⟨Z2637,(R Z7285 u104 104),Z2637,Z2637⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4220 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1097 u30 30),(R (R Z5476 u107 107) u115 115),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u102 Z1902 102),(R Z6858 u104 104),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7479 u16 16) u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4480 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1282 u90 90),Z5630,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2194,Z7025,Z2194,Z2194⟩,⟨Z3386,Z7608,Z3386,Z3386⟩⟩,⟨⟨Z555,(R Z4803 u76 76),Z555,Z555⟩,⟨(R Z1579 u63 63),(R Z5990 u28 28),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2412,Z7154,Z2412,Z2412⟩,⟨Z3632,(R Z7844 u104 104),Z3632,Z3632⟩⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z5235,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1752,Z6752,Z1752,Z1752⟩,⟨Z2706,Z7325,Z2706,Z2706⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4334 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1126 u118 118),Z5522,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1981 7),(R Z6886 u16 16),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7508,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4572 u115 115),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1376,(R Z5676 u107 107),Z1376,Z1376⟩,⟨(R u48 Z2249 48),(R Z7070 u16 16),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3452,(R Z7673 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u14 Z657 14),(R Z4826 u76 76),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z6310 u16 16) u28 28),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),(R Z7195 u16 16),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3691⟩,⟨⟨(R (R Z966 u84 84) u115 115),Z5271,(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨(R Z1813 u107 107),(R Z6780 u16 16),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7387,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3876⟩⟩,⟨⟨⟨Z163,Z4374,Z163,Z163⟩,⟨(R u71 Z1163 71),(R Z5555 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2083,Z6911,Z2083,Z2083⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z7539,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4616 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5763 u115 115),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),Z7088,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3530,(R Z7737 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z742 71),(R Z4860 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1658 u128 128),Z6434,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2596,Z7225,Z2596,Z2596⟩,Z3739⟩,⟨⟨(R (R u20 Z996 20) u28 28),(R Z5303 u115 115),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1830,Z6802,Z1830,Z1830⟩,⟨(R u127 (R u120 Z2860 120) 127),(R Z7421 u16 16),(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩,(R Z3996 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4042 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1073,Z5448,Z1073,Z1073⟩,⟨Z1864,(R Z6840 u28 28),Z1864,Z1864⟩,⟨(R u121 Z2949 121),(R Z7455 u16 16),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4435 u107 107),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1229 u84 84),Z5611,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2164,Z6965,Z2164,Z2164⟩,⟨Z3351,(R Z7588 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z503,(R Z4770 u76 76),Z503,Z503⟩,⟨(R Z1499 u125 125),Z5824,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2342 u125 125),(R Z7123 u104 104),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3596,Z7784,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z845 65),Z5209,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1734 u38 38),Z6737,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2669,(R Z7295 u16 16),Z2669,Z2669⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4246,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1103,Z5484,Z1103,Z1103⟩,⟨Z1923,Z6865,Z1923,Z1923⟩,⟨(R u57 Z3021 57),Z7489,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4491,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5643 u115 115),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2204,Z7040,Z2204,Z2204⟩,⟨Z3424,(R Z7618 u104 104),Z3424,Z3424⟩⟩,⟨⟨Z599,(R (R Z4808 u76 76) u115 115),Z599,Z599⟩,⟨(R u127 Z1588 127),(R Z6110 u16 16),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R Z2449 u107 107) u112 112),Z7162,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3644⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5241,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u102 Z1757 102),Z6758,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2722,Z7347,Z2722,Z2722⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4339,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5527 u115 115),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1990 7),Z6890,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3118 u128 128),Z7516,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u71 Z365 71),Z4582,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1388,Z5685,Z1388,Z1388⟩,⟨(R u48 Z2253 48),(R Z7074 u16 16),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3458,(R Z7691 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46),(R Z4832 u76 76),(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46)⟩,⟨Z1635,(R Z6335 u16 16),Z1635,Z1635⟩,⟨Z2560,(R Z7200 u16 16),Z2560,Z2560⟩,Z3708⟩,⟨⟨(R u20 Z971 20),(R Z5277 u107 107),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1818,(R Z6787 u16 16),Z1818,Z1818⟩,⟨(R u62 Z2781 62),(R Z7404 u16 16),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4386 u107 107),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u71 Z1171 71),Z5562,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2097 57),(R Z6933 u16 16),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u127 Z3257 127),Z7548,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z436,Z4636,Z436,Z436⟩,⟨(R Z1470 u30 30),Z5775,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2294 u76 76) u112 112),Z7092,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3550,(R (R Z7749 u28 28) u104 104),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z749 71),(R Z4866 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1672 1),(R (R Z6550 u28 28) u104 104),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2611 u118 118),Z7244,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3758⟩,⟨⟨Z1032,Z5419,Z1032,Z1032⟩,⟨Z1834,(R Z6808 u28 28),Z1834,Z1834⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R Z7436 u16 16),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩,(R Z4004 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4199,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1079,(R Z5464 u107 107),Z1079,Z1079⟩,⟨(R Z1869 u104 104),(R Z6844 u28 28),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u121 Z2955 121),(R Z7465 u16 16),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4452 u115 115),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5617 u107 107),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2175,(R Z6982 u28 28),Z2175,Z2175⟩,⟨Z3372,(R (R Z7592 u28 28) u104 104),Z3372,Z3372⟩⟩,⟨⟨Z531,(R Z4776 u76 76),Z531,Z531⟩,⟨(R (R Z1547 u78 78) u90 90),Z5833,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R Z2347 u125 125),(R Z7131 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3613,(R Z7808 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z853 65),Z5216,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1740,Z6741,Z1740,Z1740⟩,⟨(R u20 Z2676 20),(R Z7301 u16 16),(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3809⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4315,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1108,Z5497,Z1108,Z1108⟩,⟨(R u102 Z1968 102),Z6872,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u57 Z3034 57),Z7495,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4508,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1363 u28 28),Z5664,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2213,Z7046,Z2213,Z2213⟩,⟨Z3430,Z7622,Z3430,Z3430⟩⟩,⟨⟨Z625,(R Z4814 u76 76),Z625,Z625⟩,⟨(R u127 Z1592 127),Z6154,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R u48 (R Z2479 u16 16) 48) u64 64),Z7168,(R (R u48 (R Z2479 u16 16) 48) u64 64),(R (R u48 (R Z2479 u16 16) 48) u64 64)⟩,Z3651⟩,⟨⟨(R Z915 u90 90),(R Z5249 u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1766,Z6763,Z1766,Z1766⟩,⟨Z2741,(R Z7359 u28 28),Z2741,Z2741⟩,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4350 u115 115),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1141 7),Z5543,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1997 7),Z6894,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7522 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4598 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1392,(R Z5698 u115 115),Z1392,Z1392⟩,⟨Z2257,(R Z7078 u16 16),Z2257,Z2257⟩,⟨Z3512,Z7699,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z720 7),(R Z4839 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1643,Z6358,Z1643,Z1643⟩,⟨Z2579,Z7209,Z2579,Z2579⟩,Z3715⟩,⟨⟨(R u20 Z977 20),(R Z5283 u107 107),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1822,(R Z6791 u16 16),Z1822,Z1822⟩,⟨Z2837,(R Z7409 u16 16),Z2837,Z2837⟩,(R Z3982 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4391,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1182,Z5575,Z1182,Z1182⟩,⟨(R u121 Z2119 121),(R Z6938 u16 16),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7556,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u26 Z456 26),(R Z4676 u115 115),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1475,Z5784,Z1475,Z1475⟩,⟨(R Z2316 u46 46),(R Z7097 u28 28),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3568,(R Z7753 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u112 112),(R (R Z4872 u76 76) u107 107),(R (R (R Z806 u76 76) u78 78) u112 112),(R (R (R Z806 u76 76) u78 78) u112 112)⟩,⟨(R u65 Z1692 65),(R Z6674 u104 104),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2620,(R Z7253 u28 28),Z2620,Z2620⟩,Z3763⟩,⟨⟨Z1046,(R Z5426 u115 115),Z1046,Z1046⟩,⟨Z1838,Z6812,Z1838,Z1838⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R Z7440 u16 16),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩,(R (R Z4014 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4207,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1088,Z5469,Z1088,Z1088⟩,⟨(R Z1894 u38 38),Z6850,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z2962 121),(R (R Z7474 u16 16) u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4473,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1276 121),(R Z5623 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2185,(R Z6995 u28 28),Z2185,Z2185⟩,⟨Z3380,(R Z7596 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4782 u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1564,Z5963,Z1564,Z1564⟩,⟨Z2401,Z7141,Z2401,Z2401⟩,⟨Z3617,(R Z7825 u104 104),Z3617,Z3617⟩⟩,⟨⟨Z864,Z5225,Z864,Z864⟩,⟨Z1746,Z6746,Z1746,Z1746⟩,⟨(R u20 Z2686 20),Z7309,(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4324,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1116,Z5511,Z1116,Z1116⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z6879,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨Z3071,Z7500,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z337 7),Z4566,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1372,Z5670,Z1372,Z1372⟩,⟨Z2245,Z7055,Z2245,Z2245⟩,⟨Z3439,(R Z7633 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R Z646 u78 78),(R Z4820 u76 76),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u127 Z1598 127),(R Z6194 u28 28),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u57 Z2512 57),(R Z7188 u16 16),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3663⟩,⟨⟨(R u20 Z924 20),Z5254,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1787,(R Z6769 u28 28),Z1787,Z1787⟩,⟨Z2758,(R Z7383 u104 104),Z2758,Z2758⟩,Z3868⟩⟩,⟨⟨⟨Z141,Z4362,Z141,Z141⟩,⟨(R u7 Z1148 7),Z5549,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2021 71),Z6898,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R Z7527 u28 28),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4604 u107 107) u115 115),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5756 u107 107) u115 115),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u48 Z2261 48),Z7082,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3522,Z7721,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4844 u76 76) u115 115),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1654 u128 128),(R Z6382 u104 104),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2585 u58 58),Z7220,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3722⟩,⟨⟨(R u20 Z986 20),Z5290,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1826,(R Z6796 u28 28),Z1826,Z1826⟩,⟨(R u127 (R u120 Z2853 120) 127),(R Z7417 u16 16),(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩,(R Z3991 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4408,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1206 u56 56),(R Z5589 u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2136,(R Z6942 u16 16),Z2136,Z2136⟩,⟨Z3321,Z7566,Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),Z4688,(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1484,(R Z5794 u107 107),Z1484,Z1484⟩,⟨Z2322,(R Z7102 u104 104),Z2322,Z2322⟩,⟨Z3574,(R (R Z7759 u28 28) u104 104),Z3574,Z3574⟩⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u112 112),(R Z4879 u76 76),(R (R (R Z810 u76 76) u78 78) u112 112),(R (R (R Z810 u76 76) u78 78) u112 112)⟩,⟨(R u65 Z1700 65),(R Z6716 u16 16),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2630,Z7279,Z2630,Z2630⟩,Z3778⟩,⟨⟨Z1051,(R Z5434 u107 107),Z1051,Z1051⟩,⟨Z1847,Z6816,Z1847,Z1847⟩,⟨(R u57 Z2941 57),(R (R Z7446 u16 16) u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4019 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4030 u76 76) u115 115),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1067,Z5444,Z1067,Z1067⟩,⟨Z1858,Z6833,Z1858,Z1858⟩,⟨(R u57 Z2946 57),(R (R Z7451 u16 16) u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u14 Z261 14),Z4423,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u120 Z1223 120),Z5596,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6961 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3337,Z7582,Z3337,Z3337⟩⟩,⟨⟨Z497,(R Z4704 u115 115),Z497,Z497⟩,⟨(R Z1496 u125 125),(R (R Z5809 u107 107) u115 115),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2332,Z7114,Z2332,Z2332⟩,⟨Z3593,(R Z7767 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4894 u76 76) u115 115),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,(R Z6733 u16 16),Z1712,Z1712⟩,⟨Z2639,Z7288,Z2639,Z2639⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4224,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1098 u30 30),(R Z5477 u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u102 Z1903 102),Z6859,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7481 u16 16) u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4484,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5638 u115 115),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2196,Z7026,Z2196,Z2196⟩,⟨Z3388,(R Z7613 u104 104),Z3388,Z3388⟩⟩,⟨⟨Z561,(R (R Z4804 u76 76) u107 107),Z561,Z561⟩,⟨Z1580,Z6006,Z1580,Z1580⟩,⟨(R Z2427 u63 63),Z7156,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3633⟩,⟨⟨(R u26 Z882 26),Z5237,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1754,Z6753,Z1754,Z1754⟩,⟨(R u120 Z2709 120),Z7326,(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4335 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1127 u118 118),(R Z5523 u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1984 7),Z6887,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3105,(R Z7512 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u71 Z361 71),Z4574,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1377,(R Z5678 u107 107),Z1377,Z1377⟩,⟨Z2250,(R Z7071 u16 16),Z2250,Z2250⟩,⟨Z3454,Z7674,Z3454,Z3454⟩⟩,⟨⟨(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46),(R Z4828 u76 76),(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z6322 u16 16),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2550 121),(R Z7196 u16 16),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3694⟩,⟨⟨(R (R Z967 u84 84) u115 115),(R Z5272 u115 115),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R (R Z1815 u107 107) u115 115),(R Z6782 u16 16),(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7398 u16 16),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3877⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4376,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1165 71),(R Z5557 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2086 57),Z6919,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u127 Z3254 127),(R Z7541 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4630 u115 115),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1447,Z5764,Z1447,Z1447⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z7089,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3531,(R Z7741 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z745 71),(R Z4862 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1659,Z6510,Z1659,Z1659⟩,⟨Z2602,(R Z7228 u28 28),Z2602,Z2602⟩,Z3741⟩,⟨⟨Z1023,(R Z5305 u115 115),Z1023,Z1023⟩,⟨Z1831,Z6804,Z1831,Z1831⟩,⟨(R u127 Z2865 127),(R Z7427 u16 16),(R u127 Z2865 127),(R u127 Z2865 127)⟩,(R Z3998 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4043 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1075,(R Z5449 u115 115),Z1075,Z1075⟩,⟨(R Z1865 u104 104),(R Z6841 u28 28),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u121 Z2951 121),(R Z7461 u16 16),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u102 Z289 102),Z4447,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1235,(R Z5612 u115 115),Z1235,Z1235⟩,⟨Z2166,(R Z6972 u28 28),Z2166,Z2166⟩,⟨Z3352,(R Z7589 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z514,(R Z4772 u76 76),Z514,Z514⟩,⟨(R u126 Z1530 126),Z5826,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2344 u125 125),Z7124,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3608,(R Z7798 u104 104),Z3608,Z3608⟩⟩,⟨⟨(R u65 Z847 65),Z5210,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1735 u38 38),(R Z6738 u28 28),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u20 Z2670 20),(R (R Z7297 u16 16) u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4247,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1104,Z5486,Z1104,Z1104⟩,⟨(R u102 Z1955 102),Z6867,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u57 Z3022 57),Z7490,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4494 u115 115),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1341,(R Z5645 u115 115),Z1341,Z1341⟩,⟨Z2207,Z7041,Z2207,Z2207⟩,⟨Z3425,Z7619,Z3425,Z3425⟩⟩,⟨⟨(R u14 Z602 14),(R Z4809 u76 76),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u127 Z1589 127),(R Z6111 u16 16),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u48 Z2459 48),(R Z7163 u104 104),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3645⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5242 u115 115),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1758,(R Z6759 u104 104),Z1758,Z1758⟩,⟨Z2729,(R Z7355 u28 28),Z2729,Z2729⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4340,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),Z5528,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1992 7),(R Z6891 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3119 u128 128),(R Z7517 u104 104),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u71 Z366 71),Z4583,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1389,(R Z5693 u115 115),Z1389,Z1389⟩,⟨(R u48 Z2254 48),(R Z7075 u16 16),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3501,(R (R Z7692 u28 28) u104 104),Z3501,Z3501⟩⟩,⟨⟨Z705,(R (R Z4833 u76 76) u115 115),Z705,Z705⟩,⟨Z1637,Z6350,Z1637,Z1637⟩,⟨Z2572,Z7202,Z2572,Z2572⟩,Z3710⟩,⟨⟨(R u20 Z973 20),(R Z5279 u107 107),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1819,(R (R Z6788 u16 16) u104 104),Z1819,Z1819⟩,⟨(R u62 Z2790 62),(R Z7405 u16 16),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3915⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4387 u107 107),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1172 71),Z5564,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2099 57),(R Z6934 u16 16),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7550,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z440,Z4643,Z440,Z440⟩,⟨(R Z1471 u30 30),Z5777,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2295,Z7093,Z2295,Z2295⟩,⟨Z3563,(R Z7750 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4868 u76 76) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1674 1),(R Z6554 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2612 u118 118),Z7246,(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3759⟩,⟨⟨Z1038,Z5421,Z1038,Z1038⟩,⟨Z1835,Z6809,Z1835,Z1835⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z7437 u16 16),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,(R Z4010 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4200,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1082,Z5465,Z1082,Z1082⟩,⟨(R Z1870 u104 104),(R Z6845 u28 28),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u121 Z2956 121),(R (R Z7469 u16 16) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4455,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5619 u107 107),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2177,Z6986,Z2177,Z2177⟩,⟨Z3373,(R Z7593 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z540 u76 76),(R Z4778 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1553,(R Z5855 u115 115),Z1553,Z1553⟩,⟨(R u126 Z2380 126),(R (R Z7132 u28 28) u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3614,(R Z7810 u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z854 65),(R Z5217 u115 115),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1741,Z6742,Z1741,Z1741⟩,⟨Z2680,(R (R Z7302 u16 16) u104 104),Z2680,Z2680⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4316,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1110,(R Z5501 u115 115),Z1110,Z1110⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),(R Z6874 u104 104),(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7496 u104 104),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4554 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1364 u28 28),Z5666,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2242,Z7047,Z2242,Z2242⟩,⟨Z3433,(R Z7623 u104 104),Z3433,Z3433⟩⟩,⟨⟨Z638,(R Z4816 u76 76),Z638,Z638⟩,⟨(R u127 Z1594 127),Z6155,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R u48 (R (R Z2480 u16 16) u46 46) 48) u64 64),Z7175,(R (R u48 (R (R Z2480 u16 16) u46 46) 48) u64 64),(R (R u48 (R (R Z2480 u16 16) u46 46) 48) u64 64)⟩,Z3656⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5250,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1773,(R Z6764 u16 16),Z1773,Z1773⟩,⟨Z2744,Z7364,Z2744,Z2744⟩,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4351 u115 115),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1143 7),Z5545,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2016 71),Z6895,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7524 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4600 u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1393,(R Z5700 u115 115),Z1393,Z1393⟩,⟨Z2258,(R Z7079 u16 16),Z2258,Z2258⟩,⟨Z3517,Z7712,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4840 u76 76) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1644,(R Z6362 u28 28),Z1644,Z1644⟩,⟨(R Z2581 u58 58),(R Z7210 u104 104),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3716⟩,⟨⟨(R u20 Z980 20),Z5286,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1823,Z6793,Z1823,Z1823⟩,⟨Z2838,(R Z7412 u16 16),Z2838,Z2838⟩,(R Z3983 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4400,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z1183 20),(R Z5579 u115 115),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u121 Z2126 121),(R Z6939 u16 16),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3317,(R Z7557 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),Z4680,(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨Z1476,(R Z5790 u107 107),Z1476,Z1476⟩,⟨(R Z2318 u46 46),Z7099,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3569,(R (R Z7754 u28 28) u104 104),Z3569,Z3569⟩⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u112 112),(R (R Z4874 u76 76) u107 107),(R (R (R Z807 u76 76) u78 78) u112 112),(R (R (R Z807 u76 76) u78 78) u112 112)⟩,⟨(R u65 Z1694 65),Z6695,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,(R Z7254 u28 28),Z2623,Z2623⟩,Z3764⟩,⟨⟨Z1047,Z5429,Z1047,Z1047⟩,⟨Z1842,(R Z6813 u104 104),Z1842,Z1842⟩,⟨(R u57 Z2938 57),(R Z7442 u16 16),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4015 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4208,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1089,Z5471,Z1089,Z1089⟩,⟨(R u102 Z1898 102),Z6852,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u121 Z2963 121),(R Z7476 u16 16),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4474,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1277 121),Z5626,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2186,(R (R Z6996 u28 28) u104 104),Z2186,Z2186⟩,⟨Z3382,Z7599,Z3382,Z3382⟩⟩,⟨⟨(R Z545 u107 107),(R Z4799 u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1565,Z5974,Z1565,Z1565⟩,⟨(R u48 Z2402 48),Z7145,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3618,Z7827,Z3618,Z3618⟩⟩,⟨⟨(R u26 (R u20 Z866 20) 26),Z5227,(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨(R u102 Z1749 102),(R Z6749 u16 16),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R Z2687 u56 56),Z7314,(R Z2687 u56 56),(R Z2687 u56 56)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4330,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1119,Z5513,Z1119,Z1119⟩,⟨(R (R u102 Z1975 102) u118 118),Z6880,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7501,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4568,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1373,(R Z5672 u107 107),Z1373,Z1373⟩,⟨Z2246,Z7062,Z2246,Z2246⟩,⟨Z3445,Z7637,Z3445,Z3445⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4821 u76 76) u115 115),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1600,Z6219,Z1600,Z1600⟩,⟨(R u57 Z2518 57),(R Z7189 u16 16),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3665⟩,⟨⟨(R u20 Z926 20),Z5256,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1788,Z6770,Z1788,Z1788⟩,⟨Z2761,Z7384,Z2761,Z2761⟩,Z3873⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4364,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u7 Z1149 7),(R Z5551 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2022 71),Z6899,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3205 126),(R Z7529 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4608 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5757 u107 107),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2262,Z7084,Z2262,Z2262⟩,⟨Z3524,(R Z7723 u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z736 71),(R Z4845 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1655 u128 128),Z6406,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2586 u58 58),Z7221,(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3733⟩,⟨⟨(R u20 Z989 20),(R Z5298 u115 115),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1827,Z6799,Z1827,Z1827⟩,⟨(R u120 Z2854 120),(R (R Z7418 u16 16) u104 104),(R u120 Z2854 120),(R u120 Z2854 120)⟩,(R Z3992 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4414,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1210,Z5590,Z1210,Z1210⟩,⟨Z2145,(R Z6949 u28 28),Z2145,Z2145⟩,⟨Z3323,(R Z7568 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4695 u115 115),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1485,(R (R Z5802 u107 107) u115 115),Z1485,Z1485⟩,⟨Z2323,Z7103,Z2323,Z2323⟩,⟨Z3575,(R (R Z7761 u28 28) u104 104),Z3575,Z3575⟩⟩,⟨⟨Z811,(R Z4881 u76 76),Z811,Z811⟩,⟨(R u65 Z1701 65),Z6718,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2632,Z7280,Z2632,Z2632⟩,Z3780⟩,⟨⟨Z1053,Z5435,Z1053,Z1053⟩,⟨Z1848,Z6817,Z1848,Z1848⟩,⟨(R u57 Z2942 57),(R (R Z7447 u16 16) u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4020 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32220 ok32220)
