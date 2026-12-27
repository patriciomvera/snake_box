import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s37547 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3441021) (lf 1044957169273520148) (lf 155653)) (node (lf 125905692565667) (lf 123151745187880) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829040083011) (lf 15301640250) (lf 58829040083011) (lf 58829040083011)) (node (lf 7449976881) (lf 1130507971886301232) (lf 7449976881) (lf 7449976881))) (node (node (lf 42334217805837) (lf 6040223755) (lf 1044957169407737878) (lf 42334217805837)) (node (lf 130304007577741) (lf 16643981352) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858317001) (lf 126457528238156) (lf 114912858317001) (lf 114912858317001)) (node (lf 1711434936395595868) (lf 738671705165299720) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 3556941843) (lf 1106010) (lf 1044926384021225508) (lf 3556941843)) (node (lf 101717107957911) (lf 9150611975841031946284) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241755165) (lf 138000118136840) (lf 6241755165) (lf 6241755165)) (node (lf 3293473) (lf 909820588183601160) (lf 3293473) (lf 3293473))) (node (node (lf 103914386186381) (lf 85767947239452) (lf 936845484885573680) (lf 103914386186381)) (node (lf 4765294659) (lf 1026920777309962294) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777123) (lf 1130496975293464602) (lf 131407277777123) (lf 131407277777123)) (node (lf 3391821) (lf 909804095509102604) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1597575) (lf 10469212171) (lf 6125057705276382412822) (lf 1597575)) (node (lf 127005875298467) (lf 5771837480) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921869) (lf 1026926274868363328) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056439) (lf 122058139721822) (lf 2056439) (lf 2056439))) (node (node (lf 253969) (lf 105557411708939) (lf 101166075904032) (lf 253969)) (node (lf 4228243495) (lf 819749695953223724) (lf 4228243495) (lf 4228243495)) (node (lf 6107586627) (lf 15301640278) (lf 6107586627) (lf 6107586627)) (node (lf 3227907) (lf 101165136265224) (lf 3227907) (lf 3227907))) (node (node (lf 100065692762246) (lf 16643981319) (lf 1071946878650187812) (lf 100065692762246)) (node (lf 9076653868811560468630) (lf 112155286782004) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690018385) (lf 137998104789004) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391789) (lf 118759604551688) (lf 3391789) (lf 3391789))) (node (node (lf 6375858207) (lf 918820091930968092) (lf 909835988728627270) (lf 6375858207)) (node (lf 55530505150531) (lf 100061598629942) (lf 55530505150531) (lf 55530505150531)) (node (lf 9076870068535266164902) (lf 16845832224) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277151) (lf 8781442889593360089100) (lf 3277151) (lf 3277151)))) (node (node (node (lf 2483200005) (lf 125351036780555) (lf 7969759134248457289750) (lf 2483200005)) (node (lf 58827831877675) (lf 12885426216) (lf 58827831877675) (lf 58827831877675)) (node (lf 1062963875027697804) (lf 112163608428616) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8121147447) (lf 1130525565549002822) (lf 8121147447) (lf 8121147447))) (node (node (lf 927828394321723526) (lf 900825487650652224) (lf 96761587040288) (lf 927828394321723526)) (node (lf 105564995944592) (lf 864785692227010604) (lf 105564995944592) (lf 105564995944592)) (node (lf 103367511432038939215151126) (lf 8486529217773582450784) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178765) (lf 90162369658888) (lf 3178765) (lf 3178765))) (node (node (lf 1261056276323008520) (lf 774704901304713244) (lf 7969786164642314584102) (lf 1261056276323008520)) (node (lf 12684992669) (lf 109957203165236) (lf 12684992669) (lf 12684992669)) (node (lf 6913040483) (lf 1130494775867523092) (lf 6913040483) (lf 6913040483)) (node (lf 3522871) (lf 972888576092618760) (lf 3522871) (lf 3522871))) (node (node (lf 87046201075363972919820304) (lf 10469720092) (lf 936857579513495620) (lf 87046201075363972919820304)) (node (lf 127007083520195) (lf 125356540198966) (lf 127007083520195) (lf 127007083520195)) (node (lf 109412288176133265261609002) (lf 1130507971080994852) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3359083) (lf 7674521155976508391444) (lf 3359083) (lf 3359083)))) (node (node (node (lf 40134925950981) (lf 94564040146951) (lf 891795194289618966) (lf 40134925950981)) (node (lf 26941055082509) (lf 125351037190184) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966989007) (lf 1026932871938097228) (lf 14966989007) (lf 14966989007)) (node (lf 141303956185305) (lf 138004683096174) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1543675923) (lf 13690830859) (lf 122052099473440) (lf 1543675923)) (node (lf 1387172460461703188) (lf 1008900880974135340) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 136904298930377) (lf 16845283360) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326231) (lf 90164517175304) (lf 3326231) (lf 3326231))) (node (node (lf 85772310036618) (lf 1008892084880834588) (lf 1044953871946547238) (lf 85772310036618)) (node (lf 1441187619047604256) (lf 126450683002932) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 128108474425509) (lf 1130496975025029142) (lf 128108474425509) (lf 128108474425509)) (node (lf 3522881) (lf 6272568601973985820684) (lf 3522881) (lf 3522881))) (node (node (lf 15235080355) (lf 918828887084204072) (lf 1044957172628963398) (lf 15235080355)) (node (lf 48933166948361) (lf 1008918473160097850) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906480301) (lf 1130525563401519142) (lf 15906480301) (lf 15906480301)) (node (lf 3391859) (lf 6494001592850987663380) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 286731) (lf 3383707) (lf 738672804677025814) (lf 286731)) (node (lf 1026915284114751620) (lf 426024) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99739700883462732043010058) (lf 16643981370) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1657385143260282928) (lf 936845487771353136) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 81000834017453136398098442) (lf 425991) (lf 747682203089240090) (lf 81000834017453136398098442)) (node (lf 8707709976289488486564) (lf 900814488306352172) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724066449) (lf 123151745499222) (lf 114912724066449) (lf 114912724066449)) (node (lf 2105581) (lf 81368424022024) (lf 2105581) (lf 2105581))) (node (node (lf 10182836931262867980292) (lf 1117015861950873696) (lf 7305703376888051138596) (lf 10182836931262867980292)) (node (lf 135802102669463) (lf 1116987273641803820) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232909938767) (lf 16844881928) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162407) (lf 101166881308680) (lf 3162407) (lf 3162407))) (node (node (lf 846763051944411276) (lf 864776896133988380) (lf 1044943977012838448) (lf 846763051944411276)) (node (lf 6644359235) (lf 7379562420672666271798) (lf 6644359235) (lf 6644359235)) (node (lf 131407277777063) (lf 137999044608026) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211601) (lf 8191093036038052151308) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1335443) (lf 9328558120) (lf 7969732112650693017622) (lf 1335443)) (node (lf 126456052375686) (lf 7114014760) (lf 126456052375686) (lf 126456052375686)) (node (lf 59928820162629) (lf 1008911876761583680) (lf 59928820162629) (lf 59928820162629)) (node (lf 2056419) (lf 1130512370872401982) (lf 2056419) (lf 2056419))) (node (node (lf 647199) (lf 112159514787898) (lf 972867685371379744) (lf 647199)) (node (lf 35737416622121) (lf 9150404810258172526636) (lf 35737416622121) (lf 35737416622121)) (node (lf 14564352149) (lf 868438) (lf 14564352149) (lf 14564352149)) (node (lf 3318163) (lf 909809593067159560) (lf 3318163) (lf 3318163))) (node (node (lf 1543675913) (lf 774704900767809564) (lf 7969930278730879074340) (lf 1543675913)) (node (lf 16644513974) (lf 125351036928052) (lf 16644513974) (lf 16644513974)) (node (lf 53332287299617) (lf 1130500272888872972) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178801) (lf 972881979022753800) (lf 3178801) (lf 3178801))) (node (node (lf 12819095703) (lf 112160655638556) (lf 127556637884486) (lf 12819095703)) (node (lf 97926681079912863791333380) (lf 100062672371766) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136904835915977) (lf 138002265882656) (lf 136904835915977) (lf 136904835915977)) (node (lf 3440993) (lf 1071933684510654476) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074183301) (lf 136348502523944) (lf 7674638250666331865110) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 1008918473160097832) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465227) (lf 109958277054536) (lf 5436465227) (lf 5436465227)) (node (lf 16712130791) (lf 1130525565817438282) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288473613) (lf 12886007872) (lf 104465953177632) (lf 3288473613)) (node (lf 1466419) (lf 105564659515436) (lf 1466419) (lf 1466419)) (node (lf 66526963769431) (lf 126458870415456) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293453) (lf 104457765650440) (lf 3293453) (lf 3293453))) (node (node (lf 50031738724379) (lf 774704903586414620) (lf 891813892429758502) (lf 50031738724379)) (node (lf 96111964126363120197550110) (lf 13422362676) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7181492323) (lf 1130507970007253012) (lf 7181492323) (lf 7181492323)) (node (lf 3473723) (lf 999913472794427400) (lf 3473723) (lf 3473723))) (node (node (lf 3422855203) (lf 9150593952646429409308) (lf 972891874627551300) (lf 3422855203)) (node (lf 1035937878814244998) (lf 136351656640566) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 893035) (lf 1130525563267301412) (lf 893035) (lf 893035)) (node (lf 3539307) (lf 6125012668180596998164) (lf 3539307) (lf 3539307)))) (node (node (node (lf 79791760605864921497911300) (lf 11543085067) (lf 127553415708694) (lf 79791760605864921497911300)) (node (lf 11068532857727317475340) (lf 1026943867054456872) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040714443) (lf 1008918473160212556) (lf 16040714443) (lf 16040714443)) (node (lf 1153058410315186392) (lf 76967961526280) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 3422773267) (lf 123154362794070) (lf 999907975236206624) (lf 3422773267)) (node (lf 34638307680295) (lf 1116987273641639980) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232909905947) (lf 138001460928574) (lf 52232909905947) (lf 52232909905947)) (node (lf 3522841) (lf 999889283538255880) (lf 3522841) (lf 3522841))) (node (node (lf 18143888236557) (lf 7084369465202851627036) (lf 7969903260431649685546) (lf 18143888236557)) (node (lf 106115691421881) (lf 737332) (lf 106115691421881) (lf 106115691421881)) (node (lf 127558718603428) (lf 137998776172566) (lf 127558718603428) (lf 127558718603428)) (node (lf 3195205) (lf 8781325796003048243212) (lf 3195205) (lf 3195205))) (node (node (lf 1351717) (lf 1026915279751708712) (lf 8781650089261079969866) (lf 1351717)) (node (lf 128107132035271) (lf 6040502330) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449960527) (lf 138001058709546) (lf 7449960527) (lf 7449960527)) (node (lf 3375481) (lf 936849887495585812) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 77978150488493595035746308) (lf 819740903416971292) (lf 855766396733489174) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 918834384642424872) (lf 1368103) (lf 1368103)) (node (lf 927853687049044106) (lf 918839883140268096) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974947) (lf 1130534360165761072) (lf 974947) (lf 974947))) (node (node (lf 112710479093893) (lf 100064886734902) (lf 891813891624452122) (lf 112710479093893)) (node (lf 8707709976289488437388) (lf 1008900880973856812) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 941365585509941392) (lf 737366) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17249018081) (lf 999880487445102600) (lf 17249018081) (lf 17249018081))) (node (node (lf 1237015) (lf 15301927012) (lf 1044931881579446308) (lf 1237015)) (node (lf 105015642742935) (lf 918834384642424884) (lf 105015642742935) (lf 105015642742935)) (node (lf 123160269275294) (lf 138003205521416) (lf 123160269275294) (lf 123160269275294)) (node (lf 3309863) (lf 972874282441244680) (lf 3309863) (lf 3309863))) (node (node (lf 2214846487) (lf 105563585773596) (lf 1071984266475061296) (lf 2214846487)) (node (lf 13624729795) (lf 900819986804178998) (lf 13624729795) (lf 13624729795)) (node (lf 127008828350631) (lf 1130522264061280282) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424599) (lf 7453250294686092181516) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1089541) (lf 105557411561483) (lf 6494001593950499291158) (lf 1089541)) (node (lf 26940786663433) (lf 918839882200645672) (lf 26940786663433) (lf 26940786663433)) (node (lf 100344827939109294114947140) (lf 126456722931776) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1859763) (lf 138004280098878) (lf 1859763) (lf 1859763))) (node (node (lf 1187975) (lf 6040272907) (lf 101166210138144) (lf 1187975)) (node (lf 4362477613) (lf 1008900880973905964) (lf 4362477613) (lf 4362477613)) (node (lf 1720468) (lf 1117015860944044122) (lf 1720468) (lf 1720468)) (node (lf 3482023) (lf 127553415331848) (lf 3482023) (lf 3482023))) (node (node (lf 5972877321) (lf 864776894657396764) (lf 8781623046772594769956) (lf 5972877321)) (node (lf 34638576115739) (lf 900825483422728244) (lf 34638576115739) (lf 34638576115739)) (node (lf 12986944727638820388896) (lf 1130514566540247052) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3375413) (lf 122052099473416) (lf 3375413) (lf 3375413))) (node (node (lf 2214846493) (lf 85769021210652) (lf 999913478834339920) (lf 2214846493)) (node (lf 47834058006599) (lf 12214550582) (lf 47834058006599) (lf 47834058006599)) (node (lf 136355080093896) (lf 138003608223776) (lf 136355080093896) (lf 136355080093896)) (node (lf 3375461) (lf 8781650055176219508748) (lf 3375461) (lf 3375461)))) (node (node (node (lf 188423) (lf 327691) (lf 891813891356016662) (lf 188423)) (node (lf 94569476931722) (lf 1117004865827602472) (lf 94569476931722) (lf 94569476931722)) (node (lf 5302214727) (lf 9150593976835685220424) (lf 5302214727) (lf 5302214727)) (node (lf 2039929) (lf 972891876976427088) (lf 2039929) (lf 2039929))) (node (node (lf 5435957257) (lf 1026930675263766600) (lf 118759604551712) (lf 5435957257)) (node (lf 3557187603) (lf 900814490588217388) (lf 3557187603) (lf 3557187603)) (node (lf 8120901719) (lf 126459138850916) (lf 8120901719) (lf 8120901719)) (node (lf 3244303) (lf 114354578259976) (lf 3244303) (lf 3244303))) (node (node (lf 85231410240267290920763402) (lf 774704904928591900) (lf 999900283486847014) (lf 85231410240267290920763402)) (node (lf 106115691372703) (lf 1026932871938015284) (lf 106115691372703) (lf 106115691372703)) (node (lf 15369789603) (lf 1130517865612050452) (lf 15369789603) (lf 15369789603)) (node (lf 3244351) (lf 1071975465952673800) (lf 3244351) (lf 3244351))) (node (node (lf 3422904355) (lf 126454307012636) (lf 127558247759940) (lf 3422904355)) (node (lf 44535120453701) (lf 105560230330426) (lf 44535120453701) (lf 44535120453701)) (node (lf 893029) (lf 1130500274633703462) (lf 893029) (lf 893029)) (node (lf 3342703) (lf 81368424120340) (lf 3342703) (lf 3342703)))) (node (node (node (lf 614411) (lf 105557411659787) (lf 1044943975268007958) (lf 614411)) (node (lf 130304007577771) (lf 15033172008) (lf 130304007577771) (lf 130304007577771)) (node (lf 8781650092566125297862) (lf 8412724216084984234060) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1153058409375531192) (lf 101164465094664) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 12013707411) (lf 126453166162006) (lf 1071975465952673824) (lf 12013707411)) (node (lf 65425170161703) (lf 94565114265644) (lf 65425170161703) (lf 65425170161703)) (node (lf 104576584825608357357961242) (lf 137998104625160) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293467) (lf 91264028819464) (lf 3293467) (lf 3293467))) (node (node (lf 51129505521677) (lf 8264961085922410414108) (lf 891813893100847152) (lf 51129505521677)) (node (lf 106115557171377) (lf 15301640244) (lf 106115557171377) (lf 106115557171377)) (node (lf 61029808365639) (lf 972859991139221526) (lf 61029808365639) (lf 61029808365639)) (node (lf 3211591) (lf 7305604284502109274124) (lf 3211591) (lf 3211591))) (node (node (lf 55528894275619) (lf 11543085096) (lf 1044957173300052048) (lf 55528894275619)) (node (lf 127557309112518) (lf 704570) (lf 127557309112518) (lf 127557309112518)) (node (lf 13503516619794991923246) (lf 1130514568553513002) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3473785) (lf 999880487445495828) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1335429) (lf 85771235803164) (lf 972859988789952534) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 1035927976698888232) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 113263322349706) (lf 1026926274868330560) (lf 113263322349706) (lf 113263322349706)) (node (lf 811091) (lf 114361558327376) (lf 811091) (lf 811091))) (node (node (lf 7526974222789667537028) (lf 100064618528822) (lf 7969885237237047148570) (lf 7526974222789667537028)) (node (lf 7449485359) (lf 11543150636) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 1117015860944044118) (lf 1728595) (lf 1728595)) (node (lf 3162371) (lf 738672804676943880) (lf 3162371) (lf 3162371))) (node (node (lf 5838921751) (lf 868359) (lf 972878685588357156) (lf 5838921751)) (node (lf 9076653869361651925158) (lf 1035927976698888244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14966964382) (lf 16846225416) (lf 14966964382) (lf 14966964382)) (node (lf 3522857) (lf 12348588040) (lf 3522857) (lf 3522857))) (node (node (lf 4228112411) (lf 8265042150715703230492) (lf 114361557975108) (lf 4228112411)) (node (lf 15235375299) (lf 918834385582129206) (lf 15235375299) (lf 15235375299)) (node (lf 9076870068535266394310) (lf 137999715434528) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391835) (lf 828759097855049740) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630585349) (lf 9060401192) (lf 7969741119849947774998) (lf 4630585349)) (node (lf 1333091880732508168) (lf 1026926274868150312) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 130305886871693) (lf 8265060189303468556360) (lf 130305886871693) (lf 130305886871693)) (node (lf 958565) (lf 138004682096708) (lf 958565) (lf 958565))) (node (node (lf 1695883) (lf 136348770959418) (lf 127554489204768) (lf 1695883)) (node (lf 3288670225) (lf 1116987273641410604) (lf 3288670225) (lf 3288670225)) (node (lf 48934106488855) (lf 126450951569498) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178761) (lf 909811792090447880) (lf 3178761) (lf 3178761))) (node (node (lf 5972959241) (lf 1008892084880736284) (lf 828755801064947750) (lf 5972959241)) (node (lf 11585104751532957909018) (lf 1026926274868150324) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123709958062288) (lf 1130485979774369812) (lf 123709958062288) (lf 123709958062288)) (node (lf 3506485) (lf 972886377069330440) (lf 3506485) (lf 3506485))) (node (node (lf 53330676293661) (lf 1026906483659063324) (lf 1071975470918910040) (lf 53330676293661)) (node (lf 98530627489893313900199942) (lf 9150593966940080570422) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030076801099) (lf 1130496975964553252) (lf 61030076801099) (lf 61030076801099)) (node (lf 3539301) (lf 6272568606372032331796) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1368199) (lf 864785690750451723) (lf 999900282413105174) (lf 1368199)) (node (lf 1417261) (lf 125351037157416) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 13422641224) (lf 7449731143) (lf 7449731143)) (node (lf 206716307144792) (lf 1130525566756962392) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 11879456909) (lf 112156226453515) (lf 972881979022753824) (lf 11879456909)) (node (lf 12282388643) (lf 8412634126500250615852) (lf 12282388643) (lf 12282388643)) (node (lf 8120901705) (lf 15435907174) (lf 8120901705) (lf 8120901705)) (node (lf 3178773) (lf 130849265942536) (lf 3178773) (lf 3178773))) (node (node (lf 87421711769747) (lf 864776894657495068) (lf 7674737338654227218470) (lf 87421711769747)) (node (lf 105565935550622) (lf 13690830900) (lf 105565935550622) (lf 105565935550622)) (node (lf 55531981545509) (lf 82471626735638) (lf 55531981545509) (lf 55531981545509)) (node (lf 3408193) (lf 5534689831825006821388) (lf 3408193) (lf 3408193))) (node (node (lf 12013838499) (lf 819749693805658152) (lf 1044949476047454278) (lf 12013838499)) (node (lf 44535120453641) (lf 1008916274136809530) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693613) (lf 1130512369261789222) (lf 7315693613) (lf 7315693613)) (node (lf 3457393) (lf 127553281196052) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1663115) (lf 5771788295) (lf 1044949472826228758) (lf 1663115)) (node (lf 103915728511141) (lf 15301640232) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436448841) (lf 123158993305676) (lf 5436448841) (lf 5436448841)) (node (lf 1007675) (lf 127552744161288) (lf 1007675) (lf 1007675))) (node (node (lf 14161207443) (lf 123154631229530) (lf 7305658340891777351716) (lf 14161207443)) (node (lf 11437512784544503578646) (lf 9150593961442522431532) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6241869901) (lf 137999044263944) (lf 6241869901) (lf 6241869901)) (node (lf 3490077) (lf 999890383049900040) (lf 3490077) (lf 3490077))) (node (node (lf 10478164980977407000588) (lf 100066027552796) (lf 999900284157935664) (lf 10478164980977407000588)) (node (lf 1153027620231151792) (lf 864791188308705334) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 65428391780391) (lf 1130534358420930582) (lf 65428391780391) (lf 65428391780391)) (node (lf 3490121) (lf 8781343810401557757964) (lf 3490121) (lf 3490121))) (node (node (lf 55528894341157) (lf 109955995041832) (lf 8781650096957661364312) (lf 55528894341157)) (node (lf 1663051) (lf 737338) (lf 1663051) (lf 1663051)) (node (lf 1958094) (lf 138004279935018) (lf 1958094) (lf 1958094)) (node (lf 3219847) (lf 1044943975133790228) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 286725) (lf 3473789) (lf 6125012669280108625942) (lf 286725)) (node (lf 125905692565637) (lf 125351036878888) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979623499) (lf 126450951569466) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449747505) (lf 138000521003056) (lf 7449747505) (lf 7449747505))) (node (node (lf 80999653353768227677749252) (lf 9328869428) (lf 8781650060673777647638) (lf 80999653353768227677749252)) (node (lf 103915460010125) (lf 819749693805723692) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085573325) (lf 1117004865827848268) (lf 123709085573325) (lf 123709085573325)) (node (lf 2105595) (lf 747678904554258440) (lf 2105595) (lf 2105595))) (node (node (lf 29139004465171) (lf 737291) (lf 7969759141945038684196) (lf 29139004465171)) (node (lf 105015777091751) (lf 125355869110316) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826911) (lf 138000520839176) (lf 1826911) (lf 1826911)) (node (lf 3178789) (lf 972870983906312200) (lf 3178789) (lf 3178789))) (node (node (lf 103914386137229) (lf 1008892084880883740) (lf 972874282441408560) (lf 103914386137229)) (node (lf 5033730115) (lf 1035927976698921014) (lf 5033730115) (lf 5033730115)) (node (lf 128108608643271) (lf 1130500273828397082) (lf 128108608643271) (lf 128108608643271)) (node (lf 3457357) (lf 7453223273088327909388) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1204363) (lf 94567060045864) (lf 6272631657866327261206) (lf 1204363)) (node (lf 100066766635142) (lf 6040272936) (lf 100066766635142) (lf 100066766635142)) (node (lf 51132458688581) (lf 12885639232) (lf 51132458688581) (lf 51132458688581)) (node (lf 2023651) (lf 138003608961118) (lf 2023651) (lf 2023651))) (node (node (lf 385041) (lf 109960223064122) (lf 891802890870751264) (lf 385041)) (node (lf 7449468967) (lf 8264961094718503436332) (lf 7449468967) (lf 7449468967)) (node (lf 6107586579) (lf 126450951569494) (lf 6107586579) (lf 6107586579)) (node (lf 3252619) (lf 855766396733407240) (lf 3252619) (lf 3252619))) (node (node (lf 100066162565254) (lf 16644104312) (lf 8191246171619522560036) (lf 100066162565254)) (node (lf 136902151184567) (lf 5771837492) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690018337) (lf 1130493675819008012) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440941) (lf 122058139484168) (lf 3440941) (lf 3440941))) (node (node (lf 10671579287) (lf 8265060165114212745244) (lf 936857586492899398) (lf 10671579287)) (node (lf 55530505183301) (lf 1008906378532274230) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870067985174806694) (lf 138001460477984) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3318163) (lf 891813890684928012) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 126452897726504) (lf 8781415873493153955862) (lf 4630814725)) (node (lf 58827831894059) (lf 13422362664) (lf 58827831894059) (lf 58827831894059)) (node (lf 129756131049612) (lf 1008916274136924232) (lf 129756131049612) (lf 129756131049612)) (node (lf 7986798679) (lf 138004280164422) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187857) (lf 918839886160166976) (lf 891809487940616224) (lf 1187857)) (node (lf 12886352044) (lf 8412580083304722071596) (lf 12886352044) (lf 12886352044)) (node (lf 103367511405016791359471638) (lf 9150612004428334268512) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3195149) (lf 91262015504392) (lf 3195149) (lf 3195149))) (node (node (lf 1269787) (lf 6715389547731715719196) (lf 1044931881713664038) (lf 1269787)) (node (lf 1564735) (lf 1008916274136809524) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 1130496974890811412) (lf 7181475939) (lf 7181475939)) (node (lf 3359035) (lf 999910174259494920) (lf 3359035) (lf 3359035))) (node (node (lf 1335331) (lf 8412724189696705167388) (lf 972886377069330500) (lf 1335331)) (node (lf 127007486189767) (lf 9150620988537844842550) (lf 127007486189767) (lf 127007486189767)) (node (lf 109412288176133265261412394) (lf 1130512369127571492) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3391851) (lf 7969669061156398088212) (lf 3391851) (lf 3391851)))) (node (node (node (lf 2751602697) (lf 94565113888779) (lf 936831191234412566) (lf 2751602697)) (node (lf 11068262641749675245580) (lf 126450683035688) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040730831) (lf 1035940071327055948) (lf 16040730831) (lf 16040730831)) (node (lf 141303956185273) (lf 666609712007053320) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1812111379) (lf 6040502279) (lf 15569813536) (lf 1812111379)) (node (lf 11363716796102272647188) (lf 1026915279752052780) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 136354476007624) (lf 137999850315814) (lf 136354476007624) (lf 136354476007624)) (node (lf 3408153) (lf 891802890870751240) (lf 3408153) (lf 3408153))) (node (node (lf 86871821664394) (lf 1026906483658752028) (lf 7969786166841337839658) (lf 86871821664394)) (node (lf 175926223028272) (lf 136347495612468) (lf 175926223028272) (lf 175926223028272)) (node (lf 130307766132901) (lf 1130500273559961622) (lf 130307766132901) (lf 130307766132901)) (node (lf 3547567) (lf 6493929530858903093260) (lf 3547567) (lf 3547567))) (node (node (lf 12013887651) (lf 94563771711528) (lf 1071984267951456326) (lf 12013887651)) (node (lf 48933703852041) (lf 112157300195386) (lf 48933703852041) (lf 48933703852041)) (node (lf 130307430383788) (lf 138004279902246) (lf 130307430383788) (lf 130307430383788)) (node (lf 3506547) (lf 828753600833699860) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 286739) (lf 85770966990876) (lf 747680004065984534) (lf 286739)) (node (lf 125355399856260) (lf 100059450884136) (lf 125355399856260) (lf 125355399856260)) (node (lf 99740291179273090748661770) (lf 900825484362317888) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 202317522141232) (lf 1130517867491098672) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 95118293082253) (lf 1105972) (lf 828753601236353050) (lf 95118293082253)) (node (lf 8707655931444491223180) (lf 918828887084269612) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085524113) (lf 125351037190230) (lf 123709085524113) (lf 123709085524113)) (node (lf 2105533) (lf 891794094777597960) (lf 2105533) (lf 2105533))) (node (node (lf 10537312403) (lf 15033491552) (lf 7674638258362913259556) (lf 10537312403)) (node (lf 105015642841255) (lf 11543593004) (lf 105015642841255) (lf 105015642841255)) (node (lf 12913153249393756454942) (lf 138001997414408) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211559) (lf 96761587040264) (lf 3211559) (lf 3211559))) (node (node (lf 103364630315148) (lf 864776896402423836) (lf 7969930285327948841008) (lf 103364630315148)) (node (lf 5570650179) (lf 864791191127326774) (lf 5570650179) (lf 5570650179)) (node (lf 135805324288199) (lf 1130512368456482842) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342673) (lf 1044925282898968588) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597587) (lf 100064618266664) (lf 8191093041535610290198) (lf 1597587)) (node (lf 1035927981061849222) (lf 136347495383080) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388872717) (lf 123158187999296) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056403) (lf 1130514569895690302) (lf 2056403) (lf 2056403))) (node (node (lf 647215) (lf 5771837451) (lf 999889283538255904) (lf 647215)) (node (lf 3288719401) (lf 100067101294636) (lf 3288719401) (lf 3288719401)) (node (lf 1769682) (lf 16643981398) (lf 1769682) (lf 1769682)) (node (lf 3326211) (lf 936831191234035720) (lf 3326211) (lf 3326211))) (node (node (lf 5972877333) (lf 85765396955164) (lf 1044949473765752868) (lf 5972877333)) (node (lf 136352328261814) (lf 126450682773556) (lf 136352328261814) (lf 136352328261814)) (node (lf 12986944728738600517712) (lf 1130507969470382092) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211569) (lf 108856349327368) (lf 3211569) (lf 3211569))) (node (node (lf 14966579351) (lf 85767947468828) (lf 936859785516154954) (lf 14966579351)) (node (lf 11953940559313576148996) (lf 1116992771199778870) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136904835899593) (lf 138002668584992) (lf 136904835899593) (lf 136904835899593)) (node (lf 3490145) (lf 7969885229540465754124) (lf 3490145) (lf 3490145)))) (node (node (node (lf 90169886736517) (lf 136348770959400) (lf 7969786155846221561878) (lf 90169886736517)) (node (lf 90068884532267570048622602) (lf 1026932871938015272) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436465223) (lf 13422510152) (lf 5436465223) (lf 5436465223)) (node (lf 16712130743) (lf 138004280197194) (lf 16712130743) (lf 16712130743))) (node (node (lf 5435957261) (lf 12885426187) (lf 12348588064) (lf 5435957261)) (node (lf 3691421747) (lf 7527172396562072010796) (lf 3691421747) (lf 3691421747)) (node (lf 6510288983) (lf 15033253984) (lf 6510288983) (lf 6510288983)) (node (lf 3326221) (lf 4563664904) (lf 3326221) (lf 3326221))) (node (node (lf 50029859659795) (lf 774704903854850076) (lf 909828290939273254) (lf 50029859659795)) (node (lf 11732417495893935505438) (lf 112155958018100) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 7181459523) (lf 137998641954836) (lf 7181459523) (lf 7181459523)) (node (lf 3506491) (lf 127557308121096) (lf 3506491) (lf 3506491))) (node (node (lf 2886000675) (lf 123155772080156) (lf 127557308121156) (lf 2886000675)) (node (lf 1035941177416278150) (lf 900825483422728250) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7315742821) (lf 1071946879120293924) (lf 7315742821) (lf 7315742821)) (node (lf 3211631) (lf 738671705165398036) (lf 3211631) (lf 3211631)))) (node (node (node (lf 106507) (lf 100064886702132) (lf 7674737329858134196246) (lf 106507)) (node (lf 11068532859376786243596) (lf 1035951066443415592) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14966972615) (lf 1035940071327088716) (lf 14966972615) (lf 14966972615)) (node (lf 1153058410315186360) (lf 738667307118723080) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5570256915) (lf 123151745466379) (lf 127556636950560) (lf 5570256915)) (node (lf 34638307680279) (lf 11543429164) (lf 34638307680279) (lf 34638307680279)) (node (lf 52232909840411) (lf 138001997799494) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195163) (lf 127554354970632) (lf 3195163) (lf 3195163))) (node (node (lf 15944730714125) (lf 7527091322972686172188) (lf 1071984266072408106) (lf 15944730714125)) (node (lf 106115691421873) (lf 1026943867054456884) (lf 106115691421873) (lf 106115691421873)) (node (lf 129757741858980) (lf 1130512368188047382) (lf 129757741858980) (lf 129757741858980)) (node (lf 3293509) (lf 6051225687487578062860) (lf 3293509) (lf 3293509))) (node (node (lf 55528088969251) (lf 1035922479140667432) (lf 1071984268219891786) (lf 55528088969251)) (node (lf 128107668906183) (lf 123151745466426) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449960495) (lf 1130507971483648042) (lf 7449960495) (lf 7449960495)) (node (lf 3408249) (lf 972878684514615316) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1106053) (lf 85765799510027) (lf 82467935748118) (lf 1106053)) (node (lf 56628540153895) (lf 100061598367784) (lf 56628540153895) (lf 56628540153895)) (node (lf 927853687049044106) (lf 8265060184905422045248) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974899) (lf 138001461477438) (lf 974899) (lf 974899))) (node (node (lf 112711552835717) (lf 864791193073483830) (lf 936849887898239002) (lf 112711552835717)) (node (lf 3288719403) (lf 1026915279751774252) (lf 3288719403) (lf 3288719403)) (node (lf 1008921229322190992) (lf 1026943867054456918) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17249018049) (lf 127553281097736) (lf 17249018049) (lf 17249018049))) (node (node (lf 3691175955) (lf 15301640203) (lf 8781442902787499622436) (lf 3691175955)) (node (lf 135802505322663) (lf 100061329932340) (lf 135802505322663) (lf 135802505322663)) (node (lf 15034212510) (lf 138003608223752) (lf 15034212510) (lf 15034212510)) (node (lf 3408169) (lf 999895880608120840) (lf 3408169) (lf 3408169))) (node (node (lf 4228128799) (lf 7527172387765978988572) (lf 972881985465417790) (lf 4228128799)) (node (lf 14161600707) (lf 8265042165009354391606) (lf 14161600707) (lf 14161600707)) (node (lf 135805726941383) (lf 1130525562596212762) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490135) (lf 7969759128750899150860) (lf 3490135) (lf 3490135)))) (node (node (node (lf 872488965) (lf 109960223064104) (lf 828753600967917590) (lf 872488965)) (node (lf 26940786647049) (lf 105558888153128) (lf 26940786647049) (lf 26940786647049)) (node (lf 100344827939109294114947084) (lf 12885770304) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1728691) (lf 1130534361105285182) (lf 1728691) (lf 1728691))) (node (node (lf 1302673) (lf 9328869434) (lf 891803990382395424) (lf 1302673)) (node (lf 3288702993) (lf 1026915279751823404) (lf 3288702993) (lf 3288702993)) (node (lf 1769620) (lf 15033172058) (lf 1769620) (lf 1769620)) (node (lf 3514795) (lf 1071939182068416520) (lf 3514795) (lf 3514795))) (node (node (lf 2214764553) (lf 918820090991149084) (lf 1044957170347261988) (lf 2214764553)) (node (lf 34638576050203) (lf 918839882200645684) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025179345) (lf 1130517865075179532) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391797) (lf 15569813512) (lf 3391797) (lf 3391797))) (node (node (lf 4362346527) (lf 1116978477548617756) (lf 127557308973136) (lf 4362346527)) (node (lf 56630687899719) (lf 8412724203990356328502) (lf 56630687899719) (lf 56630687899719)) (node (lf 136355080077512) (lf 16846225440) (lf 136355080077512) (lf 136355080077512)) (node (lf 3391845) (lf 1071984264059142156) (lf 3391845) (lf 3391845)))) (node (node (node (lf 319495) (lf 1138728) (lf 909828289865531414) (lf 319495)) (node (lf 11544125578) (lf 13690830888) (lf 11544125578) (lf 11544125578)) (node (lf 6375989323) (lf 123158724870216) (lf 6375989323) (lf 6375989323)) (node (lf 1693419988264583256) (lf 1130525566220091472) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 3288604689) (lf 1035937874518523976) (lf 122058139484192) (lf 3288604689)) (node (lf 3959873587) (lf 109962706092076) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769417) (lf 1117018059967381604) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260687) (lf 118753161641992) (lf 3260687) (lf 3260687))) (node (node (lf 85232590831888008332066826) (lf 9150359765465805717532) (lf 127555698212902) (lf 85232590831888008332066826)) (node (lf 105565935550622) (lf 1035940071326974004) (lf 105565935550622) (lf 105565935550622)) (node (lf 15504007363) (lf 1130525562193559572) (lf 15504007363) (lf 15504007363)) (node (lf 3277119) (lf 127558247759880) (lf 3277119) (lf 3277119))) (node (node (lf 6644129827) (lf 10469851164) (lf 130857453862980) (lf 6644129827)) (node (lf 48933166964805) (lf 12885426234) (lf 48933166964805) (lf 48933166964805)) (node (lf 893005) (lf 138001058676774) (lf 893005) (lf 893005)) (node (lf 3375473) (lf 891794094777696276) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1155211) (lf 109960223064116) (lf 7969903249436533407766) (lf 1155211)) (node (lf 95119232770189) (lf 1035953265466703912) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 8486511192379956658252) (lf 1712209) (lf 1712209)) (node (lf 2056315) (lf 891789696731021320) (lf 2056315) (lf 2056315))) (node (node (lf 14161191059) (lf 136348502523990) (lf 127558247759904) (lf 14161191059)) (node (lf 65425170161687) (lf 11543461932) (lf 65425170161687) (lf 65425170161687)) (node (lf 104576584825608357357895706) (lf 137998641561608) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3375389) (lf 891803990382395400) (lf 3375389) (lf 3375389))) (node (node (lf 51129237020685) (lf 8412535038512355262492) (lf 909828291610361904) (lf 51129237020685)) (node (lf 141300197695665) (lf 15435874356) (lf 141300197695665) (lf 141300197695665)) (node (lf 61029808365607) (lf 1130522263792844822) (lf 61029808365607) (lf 61029808365607)) (node (lf 3227975) (lf 7453178237092054122508) (lf 3227975) (lf 3227975))) (node (node (lf 29140078370853) (lf 100059182432296) (lf 8781650092559614853200) (lf 29140078370853)) (node (lf 127557845983430) (lf 123151745499194) (lf 127557845983430) (lf 127557845983430)) (node (lf 16040902862) (lf 1130517867088445482) (lf 16040902862) (lf 16040902862)) (node (lf 3506553) (lf 7674737328758622568468) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1597573) (lf 85767946993675) (lf 999881586956828694) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 100062672109608) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679437) (lf 1035933474257289280) (lf 1679437) (lf 1679437)) (node (lf 811059) (lf 138002669437008) (lf 811059) (lf 811059))) (node (node (lf 7527046280383705464964) (lf 100064886997046) (lf 1044949473094664218) (lf 7527046280383705464964)) (node (lf 3154468903) (lf 7084369473998944649260) (lf 3154468903) (lf 3154468903)) (node (lf 6107619411) (lf 15033172054) (lf 6107619411) (lf 6107619411)) (node (lf 3187075) (lf 747680004065902600) (lf 3187075) (lf 3187075))) (node (node (lf 84023517546408279781031942) (lf 1106026) (lf 127555698196516) (lf 84023517546408279781031942)) (node (lf 9076653869361651925142) (lf 12214255668) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843297) (lf 138004682096648) (lf 1843297) (lf 1843297)) (node (lf 3195179) (lf 108863999754248) (lf 3195179) (lf 3195179))) (node (node (lf 6375596059) (lf 900805694495195164) (lf 118759604551748) (lf 6375596059)) (node (lf 1017928978064261315) (lf 8265060179407863906358) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 9076870068535266394278) (lf 137999849668640) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440987) (lf 7453277316283856453644) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1409392645) (lf 6040125451) (lf 8191102048734865047574) (lf 1409392645)) (node (lf 1333091880732491784) (lf 1035933474257109032) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 130306155323533) (lf 8412634141893413404744) (lf 130306155323533) (lf 130306155323533)) (node (lf 958517) (lf 1130514570432561222) (lf 958517) (lf 958517))) (node (node (lf 1302663) (lf 1105978) (lf 891806189405683744) (lf 1302663)) (node (lf 4362477585) (lf 11543199788) (lf 4362477585) (lf 4362477585)) (node (lf 52232641470535) (lf 15435874394) (lf 52232641470535) (lf 52232641470535)) (node (lf 3211529) (lf 936833390257324040) (lf 3211529) (lf 3211529))) (node (node (lf 1261056276323024916) (lf 1026906483658653724) (lf 828759099599880230) (lf 1261056276323024916)) (node (lf 11585104749883086422042) (lf 12885426228) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 140752589668568) (lf 1130488178797658132) (lf 140752589668568) (lf 140752589668568)) (node (lf 3522869) (lf 999907975236206600) (lf 3522869) (lf 3522869))) (node (node (lf 4362346513) (lf 1035913683048022044) (lf 127558248497246) (lf 4362346513)) (node (lf 98531217785703672605851654) (lf 123157516910646) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076801067) (lf 792723702625468452) (lf 61030076801067) (lf 61030076801067)) (node (lf 3359079) (lf 828744804740546580) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1630343) (lf 900814492534374444) (lf 127555698081814) (lf 1630343)) (node (lf 26941055131685) (lf 136347495612456) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 136352864600136) (lf 7449862223) (lf 7449862223)) (node (lf 136905775456473) (lf 1130534362850115672) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14026940557) (lf 112159514902604) (lf 108856349327392) (lf 14026940557)) (node (lf 12282388627) (lf 918828889097732140) (lf 12282388627) (lf 12282388627)) (node (lf 15101272265) (lf 136354877866086) (lf 15101272265) (lf 15101272265)) (node (lf 3227927) (lf 765702099425329160) (lf 3227927) (lf 3227927))) (node (node (lf 711654513434574986) (lf 918820090991247388) (lf 7969885243834116915238) (lf 711654513434574986)) (node (lf 12819284126) (lf 6040502324) (lf 12819284126) (lf 12819284126)) (node (lf 13134604257418382426180) (lf 137998775877654) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3440961) (lf 6051198665889813790732) (lf 3440961) (lf 3440961))) (node (node (lf 15235063971) (lf 94561892663336) (lf 8191327255104513048646) (lf 15235063971)) (node (lf 48933166964745) (lf 1035937872303685690) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315497005) (lf 1130514568285077542) (lf 7315497005) (lf 7315497005)) (node (lf 3482023) (lf 6125057704176870785044) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1155085) (lf 9060401204) (lf 8191327228716233981974) (lf 1155085)) (node (lf 97318390243469) (lf 126450951569448) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510223437) (lf 1026932872340865100) (lf 6510223437) (lf 6510223437)) (node (lf 1007725) (lf 675621309442588680) (lf 1007725) (lf 1007725))) (node (node (lf 12013756563) (lf 125351037190155) (lf 7674593222366639472676) (lf 12013756563)) (node (lf 11437512780695877238806) (lf 123156845821996) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6241869853) (lf 16844587016) (lf 6241869853) (lf 6241869853)) (node (lf 3522845) (lf 127554489204744) (lf 3522845) (lf 3522845))) (node (node (lf 10478164982626875768844) (lf 900805692213379100) (lf 127555698294832) (lf 10478164982626875768844)) (node (lf 1153027620231119024) (lf 918834384642457654) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 61029808136231) (lf 137999044313114) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162443) (lf 738667307118886924) (lf 3162443) (lf 3162443))) (node (node (lf 55528894275589) (lf 112155286732840) (lf 1071984269159415896) (lf 55528894275589)) (node (lf 50033081294923) (lf 1026943867054456890) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040902862) (lf 1130534359763107882) (lf 16040902862) (lf 16040902862)) (node (lf 3375485) (lf 7969930269934786052116) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 548869) (lf 3506557) (lf 693636810550755350) (lf 548869)) (node (lf 94569074278532) (lf 126450682724392) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979639883) (lf 15435874362) (lf 58829979639883) (lf 58829979639883)) (node (lf 202317522370640) (lf 1130512369932877872) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 81000833945388945089052676) (lf 126453166161972) (lf 1071984264730230806) (lf 81000833945388945089052676)) (node (lf 130303739076749) (lf 94561892728876) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085573321) (lf 13691076684) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056429) (lf 792714901499052040) (lf 2056429) (lf 2056429))) (node (node (lf 3557007381) (lf 1138778) (lf 1044928583044513828) (lf 3557007381)) (node (lf 105015777091735) (lf 1035922479409578028) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332690034775) (lf 16845832200) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195173) (lf 999892582073188360) (lf 3195173) (lf 3195173))) (node (node (lf 103364630364308) (lf 10469457948) (lf 7674737344151785357360) (lf 103364630364308)) (node (lf 5033746499) (lf 100062672142390) (lf 5033746499) (lf 5033746499)) (node (lf 128108608643239) (lf 138001058578458) (lf 128108608643239) (lf 128108608643239)) (node (lf 3490125) (lf 7674584201973245181964) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1335435) (lf 94560953106443) (lf 6493992586751244533782) (lf 1335435)) (node (lf 126455045701766) (lf 125351036928040) (lf 126455045701766) (lf 126455045701766)) (node (lf 42336231399437) (lf 8412724209487914467392) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023635) (lf 138004682702958) (lf 2023635) (lf 2023635))) (node (node (lf 253959) (lf 109955995090955) (lf 909817289648668704) (lf 253959)) (node (lf 7449600047) (lf 8412535047308448284716) (lf 7449600047) (lf 7449600047)) (node (lf 1728707) (lf 1117019159478976598) (lf 1728707) (lf 1728707)) (node (lf 3285391) (lf 82467935666184) (lf 3285391) (lf 3285391))) (node (node (lf 819742003734659206) (lf 16643981323) (lf 1044943976207532068) (lf 819742003734659206)) (node (lf 12886417590) (lf 6040272948) (lf 12886417590) (lf 12886417590)) (node (lf 53332689952801) (lf 1130494775330652172) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457325) (lf 15570763784) (lf 3457325) (lf 3457325))) (node (node (lf 12819095707) (lf 8486421093999130017820) (lf 972886383511928902) (lf 12819095707)) (node (lf 42336097181701) (lf 1026920777310191670) (lf 42336097181701) (lf 42336097181701)) (node (lf 136904835916005) (lf 16844881952) (lf 136904835916005) (lf 136904835916005)) (node (lf 3375457) (lf 999900281742016524) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10000375941) (lf 126450682626059) (lf 828759098526138390) (lf 10000375941)) (node (lf 58827831861283) (lf 112155958018088) (lf 58827831861283) (lf 58827831861283)) (node (lf 129756332400780) (lf 1117002666804428872) (lf 129756332400780) (lf 129756332400780)) (node (lf 7986798647) (lf 1130534361642156102) (lf 7986798647) (lf 7986798647))) (node (node (lf 1140957193) (lf 105562176667712) (lf 972874282441244704) (lf 1140957193)) (node (lf 11879678096) (lf 864785693569187884) (lf 11879678096) (lf 11879678096)) (node (lf 1777753) (lf 125359358771296) (lf 1777753) (lf 1777753)) (node (lf 3244301) (lf 96760244731912) (lf 3244301) (lf 3244301))) (node (node (lf 32437539397651) (lf 7379472334386467536924) (lf 855785095410728998) (lf 32437539397651)) (node (lf 35738356244535) (lf 1026930672914726964) (lf 35738356244535) (lf 35738356244535)) (node (lf 6778806339) (lf 1130500273425743892) (lf 6778806339) (lf 6778806339)) (node (lf 3391803) (lf 127556905418760) (lf 3391803) (lf 3391803))) (node (node (lf 2617548835) (lf 8486511165991677591580) (lf 127556636950596) (lf 2617548835)) (node (lf 927851487757353094) (lf 126456051843126) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 109412288167125515646877738) (lf 1130514568150859812) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3441003) (lf 1044917586854330388) (lf 3441003) (lf 3441003)))) (node (node (node (lf 4899086345) (lf 1116987274916986924) (lf 972859988790247446) (lf 4899086345)) (node (lf 11068532859376786292772) (lf 7114276904) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 13893198023) (lf 112157300277324) (lf 13893198023) (lf 13893198023)) (node (lf 141303956054201) (lf 675616911396012040) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 3422724115) (lf 9060434006) (lf 936857579513495584) (lf 3422724115)) (node (lf 1387172460461588500) (lf 1035922479141011500) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 52233044189211) (lf 138000118751274) (lf 52233044189211) (lf 52233044189211)) (node (lf 3424537) (lf 936838887815544840) (lf 3424537) (lf 3424537))) (node (node (lf 1286173) (lf 1116978477548339228) (lf 1044931881982099498) (lf 1286173)) (node (lf 175926223028256) (lf 704564) (lf 175926223028256) (lf 175926223028256)) (node (lf 129757943210210) (lf 138001058545686) (lf 129757943210210) (lf 129757943210210)) (node (lf 3359043) (lf 675616914483101708) (lf 3359043) (lf 3359043))) (node (node (lf 15235113123) (lf 94564040146984) (lf 1044949476315889738) (lf 15235113123)) (node (lf 12101460473106039095364) (lf 1117004865827602490) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1957999) (lf 1130534359494672422) (lf 1957999) (lf 1957999)) (node (lf 3539315) (lf 828759098391920660) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 548883) (lf 85771235426332) (lf 792716001010778134) (lf 548883)) (node (lf 1026915284114751620) (lf 864791188308672552) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385855918090) (lf 900825485704495168) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 202317387923504) (lf 1130525564072607792) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 112710479126669) (lf 425995) (lf 828759098794573850) (lf 112710479126669)) (node (lf 8707709976289488486540) (lf 94563771777068) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1008921229322191048) (lf 7114276950) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1941693) (lf 936830091722391560) (lf 1941693) (lf 1941693))) (node (node (lf 10537312389) (lf 15033171979) (lf 7969786163542802956324) (lf 10537312389)) (node (lf 105015642841239) (lf 136350985551916) (lf 105015642841239) (lf 105015642841239)) (node (lf 12913148743045081579550) (lf 138002265882632) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3227943) (lf 891809487940616200) (lf 3227943) (lf 3227943))) (node (node (lf 1302559) (lf 8412580074508629049372) (lf 8191327243009885143088) (lf 1302559)) (node (lf 6644392003) (lf 105565330604086) (lf 6644392003) (lf 6644392003)) (node (lf 128108608413863) (lf 1130514567479771162) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359063) (lf 8781388846397831544844) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597603) (lf 3892641803) (lf 1044925283570057238) (lf 1597603)) (node (lf 26940786663461) (lf 475176) (lf 26940786663461) (lf 26940786663461)) (node (lf 51132727140365) (lf 1026926275271098432) (lf 51132727140365) (lf 51132727140365)) (node (lf 2056371) (lf 1130517868430622782) (lf 2056371) (lf 2056371))) (node (node (lf 81605370723245044590002182) (lf 9328836666) (lf 127554354970656) (lf 81605370723245044590002182)) (node (lf 35737416605737) (lf 864785690750566444) (lf 35737416605737) (lf 35737416605737)) (node (lf 14497235092) (lf 1026943867054456922) (lf 14497235092) (lf 14497235092)) (node (lf 3350935) (lf 972859988789870600) (lf 3350935) (lf 3350935))) (node (node (lf 2214780937) (lf 819740897712603164) (lf 8781587017975575740452) (lf 2214780937)) (node (lf 16644571321) (lf 136347495383092) (lf 16644571321) (lf 16644571321)) (node (lf 12986944728738600517664) (lf 137998105083916) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3260721) (lf 114354578554888) (lf 3260721) (lf 3260721))) (node (node (lf 14966841503) (lf 1026906483659030556) (lf 972888582535184458) (lf 14966841503)) (node (lf 1630279) (lf 12214517814) (lf 1630279) (lf 1630279)) (node (lf 136355080093924) (lf 118755510911008) (lf 136355080093924) (lf 136355080093924)) (node (lf 3514795) (lf 8781541968785162420236) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 327687) (lf 855785094336987158) (lf 1105927)) (node (lf 90068884532267569981440010) (lf 1035940071326973992) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6376005711) (lf 8412724213885960978504) (lf 6376005711) (lf 6376005711)) (node (lf 16577781943) (lf 1130534361910591562) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214731785) (lf 109960223178824) (lf 108863999754272) (lf 2214731785)) (node (lf 3959857203) (lf 900814489246040108) (lf 3959857203) (lf 3959857203)) (node (lf 66526426882121) (lf 136354475212896) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162383) (lf 108856349032456) (lf 3162383) (lf 3162383))) (node (node (lf 50031738740763) (lf 8264916049926136627228) (lf 936849888703545382) (lf 50031738740763)) (node (lf 11732417495893667069982) (lf 112156226453556) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15504023779) (lf 1130512368053829652) (lf 15504023779) (lf 15504023779)) (node (lf 3522875) (lf 999917870841004040) (lf 3522875) (lf 3522875))) (node (node (lf 3422871587) (lf 9150611967044938924060) (lf 999917870841004100) (lf 3422871587)) (node (lf 1035941177349128326) (lf 918839882200645690) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315742797) (lf 1130534359360454692) (lf 7315742797) (lf 7315742797)) (node (lf 3285391) (lf 747678904554356756) (lf 3285391) (lf 3285391)))) (node (node (node (lf 221195) (lf 3892740107) (lf 7969885235038023893014) (lf 221195)) (node (lf 97318390292645) (lf 123152416636968) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 112157300310092) (lf 16040714439) (lf 16040714439)) (node (lf 1153058410315055288) (lf 765688905285599240) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10134659219) (lf 125353386082390) (lf 972891874627551264) (lf 10134659219)) (node (lf 30239992635415) (lf 1008900880974168108) (lf 30239992635415) (lf 30239992635415)) (node (lf 50033349713947) (lf 138002266234954) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244315) (lf 792724797103849480) (lf 3244315) (lf 3244315))) (node (node (lf 18143888187405) (lf 819740899860201500) (lf 855785096081817648) (lf 18143888187405)) (node (lf 106115691389105) (lf 15033172020) (lf 106115691389105) (lf 106115691389105)) (node (lf 129757943210148) (lf 1130514567211335702) (lf 129757943210148) (lf 129757943210148)) (node (lf 3342661) (lf 6125012663782550487052) (lf 3342661) (lf 3342661))) (node (node (lf 29140078338083) (lf 94565113888808) (lf 8191327260602071187536) (lf 29140078338083)) (node (lf 128107668971721) (lf 125351037157434) (lf 128107668971721) (lf 128107668971721)) (node (lf 61030076833871) (lf 138000118349866) (lf 61030076833871) (lf 61030076833871)) (node (lf 3424633) (lf 891794094777991188) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1138821) (lf 85771235573788) (lf 891795194289324054) (lf 1138821)) (node (lf 56628540137507) (lf 1008906378532012072) (lf 56628540137507) (lf 56628540137507)) (node (lf 113263389532298) (lf 112163071557696) (lf 113263389532298) (lf 113263389532298)) (node (lf 1007715) (lf 138001998348358) (lf 1007715) (lf 1007715))) (node (node (lf 112711552966797) (lf 864791188308672523) (lf 999900282681540634) (lf 112711552966797)) (node (lf 3288719399) (lf 94565113954348) (lf 3288719399) (lf 3288719399)) (node (lf 1008921229322158224) (lf 1035951066443415638) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17248821441) (lf 693636807732150280) (lf 17248821441) (lf 17248821441))) (node (node (lf 5838659603) (lf 15436144742) (lf 101166076166180) (lf 5838659603)) (node (lf 135802505322647) (lf 1008906378532012084) (lf 135802505322647) (lf 135802505322647)) (node (lf 123160269275294) (lf 15570214920) (lf 123160269275294) (lf 123160269275294)) (node (lf 3424553) (lf 127555160375304) (lf 3424553) (lf 3424553))) (node (node (lf 6375612447) (lf 900805693153017884) (lf 108863999754308) (lf 6375612447)) (node (lf 15235342531) (lf 109963377180726) (lf 15235342531) (lf 15235342531)) (node (lf 131407143297191) (lf 138004279803930) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539287) (lf 8191120057635816423436) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1409359877) (lf 112159246352424) (lf 747680006079299606) (lf 1409359877)) (node (lf 1333091880732508196) (lf 105559156588584) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 130306155323595) (lf 136352327729216) (lf 130306155323595) (lf 130306155323595)) (node (lf 1126035161941164210) (lf 138001997414468) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1695889) (lf 126452897726522) (lf 936839987327189024) (lf 1695889)) (node (lf 35737416572945) (lf 1035922479140782124) (lf 35737416572945) (lf 35737416572945)) (node (lf 52232775721031) (lf 125351439925338) (lf 52232775721031) (lf 52232775721031)) (node (lf 3547567) (lf 84664543035400) (lf 3547567) (lf 3547567))) (node (node (lf 5972959253) (lf 85767678656540) (lf 8781650068370359042084) (lf 5972959253)) (node (lf 32439015923739) (lf 105558888153140) (lf 32439015923739) (lf 32439015923739)) (node (lf 141302345441489) (lf 1130525561656688652) (lf 141302345441489) (lf 141302345441489)) (node (lf 3424565) (lf 909835981346619400) (lf 3424565) (lf 3424565))) (node (node (lf 4362346525) (lf 10469687324) (lf 999917876880851032) (lf 4362346525)) (node (lf 56630687883331) (lf 8486511180285328752694) (lf 56630687883331) (lf 56630687883331)) (node (lf 61030211084363) (lf 138004682096672) (lf 61030211084363) (lf 61030211084363)) (node (lf 3424613) (lf 5682272796012252938260) (lf 3424613) (lf 3424613)))) (node (node (node (lf 581639) (lf 94561490010123) (lf 936849887629803542) (lf 581639)) (node (lf 94569476931722) (lf 6040502312) (lf 94569476931722) (lf 94569476931722)) (node (lf 7449731147) (lf 125357748158536) (lf 7449731147) (lf 7449731147)) (node (lf 206716307161204) (lf 138004280246352) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 5436088337) (lf 109960491778120) (lf 15570763808) (lf 5436088337)) (node (lf 3691405347) (lf 918828888023990316) (lf 3691405347) (lf 3691405347)) (node (lf 6510288969) (lf 15301689444) (lf 6510288969) (lf 6510288969)) (node (lf 3293455) (lf 122052099178504) (lf 3293455) (lf 3293455))) (node (node (lf 85232590957989897477251082) (lf 94568469331996) (lf 891803990382641190) (lf 85232590957989897477251082)) (node (lf 12886466742) (lf 112157300195380) (lf 12886466742) (lf 12886466742)) (node (lf 15504007331) (lf 1130534358286712852) (lf 15504007331) (lf 15504007331)) (node (lf 3309887) (lf 1071978764487606280) (lf 3309887) (lf 3309887))) (node (node (lf 11208532131) (lf 136349911810076) (lf 7969930297422576746566) (lf 11208532131)) (node (lf 40136939708425) (lf 918844280247222330) (lf 40136939708425) (lf 40136939708425)) (node (lf 892973) (lf 1130507971215212582) (lf 892973) (lf 892973)) (node (lf 3408241) (lf 936830091722489876) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1269899) (lf 109955995041803) (lf 7969930271034297679894) (lf 1269899)) (node (lf 130303739125925) (lf 125351439925288) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436465225) (lf 1008918473831350348) (lf 5436465225) (lf 5436465225)) (node (lf 1007723) (lf 909804095508938760) (lf 1007723) (lf 1007723))) (node (node (lf 10403111059) (lf 1106006) (lf 1071978764487606304) (lf 10403111059)) (node (lf 65424633159703) (lf 8412724198492798189612) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584816600607743361050) (lf 82471626653704) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3391773) (lf 936839987327189000) (lf 3391773) (lf 3391773))) (node (node (lf 10478164982626875818004) (lf 819740901202378780) (lf 936849889374634032) (lf 10478164982626875818004)) (node (lf 869299194305118384) (lf 868404) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 56631493189671) (lf 1130525562327777302) (lf 56631493189671) (lf 56631493189671)) (node (lf 3293511) (lf 8191048000041778364428) (lf 3293511) (lf 3293511))) (node (node (lf 55528357437477) (lf 3892740136) (lf 1071984268622544976) (lf 55528357437477)) (node (lf 1044953874766045382) (lf 126450683035706) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1958118) (lf 1130522265135022122) (lf 1958118) (lf 1958118)) (node (lf 3539321) (lf 7969885233938512265236) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1204359) (lf 85771235835932) (lf 127553415413782) (lf 1204359)) (node (lf 88859811120685952419553286) (lf 1116992771199516712) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388921925) (lf 12885606464) (lf 44535388921925) (lf 44535388921925)) (node (lf 679987) (lf 118759604838488) (lf 679987) (lf 679987))) (node (node (lf 7527046286980976582794) (lf 1008906381149601846) (lf 747687700647411744) (lf 7527046286980976582794)) (node (lf 4228243499) (lf 7379517379178834346028) (lf 4228243499) (lf 4228243499)) (node (lf 5839151171) (lf 1035953265466703958) (lf 5839151171) (lf 5839151171)) (node (lf 3195139) (lf 765694402843820040) (lf 3195139) (lf 3195139))) (node (node (lf 819742003734659206) (lf 868363) (lf 999889283538518052) (lf 819742003734659206)) (node (lf 9076626847213796245654) (lf 105557411708980) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690051153) (lf 1130485979237498892) (lf 53332690051153) (lf 53332690051153)) (node (lf 3244331) (lf 111063023042568) (lf 3244331) (lf 3244331))) (node (node (lf 4228112407) (lf 109961632350236) (lf 122058139484228) (lf 4228112407)) (node (lf 42336097181763) (lf 918834386655871030) (lf 42336097181763) (lf 42336097181763)) (node (lf 8781695141208057757862) (lf 138000118136864) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3473755) (lf 7969786150348663422988) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2483134469) (lf 123154362794024) (lf 1044926383081701398) (lf 2483134469)) (node (lf 1400875) (lf 105560230330408) (lf 1400875) (lf 1400875)) (node (lf 129756332400842) (lf 918844282260521032) (lf 129756332400842) (lf 129756332400842)) (node (lf 8121147495) (lf 1130517868967493702) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695879) (lf 475147) (lf 909820588183601184) (lf 1695879)) (node (lf 91880723694654925561987088) (lf 7379562415175108132908) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 65427317907527) (lf 868442) (lf 65427317907527) (lf 65427317907527)) (node (lf 3227913) (lf 972862187813158920) (lf 3227913) (lf 3227913))) (node (node (lf 1261056275651919880) (lf 85769020833820) (lf 7305703377987562766374) (lf 1261056275651919880)) (node (lf 12953559213) (lf 918844280247222324) (lf 12953559213) (lf 12953559213)) (node (lf 140752589668560) (lf 137998641659924) (lf 140752589668560) (lf 140752589668560)) (node (lf 3359031) (lf 127556636950536) (lf 3359031) (lf 3359031))) (node (node (lf 6509830161) (lf 85769021243420) (lf 1071978769453793374) (lf 6509830161)) (node (lf 98531217821735768226848774) (lf 1026920777712959542) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61030076604459) (lf 1130500274499485732) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424615) (lf 675621312529612820) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1140924421) (lf 918828891043889196) (lf 1071957876451164182) (lf 1140924421)) (node (lf 26941055131661) (lf 704552) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448523) (lf 112156226535500) (lf 14027448523) (lf 14027448523)) (node (lf 136905775456441) (lf 1130534363252768862) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14027202705) (lf 1008918476045942860) (lf 114354578554912) (lf 14027202705)) (node (lf 100067571941522) (lf 9150503889449974857772) (lf 100067571941522) (lf 100067571941522)) (node (lf 16711950553) (lf 16643981418) (lf 16711950553) (lf 16711950553)) (node (lf 3277079) (lf 792723697592205320) (lf 3277079) (lf 3277079))) (node (node (lf 711654513434574986) (lf 85767678754844) (lf 7969930279830390702118) (lf 711654513434574986)) (node (lf 1581121) (lf 123151745466420) (lf 1581121) (lf 1581121)) (node (lf 13134604257418382426148) (lf 1130493676490096662) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3473729) (lf 6124985642184786214924) (lf 3473729) (lf 3473729))) (node (node (lf 11476983971) (lf 864785690750451752) (lf 1044953874094030918) (lf 11476983971)) (node (lf 48933703852101) (lf 13422362682) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906676941) (lf 1130517866820010022) (lf 15906676941) (lf 15906676941)) (node (lf 3539313) (lf 6493992585651732906004) (lf 3539313) (lf 3539313)))) (node (node (node (lf 42333143965709) (lf 5771788299) (lf 1044953870872805398) (lf 42333143965709)) (node (lf 130304007577765) (lf 15435874344) (lf 130304007577765) (lf 130304007577765)) (node (lf 6510223433) (lf 9150611993433217990732) (lf 6510223433) (lf 6510223433)) (node (lf 1007709) (lf 693635708220506120) (lf 1007709) (lf 1007709))) (node (node (lf 14161240211) (lf 7114276875) (lf 7969741127546529169444) (lf 14161240211)) (node (lf 105015777091763) (lf 8486529189186280128556) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510321741) (lf 137999715434504) (lf 6510321741) (lf 6510321741)) (node (lf 3178785) (lf 792726996127137800) (lf 3178785) (lf 3178785))) (node (node (lf 86322065875085) (lf 918820090991296540) (lf 1071957878195994672) (lf 86322065875085)) (node (lf 1153027620096901296) (lf 100061329965110) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 13208400242012121219142) (lf 1130493676758532122) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3195211) (lf 747674506507845644) (lf 3195211) (lf 3195211))) (node (node (lf 88253503491431971867082756) (lf 5771788328) (lf 1071984269562069086) (lf 88253503491431971867082756)) (node (lf 58829174317131) (lf 15033172026) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040902862) (lf 101166881923120) (lf 16040902862) (lf 16040902862)) (node (lf 3391869) (lf 1044949472692011028) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 548871) (lf 3539325) (lf 7969687076654419230742) (lf 548871)) (node (lf 125355869642914) (lf 136347495333928) (lf 125355869642914) (lf 125355869642914)) (node (lf 58829979607107) (lf 868410) (lf 58829979607107) (lf 58829979607107)) (node (lf 202317522370608) (lf 1130514568956166192) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 81000834017446539126980612) (lf 136348770959412) (lf 738675003700281370) (lf 81000834017446539126980612)) (node (lf 6936768500368374268044) (lf 864785690750517292) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085556937) (lf 136353133035596) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056381) (lf 101165002031112) (lf 2056381) (lf 2056381))) (node (node (lf 3556941829) (lf 1035951068658057312) (lf 828759099465662500) (lf 3556941829)) (node (lf 101717107859607) (lf 126455380754476) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332690034767) (lf 138001460477960) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227941) (lf 127554757672968) (lf 3227941) (lf 3227941))) (node (node (lf 103364630364300) (lf 7527136358968959959068) (lf 7969885249331675054128) (lf 103364630364300)) (node (lf 5570617411) (lf 12214288438) (lf 5570617411) (lf 5570617411)) (node (lf 131407277777095) (lf 1130507970409906202) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178833) (lf 7969732107153134878732) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597579) (lf 3489988619) (lf 828752501456273430) (lf 1597579)) (node (lf 1035927981061849222) (lf 126450682773544) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51132727140421) (lf 8486511185782886891584) (lf 51132727140421) (lf 51132727140421)) (node (lf 2023603) (lf 138001460527166) (lf 2023603) (lf 2023603))) (node (node (lf 385055) (lf 109960491499578) (lf 936838887815544864) (lf 385055)) (node (lf 1450033) (lf 819749697295401004) (lf 1450033) (lf 1450033)) (node (lf 1728659) (lf 15435874390) (lf 1728659) (lf 1728659)) (node (lf 3293443) (lf 891795194289242120) (lf 3293443) (lf 3293443))) (node (node (lf 2214780949) (lf 16644137080) (lf 8781541981979301953572) (lf 2214780949)) (node (lf 136352328261814) (lf 123151745237044) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332555735073) (lf 1130496974353940492) (lf 53332555735073) (lf 53332555735073)) (node (lf 3522861) (lf 130854232637448) (lf 3522861) (lf 3522861))) (node (node (lf 14966579355) (lf 918820093004709916) (lf 999907981276201030) (lf 14966579355)) (node (lf 11953832472922519257092) (lf 1035927976699150390) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 128108608659657) (lf 138001997414432) (lf 128108608659657) (lf 128108608659657)) (node (lf 3408225) (lf 7453340366678639755276) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11074117765) (lf 9060565032) (lf 792716002353086486) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 112156226453544) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 13422477384) (lf 1695823) (lf 1695823)) (node (lf 7986667575) (lf 1130517869235929162) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214731789) (lf 1035933476472012864) (lf 127555160375328) (lf 2214731789)) (node (lf 12886352016) (lf 9150449846254446313516) (lf 12886352016) (lf 12886352016)) (node (lf 53332287348809) (lf 1035951066711900256) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260685) (lf 12348293128) (lf 3260685) (lf 3260685))) (node (node (lf 50029725442067) (lf 7527046286976412385308) (lf 101166210383910) (lf 50029725442067)) (node (lf 34638576148527) (lf 1117002666804314164) (lf 34638576148527) (lf 34638576148527)) (node (lf 6778806307) (lf 138001058529300) (lf 6778806307) (lf 6778806307)) (node (lf 3440955) (lf 972891874627551240) (lf 3440955) (lf 3440955))) (node (node (lf 2885984291) (lf 1008892085552283676) (lf 127556905418820) (lf 2885984291)) (node (lf 8486430125394151096454) (lf 12214681654) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941613) (lf 1130517866685792292) (lf 1941613) (lf 1941613)) (node (lf 3457387) (lf 6051225691885624573972) (lf 3457387) (lf 3457387)))) (node (node (node (lf 4899282953) (lf 11543830572) (lf 999881586957123606) (lf 4899282953)) (node (lf 11068532859376786292748) (lf 737320) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14966972619) (lf 13690912844) (lf 14966972619) (lf 14966972619)) (node (lf 136904835801273) (lf 693631310173929480) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1812127763) (lf 9328869462) (lf 972886377069330464) (lf 1812127763)) (node (lf 1499191) (lf 94565114232876) (lf 1499191) (lf 1499191)) (node (lf 51133398212635) (lf 138000521404464) (lf 51133398212635) (lf 51133398212635)) (node (lf 3490073) (lf 972867685371379720) (lf 3490073) (lf 3490073))) (node (node (lf 18143888236565) (lf 10469408796) (lf 891813892698193962) (lf 18143888236565)) (node (lf 175926222913568) (lf 123151745499188) (lf 175926222913568) (lf 175926222913568)) (node (lf 1062977070778040484) (lf 1130507970141470742) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3178821) (lf 7969669056758351577100) (lf 3178821) (lf 3178821))) (node (node (lf 8338730055520019054755) (lf 1008900880973791272) (lf 8191327257303536304202) (lf 8338730055520019054755)) (node (lf 119311039013063) (lf 13690830906) (lf 119311039013063) (lf 119311039013063)) (node (lf 7449960551) (lf 1130500274902138922) (lf 7449960551) (lf 7449960551)) (node (lf 3252619) (lf 7969786154746709934100) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548899) (lf 85771235524636) (lf 101165136347158) (lf 548899)) (node (lf 125355869642884) (lf 900819985864507432) (lf 125355869642884) (lf 125355869642884)) (node (lf 99740291233317385788735498) (lf 109964048269376) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1007735) (lf 138004279984176) (lf 1007735) (lf 1007735))) (node (node (lf 95118293049477) (lf 100059450884107) (lf 101165405077530) (lf 95118293049477)) (node (lf 8707709974640019669132) (lf 94564040212524) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8265082710607389065360) (lf 136347495645270) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 140754267504828) (lf 972858889278226440) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 85771907383428) (lf 15033524320) (lf 8191147092427720228900) (lf 85771907383428)) (node (lf 100617327796375) (lf 864791188308672564) (lf 100617327796375) (lf 100617327796375)) (node (lf 15034212558) (lf 138002668584968) (lf 15034212558) (lf 15034212558)) (node (lf 3260711) (lf 936845484885409800) (lf 3260711) (lf 3260711))) (node (node (lf 2214846491) (lf 8486367050803601473564) (lf 1044953872617635888) (lf 2214846491)) (node (lf 97322144410151951708749891) (lf 7527172402059630149686) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 131407143526599) (lf 1130517866014703642) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408215) (lf 828753600296828940) (lf 3408215) (lf 3408215)))) (node (node (node (lf 7158066364012550996100) (lf 105562176487464) (lf 8781388851895389683734) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 900825483422728232) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132458639373) (lf 125357211287616) (lf 51132458639373) (lf 51132458639373)) (node (lf 1859795) (lf 1130525565012131902) (lf 1859795) (lf 1859795))) (node (node (lf 1187979) (lf 9060433978) (lf 792724797103849504) (lf 1187979)) (node (lf 3288703017) (lf 918828887084318764) (lf 3288703017) (lf 3288703017)) (node (lf 14497235092) (lf 1035951066443415642) (lf 14497235092) (lf 14497235092)) (node (lf 3449251) (lf 999881586956746760) (lf 3449251) (lf 3449251))) (node (node (lf 5972959255) (lf 85765799608348) (lf 8191327236412815376420) (lf 5972959255)) (node (lf 34638576115755) (lf 475188) (lf 34638576115755) (lf 34638576115755)) (node (lf 12986944728738600452128) (lf 1130512367516958732) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3309873) (lf 118753161936904) (lf 3309873) (lf 3309873))) (node (node (lf 999903581552459926) (lf 1035913683047989276) (lf 972891881070067792) (lf 999903581552459926)) (node (lf 47833655337027) (lf 100062672404534) (lf 47833655337027) (lf 47833655337027)) (node (lf 128108541542600) (lf 138003205521440) (lf 128108541542600) (lf 128108541542600)) (node (lf 3539297) (lf 8191264172823892541452) (lf 3539297) (lf 3539297)))) (node (node (node (lf 73735) (lf 1105960) (lf 101165136642070) (lf 73735)) (node (lf 94569476931722) (lf 112157300195368) (lf 94569476931722) (lf 94569476931722)) (node (lf 7449747535) (lf 1008916274808094792) (lf 7449747535) (lf 7449747535)) (node (lf 136356019617974) (lf 972891876573773904) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 3288473609) (lf 1008916276754251848) (lf 114361557975072) (lf 3288473609)) (node (lf 3557187619) (lf 8265042159511796252716) (lf 3557187619) (lf 3557187619)) (node (lf 5973401673) (lf 1035953265735155812) (lf 5973401673) (lf 5973401673)) (node (lf 3211535) (lf 111055640723464) (lf 3211535) (lf 3211535))) (node (node (lf 50031738707987) (lf 8412490002516081475612) (lf 972878685722574886) (lf 50031738707987)) (node (lf 11732412989545260630046) (lf 1008918473160097844) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15369789635) (lf 1130514567077117972) (lf 15369789635) (lf 15369789635)) (node (lf 3211583) (lf 127557845057544) (lf 3211583) (lf 3211583))) (node (node (lf 6644097059) (lf 125354795368476) (lf 127557845057604) (lf 6644097059)) (node (lf 1646665) (lf 105559156588602) (lf 1646665) (lf 1646665)) (node (lf 7315742765) (lf 1130496976098770982) (lf 7315742765) (lf 7315742765)) (node (lf 3309935) (lf 101165002129428) (lf 3309935) (lf 3309935)))) (node (node (node (lf 352267) (lf 9328607284) (lf 8191246163922941165590) (lf 352267)) (node (lf 97318390292621) (lf 1117015860944044072) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 13690945612) (lf 16040845519) (lf 16040845519)) (node (lf 1121531562716496056) (lf 792710503452475400) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10403094675) (lf 126452897726550) (lf 999917870841004064) (lf 10403094675)) (node (lf 34638307581975) (lf 1035922479141044268) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825608357357961290) (lf 138003608412254) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3277083) (lf 101166210138120) (lf 3277083) (lf 3277083))) (node (node (lf 51129505521685) (lf 819740900128636956) (lf 101166881472560) (lf 51129505521685)) (node (lf 141300197744825) (lf 1117018059967332404) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892455) (lf 1130517865746268182) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 6272586616372495335436) (lf 3162439) (lf 3162439))) (node (node (lf 55528357404707) (lf 1116987273641295912) (lf 1044953874765119568) (lf 55528357404707)) (node (lf 118761216090310) (lf 136347495612474) (lf 118761216090310) (lf 118761216090310)) (node (lf 61030076833839) (lf 1130512369530224682) (lf 61030076833839) (lf 61030076833839)) (node (lf 3449251) (lf 936830091722784788) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204357) (lf 900805696709787676) (lf 936831191234117654) (lf 1204357)) (node (lf 56628540203047) (lf 1026920777309929512) (lf 56628540203047) (lf 56628540203047)) (node (lf 112163810721930) (lf 1008911876090413120) (lf 112163810721930) (lf 112163810721930)) (node (lf 1007667) (lf 138002266783818) (lf 1007667) (lf 1007667))) (node (node (lf 6346382602072256233604) (lf 900819990092513334) (lf 127553684144154) (lf 6346382602072256233604)) (node (lf 4228259887) (lf 1116987273641361452) (lf 4228259887) (lf 4228259887)) (node (lf 1008921229187940496) (lf 123152416637014) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 141303889002688) (lf 82465519747080) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 3691241495) (lf 15435874315) (lf 891813892295540772) (lf 3691241495)) (node (lf 7010591510958326464662) (lf 1026920777309929524) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123160269275294) (lf 15570264072) (lf 123160269275294) (lf 123160269275294)) (node (lf 3457321) (lf 104465953177608) (lf 3457321) (lf 3457321))) (node (node (lf 2080595991) (lf 900805693421453340) (lf 111063023042628) (lf 2080595991)) (node (lf 14161633475) (lf 918834385313693750) (lf 14161633475) (lf 14161633475)) (node (lf 135805189808295) (lf 1130534358689366042) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359067) (lf 1044928581433901068) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483101701) (lf 112155286634507) (lf 7305658333195195957270) (lf 2483101701)) (node (lf 1333088032240467976) (lf 1008911876090232872) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 114912724082829) (lf 918844281186779208) (lf 114912724082829) (lf 114912724082829)) (node (lf 991349) (lf 138003608223812) (lf 991349) (lf 991349))) (node (node (lf 1302667) (lf 9329000506) (lf 972868784883023904) (lf 1302667)) (node (lf 4362477609) (lf 94565114003500) (lf 4362477609) (lf 4362477609)) (node (lf 52232775720983) (lf 15301640282) (lf 52232775720983) (lf 52232775720983)) (node (lf 3383707) (lf 101165404733448) (lf 3383707) (lf 3383707))) (node (node (lf 5972860937) (lf 85767947091996) (lf 1071984265669754916) (lf 5972860937)) (node (lf 11585104751532957909034) (lf 1008911876090232884) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1153045214564909264) (lf 1130534357749841932) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3473717) (lf 936857579513495560) (lf 3473717) (lf 3473717))) (node (node (lf 6509830173) (lf 1008892084881145884) (lf 127557845844056) (lf 6509830173)) (node (lf 56630687948871) (lf 1008906379203444790) (lf 56630687948871) (lf 56630687948871)) (node (lf 61030211084331) (lf 1130494776941264932) (lf 61030211084331) (lf 61030211084331)) (node (lf 3457381) (lf 675621310113693716) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1237127) (lf 94561892663307) (lf 972878684648833046) (lf 1237127)) (node (lf 11476942986) (lf 123151745466408) (lf 11476942986) (lf 11476942986)) (node (lf 6375989319) (lf 126457259802696) (lf 6375989319) (lf 6375989319)) (node (lf 1693419988264583256) (lf 1130534362313244752) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5436219409) (lf 13422878792) (lf 130854232637472) (lf 5436219409)) (node (lf 3691405331) (lf 8265060173910305767468) (lf 3691405331) (lf 3691405331)) (node (lf 8120967257) (lf 136354743648356) (lf 8120967257) (lf 8120967257)) (node (lf 3326223) (lf 15569518600) (lf 3326223) (lf 3326223))) (node (node (lf 85232590957989897410068490) (lf 819740897712701468) (lf 972868784883269670) (lf 85232590957989897410068490)) (node (lf 12886466718) (lf 1117004865827602484) (lf 12886466718) (lf 12886466718)) (node (lf 1876069) (lf 1130488178931875862) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 130857453862920) (lf 3350935) (lf 3350935))) (node (node (lf 11476967587) (lf 94561490010152) (lf 8191291226307494019142) (lf 11476967587)) (node (lf 48933703852103) (lf 109957203165242) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315693645) (lf 137999849914406) (lf 7315693645) (lf 7315693645)) (node (lf 3441009) (lf 972858889278324756) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1400971) (lf 109960491499572) (lf 8191291199919214952470) (lf 1400971)) (node (lf 130303739125901) (lf 1117018059967332392) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750395977) (lf 9150593979034708475980) (lf 53331750395977) (lf 53331750395977)) (node (lf 1007707) (lf 999876089398525960) (lf 1007707) (lf 1007707))) (node (node (lf 12013723795) (lf 704523) (lf 828753601907441700) (lf 12013723795)) (node (lf 11437512784544503578662) (lf 1008900881645305900) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510321755) (lf 137998775795720) (lf 6510321755) (lf 6510321755)) (node (lf 3440925) (lf 972868784883023880) (lf 3440925) (lf 3440925))) (node (node (lf 10478164982626875817996) (lf 9150404801462079504412) (lf 972878686393663536) (lf 10478164982626875817996)) (node (lf 1153027620231151800) (lf 16643981364) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 65428391780423) (lf 138004279771158) (lf 65428391780423) (lf 65428391780423)) (node (lf 3342663) (lf 1044919785340747788) (lf 3342663) (lf 3342663))) (node (node (lf 55528894308389) (lf 105557411659816) (lf 1044957173836922968) (lf 55528894308389)) (node (lf 127557846040777) (lf 7114276922) (lf 127557846040777) (lf 127557846040777)) (node (lf 16040902862) (lf 1130525563669954602) (lf 16040902862) (lf 16040902862)) (node (lf 3187075) (lf 8191246162823429537812) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335431) (lf 1008892087766876188) (lf 1071939182068498454) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 12214255656) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 51132727140427) (lf 1008911876090445888) (lf 51132727140427) (lf 51132727140427)) (node (lf 111830139851395718072385586) (lf 138003206307928) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7527046286980775231620) (lf 1008906381418037302) (lf 792723697592205344) (lf 7527046286980775231620)) (node (lf 7449468971) (lf 7527091331768779194412) (lf 7449468971) (lf 7449468971)) (node (lf 5839151123) (lf 1117018059967332438) (lf 5839151123) (lf 5839151123)) (node (lf 3219847) (lf 792716001010696200) (lf 3219847) (lf 3219847))) (node (node (lf 86871553228934) (lf 1138794) (lf 127554355232804) (lf 86871553228934)) (node (lf 9076653869361651826838) (lf 109955995090996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690051105) (lf 1130488178260787212) (lf 53332690051105) (lf 53332690051105)) (node (lf 3309867) (lf 114361557975048) (lf 3309867) (lf 3309867))) (node (node (lf 6375596055) (lf 918820091662532636) (lf 15570763844) (lf 6375596055)) (node (lf 55530236715075) (lf 112162400469046) (lf 55530236715075) (lf 55530236715075)) (node (lf 9076843046387410583718) (lf 138000520839200) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3539291) (lf 1044931879968833548) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4630618117) (lf 125353386082344) (lf 6494019608349008805910) (lf 4630618117)) (node (lf 58826892337187) (lf 1116998268757737512) (lf 58826892337187) (lf 58826892337187)) (node (lf 114362968260748) (lf 9150503904843137646664) (lf 114362968260748) (lf 114362968260748)) (node (lf 8121147479) (lf 1130522267014070342) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695903) (lf 1138746) (lf 101166881308704) (lf 1695903)) (node (lf 106114751766673) (lf 7527136367765052981292) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232641372183) (lf 16643981402) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326217) (lf 127553683800072) (lf 3326217) (lf 3326217))) (node (node (lf 1261056276323024904) (lf 10469310492) (lf 7674638259462424887334) (lf 1261056276323024904)) (node (lf 12953559197) (lf 109956934729780) (lf 12953559197) (lf 12953559197)) (node (lf 140752589619408) (lf 1130493676355878932) (lf 140752589619408) (lf 140752589619408)) (node (lf 3408183) (lf 936859778536783880) (lf 3408183) (lf 3408183))) (node (node (lf 6510092321) (lf 1116978477548650524) (lf 130857454469230) (lf 6510092321)) (node (lf 98531217821735768159698950) (lf 9150611981338590085174) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 109412288176133265261609034) (lf 138001058660388) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3457383) (lf 7305586274501646270484) (lf 3457383) (lf 3457383)))) (node (node (node (lf 4899020805) (lf 94567060389932) (lf 7969849206241004863510) (lf 4899020805)) (node (lf 24741897609229) (lf 123151745499176) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448519) (lf 1008918473160179788) (lf 14027448519) (lf 14027448519)) (node (lf 136905775325369) (lf 130857453920366) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1204243) (lf 112157300195339) (lf 118753161936928) (lf 1204243)) (node (lf 1387172460461703204) (lf 112161729380396) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 16711885001) (lf 137999045009434) (lf 16711885001) (lf 16711885001)) (node (lf 3293463) (lf 101166075904008) (lf 3293463) (lf 3293463))) (node (node (lf 86871888846986) (lf 85767947190300) (lf 8191327237512327004198) (lf 86871888846986)) (node (lf 35738356162593) (lf 125351037157428) (lf 35738356162593) (lf 35738356162593)) (node (lf 13134604257418382180388) (lf 1130494776001740822) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3506497) (lf 6051207673089068548108) (lf 3506497) (lf 3506497))) (node (node (lf 12013854883) (lf 900814488306286632) (lf 8781623065464292442182) (lf 12013854883)) (node (lf 44535120437257) (lf 112156226453562) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676909) (lf 1130522264866586662) (lf 15906676909) (lf 15906676909)) (node (lf 3359091) (lf 7969732111551181389844) (lf 3359091) (lf 3359091)))) (node (node (node (lf 42333143932933) (lf 9328836660) (lf 8781623039076013375510) (lf 42333143932933)) (node (lf 103915728511117) (lf 868392) (lf 103915728511117) (lf 103915728511117)) (node (lf 101553310987325458780586000) (lf 125358016593996) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 893021) (lf 81366008102920) (lf 893021) (lf 893021))) (node (node (lf 1220629) (lf 9329000538) (lf 8191102056431446442020) (lf 1220629)) (node (lf 101717107957927) (lf 1026915280154820652) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321693) (lf 137999849668616) (lf 6510321693) (lf 6510321693)) (node (lf 3277089) (lf 891806189405683720) (lf 3277089) (lf 3277089))) (node (node (lf 103914386186389) (lf 85767678803996) (lf 891809487940780080) (lf 103914386186389)) (node (lf 1597507) (lf 100061598400566) (lf 1597507) (lf 1597507)) (node (lf 13208400242012121219110) (lf 1130494776270176282) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3260747) (lf 891789696731185164) (lf 3260747) (lf 3260747))) (node (node (lf 88255274378863047984037892) (lf 6040223784) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 50032947060803) (lf 1117018059967332410) (lf 50032947060803) (lf 50032947060803)) (node (lf 7449976913) (lf 138001058758704) (lf 7449976913) (lf 7449976913)) (node (lf 3416479) (lf 1044953870738587668) (lf 3416479) (lf 3416479)))))))
set_option maxRecDepth 524288 in
private def p37547 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x95c6f352ed88aa1164975ce07249e3812971c5bd070a13ac20752d7a49e39026dfc0df01ce4a8c6c04007a54e001c6df86870d060df41aa831125c54b4e25f8e14a59f020c15e86c325031fe43954dff80f211740604dbfa56e4a7c02c868706060d541ad822306ba02dc05f818d035a069401681c303aa061c20c8dbf1bfe367c6c18d291b7a379c7068e0702d213ac12f894a9bff014494092cf1bfe096c12e8d22a59f01446e292d7259d4a0634381871a4e36e46c08d9d1be237dc130816909d6252a6dfc1a9016e4a7c9698d60800f016400381d51b7e4a040d492e2a5d31f9c36d52e78db64b963f386d0a5c73594682812d1b414a06343868325014b863018d0e8e5f1aa439752df8c06363a96ed2db1b26067c6ab52db832e066c6ba52d9800a0eea965c5bd1ad94af6036806f1b0121860238204800f1a1c34192bd0352001c6ae8d99025a33f2003c1a9000e367c6b1812d1a05001e95380732592001c43081c7034a06a40d6818d017e1a1c342828900b2096c6df92caa5ab12fc08d52cb80e6180c6b28e1b00a237fc94e8e169b7f0c0c111486180b2088c1818de8800f1a1c342807325920a249538019005200b495188611b7e02cc05f818d035a026c04b84190836059400381a92595001e01492a303861a1c34292c9051201bc14f92d500a2001c96b8d831c1a381c073845b09d616f420692ab02a54b5e119825b1a1a37fe14f806f08aa16f457882490e361a7c36780ad01a635ec2758db0800f36f46be8d991b92371407380d3000d36fe1ad83031b7e37fc1198d04a5ab1a1c34292c905124b4c1ad830306223592969c029254600b405f81ad035210646b18d5d1aae35b46ba825b0b7a13ac57852cba5963582430c6870d0a01cc9648289254e218418189f114fe37a4968c2411459218601492a3005a0064343868500e64b241448355250e0d6c1ae809b012e02fc0c681ad0352106c0b2841925a2358c6b08d5b1aea35746ab8d6d053201bc069845b09d6096c4308728a5a3014496592cd259f0a7c0378e071b8a36a4724825b01a6116c39452cd8b7a29fa965cd9d1bce36046fb8df101a60a6403680e7000f116c2758006a593077412b52c7838e01bc21b8e391c9a010c1c18010a58b07dc64952c386da0c0c1aa52c185ce0d7495d5249a4920af295fc29500a602b439486d106ba1a8c1aa870d05ce086295ec35b06ae0c0c1be52bb857a492410c52b98ff21baa95bc6870d0a0a3414892b380ee4aca95ac2912567075c12b52b18836493c21b8e451c72395c1c083d10efe3974957c4670a314ab63fb876e8eff112c02a819b015a1b34368869b0d461e1c3b9847f0a0a0ee2377c6eb0d4b1fe4367400782a61bac377869f0d4a1b3c3bf80ad000e1022953d2a71c494aae37787cd0efd4a5605692950df94aa603a815ea5234a440b480731a6d4a26316862100ae016418e9288a54f36d468d92a703524a92953c35b060a4a960968d78a547069493b52a18f9a1c3a94fc07704a54a7621b8414a46b01e491a47c38ffe1f0a94dc3050239083e38880ad0d521b52103c2070032083a94bc075252d029605380a52533072c10c529781ea058a394c2bd015a1ca494ac7f70d994a4e06b82bd0e521a6c36680ad0892112c945529182ca059c0b48d551a6e4a3e0228096a51b115c229928b9c8a493c726528981760d6a943c0b306b54a1602c928383aa088a3ecc05903aa0892358c6b10fb14a061be8356a4ff15ac93ec01b005a08123fdc7fb0d0149ee31584aaa4f311cc21e527780ea058a93ac46b0a31499623585368e8302fc1ab46b58d6a1d0235bc3390e861adc3f4865483c349943a141df83be078431a527389be49c62d48668a4df13fc0db852ca4db0234222526b829205d292ed25d0e851cd63f587338ffe1cca297c6810a5e1cd43fe52698c961a4c191866c8d671eac359875f06c9499e0ed802e8e7b202439e47358ffe1e9a357c73506ca1abc3ad526590121cc2931c2e124771a0491d87348f2f046417c46f38f2e202437946e78d661b9a930c067099e3ab292fc8090f2d497640487e88f1b20243c646f78dee496e3f78734a4b3191c26581190981495e3149226a4ab177421e525389ba1a4433444978ca614ac3f687ef0f51123624680b5092d094603b81d704a14946078810e88230e44208524f80f211941c88418a49b03b408746718d2219c2925c10f0052082a924c7090fee1ca2923c0b3016a1442922c33d0d1d490e02d83c4a483160c2c58634a47f02e405e802ea47b1a043da923b8fde20020edc1d903b618d291cc05b08ca0f1291bc0791a2648d62338418a467016c3348649079948c6324866e882301e423284108a2734342758d128a1f144c05f850ea45f118428a522d8bc218ac915c3410d1d48a63159227867e1a3a912c4f90cee100c2e6922389de1a043cb922190121fea127c1dd049d487e31b86550aba48763f587b38ffe1eca90dc6810e4a1f6c40152198c56485e2f0868ea42b18cc31281a3034a0c6a909c67709f2100c27a5211890a122c06046578c6e18fc268865682bb03f40ae520f8c6e190432b520d894a129c017520b8bd217ac05652098baa0ac430652078cf20b4c1a28336a40b13dc33b8505093613ba901c5d309fa10c2900c2b10baa0992329c6370ca547fe23c847d18ed) (ReplayFast.packedGroup 6 0x4e2c94acd5d045e33da69fc91b05de34fc93b802904464a529cec65527371a043f587ff0ff934fe177807512361a1c69f818b13a6058401482231a8205b46924d3f834e02fc05982ef26da01d4341868726ee4df41a18379123618a43428d3f02c200a400b8223012e09ec6db8b7503ee15ac66a4d3f85de34fc94ac1271a8134fe341868726ee4df41a18379123608a49418b75252a2c2c0f98d3ea52b18ec48d928305de0b4c1538095252a33540fb82df046a4e6639b87178fb61c5a94acc850c521a142b385a70b1a316424884791952394c25f8e3c923f364435b8c07123629fc3438bc7068e32f448f891d1af64db46ad82ef1b3608a49649283044615bc6ce8d99005200b40e18b7503e605840b18b0b0492062c05f80950e3610642fc8c850ff236a46da83fb0f971f2c2f84d918d6e301c6c8807526da4da4077816124ee05940c681a7252a2f1c08c8ca8a52b34746ad8d7519ee01ac063804f19524ddc5e38347197a1414284929503814e5e3e686d2a72b4e546ad813919ed4e56098812f19f536be6b98daf025a34426c8d3911aae33e40988d851b2236549c9c66706514e4602b80ed02414e3e2fc8d788d6f1adc603538d86da0d5235bc6b7178d4e2e03a816302be1a1c014801701de081413d818a8f331ffc3cc47438b4a159a35bc2d30ce61d0c66e86370c821ada3a1c2d316ea18ec53f867306721d0c40487312716384c9b78d84a71718a4342862b16ea0b7c17081e903ee03fc66a85670cce12b23f6c7ef0fd94e2636a80aca70f361c9b68d66a70b4db46c253838c760b341705381883238aa9bfc2571bd54dde1ae9377180d4df69bb8bd0a6f7014c94c821925f636029bcc36d1b094dde5e38345186517ce97c856f0be54dd616682dea6e738ac22a8e32a6e301d4129536f834a0d6a9b6c1a3252d4da603a80ef02fa05829b1c12d25ef04a469e52d388c617e2154c2a913e10c166c085bd1b190aa615382a9000e0c1496942a9860a0aa44f892d39ba608c468245138a2633e2154c2a906b60c1418885f50b2a0ad46b28e2325a62baa15ac46f0bf10aa6182929f054e1a1c34180bf031a06940d481ad0bfa4af41be92f70b2a0d541738ac91c2a388c4f8845705520ad46b28d85097e039c97352d585260a546e74dbf80a237dc6f78dbf033e4b52997c38500210c16182933926c60c0c9975363860a0a9c9989337a6ca0d6a95fc0ef25454a3e05980b7251d34fe69f81271ab90c161829337253e4c949b1801725464af494d9369257e08c49a08cfb19ee01249b5c12719e54d8e9b1936b2537015c0d4929aa6d74a7c9b192a3257a4cdc992830526d24afc1188cf90bf211a4237851315e54da66809367a6a6367295fc1cb24924afa9b1d33726c64d9605f85f8a6c700a499b9325060a0a54029835706ba08149a088250e52492622385f8860b0a5494f818d01424d5c1ad835705ce0c141ae932124ee00a400b82052682492405253619b5206446b653378d3e063499b932124ee00a400b8205268227c2990d3211aae063c6ad53378d3e063499b5357831a36740c781911b024a5c6b0469f854e1a7a9aac249015a1a9438d52cd835a146234fd2cd254e4cc499c93550d3e115422c933a8d3f4a9c9989339259a4d5406980530532001c9ab8d0100de02b49a886cf0d3e1c6c9b08299055e072c03786290c4209242de8d0d2676493c2bd85a3160d4d860e5806f0532096495b82490b7a343494e92e0a6af01dc129825704b24adc139802903864d0495192bf00da33e29aac0d304624d5403b825304ae4adc00f8029005a4a8c9ab934f00da04b46ab5357888e113c22a845b0832391c72480db035a03029aad35726aa115422c935d26bf04b46b6535da49e4d6e0968d6aa6b337c49278deea6af01bc9a953558462034c9a89353825a35829a8c1cb257e4b4453f52cda6624a9c00386290c424c9467d8231259a36a492785a31b4e15ec53e52cd80e211549668d9d269f01dc129825704b2070c95f534d882a4c9c20d803301094d2e0e5857b043d4d260569347a5ca4a629a2c7e70e194d0e6b08d43025234029a0c22d046233f299fc6031b551af63f386bca67b015c091533b9a1a493c6855331a6624ce60d49337860a0d6a99ac6031bb94cce2de8ddaa663001c997cd5f1b3604b467f532d88aa11646ed924f1bb14b9e02880ad25ce046a995c8090e854ca605f835aa64f01e492784151a5e10dc71e532581a6033c67d53238c760b7c39a8654a64306440cb8d7aa63f376c2bd8e3aa63b1fe4361531b85ce4a6298ccd7f1b1a15ec9278d8aa443187c34092210fbd4c5e2f38cbca62b036c989c047012d4c46037805303964be4124870b261f1fe438d52e5a5ca1c32986c18f02d202b4042930b8d9a1fdc360469b80661aa4034821b0d72003c34d876f07754a7622e929ca5b3115422c8e3a8d5b1ddc05686ad0dad1aa638487110d361aa435c877525b11a8e35193098da202b2983c0ad0d9a1b4434d86a30d721dcc96cd2d900d14c1605683bb0da24c0e3f38772a60309cc12952ff80a601546ec52fd8532180c6ee8e3d25f2116438886a90eea0eec1c292af1c8d4bee0e18256a5f3072c10d529d80e64a7297bc6870d0618b4310831d06fa0d5297ac385097e0efa979c57b07754bc60148256a5df014c10c92990386)) (q (ReplayFast.packedGroup 6 0x1fdc360808304b2097c6d98d98a7f703149fd5415853a0a4c70054138bf238caa08cd2126d234f29fdc1430a0e02fc06680d11b56348494e93fb1b5136ce0ea8db30409503e11581a7281b04b46d8540b817e114422a8e411cba50262ca85fca80f04b46cd540587aa375aa00c2a51bf54fee2de93aea7f34f147218db8a5f704b46d44e4381764a0a6bbc5950802390a115c2110286141c0d381a526da06340278d5f1ab6359c6ba93c5019a4fd46b0806f053a02b436887e70ee64bec173822b1ada16f46bb8d78845702fc05d80b7009e493c20c8d6b005a0dfc1158d690ade4fce1ea83baa76315bc1124d77880235da97dd36d034e35d49fa81a51ace08446af93c51ac20a746ad80cd031a013c03780ad0da61f343a992fb1ac60d7c1a652fba6da069c6ba93f5034a359c1088d5f278a358414e8d5b019a0634027806f015a1b4c3e68753031a02cc44ac34d0e1f0d741634401817e16242fe42118286141c0d381a526da063405b804f0c5a1884108832127e61c3c6ad8d671aea033415093f5112a4fe49fd80ad1a3a1b3436786d100661fdc3fc87e70d821a7438692fb045e35741368d61039610040b08165010609045c352fb816e4a6410c92fb1ac122569b681a50e1e359c1508d5b019a4fcc316862104220c840a18507009e1a1c34183791ac608c41af889528011c3e38793b127e303349928d9ea7631c3c9d88231025a367a9d8d3f3034e4db40c680bf016e013c9f882a1275204b469e8db126d203bc690816100d605949f387110f464ec29f3c0b72532086497d8d9ca73f116c946470f8e1e4fcc9b681a50c5a18841088321143d4b96972821c8eab36a49278da68e1f02cc163822f273e4fcc0d3818d017e02dc027835d27e20a8438793e71b7237249e682571a46070c0358754a7cf069c1368df704da063405f80b3058a17e413d8dfb1a4e116c03593e6a8071b4c9ffc7cd0ea54f966ce826d1b314e7e05980cd018a36649cf8d208e1f0a849f981430a0e069c0c680bf009e4f9438753f3a7e6050c28381a526da013c34386831ab6359c06682a127fe0de49f6823106be232ca00d36d1ab606946b3835f034e35d49fa818d0e5209649b88d6104822f4a9ffd36d034e35d49fa81a51ace0a846ad80cd0286141c0c680bf016e013c9fc80ad0d9a1fdc36093fb1a3a00cc9d48d3901de05840b280850106106c12c841526e235b46b085bd271d4ff61ae8259058110069b68d5b017e02dc01580df01de10640088d391ada10040b68084a7f74db46ad9369026634e29fcc06f00d635849fbd3cd1a394fd622984571ada493c6b553f3834a0bbc9f753f1834a4fbe0968da2a7db38041778d628e1f0a6c0e5806f0da61c3c056821f0ade17b42fe928d1cb94fae9bb8bd08d4b004405686a50d391c7e3d1871e9a8f18b43108133025a351c6b280ed00ae047c09081a9063136f66de92b31bcd4fa607693dc8eab0d343a887550fce1e8c38686d5043e02b42b7845b0bf64a329f3c0ad0da64f963e6875306994f6e9ed8d9684db075c13653e388b617e494653e180ae04829efc4191b894f7602b81ab023d4f6e1998dfaa7b3082c9ebc1d705194f56076929aa7a70ccc1a753d18eae1dda9e7c36d058d4f36039826f04a54f2e98580aca7931b3c05646ef866602b43778150a78f379c1998e00a78b01dc96453c3923e0d9a136c07704da09529d4c12927514f0618183789b5f4e546d753bf866605429dec0cd018a367c6cc8d3f1a414eee199824689e313dc24d850509e14ee62828cc4a76f17e470853b580de091a0afc0750d0e0b0405980d902be4ece93b80ef03154eb615683669b6701d434380170092011c0c581608e030a2414780d9058d141e027891b26da01d40ac82e714fe18b43108db306ba4eb405f818d034a069c19092c900c632f448e93b3026604b469c93871aea3584077829d02c20d340b287550f461b5438080ad0a0e07029d9c04f26da01d46ad8da31b623674094829d1a7a0d34077875502c21e8c0b293b18daa1b24056844d08a6115c9a68da8a75f17e46da53ada756246a3a2c7ff0e894eae93b80ef26da4d8c69c93a98266356a6d9c91b26da056431686211b660c6c9d2c1a506ad36ce48d936d1b654e8e05982c69b674e546d793a3274e36ca9d1c12d274e35da48dccf9195229fc48d8d831b2a361493d866702b208c46bf83071aae4e8c28784e31b260fac25f8d8aa74729fc03384db18b1246e67c93a3123634ec0768a7f0d0e4e946bf822f1afa0124087818701b24e7a9d3c66706594e960ac83071b094e8e6ab812d1af51e2e3c593a18eae1b2a9c5c71f26271e8c364529581b209ec1604d9187d20f2a69fc07301b209ec989491f8fda1d6a48dccf90f9704cc6bd41598d0e36440ac8d3b030a274c0828b748d6f146c287415994fe1adc6038d91123e05645e343478e3e00443d186a682b34db403a891b068e247469f938b017e069c6ba81591abe08a49649283044615bc6b08d5d005a070c5ba81f3083209246b6871b08a617e43fc87cb1af105669b68d3f271602cc03a86830d0e4ddc9be834306f205640b0818b252a1a0c343937726fa0d0c1bc939f84f60b120acc0b326da34e403a801702b24a544e9816d1a3a09ec04b538ba6da34fc341868726ee4df41a18379123649dc01482231abe) (q (ReplayFast.packedGroup 6 0x4d62030c45b0dbe0634027806d015a1b4c3e687530da21f9c38687730d9a1fdc360805d035202fc05b86290c422e2c92784150832168c20d837f254211cc94e935d26f60184697816926994dee0368dd71a4a00e40b4808480c301b4027857b25f20eec03083d5261a34b29aec04f1b36369c6d292f38af64fca950c0b7017e01740d4845b031a013c03680ad0da61f343a98b8b08320dfc92786d10fce1dcc9508d9b1b56369c1ec92f2a5430d8402e86830a7a02dc05f81a908b60634027806d015a1b4c3e687531716105420d924f0d9a1fdc3c386c125420ccc1a58c0517fa06e4292934d0af63772950ce2d1c5214941ec847e971706349508b8b1c554a86339833317f20d3c60384eb09d213942dd85b71bb633b4905c2f105d24882364c6c91b4536ce2de8bf68dbf01740d483610422033406780c501a235ec6d18db11b6a367c6908dab279a4a746ce86c99b520ccc2de84eb17ed01761b0805d0422063405b804f1aae357c6ba806d0dbe4fd43648d6104ae00b40eb8d5d045e4d946bc82a31b66083c06780c527ee358a6d9c0bf017615bc2bd83cd1ad5083e107821a8d93017405f938f00ba357c1b08d7527ea08446ab86c91ada2e2e27587e18b7a32f2364c0bf016e013c9278415083235ac20d837f0af635a401c83d507761dbc3fb8767074d0d8602e82110c5a18840d681ab0642359c6ab8d5f06c208c41178d631aba09b46b083330d92084c5c346c980ba06ac6af83610462358c9b282111aae06b46b3822f1aba09b46b083330dbe01b41508d5b019a063402787e10d9230123f0cd790c5218841268c030e36168c3fc924f0d9e35b422a80ac8d9318a43108d790b4616f49278d6c86c301740d58d5f035a359c6ad862d0c420c8405f836126ee50649c786df0422355c03682a1019a063402786c90e221e8c36a80ad080a11649ae8d6c8d930a8410c834514590d8602e81ab1abe1b7c1088d5700da06b46b382a11ab6033431686210642063405f804f0d92086c2b787e10bfa358c6bc857b1ad6493c6b68455015a1b3436787f70ff21b0438d83611ac20ccc2de824c8fc31b7c1088d5700da359c0c686870d060a9c1bc937d26ca35e42f686a68dbf02dc0e181cb04ae3582364c04f00ba06ac0d68d670422355c6ad80cd00da18b43108321031a02fc34386830e221e8c36a86c906f24df4905938e8d9306ac02e82111aae357c0d68d670542063438887a30e1a1f9c3a886c906c23584199834a86c308440d58d5700da356c06680b704a64f3412c8d3d1a3901760c6804f0c5a1884088812d280e0d8402e834305420bbc19086df0fc236cc06292a117164f9c690870d279a1f9c6ce8751281d4a861a18111042206ba6d9c18d05de0a8436f87e100da02fc02793e70e221e8c36a80ad275e1d5622a84590ea92e2e17786df0fc20d0c343868306f2308c6d98b8a9b23500c05647e1854208440c680b726f61c343f3875106991b7e1088d7b045e08c41778d9f27ca0ccc5c3405d825a01746d146dd8b7a37aa353c2a3009e033c05686d10fce1c3410d85e718650176096838b1b62501c1088d7b0d4e01741088d7b00da063405f8da106da367c06793af1b3e116c9a793511b391a9e05982311b424f3c6cf4361825a0844a0e838b06c235ea1c5c1ad1b450d861ae9407025a02cca108111025a50746d8835d280e02fc316862100ba0c8436e937f01ce01b40c680bf0176013c1b08e2d01a2113405686cd0d9e1b443fb87f90fce1ae434e86eb0efa1c3410d856f0bfa38cc2bd8e29249e38ac275815302ca0e2c1bf8005071b0f1c1e78068871702cc05b804f0022102401880330836026469543618dbe0bd4176937f01ce013c1c5821b0e221e8c3ba838d1c56114c1b0438d817e02dc92784191c520dfc25f8457077d0e2e05f80bb0ade17f4719857b1c623644714436199d201b40c6804f0ce61b5435380ad019e4f8c1b080110eb20e2c1c686f18ffe1f8430f46dfa6fe039c0c6804f0de2086438887a30dbe046c25f8e29249e38ac2758bb08de302fc36ec2a328250176a03812d017e0d54173805d05464eba02ec04f01ce1b746d484eb08a601b4088818d017e02ec9f387110f461b5435386df0de202b408d8153264a034402e8daf097e05946d58da7277a0f9c0e283c506fe004236ec18d017e02dc92784191b4e00b425f82570236367436e829b25424a62a0ec35d280e04b408882110c5a18841a182ef06422ec49bb941d1af636cca118a1ea627020c9898710a84702cc11882c71c1936ce17782a1022236cc6d7541f84b2091a6d9c06d283e369ca118db31b55508e0c680b3009e034422580ad0da21f9c38693e7284308c41638d9ea83f01b40c6804f249e36a428784050806146c2998dab01a202b436686d10fee1f9c3c3870d08fe019c9f3541d868604441088503035d506e1f38494a8332ec4a0bc34517f15046024810ea81f0ccc1a453fba75238aa9f1c0391c4d4ea61c18e26a6ff02dc0e181cb26fd36ce299850e9a7b00cc0b48082845737ec1368dcc8423084411594070456069c05f93c5281e23ac9f18d3c91d71a0c037806b00e236746938df126b24a7425f853d1be614944754d3da78a08ac69e812d1b3934f611581a526da063405b804f27f64ea40968da3282234f414e803301de02b40b086cd02ca) (ReplayFast.packedGroup 6 0x1a40a381eb0021504e9b2939327ce084402e93c5257a4e040c6804f275e02b436787f90e360ccca0d824704b2504aa0dd36527264f9c199821100ba4f1495e9381031a013c9d780ad0da61f343a982f3016602ec0e193c5275e0d2611182e70e1e0d22a09c2f3280f02cc1625403842201749e292bd270206340279365275e02b436987cd0ea61b443f3877305e602cc05d83bb0ade500611482c105ce0d741a453fd809e02b436987cd0ea61b443f387730d9e1fe438d83d507020eec2b782250452070c173824727fa0d229fcc35d05814fde00c8224a7eb2fe45f884eb27e712fc6b653e780ba4f1410893e38a0e4f7e1828d96a79f16f4207535380ba4f149a953bd80ba4f146ce82111b021a1c693818702d24edc6fb935383564d4a9dbc4eb13814ebe14e9400a7274e049b2821100ba4f1495e818d017e02ec05b804f082a106494e841b272637ec6f682a5271e02b29c9d381042201749e292bd031a02ec027829d015a4e3c6c48d2d00664c346d2538f8da21f9c3b9837f005a013c1ea93b107754e069b2845908ae39740d592a5a54a36d2721d2c31c4510069618d6485e701741798e431c02001c2008e0e9c870bcc05f8e4325da4eda983c5bd180d101e14e8333001a003c0ab84070499390e108805d278a4af41798de7053a063402780ad0da61f343a9821105e6360c02e818d017e02ec05b8d9f1c8638340d5812d1ac5390e9e28de7053a0ccc5fc834f09d60b9c7038419005a088a179c0bf0bf20bca5e9c04f260d1b7e1998bd285e71b7c6da821100ba1b7c00393c50d4e368c6ce87551af60ccc36f821100ba4f1495e818d009e02b436987cd0ea60d3c17393c50d0e1a147218d990512096c55d42eb85e60bac910537fa49e39229a6c4bf25cd389602e93c51bd6084495e80bf016e013c01b81c7002209241bf85bd27011b7e02e93c5017e02dc34386830d0a17e4003837926ba1b7c1af82b71c6637ac7098e25005a075420c82891c5616f44f64e2580ba02ec111830726991b7e02e80bf0bf2001c341868706f24d749e286a704221a1436f937f1b2e37ec556828903aa017405d82231c4a0c1c952537f842201749e292bd031a02fc05d80b7009e4dfc3948233271e088c9fc937d005a07542de93dea71f084402e93c5257a0634027937f015a1b4c3e6875305ce0d3236fc21100ba4f1495e818d009e38cc9bf86df0e514dfe2f48c32a6bb0abc1588a408dbf08cc36f934d825a359a96cd2d91c8a114472652d79c5e06ac6b3528d8d9a02b269ed29d1c552ab61af833315591b7e6e08e13060e390a353d415052e37aa02ec0bf0bf201721b0d2bd1b02072c107406186662fca02ec05d03520184090c12105460a946ea41219bca0a8471940618dbe01740d483610422063405b804f00c237946cb8db51c663974946806d015a1b443f3870d024237ec12b81c303ae3734117821902720b9c7128e5b27263982090c2111b2e01b40c6804f251a02b436787f90e361bac05f80b3016e0ccc0e5824704b24a440a88155001a00042758e4d249e1054722841b261a38e469b83d5253a1dfc72b40618dbe01740d48361042201846f08e2f1b2604846fb83330d4e115422c8b8ba5ae3922353c1211bee072c1088d9300da063405f80b7009e02b436786d10ff21f9c38d8773049a16f4724924f083239041bf857b27e638da090c2111b2601b40c680bf017602dc0278257005a070c0eb84191b923924117803708aa083c056856f0af61b3472087f70719018636f805d0352063402786870d06116c090837900c234f403680ad0da21f9c3b98b8b0d4e366c6ea8ddb25423742979c35f18451a9e97986a7046208bc6de52f38d061a1c0d48379016e070c0e2937f04ae36f46ce8df125430d7c2758c228d4f116c0c6804f00da02b436887e70e1a1a0c34381a906f2083c10c857b05ce4bcc95086a71b5213aca0c52f38ade02fc05d80b71c5237ac12b802d07994a86353835f25425062353c06d08b6308c35392a189d6381a69ec6830d0e01740d4837908b608440c680b71afe361c6bd8d831b0208c41af82571196070c35340618d061a1c02e81a902420de422d8211031a01bc0308d7f1b0e35ec6c181cb04620d7c353412188b61b7c108818d017e02dc02781210a0e35fc69e92bd1b020c1405685bd249e106436893191b160dfc3f38d890ee64fca69ec211031a02fc05d80b7009e095c9e6826d005a070c68f8d7d00d600cc11780ad041e1b342b7857b0fee362c1c6c6b90719048622d86df00ba063405d80b7009e01b405686d10fce1c340308d3d1b3636749f28257045e00a49f382e7024134f622d86df031a013c03680ad0da21f9c3b9806117161b4c3e687a10d9a1fdc36080b725424bcc2758df104a64f3412c8d3d1a614bce0c680bf0166142c28d85230a4a4bcc6f78df5283637ca979c2110d0e4f340c381b713814a8622d86df031a013c03680ad0da21f9c3b9806117161b4c3e687a10d9e1fe43be805d035218a43108673075a168c9508ce31baa376c2758385081e2fe4286850b197615242da8331097a12ec28f9220a543116c0c6804f00da02b436887e70e1a1b343fb86c1016e15ec950825704a64f3413681c304b2086c1178d3d1a454a866f884eb19752e2e05f80b7009e0fe420c802d06fe095c6f68dcf25e6)))) (q (q (ReplayFast.packedGroup 6 0x4d646ce8df70812106c285851b0a4a148c6f98df507ce123a713c18d016602dc0b28e2725224b1c7148da3249e059c0b48e2b1a9234ac2de8045081a106c04c52c786662fe2948cdb51c664a44199825902ae002c1234e279b3a37dc0db850a8daf1b5c056475586664c1a1a4cd7509d635b2055c0eb00ba02fc1a481ad03560e2c0558d69249e5024713812d0ea9389e6bc84551ad935a60d58d6887170e2c14e829f1c525024719438ba78a37ac6f79409275d02ae0558349035606b4075821100ba4f1495e818d017e013c05686cf0ff21bac38d838b249e50246bb8e2702a2002c073824d259635e2713c3491aee06b428183331c4d35de02e93c526a636721c5cd6b1bde38a407393be81570d240d5838b26ca02ac3aac7551b6902ae02e93c501d635dc1798211257a02fc059804f02d202ac2278455264e4d7a055c1690156051c0a4928b252234dc224840507f6096413d8e5717c6092c6e692c70e3a1f9c3504d77a6b211546fd438b869206b402e93c51aee0e2c69cd3af25c50e2e1a481ab1aee05240b280eb05e6084402e93c5257a063405980b7009e02b436787f90dd61c6c3be935b251e493c69c8db5071636a420385bd0816092c20d808104b202746904d39829205940d582f3042201749e292bd02ce05a40968d391a3a34fca0d528f82ca369c0b381691a9a34bc69f928f277a370a9adc05d278a4d9a6bbc0eb00ba02fc6bb85fc86930d249ad9381a81a35d29adc34909d635a492792d7a6be36a26b4c0eb1aa74d6c6d3434980ba03ac20093c50222084495e818d009e06a40a28333053a02b41a486cf0ff21bac38d81510016091c12c821100ba4f1495e818d009e02b436987cd0ea60bcc05993f90695100605f85f9273e3904a05937e8693059402e93c501d604440d48145053a0ccc10892bd031a013c05686cf0da61fe43e6871b0ea64d941a48e411cba36c4927816702d239246a98d350b7a4a3c12c824a8693051414e833309d64a2c1a581b51b4e493c36441459c5238bc92784eb1c5504469ac84eb1bed03ae108805d278a4af40c6804f26ca4e040758d971b020d2414f80ac81d703ac6b48bf881d7051408880eb27024d94108805d278a4af40c6804f1ad21004056941d035e504c9534401822203ac179821100ba4f1495e818d0d9e1fe4375815301ce10046b34d69822203ac9c09365042201749e292bd031a013c6b480ad25ae50760d692e39bd60a7c71952d780ba4f1410881af254e0a7c9b34d6981d635a428181ad1c4f0e2c09692d69ad30444179805d042206bc9618da1025a04449c0805d017e02ec05b8d7509d635b420c938f1ad10446075938126ca084402e93c5257a0634027811103524b5c6f58e33053e02b436787f90efa389c9718e2a9c4f084402e93c5257a4e040c6804f01d64d947198deb053e02b405f80bb016e389620c938f1c4d05160a28e24a8270a7ca01cd611bee4ff625f8c909c4b38940d482f300ba4b0c97bcda1025a3592712c16501d64e049b282f3042201749e292bd031a013c6f58e331b460a7c0b38169015a352469586cf1a7e4a3c3fc8dc104b21a7438d8e2481d74e049b2821100ba4f1495e818d009e4ebc05680eb0691352e5fc83331ac237dc25f850c9a5b0b9c1a74349a7024d9402e8211017e02ec05b93e708324e3c6c440eb81d6084402e93c5257a4e040c6804f26ca4ebc05686d30f9a1e841a48df31b3a34b49a98df70a4a142a1a4c349042201749e292bd270206340279365275e02b436787f90e361bac17980b306660544005824704b20b12696c0eb042201749e292bd270206340279365275e02b436687f70f0e02fc05b8df31b3a0f649a98df709d614946f8847f0753106c20a4349842201749e292bd270206340279365275e02b436787f90dd60bcc05980bb07520d2428f833327fa055c0718d4a8a3f36740b38d4286930ea40b280eb042201749e292bd270206340279365275e02b436987cd0ea61b3c3fc871b0dd60bcc05980b725ee0ccc1a481571a5a0034005851f048e096404b940307b234ca97bc16501d6084402e93c5257a4e040c6804f26ca4ebc05686cd0fee1e1c05980b71be636741ec81691a4e011404c841b036e11fa1d4c0eb0d060ea429e81ab2826507497b8d5aa82703ac34183a90a7a06ac02e93c504224af49b293af2702063402780ad0d9e1fe438d814905e61b4c3e68753069234b40b29412a83f106c23f43a98a1e0ea2a0ec167025a34e2a09c21100ba4f1495e941b025a34846ce94131b31506e6b08d1d1aba504e94793bd838e507a696c1691b3a36640e3825f048d0ea610880eb029205941a181af0752059c0b48d2d1aa2354c9c9c52517f934b6076810f0a3f01749e29365275e4e041798211257a063405980bb008a349c9fe8d2c875301749e29365275e4e041798211257a063405980bb1b3a4ff46d2434980ba4f149d7818d016602ec0ea834881d7084402e93c5257a4e040c6804f26ca4ebc05686d30f9a1e8436787f90efa1bac339939327ce504c6fd8ce51be20e146ce93bd07524d4c6fb84eb081e142c5fc81530a1a16e42da851f066203ac6dcc4bd24410ea61c286cf0ff21df434e86cd0fee1d9c35c938105e6084402e93c5257a02cc05b804f02ca059c69f8d431b72011401b80991bda106c1ea84090752) (ReplayFast.packedGroup 6 0x393497d8df1053e4e7c0cd806d009e0d1c05693bd819a36a21a3c14b09d6393497d8df1053e051402e86d10fce1c341a38e2b06b60d5c173938125c6376a1a3c6d30f9a1d4c22f8e3b017a393414f819b06660d3c1a393b185ce048a9a8c0b5058d4bee0a584eb1c9a4e7c0cd806d26a24bec1c65351819e031470393cd1a61482e1189350828b13ac72380d10296393427284e9273e066c036805d009e05141c68df1053e02b436786d10da61fe43f387cd0e361c343a98ced241638ac1ad92e386224b8a905c33324154cbe3018e06a417391c341853d272636a2676c29f00ba376c6768e2b06b60d5c173938099db376c0e5829f19da066c03686730666091c126834f0b9e16ec905438d809e01dc96482571bb6007c01681c303ae0a8c6e280ad045e00dc366820f0fee15bc1c6931e828b13ac72380d1029639349cf819b00da017402780b508e20eb497d8df1053e02b436886d30fce1f343868753265e05141ad835705ce4e046ed83031c2d4e0602792990462385c1b68e06a65f13ac726829f1c8e066c199834b06ba180c1638e06a5f702f405c814b09d639349cf819b00da017402792c904ae376c01481c303ae0a8c6e280ad045e1b443f3870d04320b9c08e835b06920bbc715414ba5964b4c0a585f89ad3112402783851ad14a460278d6987b20eea0a5cd691c92394c05c846d1c820e141ec92fb1c5e052c6fb9291265e4b6a993d299251e1aa2948c05d06b60f646b48e49070a1124027932725214d7e1b68e22a64f392422480d100da013c3b987e70da202b414d8de1062236c40968348829701741ad82e71ca60344036804f2592095c6f081c303ae3724117803700d21ae43fb86990022052c0a39326a5f735a42368e4107b20e1405c844901a201b40278199042237dc14e80ad0da21f9c3b9929187764a3e2b785f48423013c96482571bc2075c15082111b9134a606780c51a51375e02787730e1a0eec1ea8dd71c06072c118821a8eff105420c841b06fe1dfa055c0ab015935de118820e9ad317e46bb8d6909d611b42348e3b25224fd26b4d2d31ad1369603b8257003e4a3a6b4d2cb1ad20a749af84eb033635dc036804f0692391c07380d1089a02b436786d10ff21f9c375871b0ee605442fc8e47089a02e405e80b508da38ec1ec935b25f6091a6b4c4eb033601b46d28d6900f211a40108418a6bf4b4c9af4aad9c0e37c41a186870d061a1406d8da906f234c4146825d15594a3e343868500ee094c12b80c103ae4a3a9afc0571aee35a414e92cb0bf201b42758e4701a2066c027844d015a1b443f387730d9e1fe438d86eb00ae017405c80b508da38ec1ec935b048e4bec0a880df023d4d6e02781c3001e072c1dd93b11bb54bee0b2868504b24bec21e809ca5f71a142208d3101022f9a6b4c4eb033601b46d28df51ad24d626d2ce471be2113403b92c904ae34f40e181d71b4935de6bb92fb27014d4e01080c0a5f74b2c97d534984b60aa297dc4eb1aee4b8e97d83489aef053c0a68d7725c638bc997d3391c454c9e729806d08924c9c6fb829b26914c9e729844907f201b40a186870d0a4d3c70693cd1a6a11040c3842112654b8e03683331bee01dc9648df504ae378472481c303ae0a846e4822f006e4b8c9698e52a5c7013c0688449041e02b42b786cf0bfa1fe4236869d265e39026bbc0571aee13ac94892cb88d217e2948ce2b2672385a6bbc4eb029a01b41998d77022201dc96482570386075c6fa8e3b1b4a117c2fc528f81b60a426fac07704ae00b423484189b4b013c71d8e471bb6371423680d1089a0a8411785fd0ade083a6bbc333029a35a6969845709d601b402e86851a7a01e423484150832106c016837f088a01ec6b4877f04ae028a3bfc06d01a20f643bf4d69852e030412b80d91bcd34f60278da91be2391c06680772592095c1ec8ddb03ae0a846e28211815a08bc01b80ab8da21af4034405d817e084405580c501a2017468f8d8f253a17e49f348619cba12fc6bc46c99a6a4a7472944019a6e4a7472b4347a7ea3922075ce2f1c5a34ac2758d3c814737dc6938df309d64a746f8405d8156033c066805d1b3e028c9618da0814702ac06680c51a4203446d5929d1b52028c1c18da4814702ac06680c51a4203446d5929d1b5201749e28d9d26ca36d42de80cf1b3e028c10892bd1b461b241998db10356356c07380eb1b32075413d886081d7013c01b81c7068e0932055c05d042202fc07580ab1b16493ca0493e685e71f8471540ab815603ac108805d278a4af40c680bf009e10040d681ab07164d941798d69249e35dc6fa86eb0ff21b3c94780ac9beb054c0aa80e70666359a179d365080206b405580eb017e37d41798e27249e4a3e96393729c4f39146d392d9089e05a499342f39bea4d9405f805d01d610040d6838b035602ac1798211278a4af40c680b3009e02b436787f90dd61c6c3be92911c4e493c94780e702ae0ccc9f7528f9ace35b420393ce9c4f38a4199928e9beb35dc200c05d278a10049b280bf01d60e2c953829f05e6123e9618de888034d9402e82f301d610040558211278a4af40c6804f015a123c96181a925ed123e36987cd0f421b3c3fc877d0e361bac95e818d017e02cc713815502a6003424783331c5238cc92793cf1c55123e36987cd0f421b3c3fc877d1bde)) (q (ReplayFast.packedGroup 6 0x39042728bd30af308c47064573a49e39041ea8e3689cb493c720807900ba08449df83d91ca5051e0448147019a36c21ffc57b1805051e0a580891cba392422a81471c5e0bc46fb85bd07fe10066f08e43000d0ffe04483471c1a08c453f434780ba4d7c1ab42f180da017402780772592378412b835b0546070c0eb82e71b9208bc10c87110f461b5405682e9831e36c20a3c14b011239740a393c50eaa37da0a3c14b0112397422a806d0332013c15280ad0d9e1fe438d8de1028e37dc2de8333039609320a3c0891bc2052c72e845500da066402782a5015a1b4c3e6875309ce13b46778673028e38341188601068e0d3c60382f105d216e491043478c0201b40cc82a506620d1c1a5c5790ae648820a3c0770d9e1fe434e86cd0fee1b04044806d009e4f3412982571a6a09640e18033028b36e404183ff01d7051c0084089829601740a2808908020d2c27280cd018a03440758aad000d1396044814b028a10041a58e33053e01e49cf819b00da013c05686cd0fee1b0427280071c02180c716928301d50ea612e83a889cb052c9cf806d033602240a28401069638cc14f804f015a1b443f387730d9a1fdc3c3805d277e139437e805d277e493c3418c07272617fe2f384e987b201e4027938e89cb01749df806d03360a7c27284e902920cd42ff86fd9c5a4b0c70d45ff809e02b436687f70dfa493c02e935307b21f3c2b8c5770ae2188433986830bce17fc62c92210c6e33a466e92c309be19b23e7c3d9009e02b436687f70dfa1b443f387730daa1e8c3e786731bae22fc1de835d0a0a0704670434b833601b4199834b00c628b21a5c29d00b208f49278079273e017402786870d0a02b436686d10da61fdc3f387cd0f0e1dcc3a9920b26f60d2c9f792e3253a1174146841501822aec24482b11c062f741ea8e04a5c74b8c70553ef980e493c03c939f009e179c3018e0507b24e3e94883bd06fe1414a0f8416a6f74e7c14e804f015a1b4c3e687531c220d2c971c2b714594a0e12e845d07530ea46dc520ba73e013c05686d30f9a1d4c1a7834b05ce0d7402c86870d0a0b1c06c9283051e0b0a6ebc04f015a1b443f3877300f24a441bf9351083110060a2805d080234a606680cf01a234a4556d3bf1b551006044814b080238cc14f8621028a493c31485a300f24e7c0cd806d009e02b436686d10fee1f9c360870d25c6482c556938f253a117420a841908360dfc6eb857b26f6366a556d39f00da066c719829f009e02b436a87a30f9e1b443f3870d0ee61394274867327de15ec97c8c050be208c42e4833519ce2ab29f7cdd526634cc46e9520b9c5237649058e04a5c7052c9cf806d033602242008e33053e013c05686d10fce1c343108145249e18a42d1805d277e4fe49f792e2a727369c29e9392a7df01b40cd829f009e02b427284e902920cd49f793f4a81738a41ab836d1c294fe69c78e3ca7df1b343fb86fd00ba4fbc9a9d3530a4a369a9fac05d25f7375497d8356a7df1b543d187cf0da21f9c3868773053e01740278673039615ec45f821f19d24f9e173835aa77f01e499c538f853e01740278ddd1c5a072c2bd835b05ce087a9a9ce2906ae0d740e08da68803052c3108145249e18a42d18089033601b419992e308011a8e06c844488031a8c06280d108011a8e6f2829d0c42493c31485a3273e013c05686d30f9a1d4c351533988ba0374958d35308311a8e602834f042628b2044c05d01121a8c9e28deb06b60c449b346a38d46052c0448e332562051297dc36d1ba54ac603c8257005a105c20c845d04a6188492786290b464ac2719d2a71c651a8e0448145249e052c9cf819b00da013c6fd8dcf1bd60a8c05186a30db601741ad82e71b7e358499c8de89a5334a494e8e0aa5631a14222809525f64ac23bfc04f1bca39147088e39046200e41ea80688113051403c814b273e066c036804f0146022402c93c502224ebc056877f08ba37b49c784188eff4f149d7807909ca13a46f98ced016a1dfa676d3c51be64e7c036819b009e4ebc05686d30f9a1d4c6fd8ced277a1c3e9e293af0e1e0d2a676d3c51be64e7c036819b009e4ebc05686d50f461f3c36987cd0ea61b443f387731bf633943398331117e15bc67693bd8c06379a676c059112b08a41738894917f17c42e48aac814701e402e80c3019e031406880a304ae007c060845d1c164f34699408982960d0c0908621028a493c31485a300f24e7c0cd806d009e02b436687f70d8222fc676825304ae00b40eb8419082e117404492fb82924b8e60385e7180936e601980868113106c12c804f015a1b343fb86c10c4218a42d180891b720254958c9d30bce27426dccd331a4a34bc69183d90af608bc5e94ced82964e7c036819b0686048402780ad0da21f9c3b986cd0fee1b043108145249e18a42d1807909ca13a4339811119ca373c2bd8cd9180a052419885c9155a37cc051845d00660ea40424aad809e0f6494883bd071236e245fc07900da01746fd825304ae096401681d7082e373420d92b1006e021c69b4347815a1b443f3870d041e08740e782f10c0248820a2c145029613ac72684e509d24e7c0cd806d00ba013c97d8df1053e0d1c45f8e2b06b64ef405686cf0da21b4c3fc87e70f9a1c6c386875325c633b245fcdf1066622fc45d80c101ba2ab21a3c14b09d6) (q (ReplayFast.packedGroup 6 0x5140e88e3301d60a7c1ec846708d6111c036804f066a16f414c80ad029a301a19ac05d009e381c6ed931f04624bf214cc6d10fce1dcc14c8d68828b07440448467028a0cd471592c31c2d0cd619a81d1011211bc719930701d50cd60a2808908ce074402e83351c560d6c18892d6866b111c03681d1011211bc71980eb053e013c0a680ad0da21f9c3b98335028a0f6427684e70ae235a20a2c1d1011203ac233805d028a123c715835706da385a247c08908de188423586290b460744719805d0b7a300c2bd92fa828b0744044846f1c6603ac14f8467088e01b402e804f029a02b436887e70ee61c349fa81cb0af635a410f93e71c5503ae044846f03a203ac0a293c5000e37aa0a2c08908de118407581d11c66119c23584470c5218842d18ceb028a053460282998af6180c6e8414583a6051499741d385320a8c6e840eb83a203ac9e2848f1bd503ae0e8808908de38cc233846b08c2111c036804f0c5218842d186c303a62f4407593cd1b9e0a8c3e793570d5903ae075818f1a412f46342807b084211045f346c383a20224223806d00ba05340a48bd10d8603ac9e68deb06ae0db46f440eb83a202242378e3308ce111c69380eb1a492f460e8808908de38cc23384471be2376c075c2a301d51b0e0198421010a1b0c3fc87890af10746044805d03a203345e892751b4d34f61778d238b7a2e12677c46108d638f25e8c1d1019a03140688d2100e6033c6cf8cef0666030c02e8bd11a5a348c94e8daa9a5b01640604bd18112119c5e84d23875a18a431085f90b4636a46da8d9b0b7a0ffa677cd9d279a3482674cd33279a37ca5e8c1d101a20314067808908c21adc7238e0b1a664f343aa8df283a3022402e92af03a122d61ef847e8d9301e420c8021082a1a149df86a301810746044805d03a2111c28c42f186be2f420e8c2f1011201740e886c90eaa33a2364c1d1011201742bbc519049b11ac2378e4483a3022402e851905e20a740368199009e02b436787f90e361b243aa81d100b21b443f38773066602242308e4707b24d6c1238259265e092e05a82c483a31b242f283ad05e20a740368199009e02b436787f90efa1c6c37583330c5218842d181d103a74c7c60241d18bca18841d686290b460ccc14e819900da19cc27684e7080e16f4205824d1806092c2ed81cb03a607442bb8ce324411b2604488b519de0164178829d00da066402780ad0da21f9c3b986cf0ff21c6c36687f70f0e0ccc044805d0d9235a42bc856f0836100c21093f7116e092c28c8259016a11bc04d8d36916b022445a8cef856a393245ac2f1053a01b40cc804f015a1b3c3fc871b0d9a1fdc3c3833301121b2402e85790806093428c81cb08de3792364c05d0a321ade230846f1cad15e61ec86b708fd0bc604482f100ba4aba178c08900ba0ba43648579054a0664044806d00ba013c05686d10da61f9c3e687730ea60bc49e28df1116a0d2e9e2889508c20d2c675d3bd1be5225602e851886974f1402c82a5016a11846f98d690ade2252178c579054a0664044805d117e03ac178834b19d349d471d434b811206640368ce909da139c1a54ce980ba49d46ec434b854a013c056807700ba094c12b82590386075c93a86d10fce1c3436687f70e060a94027867319d638146e18231006e07fc0fe821b04321744165834a85e301dc152806d0332013c05686d10fce1c341d681451bb64c7c1788e06828b01b402780ad028a3744556c0770d9a1fdc35c804f04ae075c6db803704665014034414580ee013c05686d10fce1dcc02e857b1ad2146423082571c16070c6bb40eb80ee01b402780ad0112017413693cd04a6095c12c81c301d649d471d86cf0ff21a7436687f70d8201b40278dc31a5e00dc0a240eb80da013c05686cf0ff21a7436687f70d822ab401b8ce11bb634941c280ea99c3013c2bd822f041d2ab636787f90d3a1b343fb86c100da013c6e28d23070a00cc075c0eb010522fe152806d0332013c05686d10fce1dcc02e8df11b9e1f3c45ad2751bdd1f3e02e857b1ad237cc37ec4610a3115e604482e900ba15e4364d27525b115e66fd8077259237941a18121033201b402e804f015a1b343fb86b904563844118857924ea39122bcc05d0af20f6c1ec8e5b1cae118429985148af301dc0278069006600dc69b93011b9908ae36887e70e1a37ec03b92c91bca0d0c090805d009e08ac11781c504ae086400f802905ce0bbc08e8d788ae715cc71d844925a638f22b9c45108964b4c72344e5852e0a846e84401809e37646f78e0500ee0bc612b82310386086a174c05d028d052e9698d3c828f11bc28c40a385de4b9a044c14b0112051c9278e4101460bc40918e2f05d20d1e72e8401053e1164036804f03960d1c2bd8579041d048e178806d03320ccc09142f1818a034436441239cba0a7c9278e4108b201e402780ad0d9a1fdc36081231c1a180c729929d08ba0ea469a4123a49e39747208459053e013c05686d10fce1dcc386812300b21b4c3e6875300ba4efc72982f1252215bc696822885e301e41bf8419016a1c3a091ce5d053e390402e804f0c5218846f085a3039615ec10f88b505ce0bbc0918d748147052c0448e5d028e493c720845900f201b46fb92c91bc20a8c2bd80a305e238bc0cc84e48147028c0a344e580f24b246f08573249e) (ReplayFast.packedGroup 6 0x1745e988bf071a4d625e9ce531bee03741e248bf80b6022402e89050182050c34380dd01b233a46d581870fc305a49db4703833201b402780ad0d9e1fe43be871b0dd6022472b822b2516037419981cb080e10244598155048e106c040816504b2027469b4579811218a431085a31bae147c2bc414583320184044806d009e02e40a28121015a1b343fb86c10e061f846a5845f1bba2fe41998df319d209b412b82530066371c00c80290386096411781fd010604140b2810f1aa11f860cc806d009e02b436987cd0f4202243148621075a168c3f08de11bba143465d84b50766377c62583ed1bc51f86044851f033201b402780ad0af30224963822a828b0664030808900da0174027846908c611b47238e531bba38f415080ad0d9e1b443fc87e70dd61dcc94792f503a235ba030c061028a111c44a4145828a3754030805d0a320224036846b08de119c7148e331c5615ec1c28d691b921dc4207c7f90ef905160a284470896113c22485f925150516030805d028a14621e2c07701810ef603c84148297013c1ec814a828b0664030808900da013c235846f08ce048405686cd0d9e1fdc3fc87870efa05146ec8ddb1bca0e141de8578828b01b40cc804f015a1b3c3fc877d0d9a1fdc360846708d602e4044814507b2093471d840f081a10242de8005195d05160368199009e02b436787f90efa1c6c37586cd0fee1ae4310846f0c5211ac2d18467017a02241e28e3b081e051420443c580da066402780ad0d9e1fe4375808900ba0f14199815717ea037c073857b023e35e21e2c06d0332013c05686d10fce1dcc11588bf0af609b45e98d69045e3712030c08900da013c03087e1089a0f147178e290336493c71585f9024238cc05686cf0ff21df46e18dc8889b11342248b8a878b06643f08061011201b402785f9024202b436987cd0f42375c6dc924f00da066402780ad011234d41e292c70da61f343d086cf0ff21df40cc808900da369a1e2c3cf00b60dfc1e24d35811235dc963924f0da61f343d086cf0ff21df40cc808900da08ac69a850b1bda0e3423d84089bdb4d64204841d1bd9375e31486211c8a168c98b8cba9a5f013c05686cd0fee1ae40348003041d1f86030808900da013c05c84471a5e38bc714819b249e11b471581211c6602b436686cf0fee1fe4360877d1b9200146eb87e11bd5375e9e682531a56096421080869b934f3c2048deb08424f346954dc3a49e4fea6d3c4730d0a34d42858477081231bc9ac93cd088134d67248df708124f342108d349a5f018402780891a5e111c0368199024202b46a586d30f9a1e846e18da708e61a0c23e853d1965370e0cc84471b73378428585251b35369e0448d771b4e32f462583c30bce32ea6d3c6cf0ff21df4223808900da4a2c204841d1c7135de36787f90dd61b343fb86b903320224036804f000a0034034815702a608bc19984730d0614f49f281b71965352e0448dd917f20ccc6f7826d1b8608bc5334d2f8332111c05c806d08d211b471d8dd9054202b436686cf0fee1fe436086eb0e361df42078409000a101c657cdef279a094c6978259010d103e20e8e34828b0664036804f000a101c0348def045e09b46e14061811218a431083ad028a17e42d180611baa147c7194061828a17e4090844b00da013c0cc806101590ef69e784211b9e4f346924061809e112c1ec83ad0bf21b443f3877302961b3c3fc877d0dd6066431086290b46022403083bd00f210641bf931725210ef623986830a7a112c1d6808900da0ef4948931f0bce103a030c4730d0614f40448e5d1b6a08ac2928060877b0224036800d070a0ed40a98da9036e32ba0a5c3ad07720ef41bf83850d864c7c7264145875a02243148621028a38bc6ea819b0296348671987778b46147e2bd8cba8297112c044806d009e11a47158385029608469478d6882971dc43b987f90fce1df43688409015a108414d8d2b279a37aa0a2c3d908960eb4239806d009e06640a5812108e202b436787f90dd6147c10880bd011201740a2421180da066402780ad0da61f343d080b90112352c430821104da095c25f8d5d038633846af451f8da21f9c3b986cf0ff21bac36687f70f0e066405c83d908960224036804f07720ef41bf800d082e055c0a9841b066611fc11581b70af6366a0a5c199017a02e4225806d00ba013c0a5851f015a0a741508de11b9e12fc12b8d5f0052047a0a5c469033202e41ec844b00da013c69080ad053a0a840a58dcf070a4f3412983b91a4a09643bb8421274236e2690c04f0d9e1b443fc87e70dd61dcc06183b88a3f11a422586cf0da21fe43f386eb0ee6030c947929083a302f40a2c11f01d7066405c806d0052037c076825702ae054c199851e81870664044806d001a0e140ab83330295022602e808903a203ac06180cd019e03140688da31b3e34841ab80731b560db4230814499d717e471940eb81120174075851897a3050c0c793211b461f3e188835a8d8701e420c4145a5120302075c1d1011211ac2378e3301d633bc0a285718c0638120a2c05d03a20224235940b01d70744044846f1c6611ac23086290c4203ac71681451c16001c6ee85a30af6123e1188a7c828b01740e8808908c203ac716835706da386a075c1d1011211bc719814501d6001c14cc6031c0103ae044846f08c2))))) (q (q (q (ReplayFast.packedGroup 6 0xf64030805d009e11bc10880a703361c0c6f08e0d06ae0d6c118835d05ce0bcc9938df685e702e412b82530386096495d421188de0184036805d009e0bcc1ad82e7042237847068231052a02b49a38a2284230184108823d0ede22fe96a829b1ba11dbe108805d05e60d6c173835708d201b402780ad0da21f9c386822b2702376a115c06d009e22fc056421185e611a405c83d900c201b4027822b04ae00a40eb8a231a620a546ed8db7006e08cc03486b90fee1dbc1084d31817a018402e804f1ba2381c6de8385006e08bc03486b90fee1dbc1dc84bf17a3047c6b14a2381720f6402e835706ba08ac129825908d2013c05686d10fce1dcc38687770bea1ca42b782311ad2376a3bbc05d06b60b9c05c8dd11b7a08bc977422b9bce373c14a822a8d930ccc51142f388d202e41ec806100da013c36482f304ae075c3bb8dd51c02370414a8231006e02aa3bbc06100da013c27280c28d9311a4030806d009e15e6a0a80c3818602b2179c06100da379c6f58dcf052e08ae118928f1a5d0186044805d00c201649e2822b088e0bcc3bb85f917a238cc22a85790d912f469cf808900ba0e2c47fd2750a291dde1798447075a114436493bf0bf24b62364c6c91c8d0bce223844b089e112494594090d9238ea115c06100ba2f441798061278a0164044814300ba1a1c115877706b60c446a985f9254e4d9c6bb80dd277e030403988ff030e16f440e8da902d234c26a9cd7708be354a6bbcdab025a35ba3bbc22b05e601849e28059011201746b385f90eee4b1c6bb47779c5a38cc06e93bf0eed35de6f9857981ba15e26b3c34b258e38b422f8e289a970d1c72b845f1c890d2e6f9845f1bdd0d1e231846d1c7908ae03093c501120174115834b0bf24a9c6b393fd0a320d1a1a5c22b00c201741ad831105ce0bcc9e2808900da013c1a592a71ace4ff41a3846108ce37cc723829f1a952f4e5e980ac9acf08ac030805d06b60c4417993c5011201b40278d6f1ac24efc14f8d6d1a9702b46778bd3881e1b3a1a5c06d08c6351c6f98d6f17f2039c25f8c8d04864b9a115c2f300c24f14044806d00ba013c1a585f91a7202b436787f90efa352c6b3806d009e01849e2834b0bf234e4115434b85e601849e2806d009e2f4c6a38d39015a0d2c71684611c5d0d2e36787f90efa0bcc6a38061278a0224036834b0246118423386b719de391a6a3c46f08c6394a5e9c2f300c24f14044806d00ba013c5e98d39015a1b3c3fc877d1a8e352e6f58e2d1c664efc6778e2a9a8f01b4027822b815a022496386d30f9a1e8436787f90efa0bcc03093c5011201b402e8673045637cc672850d277e2fe465e850b097a12ec6f883310b7216d41c284091a6b13f49104bd388c638b49638df285e7018402e82f317a306645e8438d8a321c0a179c2f300c2017469a42f3871a018402e8d4b05e617e45e98e2f24ea38a25e9d3c50112017428c838b9c8237dc72e924f066636cc72442f380da013c1c680611a960e2c05693c50112351c5e982f29a970e3403093c5011201b402e804f1a9617e469c80ad0d9e1fe43be8d671bd638cc67786c91c55359e36787f90efa01849e2805d0a32048e044806d1cba37dc0918cef1c91352e1c68061278a0164044806d009e351c69c80ad0d9e1fe43be8bd31bd638cc6778e2b00f238925e9c6d30f9a1e8403093c501122f4a6a3c5f9071b018402e838d1a6b0d6c961831125ed34862368e1499df0e149e74ced877200341c2811b1ad90d1e1a38df6917f1b443f3877304210e3645f838d03321c0c2358e28871b22fc03093c5071a022467682f39bd638a4719924f05e533b603093c5071a34e4036804f015a1b4c3e687a1117e022465792c71bee11ac6f74cafa78a2f4e5fc850b066614946ce48bf80c201745e98199032e22fc6b34bd380c24f141c68d39011201b402780ad17a61b3c3fc877d195e38bc71984671c560e146e44caf80c24f141c68d3900da013c05686d30f9a1d4c36887e70ee61b3c3fc871b0dd62f4c05a805901120d2c1998157001a002c94882470ade0964a00434ba78a37dc23386d30f9a1d4c36887e70ee64f14115834b1be12f4e1c68061011201745e98caf117f22fc7094cafa7fa359a5e9c06d009e02b405a8089258e1b4c3e687a108e60184044850d0a1612ec28e8cec917f01641838223005204921c6c061278a0224237846d0e060e3444ace29258e37ba381c199033638ba1c6c46908de01849e2806d009e0e3406180ad1b460a746ce438d88e601849e2808900da013c341853d018602b465985251c5e0a746fb40c3a51e1b443f387730d9e1fe43758d692522030c715406180ba01841ab836d1a8e36820a2d2e50159018603081451c5a0374044805d071a17e471987031c52016c92787779c56030436ec0770dba23fa381ce331baa18a431083ad0eed0e3603081451c5a375404486290c42117c2318d211c510516044805d028a111c28c838c8a2b111c02e85150112050c34392d91c7a01e420a929d0a66121c0c38e351c4e38fc1f08996871b49249cf8e5d08b211549bf8dd6828b05140308895011218a4310846108d611bc35b8cef0eee37720a2c061011201740a2838d1bba03744808579920a03021c6c19900da013c03081450bf2048405680890af20eb438192c7249e0eb402d819900da) (ReplayFast.packedGroup 6 0xcd4091c001000a4f140448df31bd2048c6b38def1bf201641f4858d0795048e0918005278a37ac030808900ba1a1c341822b28320de4611422ba78a0c1c28c9402824700149e28ce5000237cc6f5800b1bf60864036804f0422018435380ad0da61f343d086cf0ff21df4044867308c211740918df10a1a0e1420484bd09762fe465e850b0b9a0cc42dc8d348017000410c806d009e08440308005278a1a9c05686cf0ff21c6c375822b001638b423185fd0b1238c2005c001011201b419988b302ae055400580e302ca091c12c825d04b64b4c6a88d331b8e17e402480b5012d08ae9e28df308c617f42c48df8800b0864044806d009e001409080ad0d9e1fe43be822b05d20cd47148e33249e38ac9d493ce87174ccc6f2433581124b1a174c22b0002018402e82e91bb2373c6ee845f1b490ba61088089053308c4533422b843201b40278005024202b436887e70e1a084411582990666375471982310af64be214cc08917f108ae002821900da013c09080ad042208ac5568dce8457001410c81210c4218a41d685a30112147c03083ad00da013c05686cd0fee1ae43bf4005800a08660cc818f1b45001610c800500c25054108808900da013c05686cf0ff21bac38d822b1baa0ccc459815702aa002c0b2824704b2097412d8d25262a36da115c6d10fce1c34231804f046217ca002c211000202246ee80051c5908669698211000237746f98e2d054201dc12b82530332070c12c857884230004030808900ba382c10882191c2208ac70292eb08be36946f385bd14ca383c1f48067189108ae0038dd11c221a1c31486210d0a0eb42bd85a319722fd4531822f1b7a08f42de82411c0e2bbc94e828c843308441a1800100c2382c2f2846319d5084600080611c160844702845f011201745118da51bcd08460308e0103320864044876f278a084210cc06100024b4c70542118422379a000c0010896113c224844d05d24a2a061c33305de2dfa002c2310d9100061158001254e180c002403184624cc2002c0c300c208ac0008007254e15c40e9806d00ba013c6e88005015a066c93a8e0c800b017402786cf0da21fe43f3877d0e1a00146f3807704ae0d6c6de81c305ce08bc10c4005a49e381c044806d279e0e0c70140018532180c1158001278a34e4036804f0112030c14c86db033202b436787f90efa1c6c37586cd0fee1ae40a1840080030cd402e838d04560a6436d82990c060e2c03b822b024201b402780ad0d9a1fdc35c80c305324a2c6f28231000201a41ef8e38800301b402780ad0d9e1fe43be86eb011200c40028001000600cc20481530af234dc20d816504b2027a1c5c22b0242101c14c4335853208ac37093c51a721b6c0cc806d009e02b436987cd0f424f1411580c301120cd42358caf07151b8614c822b01860cd4235870304560a6409086db045602e4203825704a6070c12c85790c0637922bcc06d009e02b436887e70e1a02241188729282e0862203c06d009e02b436787f90efa1c6c37586cd0fee1ae411580c30112050c3018401a51637ec9ed84070af211e420443358c06391214cc061045602247008e11066a018403b92c91ba208f41528199011201b402782571b7a070c1179317041d08ae061805d05320d6c11585f906063482115c061045617e402e835b05ce01b4027846f08da37647208231052a066c9a780ad268e37ba14cc0c301120a649e285f908da225214cc0c3053217e4030806d009e11bc23687031bb238a41508231015a1b443f3870d251e376402792f908010a66030822b9c0a052e23685f88187018404486290c420eb437080c3000e4a9c2d186030a3e3742061c0c300ba0e34370814b278a0224030822a8297018437080c3011201b40278121029602b40cc82991c65052e09083d900ba1b3436887f70fce1ae43b9870d029614643b7860310c2015c02e804f1bca2184118806900064ec410c476f875a188431485a31ba2147c70846e1818617e2108c06d009e0184a0a80ad0d9e1fe4375823d011201749e388af02ae037c0738bd0818701840448211278a030c00383350dc2066436d46e18112018410893c50186001c115c3351a720f64036804f015a1b3436787f70ff21ae4375871b045615e419986db8c0638ca2bcc08900da013c0ab8001001601a41578246866b4f1c5fc422b9bce180c6fd40c38422017423780c30e061f3c96d40c388d211bc10893c507b20184044805d009e030c1ad82e706060c4419a822b052615e4646824317d108ae1ec806d009e02b436887e70ee61b6c6768e2304564fca2bcce0d097e358a19ac3ad1bee37c46b083851b7e12fc37093d10771030e234806100da013c2bc846904224f14030806d009e37ac6f38297018508461ec83ad08e6018404486290c4208442d181d30ede06640cd8e330c0638046e88e0d0eee15ec2338cb90b7a0cd23bbc04f1ba236f43bb857b045e1aa23b7c0610422074c036805d009e02b43b786d10fce1c34698835b254e0b9c9a593309a63018410881d30ede0f6411e806103a602245118d31258e3752698c06d009e02b436787f90dd61b343fb86b90112050c1188d2f00d215ec0008e3327b6055a511d2c71c01074e09081d3254d1dbe030821100da013c05686cd0fee1ae43b783ad0c061dfa3b7cdd11b7a38440e28ce08423)) (q (ReplayFast.packedGroup 6 0x186126800100ba01841a58079249e10646c5802b02c50d2e030822b0242093402e83470002141c02e804f1b16365c6bf8d8d054a01c422a826d279a49d46be8d1f0112071411780c50bce083a030c24d00ba1464310822b0c520eb42d18121049a000402e804f011201841fc8079083200ac1bf92771b12365c98c83d508b20eec48b87730fce1b4405680c5070a4a7468f40618456093402e8061068e188431483ad0b46000402e8d8f1b2e35fc15280dd0af601dc48a80c080c308ac00080890242093402e834701a20eb496c80011b2e35fc6c6857b00c10d1e3438346854b00049f1424d84560004283805d049a11c404482a5278a4ebc2868d4b069616f42bc8e3b08be391a286c0bd04564f14182936d017201740b1802901be11c4223822305ce14349df83851ca635bc6f984bf00de4b9a286c0010a0e4d9c95285bd25ad0c16000850700ba363c6cb93bf06090a96000824d08e202e4115805d054a14349b68163005203bc12b85710af3493c9df8e3c8a1b363c22f8d8a88e302e4000850700ba118435b84671b1e391c0b185bd0052095c6f942a58c4208ac31483ad0b460934000805d054a4efc72b8d8f1bba394c2bd936d1ade12fc65342a58002022411581210172017415282f3a6da058c01480ef04ae15c2152c447017200042838d971afe3634182807104da4f3412b8d7d1a3e070c0628ce0849b02f405c822b00020174152824d01120bcc9e293af0a1a4db40b1802901de08942bc93c5000211cc28384710b1a37e473085bd1c950bce00082a5049a022411581210b6d093605c80010a0e0174126927508ce0bcc2de8e3a8b6f02e402e850d26da058c01480ef04ae15c42bcd24f071b0e346b545718002141c9a184bb0b7a0cd2286c0d1088e02e40008507009e362c6cb924f060a363413693cd04a601c46be8d1f04b202b401b84212616021a274c0d1088e018419ac3351ad90a9611582a5065f01749d540a3817201740b1802904ae03bc9b680010a0e18b431083210146119c197819d1af235b41c5c5bd1ac10cbe9d780010a0e0cbc25e838b0af612ee6bc847f82523552197c3ad0c4218a42d180d1088e01846ed832f1ad9028e9b6862d0c420c841d686290b4602e402e81630052095c9d780df00560f640688473088e0004283804f011211c420b841b0976028ca01806f015a1b343fb878708fe149465d85e71b6912ee1d686210c52168c72e8de11aea15ec19740a3a75e0f6406880010a0e013c25d84bd00de02b436686d10fee1f9c3c3877308fe17fc2828d790146379225ecdfb0af6373a25dc3ad0c4218a42d193af01a2013c25d806f09d112ee6e78d61065f0bbc5e242a581a2111c05a80010a0e013c3398cdf1b2e0a942b893c5257a360418285bb0b6e119c0448d93015a1b3436886d30fee1f9c3e687870ee61d4c3d085ff0e1e142c286832f0a3a12f425d92208ae300046cb82a507b20eb406884470a0e18a431085a31afe15ec2bc830508ce15c465d45798002013c13693cd1afa347c117869a8ae300046cb8d7f0af60eb431086290b460a940688473088e013c04484711b26245c274c0ad0d9a1b443fb87e70f0e1dcc27445158542373a226c38500c508ae1158001081b4e1c6c3807500ba10060b180ef025235221a3c0752552058c00e80ef068e0302115d2d3070a08ac2fc4385819a03446d5422b800211bc044846d08d2111c05c822b053a4b4c02e8401070a363c9b681631ade03bc203c1291aa11006000805d0753362c9b681631ad603bc1c6c1291a990e16000805d00c636349b681631ada03bc19ac1291a9d08ae969822b278a0cd21a3c0d903150cd60008d8126da358403a805d02c603bc198c1291a850a6695686b8834301d40d0422b8bf20cd400080b908d211bc236829905e608ac04482a106610cd606280d119d10cc603884470002013c05686d10fce1dcc0318d8f1a8e4a3c9b692f51add0bce000805d1b1606846f74299800201746bf81a11b9d08ae000805d1b1a37c40d0d2f102c502260ce81a11aea4db46c94063a51e018602780710d5a35a2005cdd51c6618a431085a31c5215ec65c40058fba1d8c3b0836680030224000806314cd00060448061000a000400592a7000e00c414c932c8003022411592c700010ba61af8bce80030014005939f00024dcc7198e2f249e116428a4247a832308a115c00500020184044805d00164e7c018821108b2115447f8b8a84231a1c3418e331bf601dc9648de506f236d4118835f146900c69768e1080174924002c06101120844002800b000e00c45334219a49e168a091c04f04620bca005c005000201741ad821100160a4c09192d305ce01b46ee83110bf235bc1a38d4701ce065c9a641238422002c149805d000a0d6c173800100da013c11892990e221e8c36a80ad0336351c2fc400b8422000400292d300ba0d6c173835706ba013c6f9807725924a7c12b8ddd04b2070c118829525750016108800100c20224036804f043200149e286a7015a1b3c3fc86eb0e361df4005812304564b1c7168e331c52493c71586dd0b7a4f3c206800d001e106c0a9824902ca096412e8d2b01b60272115c1230016000410c806d009e08440308005278a1a9c05686cf0ff21df436687f70d8202241158e2d1c6633bc7158079253a11741d48d2a8457) (q (ReplayFast.packedGroup 6 0xccc0548ddb1ada0bbc5c340a986660eb43168621064202a407580c317ee0e142de82ef1bc9030e1d680a90a32030a075c46b258e030e275834905de3782054c33316fe2e1427585bd0aee3972053c0011a0e188402e86290b46028c050862d00120c8419980a71bb635b4726931f05de2e0a053c0a300ba0284316862100120c84052c333000233fc67b8d3d1a35028e02e80a10c5a188400483211bd6373c6b082ef01460eb493a81111761028e31486211bde168c25e8bc480bb000467c800900c20ad431686210642000467f8cf71a0e144c061400980c2002402e80a1a7be246a02ec0010c52188467f8d071a1a346c19985bd17ee144c93a85a307fe342a004d2d300ba02846c78d7b01aa00242fc40a18bf24b4c030805d08de002405080a5014636c406a8d46814b391c06a8da881470ccc2758bf8814338b406a8da280c7000467d80d51a1d01860008d0080bb017414e829b1ba9017628a8dea801311b497f846f088e4af405686cf0da21b4c3fc87e70f9a1bac386875300124d44237800100ba0b9c67c80011a0e015c000811d0a2603aa02ec35d08da4bfc030940f00ba35fa030c46d25fe375402ec1cb251e087a004c6cf0ff21bac6f58df11b0237dc27581d080030174004806300020d6c188806101424c840a28467068d0286030800101460022030c009000201741ad830306ae1a1c341837d00c20024000805d06b60c449e28347043a051423792a680c30024000805d06b60c449e2806325ba0ad4152400180ba029403c800102c600ac20c846702890006052807900c2018c05080a70012000402e8d7f1b0602a46c0835706b6095c1ae82e7005a048c20c40a980c200046c18d7f046202949278d8b07f2018c05480a1014e0024283804f0c52188496592a70b464c6496889eb25f24adc354929d07b2363a052c05d014a01d40b1802904ae02949b6800904224a9c10ec0630002141c9ab85bd26c1084602e8147028b4db40318145025a067c6d841459ab606546ba40a580c2018c05080a70012000402e804f1afe360c11880a500ee4a7c12b825906ae0d6c0e192c0814b08c40008d8d00c6002402e82a51b020d6c17380a50e2217e42fa87a308c611b42b787751b1e35a46c540a3a596001a031c32f00ba018c004821101460512108c05d1a510516197806300c2493c0048001009e18a43108d7f1b16360c1188295028a4a9c2d184590af60d84422934e80c70cbc004806300ba028e1ad830300023612031c0090c5a188403180a326da4fc49d2936f06da0c72051c0cd000235ea031c00900ba18b4310806306ae0d6c051807526da058c18e802906da095c45f93668147002402e8357000235fc14a93791b05018e197806100120d0c0008d831b1a35fc031844708aa33aa031c23100023634038800900ba013c056934f0da236043f3870d26360d6a030c00900020174316862106ae0d6c1b6938506390026000840d00c2000402e8063001201649e2834b2596028c927807907f2000402e821125164bac6c581630056106422e86031c79084603c805d043a08440b1802b01de106422e838b0976180c1264211800201740278d831aae4af46cb80cf08b202b436887e70ee60844361837f1b120f541dc84bf0a32364a10ec05d26da0844361802b023d08460008d971b06117496f400980c6000402e800901474abc044400980c6493c03c800100ba0ea4030806309ca051403c805d0c5a1884004936d02c60c840158419014611742338d6f1bba394c17784bf17590026272814507f200040278d971b0635fc98c8459019e08c46c483d51a5e1aa4004821a828b493c000805d009e11a46fa86c3005649dc6c48d831b1635fc6c0803907aa033c11880690d721fdc38485f280c7018c0a293c5054a01d402e816301de4db419a8063028a4f14152807500ba058c077936d0002141c9e28330828b0bcc031806100020174090814526da08440ce808924ea35aa108c06100c60bcc090814500ea01740b180ef26da0cd4031812100c20bcc0a2936d0c5a188419080010a0e0e3411e821d006211542028210843b4dc403a805d02c603bc9f8936d09760e2c1158071009e02b436887e70e1a1b343fb86c104b2000428382310e52179ca0c820f043a100c00181c505de021c6ae82731a390e2e6b181291a890516000805d1b2e360c6c68d8b1afe01c422a814524ea02220a2c231019e0004283804f0716355c17785e702890e2e000838b01da1f2c69d438b80ba016c08f42f380c60bcc9e2838a871b0004283936d070a01d402e816301de4d8a1c5c2a500ea01740b180ef26da15c2198c385066216f423f4385871635e2182ce071bce16f470842f380c2018c182807500ba0bca182c3ad0c4218a42d180011b2e35fc2bd8001091e360a115cd5f02523502031c5f900c2017405c846d00c64db40b180ef071a018405c805d00c6058c0148257069603bc9b6800108de022423180bd045608942b7858906090d2ea0a86a71bcd0c162748e54845702e402e806100c6058c077936d08c609341158334849b101c6b7422b888e0184272800108de0224231844c80c70004237808908c60e1423684471b0636346c78d8b052e018a030c00100ba01846c3938700ea1002030c22b00ba1a141268061278a0d1c18282a508e601e420a86a31a59) (ReplayFast.packedGroup 6 0xe3a247c8090f8111fe40487ba88e31d5c3e8444d8eae1db2210c7cd0dfd0f263fc83c888331fe43b444178ff21c1220ac8070d01104e4028680881b1ff4340440790061a02202c8010d0110063f2861e87ff1f8c30f43cd8fbe187a1c7c765071d0046355801087971a8400843c98d3a00421e3c69900210ea631d9374871b19dc278438b8c9249ca1c2c04924a1027e039809e813701cc04d422380b2088a1bdc07908250dd603c8416844f0164113422580b20892114c0590451093e03b824e84ab01dc12a436180b60f1a092c057024902660398098812f01cc04b409d80e6027208fc057023d057603a815c82b701d40ad416180ea05821a6c05b07910d2e02d83ca86930fe4056425780ee095a1a3c00126750cd61c8923886630004689432f80023442188c0011a1d0c160008d0a85e7000468442f1800233fa175c00119f90ba60008cfa854b000467b426d800233c2129c5dd0d1d09362a7839a848f1cdc115c7db0e49087614b80d306be0af2108d2810e35074634a81c3867a485a0b1c5e10879057e2848d91069d053602d83cc828f199c27140eb86f61a2c1ba40ad828a00241b693a306ad028614a80c9253209749894009828a000468380a1015a4f14341868706f200249b680011a0633dc67d835f26d600046808d030d0e1a149b48cf1051a097456440ad80124db4316862106421a0c34380a106f20c92050c05d001202b40a1815901424f140008d0d1a0203ac2de8d1a815b02849e280090002343468080eb1a36053406e82c708aa0a74000936d19ee014467d819300e2051c0568127018e33cc9b48cf0829b00049e28d010b7a115414e936d19ee014467d819300e2343c03180ad0d9e1fe438d877d028e057c12c8249001e071c2058cfd08424a5467841478da61f343a9829d000233ec0c982e706ba0d32075c0eb023905160008d0481430174004936d0c5a188419080a0814f07dc90f40a1828605649b68075000233fc6868cfb19ee014c150807103260bbc0508d1b08aa16f4680937104da4f3412c8cfd19e2031c01e800b08062ec2050c07100a600049698d0f00c6112405686d10fce1c34947821f0386072c12b8d00801300249e280a7014217d42c48d9481d716242fa40a78002341c3418687014e0de400493c501d6381c6d48df106be1b7a075c009014e1a0c343837901d5048e05980b50a3103ae9e280011a0603ac15a8144814f01740dd80a700124f140008d1b0eaa3402053c2b5014d04760008d18814f0004683811d03750296236940880130224004805c8063044400092e0801306ec09180b70d061a1c0048379014a18b431080310a0606ac19080a704a6053413981471b36367c6ad8d9905de08b450f414784b218b43108321048e139c27684e5033201b4339814706be034c9be840502c616e42da81d119c6357c1758b8c83a3014c394822d171a0bbc6ae41639bca3734029822d0e51051e31686210642091c2768dd119ce4fb45c69377244a2e1c123814912f202545cf40a78c5a188419086830d0e0de4272814702c6366c6ce8db51ab60bbc0534163848e0664036835f01a64df4202838500a202b436987cd0ea6058c2de8dcf05de2e320b1c1991bca37ec177940e828f0c149e393ea80631a0c343800906f202940b18dd11b3e00c47068053028d048e09181bb80023432091c009014a048c0888163029a06ec6da851908c24cfa0ddc4e5037614646f28461266906ee069835f033201b40dd84550a32014c03b846104a6096413986030e5208b46e341bb86be0664036851900a601dc35b825304b209cc949822d1b99058e341868700120de40008cfb0a264bca0a6c0770d0e1a1495a8252828f13940cc806d09d6308c0df81bb0a1602b49cb87a082471a0c343800906f2029409181458002346c6808cfb0b7a0ccc1784123860a4f1c60340a58012029403b825304ae075c12c924909ca06640368111000233fc67d93252682014c1af8728814b4d9405241118002340a052c0a508c6146408841218da602b2088c6830d0e00241bc80eb800234046818cfb0a260ccc17440a580023404199814701d500260008cf90002341c0008d0d02220484343862d0c42002419080a504da4f340c3806d000233fc67b8d1b19f633f4678805305de115401e8169018e25d4986840312dd0296316862100120c8408880a4801300240d5811d80021a1c2898d1319f64b1c68093cd030e1f846784111a6ca0022075c6830a7a00042898d131a1e33ec2928bf2814f0ccc69140a58002029468040a38002346a004c0090113000467c4009801201760008d06801301b402e800900ee095c00f825304b24f3413681990146029c04440c38bce2f1a044c00101123432053c0dd08be0302044c0011a36115467f80530111028e0cc806d00ba4b6497f800900ee095c00f825304b24f3413680a7014602a606e84610181029e02e86210c52168c0008cff1a36342c289851e80bb000467c85f908da0004683806d00ba4b4c004807704a609649e6826d25fe15cc051c0011a1a02260008cff1a1e33f467882a1007a1084065800ba796021a004c6290c42002402e80a103321c0c7158dd51bd638cc93a85bd0b4638a4005857b029a300a02ec05d1b0e0ad4044405d856a1c0a004c0010012017405080a3014e341c31686210642)))) (q (q (ReplayFast.packedGroup 6 0x2fd2283c4fd0a0e1a82671c5e70a9216fa670c3410bc20254146481f8c76207a66fceef228e0f548a44cb98c9232be349866a9893101492d82de98071e342604bf789ba19b25fac5a70ac92f460fa855e971711e43024b87867e061a5c2c4130a592e0e3f5865495df121c29f4975854e099a48ac7eb0e664e0a473c2e1115b15cc3fa8652913f171c347489b8bbe1a3a448c5c9102d22160398077051a0a1c2ef8914910712ec39b487785960414170486f85960b82435d25b075120a67e581691eb5207e91d83a8903b1fac39983a880eb01d419448198c82205e31b939c80eb01d4408c33f1559203e2a1855c901b100c2774075804a088c4ba880f101a01d4082886a80eb1a4c082886f1052220c0a48075023221fa03ac07520063a541098067110a0e2c43b480d804600540878811101a205c259480f80460054087897500ee01d44488811102a203c16982e10e621cf440c82d31705205e40e80b9016e137c26e88171032144440f80670232141475748919122008c00a810f12ea01cc03a889b115a0464577489b9122008c00a810f11cd22460118015021e25d40398075112221ac57782cd05c21ce4274889f09f6226a44fcb87170a06dc096889f09ba3a3a5c3c12f170b05d40a4889a9707191c08c8b8505f12bbe7da8f5902d23eda473c975004a088c169807700ea2e0c170873115de2e1408c82ef11ce05247e44b859f720ccc7da4b8380ea220c43f814902323ed2577c2d30e7a4cac19c814911ce1e5e3238796955b01cc03a818694470054012820492eb02dc0118124923f101c35886049237101c25d855a922b0054012820a91ff1dec2e048eb8cf2103235ac6410d6922562b988948d6b0be432986b50fe922fe1669262916b02bc16248b38d62101a457c7b3081a18542ae48958fea1952356c6ad077107960ee822483c7078c0f2863490c31e643d3852c908b01bc149938890131eac1a08098900f145c249c0b3092514a606480d31cd1148e29185291e91201606780d12215200e02280d904de026a1dac1a502b5087e8cd83df235d065e073819700a24f2498492e707924d141da821e900317443e347ffa3f645842bd91dc8ffb487432a47f98ede17023fbc6070fdf1ac43f847e789d610223f2c3e307be4192205c5bd081505460cb80e702a1104e28584128fc7154c3f0c64d0c69084614982bd04224ed23efc56b0bba177c04f47db834603d4092436188ca0d823e8c1a506a51f3e06c809a8f9b496c3ad47cb812a062a054c37d015214fa3e3c5410ab91f0623f87b08f7f1a4c34747bd81de056a3ddc5bb0f4d1ede2e887fa8f6b18bc2b2436187220d823d6c4070d6218323d5c0db01351e8e27b852c8f43172c3b945c38c5612c2247c5cf0ff6123c2e147938d2a14da3c8c74724b64e0a3c3c7a70a551e1623d85d308651e0e08684b08f0315442a7802e86cb247c1b2477f8562099a3bec4db09551dee27384068ef3105430786528eef12f43ce4775859a0cea3b9c07100de1da23b7c7ed0f891db69cd86528ed3150c2e24765802e08123b1c04904151d861dd829900d11d5e23185f68eab17842214753816a17e2065c0cb007e10ac043474d8352047a18fc3ed063d164e06e82c48b1f00ac07880f3029a163c2c986348e770e541c986348ddf01bc14e86ee8e4f117c1b0428b85020a2a392c0dd058d1c8602b81a901811c6e35187198052043a38ac3710d1d1c4627b84048e1f0a0434740a9835a02a2386c381077111be23785fa862b0c5418686348e1311ac0a6470788d60d2a382c46b24851b7e12f86de8e07117c92146ff85be1ccc3ac83628df70a14141868e8df30dbc19646f586de1a3a375c41907551ba600f8204841b076c10646a787020eea159c2b30d4d0a2e21d809a850f0a2c34682868a13174420643ff8a120ffa372c1a926791b861b783548dbf00f40e380832716092236ec73d0e611b6e209850b0a551b5614a822d019200f413086ce8a0f141c20946d381da047a368c3cf09c50c7e33385b0862f0c5c313831e8d9f01ac96740a180d60282005c06b0015083e029820e8d9b031c98646a980aa1aa2364c06f27751ae606888b48d6f140c47546ab8092492a353c29b2621144e00085128d4701241024069809e01a22e1c6750b85171633a85c48b8319d42e045bf8cea16fa279c67709e513be33b84ee82a301b40a8408780d6021a124c06f0491054e036815282af01b40ab43bb80aa0eea041c06b0105102e038840a877301541dc43bf80aa0efa0aac06d02a9087e029821e8437014c10d411b80a2046a204c0710811021603580848d4311ec90142e38c760b8a170c63b05c10b9631d82e485bf18ec16f46558c6e195219bc679066d13d633b84f4867719e419d43398cf20ce232cc6370cb1157e31c855e8ab718e42ad455d8c72157234ec7ef0f791a6e3f787908d331fbc38a46818fde1b9230fc7ef0f6910363ff840c8bff1ffc3c045f38ffe1c822ddc7ff0de90f2e3f383ca8b731f9c38345b78fee4a321e3c7f7078d16d63fb877a8af31d8c3b045778ec61d322b9c7630e7515c63b187268a3f1d8c38c45158ec61bea286c7630dd1142e3d687aa8a131eb43c945078f5a1e12278c7ad0ef113a63d686f889cf1f6c3e344e58fb61efa25ec7db0f0512ee3ed87b6879b20241e6438f9012) (ReplayFast.packedGroup 6 0xf3c0e7800f119e138c74741cf80ae39ec73f812f1d1e14cc68d8e8c839b073c0e683cc85db15ec151930926060efc0068389070e4b9c17a82ed1aef194c1e687e8912f146c44b4d2f8d1e0cfc0874897801e225c6974d6f8e6e1c5c11b4d4b9a961a3a697c00f08fa34bc1e780bd016212542718f469aab150c2e5855c9a6f34dc77d44f189e21fca6a9c5b30b6215342b54d51816216cc2ef82c49a97043c69dc33f065934be6978d35879e003c2714d2f9a5e0f6c1ea847d079e02f40588495239134ce83a812d21d934be007889708fa0f3c05e80b100b612548ea45a18e660b922cec5a10c461672692cd0f11a1340e827812d2195245682b812d21a123468d188cd87aa4662463c183012d228e09690da9133016c02b901502523f4a44bc4d3098e23ca449c5e1012a11121acc0bb06d20d62439c33f064d20f63f587618e660b7a1fac9150cb1045e08b8e7f1cc605a473e4117822e39a40b58eb4822f05b40b38e66801f22641fa800f0cce045c3b083d910570f4478c47618cce3492357ccaf1e35045e1fa800f0cce045c02c8057113a03fc3b083170686137c45188c11a6621cc35793828ec3045c05883f5001e199c3b085a9058e20f469a882b112642fa41ec05900ae20f4462882f118e04641099032907b016402b88971a5e06fc08c883d2065225e02c80572162403c08c8d548ec302ec08b83f5001e199c02c80571a66225c858900f05de0d64864400f822e0fd402c88cd1a96003c096812909be2304439883311a20b9439987591a060d9a007c8cd022e0fd469d80bd0176015c28b901a8007003c00187609a9702ec05e8d4b0a2e3b526a5c8cd022e0fd469dc4df1a65233605d8899017a145c4664d2b87663cf2468c1e903ee07cc4688d1d10b52f462ec8bd09a37016c68d83d907be3fb268dc05b1d160f44744489d80ae352a08bc3f5113a199c44c80bd0176137c28b88d71a760f647914113822e044c3524caf87b20f7c8ca489d87ea234c26f889c91a7192c1918cae913b226444e88d31a360f641e88f329a47049c76b4d1b80b63cf402d805700ce348c83848cd80b623348f048d39132354469d88cd87b23d4a44ec89700ae34ac02c903d10e6015c009801f1066084c46986491a36234410581f720590fd644c847300b6015c6b78d831b1249a444e83f5112e3544466811920f522766bb8d8924d2360c6b7889900b2015c6c388971aa6227469590389b0f16ac6a9cd771b0e35bc009801f041634441178d529aef360c6bb88989b13361c6c18d6f113211cc02d8d771b120fd46998d5121dd36260588013003e344411782311aa6082c2d58d33058e43126c3cd6f1aa23d326c1cd6f113235446c14d85856e3c426c1c05b1e9a0f648ed4d7d80b6015c1ec8d7ba0da35e609690e69aef11cc02d83ef106535d60988139201535be44c88cf08e6016c1f746ff85961bfa68fc2b706cd22762d28d1f08fa22726b6c4b9204135ae87c8233227935a602d805907ae0f8c7794d1f8b4a16ac68f4893856e224a6b3c22d045e3c426b1c88305bd357e1c083a69aa7015c69ed0291dce04b48544d1180b2015c77b8907a07204b485b48cf919e23a426a88cc919f132c26788ce913b22741098906913335446888d3d00ae41ec44c88ef025a43ba69ecd11113234f447780570272406a41ec89d120e084c41e4d3d9a22226409888ef80b6015c7a68eaf09723cea44ccd1111323d3402b8eaf025e3b5244ccd111aa6357c02d80bd00b2358c19188391132019c10988cd11de19242d48d3c9ac723a44628d6300ae06fc80d4d639a22231447481bf026243ba6afc05700b2457c77c81312075357615b88c49aa734446a88d529ab7015c02d80bd016212548f6907723ae0f6c6abc4b91199354e02b805b00b246d48d891a720b2454425c8d530c92192c6aac8ef1132084c41c4d53a36a016c8d3805720b212e43368693118a1c9441c82b722f1354605e80bb0a2d353e790812f1d41344605e80bb0a2e34426a5cd491a963a1c02b8d4d824e3a826a5c0571d8e35266a4812d02663eea6a4cfcf0252403a6a1ceab024e3a32688c4df1a22199c6a18d0f1e91350e6a28d429a23137c6884d47825a434a6a2c12d21e5350602b8eaf1a823b526a1c057210135060938e909a7b17e42d04d3b80b6469a69bc22d1e291f2e1a087ca9a6b22740df88929a27344c92c4d33919e06fc4604d31825a04cc7e04d2f91d206fc4624d238646348a695c119119934a605882c69a4b016c02b90511e3604b48664d23907204644154d21846208bc8834d1f912e084c4694d1d8bbe15b268dc05b00b215342cf4d19846245c2689c78d0f4934468d88d0f817a02c424a4d0d852a083a354c6a90435342e317863303cd34261c083d30771341e4d684c9138534168638d03846242e2680c0b50bf50ace0ef8222833b0e6431a411b833a046a124c0710b7a072c12482b3041d09261578249261e0ae49e44cff809215aa67ec1bf06ca196267dc3412766061a67cc40709ce16fa3cec4e70f391bce3f587b30ab505de379817699db175c6764cf78d2a4912679c64b0b5e19a2678c4df095533be2a1855a99db0e8c2ad4ceb99d612ec2ae86110c36195439a82e299d71cdc3f882e319d3184c32a4ce78d120de2672c7d50c192fd63468187030a011404d46a18a9a)) (q (ReplayFast.packedGroup 6 0x65e1e782f500be073c46285030d1214f44798197032a015c4768eb11cf2031c14148f3817a02c421d849091db0bd426e81cf0a0623141e782ec918b073c42f82f500be065c34785351b4221ee02b8ea507a23aaa42fc503017a02ec02b8021003a0a943619277097e144c47242ed8d12343c29e428380d60bd402f81cf097e137422b88a3098a013468a8d171e6604741e88f4b0a6a1a3c2e388f305da19643f7860484f30f3c02b82a51d4a0f447558eb10a6a199c462419780ae065c73d8eb11b2a199c69d4197897e007c0cb828310be3a4c73c82791b3a3c5412a8d2e90bf1a1c3468013003e199c1028cf706590a0e009801f050608120cbc4bf0d1a0f3c68d868d1d263bac2b68d9d10be21ec0fc88ec822702ec026801d0702217c1a08d9502b63a047318e7d038a010c0358113032d228e02f82f5039e0f3c02d805900ae0bc47798eef1d363a0c77884bf07a23bd477d85350cce228c3468d9d11a2231c6c4885f0a223bb2451c05905e2231202fc05b00b2015c02f88a3206e04b485948c59a1e1a3a451c8a30072017c17a83cf118a349469985351ab6352c02b805b025a41426a5c5350002016c00e80131a963fe4347810f09ba34ea6a5c53500b6015c6a5812d1f7d352e3338001003a004c6a54d5b8002016c026801d0026007c7e990cd21d6199c468868f21463674117810f118e36240b288731efe430c12a82e7014242ea699c3871a4b231445183df00be000417a83cf00b6468c7f991d911a2346e3338d5291a3199c00f832d0d4633dc27148c5918a228c01c83df00be073c1e780bd0162016c02b804d003e23448288d5b033e12448d090cd0836178421d8453019a09547d191670536002c12e82c522e1231602f805b00ae2314838812d21d5231617a81cf079e199c4628d0f817a02c468d48c58d12140c29e84e2810f098404348a380be3662395c6670da11b362a68564828f1fc432c405f80ae0f54681806707b20f540e7805700be1cac831405f87aa015c02f8fbd025a3f4202fc2f5028e14d4699805f07aa00040e7801d00261b3425f812d11461a3c6ce810f1b12217c19f90c105622312451c2f507aa04b487186671a660f3c45146cd8836115c1e7805720d2404c33388a300ae016481a804d003a004c3478d9d021e231c6c4817f1eca411c802806b052a1b320a3c3d907aa0bd41e780571a4a343c096814720d1343e68790dc9a4b0f3c02d8d249a670f3c1ea83d9017a02c402b8d330922418a699c0670e56073a474c057032a067c74b471586e61c52467c241240d13c605d801d24ed0f9627883e48a4715cc17243898c7e194a17ac1cf0a4635746c1838911d2364c47482f50a060f3c25a8d33119d23a602d850300ae3cdc79c8ea71e7a148425b88e91a6714dc33184d911e50e2602d80571a660e246bc83e320d6461425b8da29af3016c8ea83df2385357602b8d5d1af20f541ed9065039e36846bccd5d00b6015c6bc906d07c241826bccd5d00b604c46bc4da58caa1cd41704da3846220e26aec387039e016c02b8d5d1e723ab46d0c4bf11e935760e785231ab9367e34f81109abb140c02d80571b3e3c3475384b71aba14ea6cfc4b511e9357634a8d5d1071245634a853a8e5712fc41c452380ae148c48a8ea10e563c8248ac05b00ae24548d2813120a1245602b83db1229360e02d8d831b3e0f6c1ec91ae9b3f46941f191a285eb0bd47a783d71e95148e0e7852306e634a26bed1c507c247726bdc3d507b6473a291c5030a76148a17ac3db05e9148e1e78d0f0a4634cc46780571da63d1c7568525097e23a2699c05707b20f6c6994523879e343c02d8523119e35f48ea45238a06016c02b8ecd1e72148c75384b711d10bd61ec91ee839f073c17a8d7b07b60f5402b90df025a41926cec01d00260d04087455f9106157a6cdc3d9239109e613c86a29af70bd40e7805700b635ec17a83e11b33016c86d805b00ae04b4830482f856220ba6cac01d0026043a6c9cf4707a23cba6c8c3d707a63cb26c1c05b1e363c841eb8f1e8e5704bc7634417882e1caa697cf0704ba217a228cf3d07a63cca17ac1cf05ea1142463c0b10026231a686c3710e49225e1168d0c8a23007c12c82550a2239ac12d8e6c8a2309741308eda88a3016c7a68f3b07a63cc20e7c511039e0f3c44b8d830a6614d47918ed51ea60cc433384511e261c946a8871488a3015c7578191066202f4058801d0026034c9d384911e6234bc20d80591df20a5402d8f3b009a007c6ad85e108763d0c12a8e7708a23c1401f825d0015360e44b8d8305ea3d241e88f309b1f4d240304d8981620b126c3c0bd00421b0c0564d83912e016c17a8f3a912f144402d8057112e0f7c1ea8d8320d604b48724d8380b6015c299906f025a43a26adc0bd016210d42484897912e144269ac8ad2705346e24888a38bba16ca44bc05b00ae225c1ec88a320c1225e44b9063025a437244bc53320ce04b487045119a6a14441e780bd0176225c1ec85171ab5225e05e80bb112e145c7a645119a6a02f405d805b112e14448ed49098c260b8244bc897001e346c4844d698fd61ccc4374d1b899a23a21c4c05b00b2456c6b49158839f073c02d83891a363fca1c4c05b039e3a2c7fb83870a663fd41f08fec870f0f3c68741cf839e0f547f882f5817a02ec28c41cf9d22) (q (ReplayFast.packedGroup 6 0x150c2e58da1a47a157241ec2cb107933e633a85430b9633e26cec39701fa48fc3614d9988ba12ac25286c29b2f1fac3cc92049b2b117424a4d93a7060b841658b809b1b1cd432c4d8b8c7e19045d64d898d8611742224d87836e2632626c4d709b231326c1c33d0f7d360631b863916dd244e1a2891291af008446b4d7f9aa615b2462c63f1189350605f8d408e571cac1b347878f321e1a6bec0ff270535ee0a187749af3174446c4d6b81fe0b826b4c2cb05c53576348868e9ab74f0c3294d518c7e32823b4c5cb0ed1352e1cc86c2917f19e431d88be9a83095c01686c28a2318f428888629a77142c2984d33907a1962484c40d080a1fac92d89090ca905ee0dc817a8d9b16943664d2f8cce3b1a692c5430de5346e08c92609a2f16843f547cd8f9a0d9a68ac543014d087e10f8f209a1f172c6124cfda4be1e92675c01b041507863ba81e10751338e1d9857c929f194c4a0c63f16c924a66b4920e92270d9490748f3840615aa476d25b05c123a60f482e491cb0adc3d647bb837214c43dd817491bf174466948d9a7361962468c6411635231e33a8b74918b13243b648c38372104a451c4d719f91bbe0cc86ee8d9f032436748998ba233aa403c461100d21ee14e93d28b1f11b42c746f38ba21bca043c03d010d21ce6bd8d7c8d930a7436441978892065a431c5c919c50a2e06d828a90bf000491b448f80da01c46c6924f1b1601bc6c093c51afe37d46cb86290c42123a422c16100564aa405f86c3034a0022404c0bb00b60c1405e885f0a320cc23bdc1a7050503862c280e08ee7069c0ae476f89ee13f446c44bd80da01bc3ba448f8af6168c48b443388f614aa133c88d04ce2472134c0ff05c9099e2e3826904ce10cc3b988690bbe244a219c5c70cea18ec3bd42678cea18ec038806f091e01c4035806f2436099c3018407097a10ca134c2690bba2382134c9130b8e09a43b785e111be1dcc2a187c50c3e1bcc41b42698b8e01bc03581f904d21c8c92d85710c760b7c30b84148edf171c43187730a861f1430f88250de707dc2ae46e9854e0df2368c6890d5312ac312866c8bfb12ac31286688a6b00a400b820a8a53075411345118ede194a278c6310b3d10d630687ef0cb1000e06780028813036c04e43b588d217f2001c0030d510e1e2e485d30ba231ea17acd491e410bb662b85e718b10a0e07e927684f313ec93541cf8aaa00ba0cbc383083a10220a9cd6b04620bb207ac0f52535038e0718153128207dc4a7415383e607d44b140e3925224ec0fc892a81c3188c314862f009b077c112403b8c7a150437986548043015c01d8021032e01341ed805f87aa4192026c0571d5a0f4c752403b807600840cb838701c100ee010819700be00ec1ea80570266404a01dc1cf0a66015c01082a50a22065c02f8e971d5e23a413c8535009a211401d8e64809b115c02b80b10026202417a8ea5083610dc74a83811d52038c0b384eb08124aac0a9403b80ae00840e781970a2214cc75788e908ae3a5c02f83cf0076031c0b68eb100ae016474d804d10e63a7c14a93c9263a10d40418e9904b20a0a13cc68d04f10d6636285b903fd073e010819701c3015c43d83d507b2418a010c05f02521ba402f80e10a22065c07f81270da2073c45183cf017a00842998ed5113212fc76288e51dae0ed42788eb509d63b3c1bd84371cd214a41ac46d18da2228e3338ed686b30164761829500d60ba429a85331a82067c22b84bf25ce0b9c17783591d91225e0e28896913b1c541964413882614c229ac5350d1d2116036806b00de02ec00e801f108a399c73682550682056a422c06d00e202c400982f5101210dc75c471fa76a1c7c42248739b0e21ca44ccd87079e3b5c439c6670e4a354438a46e980be04a402f812b0dd121761b385310e57142c3af46e980be049c76946d78c4a18cc190451180be03fc44e443584c2020a1dfc2b106cd065e02f8197077e03fc44c43bf832e04cc02f42f5817600740c0815a85db08bc884428380261ba20cbc05b00be015c75381271d99044e2b280a18c5e12c202fc3cf017a02c4050849500be016c0898f1b1e320f4478f411380be044c0cb41cf80b63b2c76883d11d99065e02d8f3d1e660f447a5411385ea1cac050c05f05ea073c02d88a30142065c7668ecb10be140c1e78ed70cce044c7628d2905da1c52089c05705063a5c25f8e7f1dae199c29a885f08ae0f3c14a83b50d1e234421a85110a52044a1dac50305d90a0e1e88ed0832f028402f8ec68143228c02f82f5039e0f3c02d8195014205147438f1b1e32115c1e883811e3e065c1418e71086a2312141c6cb017a02c4026801d00d6031c01f86d70542124478b841b010a05940b483b51d6d065e02d8f1b00ae3a8425f8457017a4f441df856f0af617ec79340a19146017c17a81cf079e016c026801f032e0c147958e8b1e7a199c4638e73007e0a0c3468d9d11a236546c48ee302ca21cc786825505ce08b40508efe8507016c79588c71ce600fc0638305032a140c42e853505061a3a42ec05b1ce63cac182853d1e6e1a2434a842b11a2111469488c305223c34158885c918f199c02d83050a0610d4462853d0d1223446a948c58a6a23cc34744359b3a231a141c0bd0162016c026801f0922106c2f0843504aa3cd477f84530536002c12e82c51e19) (ReplayFast.packedGroup 6 0x453a8c0d0f51eaa04b48414f0f9e1e46041ea9184a33319348408634a1bf06fc9d64e4383e60782690d0df1dbe348487b4c439c86310a11ac1f30469459e0f983a8a2c30c7487cc0f90c69420616c9080a1bf43e486f508185b600ba6a2cf531a8a42028acc02110650926151824888ef06fc27e84769a8f3c8c6a3905888ef11dc298513da29e44641178f20a1f308cc1168eeea1db242c480850511e943a6792917b0462454a872d20d005e042c25650e182663c2286fd13b1a423c2286ec0f101e618d286dc2db0631431e23c90c099f71a5c37d408b8182022c67d48c18042230415b8832a18718fc52e50c18ba61eb2748c32d1d2142ee6fc8654a173487c3098d62a1674824239853ea14731642668ca8a0ef134426c8acca0df157c16f4b31966233b62a18ceca0d7121c25584a50a7e1a2421e92350a71419e5ac84f916d1418e0fc8b0a90b7008442d45c5847a1712830c4ab094a3622828d177235e180c8dc504f894a12aa2e2c3f90b89411e2a185be9fe311a47f8503b8232415a671c64d0b351e262f38ce2881f103c3c450378c921a44270927095df1a442708aee97a30e8c5e8503589a2324a810cca1118b18dc4624e119c2215720e7c553039d406e07f84b29ba3150c2e58dd0828f051c2ae5015997a32442a1863f014e299a601cc030fd1401615892090a4e0d9a3c7c5cb0f1d400e2f987589fef0abc11d4b098bb2172c5844d7988921a922dac5b50d81051e25d81468e3f0a4c38f4d778c8235da407c6391af11e3e329921d101d1306170878f09813fce52484f914bd3fc603c92b09b9307e46e449e583ee27927f6c143030937266e48a9890c313dc265886124093f4e23d84129f9f10343ac83be9f83150c2e0488383ee220a7dfc5e716e5382e2e48e0a9bab19d46ea4fbd8ae21ee27dccd6b0de1220e1cb8883101d2bc633b867515e13ed60fc8d639ac6203a002c0050c1932d633b8675196934ee0df8d3a8dc71ccc3714fa38a9219142f382130afd3dfe2348c7b833a1b0a3cec79d0b7d2b6656c8c7a8d37126c282869b07193d9639d814c9b4718e46d14dc58c7e37127adc2b708693d6607c93e09a27344c2954e179c2e48127a1c3f924f13cee23383bc9e6b0abc3064f31855e181a796c45d07793c4e1578434970b06fc5c24f078cee19d46364f058936141492c4eff83e6299a77cc40310c53bd615886068fa711fc3e94eed85620abc51b4ed58cea3372767c2cb1ca53ae60e383cb0e3a4ed2717c54d0ad136de0df836696ab19d46d34a959b6e2d5454a47e18a9a1f823bcc6751c5d1db63bc857305be185c309876c9d6b3ad42e685cf15ad3ad663a85db15ed1fe63fc86549d5f177400d80911b110bde165864105ed37162a485e71b893aa6320863d17893a4608f83169d1711ec23e8b3c9d13132459f4e7d821612c273cc4e3095539de26a84cb167d39ce25586890f6939a65b48e678a0a2d92732c4d709a22d72731c8c71cbb18dc46c4b558bb62d5272dc4fd09ee2d3272bc4cb15d1395608c9072991f132c6474c4389a21364621443389fa10ca729c63b24c52ebe33b8675175d1de63fa87789b1336242214e4d8886392e06d84949c9318fc3208ba29c8f0e6c0174e4588f613f436d4e1b8b92386a721c4c909a6311a3c3c5050f0e4812714c5c91c512b6e2e48ada9c8317545534e3f898a12ca6b5c4990c3a35aa71ec2c905bd38ee0f982de9c7312642554e378fae1fb432a48e981fe23a271ac59f0b3611b49214e338bba1a82718c6410ca935ae6b584b09c5f19dc65e4e2d83e60e5a6d3c6411b4d38ae206875906cd38a62ea8b089c4f17742b54e2589fe13f44d34e1b8baa2c2a3c7c7330f1d1a6e3cd869b24b12b6e2e985d515b5385e34d879a9c2b19045e34e13899232a2476c8ed0c1e185c4734761a43e1fac30d87609c23184c6b14e0f808a025a706cd170cb105d60db81749c172c2c2ec8cd48f7713fc3dd4e07893613ba702c1f903ee279a701c64d0aaa18d2658c1f903ee27ba4dfc9bf196213ec4e449bf89ee13fc4df4b67969e13e45b34df38c5e18946f94e019c02258427d8b669c0313dc27f895e91db18dc4764c1f983e13dc27e8c6e983f31e427c8cb29827380460984f9183d380627b84fd182127960fc89e49bf718fc648493789ee24da6fcc63d0c7e329a6fac73304d137ce11085a29bdf18dc3b64deda43a194a6f5c1f513f537a607f886e9bcf13f44e248ed9b4e101430988ec9bcb18f46404de383e629a244bc0d3112d378628089389bbb377463c8ddf8a02272a6eec4fd09fe26a26edccc509fa31fa6eccdd9169e14044b04dd989fa13fc4ad4dd7809212c23fec5cb0ffa33ba37fc1f70dfd27760fc81f713b9365e6cb86529bab48f46774dcf8ae6373a6bbc2cb1aed37460fa921e9b9f184c16f4dcd955604645754c498c7631226e4c1f713e137161d984cd1b8a194a6e3c47f0fd137163f884e50af9370e2a0863d243d3706165864507992a4e2e585cf152536fe44182e49b7b193418e475b8eb61a040a0483d907a483a6dcc1f9072f0b2c16f419d872e0672291c52308292b662e58ad89b6f173c2e68a8a9b6b15cc1714c7b98f617642eb8ada98f72bfc2ed8c7a95b3173c2e68ad89b67011c04c4db18c7e26d26d5c0db013136a622e837a9b4f18ec3b64da38cea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x92622a8248a1f303dc87c4f2f80de0a74984479181a201a2396c7910671087610e835f03261cb26cdd33b1b363cba99dc3d107aa3d1a99acc31180a0d145e25333978230bc1a28c0095772b24555834515754cc68688ec70262403a7dbd20f17813d8e098813702723eda7afcf5f04be096c7b14f5f9ebe09748124d039a063c62997c46d0299217627f885ca65b446c8a9822f1e4934166828ed6946f28dc0df81b7126128de51b81b512714c9e07d815aa63f2fc45d6834518391cae4fb89dd147114b60df872b0a5949760dc82789fa713f47e952078cf219d445b50c988f614c2826c5dd24893f2e907925d240d23e608288ec91bb136c25948db91f2237427b88da91f313e427e88f89f8f19441964f7d89b612b23cec4030b9a1e742774f7b80e601dc344868b051d33e631c8cf89dfb17849154edda19204b482646cf80661b3a414c8291f8d05ae7bd908702d63f2a737c5df19ed39b60b58f7c9cd739b476e8e6b04b639ba76ec25d04be3b72461c4ff118513c631384f09db702e405b85169cdb39b476d82611df94c6e1638286a63335bc171472789be12ca220c3610e4e110298bc02d00560b72050c0a11c4d4c5633a85cd0a021032441c5cb11054c4e4ac86f3126137b66f68ceea62319fc977530f938213fc659498389fa14044c148f38bbe23ca986c28f01b20262985c5510402389a983c6750b9237ba081c2d102060b82980c4ff08194bfe4e781f7127d4bf63208895072d38165008b6b03ea2a426f1ce051bc62bd2962d2c514ad4bee30d82dea5f317443b052c7886e036c96352f38bb24bca97bd2ad0ecd37562e58dd4a5eb06b429d43658c820d9294cc64d06410cee166824106751fe62a485e70ff108d69cc823488ff11fc39852018bce4a644314fbd848235547de92009b1b03fc6c6516186320c740d49161023d36369c184c51b194bce0fc8760861718d42d181df0616088a04fc045013d4bc6022802f0216027a977c1f70ec1450e2a691018bba159269bd1011a6e3baa880d101046208bc8885101a20208cc8a141fd809e07f2167c2cf05c11be6343868505120baa20bc6650df107f602880551d4d033e0678293038e00dc12d8233057a105c0fe52ed8d1a061a975c1d50ec54b9631f8505092d4b8e02387aaa5c32acc54281f713b5203624d880ca5bf17742b652dd82da059c7b64fcd818a01a27e4c45f06953d767ae8fc902d23f3296dca77140e07e44f74e3783e607d45b74b179c6e1832552d2db162e07cc55252db83ee07d454152d9846240e2396c1c108421cb26a7cd4f027204b482b52d7a5ae04e4096904aa5af4b6474f48bba5ae04e445d52d9825e3c4296bcee7025e3a6296ac55f05c54b4686e810ea59f076c3b152c9a7d214ea75ec533035612b4253811e9d2b3a5475e812d200d4b1e22e8490a587211404452c1912a4e0a74ac139025e3a5295ec0b3017e1242526c1ab26791b2e526808113d508460e3825b0421113622686caa577177c2b2498f938a06fc4c752b58d2214fa3a1c54d0e8507760ee8222a56311941c8814c885b10b413552afa55e30ac0db8990a55f06fc0da89caa5574d442fd40e181c21f642b545f188b617c2952c05100a60bea708c2a70c191d863b086111c211d863b086548f4714143d1529b8fea0e226bbc63b1aed410e34486cc9ed3410c12f8f68a53310743025295a41a12aa1f2c3e50ca54a4e27d840c91b318dc28088d8a52315ec8d44003852a000a684c5c90ba6293a055c04f015524460ef82269203115c68448ef8fa615f245dc12d20510bbe8a782ef2325222e02d8057203212fc873484f909e222a433c5df0d41213e477890111ea13141c487eb0e6618fc42788bb1a6a0ea48b380ff03d207dc4339283122143b632883289247137c46b48ef91ea4a444778901924643b400745078ba6141a477c8f5017a02ec28b890b00ae0e243f9850b21da2404477907b09ee04b429652918996242a10bc2170afd37a66f484ae86730b3419c4c0398060e22947c47307dd348e0948d22a51b19e416683cca5171ccc33c82cd1ad60f32944ceef0af63c6a941c5df250302842b5487b833221ea93cc0950ea9411e2e590469f83172c7e052758d2a14f2939c5e111e533be2e58cee810f03240434f9d8bbe3e726c0c63b1b011f363e69382915f18e4457526b857e0302931c4f90809498626d853aa4b304b4836525184f21bde37b938286cb0d9432a524b859a239e08288e6990717242e98c82a493095c147524580e601e4221523d90e63d3a91dc3610e4e10f272dcca91996141465e4b679cb62d9a91cc54f0ac948de19f818aa46b140c29d5221835a0d5a8b1c64d0b3d3e762a882010acd395e4ff840313f5099612082649a9b395c57c4d499a923b1c6a68e8685530444154826c9f270ecc655478789ee1e1a7c3c4a509612fce7c38bf309f22f827c3c4f709fa2f7a6c7cd8f22c63e7412f910c9b1f363c12d82611f25363e7c3825d22050bae08880091b1e0baa90ec34516350cde120833685534a7c154825d00c11d960148764a4170dd42a7856a9faf480c7eb8e8f025a3f0a901d1fb1d5a04cc80c51fb824e04a47694d8fa53e363a8f0c02d005249dc95180bf23bb1b0c00451d78962189431984a7241a07543a6c31d0e9a0c628e4c62f0ad5461679091770462) (ReplayFast.packedGroup 6 0x2f42fd805900ae1ffc302880b207a15ec842480b897223d2302c05b00ae3cf40989070801f3f1c007884887e7015c7b18e97025639fa007d15907e6415c46488090cc620fc41788230c0a3bf44058aef036a242c00788390996222a417c5d101620b1c464805b00ae20bc96b928f000918168ac883507e620fc42385d10c72016c2f393f70faa4a3c30243f39f8e00841f988330b5621221f9d15900b60fca7e3cfc720ad502e02c8233045a3bdaa04c63d28114bee3d9873325f61bcaa04c5c90bce1fda931c67724c54f4e16593d2a80b0d0404a85e10521500e1a085df1ab9415e46b80572662136c42742ef85de415a76ec3451db91ffe02d80590ffd4d5e2e49356a80308cc77b53fd8c7a190450c527f88fa11ec5ea4e099c121eb27b5d1070cce4432089c5dd022539ce2d584df1ce619a223ac5e908ea1812214c5e708521812702c62519e12e2e2e98b8a8acf159c11346dd8dba0bea414c54f24fd159e2a881d50acd05ae6f18e0482cf20a40b5816d02ce3daa9fdce6916d94fe600391dc9ee701ac0388f72a12b434c7d2816921293e46037806b00e23e42982d20d09614a9e15889e290f70e0402a8459260905560cc887b06661d3c95c8154947f46e4301917693df27bc1588a3e9b6b4a9c004479d89f215242f3879c880318ec0fb8db508014fde33a87b30f861034677842310c51fe631e87f8a7eb011c1054de189fa37829f9c4d107e943c609890f0a16f04c485b5327834a4c9a9f8c0b3017e1252063c0c713094fbe2828c46885310a420e85be903b207432952919b9228248dfc1f503ee2a628a9d1bf2522454a9f6c0dd09294fae62184cb18a14e669cc823a988b310c62284d51931119e0d3846724ee00ac36153e78c4e18c42cd4cd3812a17846c44b0996122c042e78cd2a7cb07a41d453e3a70a168a9efc4a7021d4f6e255862f1c4d1bde08286f691d718e42e888ea9bab18e46ea525d8d1a111237bc6f724b91bfe15b86fea7a719046d253cf88f61832484c63712114f362a69352a7973d8c09a8e7b825e39ea932c68b08be49929e4c5c916e94f1e011810ea78b172c97753438ba21132933c3e90ac926460fb906e818f499c4c8400b818e002a90ed21d165d1ad609386b497c32f8427f897ca56f2a0415b8c34a4cf0d144bc501d856e28227eccfd91a4640728fdc2cd03ee358a8e1c2cd1ac5343e31885649853343c61451c18b92274a8d1c093021d41ae3208b9e9f9b0a8414e91389deb175477a42658b9e0992406c4f91019240626d906a8897112c9a142a9a56e0aa22cfc0331f9912d625a89008297188431485f50296167a7dac33d2491358e2e58d628edb18ec3b64f378b9e3ed2795c5d51e25323e26b8c8e8493014c1244e03825647ea3c2c4fd0f0936b616c8e029b370124933445388a610742928197081e1ae26c8cdad1b360f6c6c84dad9b5a3cac1f083dd1e6d3cae8e083e31e5536b66d691c28d5f1abc8d153c389ba1a4429b53798c4618c43149378a77f043408581ce90bb06e442e50c989fa43229dec2a7277711cc30653b7868a4eaa715c2b71c554d9e08c9366a7630a9c8b253758ba64dd29d7c22103cd4ea623993a8a7570b4c3cb53a989ba4ad29d0c4dd01f3047c07680f9095902a634a833f01524d7a3fbc7f70ca93fb607f8feca3ab1534713503b87a247523cac4d1207514362868794a3ab15042be4dad9b5a47529aac5a511a5435e66d85e719b93b7676e8f16a0bb435c82e812d1e4d486e2318494a0470204280921b04d53d8603793549ebf408c7af8f609b7f4c5c39d46e382321b8a3e3cdbf0f8d4e766df8800a72f07dc6df86f2928b13fc4a2431d809a0c72819d0b1206604b4777455d8e2608da226c1f7080d0e9e01f83a7089a0212203c63b080e105425d85730ab94e4e2ec81f90f661ccc2aed2fb0ab94e3e028804f027d4e260fb89e2871313241c441df83be0b729c3c3ed0919391e0868e46880315043218400a0df0b34837503f8c7a4c8a205c4550815408e03d8f5f2046098481f53858e76490a9c0c345181d1f9e22987e6892702fc249537f830e01140c2537d8aca153c6c4537b8bae173466a4dab808a36aa04cc04501311b8e082813b0dc621ba9bcc73b069942be31081d0a13f3c248ba83df22dd427684e909f1d8a08bc857509f846608b4761509da13e3b04118909ca6ef1e042b4537588f618129b9c615243d1f360da81050f994dae1a08184a6cf196409d86e70fe54d8e2e892eea20b019c7924f9f8056006c0874f9795f211ec56e48618a0a21827c5d1051f3e3e2c12d8f969f77121c2224e87834e49da17ac2f51d0e3eec09b8ea09d0f04c40958e86a6c31894319831aa6bf1a5419f83769b5b366c1ef8f38918706e46d688c2a6b7178424852a7856a4a9a9a7c46b269d4cc66a79330a6b30b2c47353578bce18129a9c5df0ad54a6e3268bbb0c4a2db425882cb1936134407f82e10ae64a6a9a7c1ad0a2d4d3606d8096863318c43118318a2cb0cfc1bc5105a20a459412f9110a20b098412e910488170e0c205534b80720f7c3c853498922074424a52e78bce29fa353c44b07a21a9a07ec8f725cd03ee07d80fd0b2d4d1e25384b08b2f16442cb8634a68b0fa4381534387a21c320f1c1e304ad4cfe1f38fc8a6770e4c25840ab81a202aa092c1a90249)) (q (ReplayFast.packedGroup 6 0x1f0c3d981650a8633bc6aa87a10ab6010c2588499079a072407281090db20f1c0288055098621e209ec6590fe61b9c3f4873d0fe21ac49db8119150a04f41ef920895cf2a9c57393b7156d156e1cf85450ab54fde27c8cbca7eb26340df89c2a7d706fc4b053e78cb21fac39986750a8635aa5a6c4fb1699366e3128d9aa7c70cd421e519980364662636cc6d134d4f2e46d8e5c818f0d9c0638362a77f024402553bd939e13ec65b53a7930a13ec5fc40c7836a031a987d30f09ee13ec4e54e498ef239720e2c49f0389389627d881898db13ec2808c6c9bcf397440b84d71c9131d67128de70a0231d2842d085005d4b760919274a34748dc0778b86a06b136c19480a88f2f136c5b587948e1704040e2454b89ae40d224ecc7f043714044e741c58e7a04643cb82fb038a0a8410d870b0792152c24e83cc9a0f1a243458288976724a441e80ff03d212c431785688f9f09ec3e74b6ba7c24e4425384ac8f6b17743da49a389ee268a4b9c80d16d1258e4b9896309fe2daa4b9c973176612cc07f89292346341a5d9c973098a26e44948105138525ce5d984ff12e5468e27f84fb195926e627b84ff137142262f084ab0966129425391a31b110ace319862705664f9a7aec04909652c8e087800e919f2dd459a8b23151a233c5894e6d9eba4b7473690889cfb18bc73e8780a717135c664537795be13f457d4de1a6ee13fc2808b9a9267378452484ff12654e062688beaa6ef25ac27e89709bcf38944e34a3b8a02379a513ca7b143227ac5138fcb14754d9e19481449b67036c6d94b998a0213ec5cc4ad18b9217545684fcb84823f2a98bc92917814c1659b84fd16654bc6023804903154b96085810d1a094b6634a9226a5af15a431784aaa51f4404089831d8c4618c4314862f063a03b408f81a9251d4a5633a8a7e8deb18f4583436986d21bd290dc753243531ae27d850118d50aa61548008a51f15441128318a4d706d44c74feb9e423fac09990d08f6b1ed42554d7d9afa3002104c02d0036082247cc50111f1488e9b0804ca4230dec0168254a41b27944ff42a9815a0aa28ebc3c1238d474627e8b6ca38f222c62251998126362282ad055025a3c7a8b1c28927ea0a32549ca9316e9456626c8c46a1f3134426b8c9aa1cb117c9c250d9835a0302460c8c10a7d05860778160a047176c81150c5894a1c22854c5d324c5425e1109162a10b042c0074fd38ba63f4a61bc3510181264e61b8993132d42061538b16a0af0ca48db503f868240f604a81869ebf316c5eccc55169217449778a4297ab2f6427e8bd497971a548b240a9902202a448a4b899e522e24794938117953ca65ee83451729246e82f8f29025a436227ac639123505de0bb84f49cd706fc48946e3836e132c3714e3f9ebe04c47354e2b81fe38fa61cc1b51c5530de27d8501186d264e27c899292f725ec27f8bd89333266428084ff187126664cc84fd132540c67bf843c9877174c2e88c3aa01322ec760cec1215204c4804500d83e607d45a24ec191763b0279bc2cd1e6d3f9e3018f2693f315049cb49df93be27e27f0d277170d3f763d5853e8a5f14142974b47968e134459f4fc7a77a224a77ac86f01fe1f2a6b5cd6b1aed277e0fc89de8027191c0094ec589ee4b9241fc341107d3a169b681849c8f1f6c0c24dffa62e4e126cdc62f0c664f8a6c2c283030906960d28184813b036404e400f801e4c126abc00f1b3534a600793be8153003c0544d11801e391a682c00f26ed073e00781ce99c7003c6ff4c45801e46623c0c00f0f012e2e00792f09247003c94a490b801e49aa47ac00f23ad235e00790e49193003c840408b801e022a1e2c00f0789030600780c09183003c908402f801e00ba445c00f2419216e0dc8d1e909f0adc424c1b506cd211e95e853c908717846c1483f8bc202541474839867a0df241ac5d1102d20ce8e891c709d6425a411c67518b1202602284b08fff4fac62246b38d6614c2364c677244500f601e825f038e020c9c586c88fdf088467147898ca61fbc5c54763a1f2047a260c4b91d990fce2a48788858313449b340bd81fe369205dc2cd207d016e8d2914f0af646e202cc695067e0df2007c00f11ad015e2e48e5c804344bc7a6822f22bd003e427800f017a02ec26d85191229007e7f08e85045e3f7200ec641162d004e08c82cb0981003e82b87ff274e004c02b800f003a3b9ca058d291e21007600e800f046234a4411401d80ae3442009c01f003a004c10587ff0042415a02bc01d0ffe415c02b801f00b2016c9e583f280b334a4007805900ae02c684e92d7027204bc45d822d1d35016e3b180218b560cb200ec84f1a52003c01088c900b6015c00e80b1056e3a7c6ab8f0c8163003c00e8d8511910076058800f20ae202400e801f058220cc09488c110463f9ca08876328060cb2419c05900ae4b6482542c1801e232415b81310272015c80640b1801e232405880570582216c156882fa5ae3b1480681312189208e0078059104604c4886822f2281208e02c8057204a202e11790308fff016400780b1058e415c4648057056e0cb4682892325ad17ee2f38ef48b3b177c915400f804220cc4278fc7001e1384424400f8b3a008400788431f8e21242d488328b3b16742fd4605823240622cec05b00b2167405e85f88bf7210c007c00f0ade) (q (ReplayFast.packedGroup 6 0x502423c8bc510ce2e52072ca1114164f9457a40a7806a07240728b1b014e2f02072c6590fe21ac433a8a170a86051c0f4880f15ea284427c8a12818f00d45c640a78a86172c0fb8146806b00d405386410ca61fd42bc87eb01ca0adc06340e58e6624fc43b8a08808311f479540358c82194c3fa85790fd61ccc328832b014e039402085c9056e3d6c23981fb006a0b0c8bb84db06c60d1484f8b1e842b2d6423c8b48806b194419586410ca61fac39987f50af200d4053804103f617247ad84730fe213947d18b7310ce2d2423c889316b107ee15b886f1a3e03fc093813303f60b0c78441fb842a4daa020ca090c6e19043298035014e4c1c3f886b10fd61ccc3f4839710de07a407f80a1042e07ec02084f90531010641b804114890a6652a883b26b1085e3f58733027f0e5c0f4886f01fe4a0a072c0a70ca20cac32086530fea15e43f58733027e0adc1b18367068a06fc0728b271c5a2ac2072c2b706ce06fc1b18345164e21bc07f80e4827f029c5fd86410ca600d4328832b014e1fac399839710de07a407f9283058604fc32884e30f2a4a9c8bb41fb8bf614449ab841f13c104fe32086530fd619d431b8bb31662169c2a48a2681cb0d047238d48814f00d40538b3b0c82194c3f487eb0e661fc427280e50b921cf435882cb1c5a21bc1cb80ff03d223740509283157a2b0455f811908f20bec116860c81cb190441889f710de03fc46e8a2f14660fcc94640a7806a190432987eb0e664c1c59d886f072e03fc0f480a1182500d607280a7006a085c32086530fea15e43f58733027e0adc42489ce827f24ec43b8a0281cb00d405386410ca61fac3d98cef0cea172c39980e51ad635543fa8579027e0adc4248966827f190432987ed0c6e24ac4fe840509f604fa072c6410ca61fac3998651065617bc0fd8930814f029c07286410ca61fd42bc87eb0e660a6415b933306c50a665128a0305a60d1448986b5270508563ed8ea081cb109c01a86410ca61fac05385cb05324bbc3e18745120208545ec80e5119d109e14c86410ca6194419580350fd61ecc2e592ef084e2f646768b58884f190432987eb0e661e5c8d642998c82194c3f587b319de1ccc33a8d6b1411029e01a80a7042f28e4328832b183207ee3cb8428814f00d432086530fd61ecc6aa81e90a86172c3e187330ca20cac7e5810903f607dc0538797166907ee32086530fd61ecc2a1867513ee3fac6bb81c589321df201ac0350c8219d40e281fb12c622420fdc651065607ec32086530fd61ecc2e58d5525de2cca0fdca3721aa43442d985ad07da0fac2b78ec7219e432c866934b05321a9a0e2c6410ca61fac39987b30cea085c49885c90a864c4c7dc81fa806b194419580350b66138c8db413d8a4e347a01ac035038a190432987e90e7a1fac3a287b3084e1c7c09e8d551ba24edc97044278c82194c3fa85790fd61ecc2e482b71eb64c1c1b38473037e224c6628cef25de109c5a74035838a0f3c01a93e717f500d632086530c6e210452c8a03006a4d62214cbd90b6644120e2c1c50c82194c3f587b303f61ccc7e587e90f1a3f1c60c8f05184107ee6128d25166d071632086530fd61ecc3998fcb0fe21ac43e187e9106228e44fb85c90a863554677821503f628c421481c4926327dc43b8930a1bf043408587809cd70284713810d021641343c04bfb93ea39ac500471f8c82194c3fa85790e3e2acc51290df17f545b6118916c827f190432987f50af206d41b386410ca61fcc3738119027e08cc4ff4b338c82194c3fa85790ca20cac4c4891316663b1a7dcc4ff1cb92cce4c48b3312ba27f41198848966704648078a4d21a62c942828b2696631ccc1658fb8814f150c2e58feb014e2cc45994feb946233b45174fcb9f9628e45618e2d16713f2e6aa89dd93ba1cac0fa8a869f8f190432987eb0f861fb410a9304838b150c39e86410cea18dc1658d77014e4a940e28a3295eb3f1ca02498d90ee274a451c4fb09f226a2431c47d15ad1ca623e93568e3f3f2c1a288a315e91c762f39374876f376420642c190c6107c9ab42bb87aa3c9210bcb3910ee263210ac5cb042906f60de8728842b1e3c2a181b383d2042201ac119241e1fa439e93b70fe61b9c3f886b109ca19042a48217076e17ec3fc85e728124d5c2bf82bb00a6085438f93b503661c74160813f0d7a00d43c847958f2a4e447f553058b9619d431b93e7260a10128d6c4db0efa237425280ff06ea21bc8d68b4b08062d6a4c4c1b527d5173e2e793008bdf2cd443b89888bdb2d7c43b89ac876f15242f683b70af9085e2a485ef042d04f69f388ce81cb194c3f587b30c6e33bc9f380e502794a3631b928d10794d663f587330fd20e5c020886ea51b010449449a38b9a251a4d0c9a3134135ae41e85591ad5361e9fa81b51b0e3092945c34d072612aa81dc5e720764d5a7b9c63b26293b1631d928c8cf7183c33d4dc189923b123fcc5c90ff1344634a853e8fdf15543f7454f8a9e44025dec06d1ee52e2e31d928a95cf12a468848ff8cea23fa542c5dd26f919ee33d9372903f19049ac421d81a60872385c07317151b6631d8dc0800708c400145c58cf2207a1f9c64307e5156e32c87e90e7a4bcc5738ac4839317442e48bbc8083010439e82cb254a19d43854109907e171493c40e581fe19d43f4878d0fd6) (ReplayFast.packedGroup 6 0x134c56b4beb97d604e40978ea297d73b24098901095630e8c5224a25956228947494bdfa4ca0d2a5eccd9508851cee39d923f1ec92f1e0c5809b016649da5d9cb310bce396a1cdc63307352cc65988cc897434c341444a27a3fe289a5ccc5d30ba231f25c8c6910cd92dfe27d84ff18d12de631c8da0969b435c8de4b4ba77232da59ac50f16692cfe08c9082966f179c6684b35964e46d2599cf2521aa04b482d4b31997614146534b27999a32fc2828caa963f134426b8c5e961f14146334af583c60a1a566c5b302392b1612593ec936f26dc5c74ac185d202245e58111266e1a7a044c18f032202249b682a4957f14fc29d816781ba1184248411782ce045a483cd3d045e241a55ec4eb1e892ac67ec8133025a3f12228c4512479270e4e18eb094bf0f7c1ec917e94b33a041168e82945f28bc52c83e107ba3d2a52ccf3307c6472a52ac47d08f22922522d0e31e6604b48344a3d89b2135453747e5a0ea1f947564a318a9a0c72517d1cf23de0f7c7a74a27987e11ec6284a259a463ac24c5d1cf247a262c7a7416782ce08bc73649c3a0f20f7c83449b788f62e4a4afc54d0fc21a142b247ff92be1ffa4cfc4ab209a222a4afcc4312bd265677983d31de126364c68d671dce08c4886498da282500487e496b9f9225ac9a24987930e3bda4c0c98101d5262e1ef870323dd261e8ab83d522b526069f8835a92df1cec91f938492d7162c39d496998964fbc62948739e160f44786445190e611424b1c4610a75233618882f307a20c12415d1b31e4a0f7c8cf46af8d5e20ac4668f1e92bf13542678c98873718c41cd494b82322ee2415ccaf105524ee1be8377280e0d6a498ced71a5e3b4a495d04d1cf9236646c8c6f09f626a2489cc5d09f6267a43cc879014114e6091853891b313e428089c0919f31ac4d2487f89fa377a43cd04d0bba3e1c6c48047001e4c2c04b80b501b61b0c92a484989a2328241dc97f09f62fa216bc2d70a022d3241bc8370a0213e44a54837928e13ec56a47978f2e140427c89808f2f2f7c27d897c8f2b18fc6fd84fb09f2267a213c427182213ec4c3476992ce13ec5b4471f927213ec52f46ed8fc6073c62246e78ba62e7235acb9912d613e44b745efa56210f22f6c3a916fd173e15782648a4f149c94140578cea015a2adc0a12616149e101800e885301dc039828e8367150c0d98d54884f140427c898a883f13f440b43678f42411c3b4829f1d710d96346928086c732b427d89c2868b13f44db43278ca216c217ac5cd11b10b5e4ad84f912bd0b5624d86d885a7140440c4299a5620fba10bc6750a8607ee71c83cc839319d42e7413f8b921032072cd5325bd00d601a80e5027e13445d4413f806a039432084c50ca22dac32a87eb0e6613141938b7510de03fc17a40e5806a131407284d109b2135c5d1867517222c4c48084b3172e03fc2e68ba109f22422072c03501ca134426c81c90c8219543fa85790fd61ccc09f8acd167e21bc09a83be827f00d426884d7039204fc5f586410caa1fac39987ed11ba03fc437863712022d2c8548b5a839300d426b84d909a2305c3208c0b11ba03fc32a87eb0e6621bc59a41c58b922062072c1c5006a136426880e50c82131432886550fd61fc439984e5039207ec5a38877132907ee46e886701fe21bc4fe8fa316c1072632086550fd61ccc33a85ed0b9612cc07f886f12ba38945ad41c583f600d20a8c6410caa1fac39984c5038904fe32086550fd21cf4169834505f204bc1b240e5806a13642688641027e19543f4873d0fd61ccc26280e5039205445c48365026a04bc43782f905a62c7a0a8c8dd02a203fc437887e82a323743be810d0c5e248c100935281cb00d426c84d10ca20c9c0b284c503f63d7c4808641042e05445af82d301c905461c386410caa1fac3cc8b6b042e2d7c5a5887910fa150c07287fd243e187416b82d500860e843be83cb094a2d6c37683750806484c0a89052842f190432a87ed0c6e0b2c0728c612152322a0fdc6410caa1fac39981c9898a39940e2d01b10dd04fe0e2803509ae13642688641027e19543f884e51816219c7d18c1a827f190409f8641166e30946148d14838b00d42688a32827f2f6409f82cb166904fe60c80e58caa1fac33a86370a8607143784035806a2f1c07280350c82194c3f58733131a2dd2072c6410ca61fac39980e5006a2dd41cb81e9042e21bc07f80a1027e1fd42bc87ed0ca20cac31b8adb03f6072210bc13f0c82194c3f58733006a2dd42ad8a751c5a2bfa09fc03516ea1944320865301ca1fac39987f50af20cac0fd80350c82194c3f587331dea1fb431b8a4f0ba604fa0e4ca4f027f498c53240e58c82194c3f58733006a28f40728ac51c5a2dd2072c0350c82194c3f5873301ca04fc5ba40e5947a190432987eb0e6630b45ba80c783ee0e5a053c10501ca0b9201ac0a7006a031c58d8a1f155619643fa85790fe21c5c15693ad03e608ec0998e0c818f28345878a9b0cb21fac399916716f1029e06380a7006a172432c87f50af2085c3f986e70cea397414c81c912f10a6649684fb1425085e4ab884f13e507260da8849020a3834072c2330281031e0538035161e25a408283f516f1029e01a8b1b0b92031c32c87f10d621fac3998035014e03947ad847311262e7a053c0a7018e00d450f82b71eb6)))) (q (q (ReplayFast.packedGroup 6 0x4fdc642415183ba054417c801d03ba190432987e90e7a107c2ef920b05ee16747bd8735a6a6437c941441f8c82194c3f688ad0c6e2b6c578867d083e2b5427b881685f3007401a833f03ba0b2c32086510d2a0ca41bb80a9068613140a28653115a16743f4873d1b9a0be233ecaed24c62b5a17bc00906860bdc0a29341271a04421a2c5d317c507765ac8641003a00d433e834516ea0cfc62881dd10ce2dca0eec5df0b922d0c0ee467d8c821cd45ac91d10cf91cd600e803516ea194481a832901521314373c5c916b22a6452f8b48868b177c5ba92d924162da40dd840316b107264d18950813b172437340578b92174c4d3401d803a24e44738057013a135c1a2409d8c82027402b84c511ce19543f587330e6a072432086550fd61ccc7168adb106e2bc440b47358c82376433ecb75118e224204ec057098a007449c88e727fa19543f587f1013a1ac44a1892d0e661cd40e4d3530c5e37a202bc01d1272239c32881c926a618bc3148623122224cc4a682a70cb21fac3f887330d62251c6f089610cfa015c5ce8d43279d19f633e8b9a92c32c64a048b74928f19643f886b10fd61ccc4a3896112e2172462893cf103e26924b8c9bb0ba64f3a4b0c81f138a31444e349479bb2015c5ba4933803a24e447386590fd61fc404e86b1128624cc496ca11125a3dcc50d4933803a24e447386590fd602743f886b112861ccc4998d4316aa207c49e494393f62dd438e8a048393239c00e81c90e6a24e432889470452253249cc5a71c5d072656d86370cb21fac3998961127207246a58aa712863dcc54f41c99506255c0e48b7492c3276450a892d0392286a4a3c2a70c82194c3f886b10fd61ccc56d89391a2a352c306847b103e251a4a6c3291a4124e639986371272352c57b894d1ee62b5a49cc961169e4c545ba47358c822b6c4999295102d02765008939013a29221a2c63717362ed45db83450ca919f64b88f73176d077632881dc868b17341a2401d803a177c3288d7e83bb420414481dd1aa634da04ecf7314d90076473867d15220a9c31b801d09a6208c4cc809d171e26dc860409d89a626644118acb10310076473848d141e19f4548809d054e007439a8aa3173625c45c981f308f202047c247358c8219543f587331c5a3ad454e401d967a28f458a8b43003919f64738adb0e6a283c692848d0cfa30fa39acd25141e239c2ea8734915b19044568e2c9a4b239c68a4bb58c7a19045da47358cb21cd46a54a91941e239c6988adb152230fc6928a9c912b22547164a9d9a9a134c411899910322a726a6c94d15462b5c28088190cee2bb2692c651055e07cc1949106987f123432c87eb0e66352c6a68d2508fa394461f8e5c9a9b25345518acf15ae14046d384791ca12a4624686371bb2345459e8b431c120abc54484d315212d0e23c8e8b168534c6473848d141e131432c87eb0e6634c456d8d4b0cfb353426286590fd61ccc6a58d2508fa359c33e8c3f9bc2190461f4d67898a194472e83291c3135364738afa9a9707cc7168de10ed934c62628d15952a37647314a5f88f23c4a51ec5d3169d283e4738a5f126619441948d15147a208c40c8a0e9a2b297c24689331cba349452a8e18932f4464790823322ed239e47384c5132e23743be92d701fe18bc2d393531d522b6c3bc86550fd61ccc68a8816932f194419480350d2a265c19e81451135265e4738adb0ef2265c69848e7806a239c697c5df137b33dc314935291cf26f469786590fda18dc4738e5d106e1ad441e81f31a4526f669788c705ae3972473c6770c1e185c33a88e71379350e2e485d3137534c663688191a6213345c74d3190322e5a4cbc779132e20645ca84cd1a61265e28084f9132d34c640c8bac967b2d3c2698b3c868b1fb493187eb0cea4c541a2840c98db244c2668992932f265c26689aa96ff3c1c5bf840c94770b0451d49bb96ea269c43b8b9c919f18dc783840c8f13194c3f68def13261e2463688cf1b8a244a3c4c6370a0242a43c489bb0bce26f2697c5d30baa2a2c4a3881f153d2fee629847918f12b2e2e985d517f62b2a5aecb5d09a63a225c4d31f17120ecc99a4b5d96ba13345a14d259046266472e40c1834e0302691ca5324c6299a68ac6b510de0b5a677c91507da49d2676cadf182a32042fd8c84995f16c42b44be18b9239024c1c98317c12f1e49f84fb14cd2abe2ea85d3155d27be0c2818b008e2f1a1d0c3a113dd300e31f8c0283cf079c31a4cad80ee01cc057931a83cf079c4454c2d985a3532204c4090a7d32960a98ef3045a3c321d0c2b70741098e801826298fb077481c43ff8c8e0ffa3e7c0470f9d30962e98c70958f30947f943a1855e2b1a1b3c3a106cd31ae26b938098d303fc43c4c618a8615245394c519c62371c7d143ff87fe3c125e1cc511756190c5e14c518c8a191c6524c3f9f7237bc27e8946985b135c2688ae0985342b4816812d1dd5309627b84fd148d308615889da983717542e98adc9373134464b436393720d8a52fc5d50ba627821e6c543079921ce7878a5f10e5237e2e488de98333e4c62d42bba3520aec8cf4c17a7ba211a609d221108e0d5a608cd311a85302e6d5853e812f3624022934d012e10f405a8d4a96f318445bc4511a6ae3d0c2884299853210f241dc4d110752ace2e885d515651ace0df86b297f7) (ReplayFast.packedGroup 6 0x7463f937b196a12746a888168edb4bbc52946f58d2a0cf49c180ff246e06140a1833906862f2c140922b0c563df4566467da6de4bb233dcb590cf62db426b86590fe6142c9fd84328cf700745b88b590d2a2dd44a087fd0caa0e8c3f58b490f322d94930850312e5109e4628b6487cb250440b436b9c2626e218ed28706f10c6e00e831b063a2b6497992ef13e10c7600e831b15b228245ac91bf063a2db427e867b16f2205a18eca991412007418d8ad9063a12ec3d987f10faa0dac5a484db1a2211cc79a436b89b2253a18eca0916b22a645e88b4911ba2d9407f84d120ce0c7218dc01d15b22dc453c8b0303e60c6c6628ddb07c90c6e00e8ad916062dc453c831b09b6344423982af162e1834309836b0fa90c6e63f8b0315b20c6c62a43e589ae1db21b5c7331c750c6e26c8a5e85a7255455582d315bd0b26157826a81c33aa407091bf1b8633245e28b73160e135c45640e196e22f0444a8b02815307e44f5401d83924f340e4893905fa072400e865101c20cb456d854d0cb21fac3f687330ef23974054856b0d0a1a2418d8633059212c407f82e120cd0c6e32687e1094e304c18d8c17023d0b0615b8c20815318dc72e8bf316ce02a48b38ac683bb4f7429d41c9839203840ee8cad0e6907760708df90caa1fc435887eb0f861fb456d86370ef2205c0ee8ced058242a465d435192c614fa18ece5d11da231a0e4c63703920dac6fc86550fd60c743bc881710fe0d4218ec4c501c2007432885c70ad618bc257832d06390dae0e484c501c237e432a87f10d62109c1b5877d0c5e1de49a9856b102e20dc34483e486d707242138df90cfa0dac33a8c6d102d19f66fc86550fe213943f58637214619d498a8817132626d41f989d0884f171c21391c90ef9109e2e985c906d731942668c3c839319643f581c906d6109c6ee88ce884f0384328801d0b8e2b6c2b5832d14624a0a1b5c1c90cb21fac3e187f10d6237e42e9836b0cea28ec72e436b98ea1de46f741c981c219643f886b106d6136c3be862f1bf21de49a9856b15b61a246f781c907cb42cc213436b8cb21fc4272836b190a319c64083f318810dae6fc86590fd61f0c3f886b10c6e174c1b5931507ca48044e8436b8ba62dd447c89d286a32dfc4d042fd89a245620e4c83715e21bd20b3c49b1d8903860b3893901c20724175c5df0e6a00940398fb48393059c070801d03920d4417590f902ce038400e835105d6307c4a642eb8d2a204426d88c08393059c07082eb116a092ca0381e30ad20bf487c816705d6092c0709407116a078c2b482fd129a501c153833f03920dac07f83719b0a12c21b5c3f517e50bf628c8cee85d703845e590f901c22f2c19f894d11b620740f1c62f21be12c20e4cb7528122dca070c167127200741b882eb06da0dac0e485df26a615b4070862f0c5218c431181e305f9072617582a7039220ea175c1c905d637e433e8b828f131a24346837686e31e24153816706e2131449c81c91076177c9a982bf0c5e154425780991f6920ee56d867d0faa1fac46c86548f13059c1b88939039220ec3f586550c7a4e2a1b8c1671272072400e8ddd06e225342ef87890ad90dc632c87eb10760dc41b988d726a618a444d48d78392239a41dc1c90cfa0bae2ef833d05d60a2233ec7790c6e377433e481d99ce15aa3c4c5df0f124d4a33ecadb081907260b3877d0c5e4d4c56d81c911ba03fc49c87791bf2205c16b92c1107507260b3877d0c5e4d4c34a81c90496501c28c92608393059c3be862f26a6129c34a84db11ba302c49c810f003209540e442fd8e9a005c5d042eba6a6154412b416785fa13141758c431a22059c48a42eb8cfa0bac2ef833f12590bae17e801d0ca2310c17589108cfb194433e82fd18860bf426290770d2a102440e929f0a7606ac71f481d85fa131483b8695081212cc369929f1c7d0bf6328867d0ca220744a388d705f9268e086818a91af22d446b80d9013600644b048d7a80e22d45c392770052005c01584e311ad251e17e89470bbe33dc905897180120db40a2494785fa164c93a812305891b9e5ba86e71411236631e89471bc9207640e86510cfa23624a6cadb1c91251e9e78cc88f13038418c42fd8f1215349a9894d067e194417e8d7f0d120df217ec94d003a1e241758651128e35fc3428689253e0bf24b0c4e312a312cc086892285fb0cfc326854d06f20bf41a8830312a1251e56d894685d70cfc326854d00b220445e582fd06a20c0c94f82eb0d0a25460f387e105064dfa4a6c789103b15349a9881c928f481c9e549438d1a0df240ec77915b6397416b8797106e1e5440e81f3178d0bae34a868f24160baa499c2d9275d24b614480770e691e263c48651122320442d88caf0c5e4b9425847898ca219f456d8df90ef21e22473cadb0ef2377472e48d995b623620e4cdf91b1e1de441b8817152a07249258aae91b337e43bc88d9102d224690580088deb1bd46f7467d8bbe35fa20fd1a31fc10f964e8899d136a26a423c83b307c90d1634a833f12750be62ef936719ed007600e86371b162e7c32a87ed21522ec20a8c4fd0f5900760a8801d0c8218dc32a87eb158e342494a840c85ef17241a240a98cfa13f427b8ad4803b007417b84c5006a43b405442f785ee177c4de803485ef19040a88adb0ca61fb431b8d2283bb)) (q (ReplayFast.packedGroup 6 0x2d124efca39055e2b0a4eecb4907522f724e9c203040200ba43dc3250c960cb214fc06f053e21ea4e8c68908891cae0b581bf06e30dc43958b3903e62b0a4c7c69322c90aae4c782ab036e309a4e3c9c71bd62a2a4e3d2f325de27824e2cd290961226644c89de84333dfc10c49bd9e3a3c8c2758eb6937747e48f3915f23b646347a68455000715ec00149b9969632824dbc4c91b2d26a60fa8a1c934f1a54129480b83d21712291cdff248511fe31d8522881f3e8c23f886e832f202c2078196934b389c00e480b8892107435c41539016054c4d2822d194a12e474d49a59dc612e474c415382a608cc1188d6c93433f5c7b189851c0604d474b49859ec639ec73f480b930a12e4812880b1d3d246e5f5891a816302c44c64933a70a4394499496f894e25ba4c9cf59095901761aa800907f201745c483469323285408c8a56930b32948844973941a046451949639faa3b44094901692ab192c5c8495390760d324a7c04f00aa3c6a431c47910c5253608693be83934b7c0e447298c4a1ca24a3c5f50a1e2c9c5a64943a292115c8a8429b80a60a6a4a0c5ad023924e62d2866a926f0adc15889e8926711ac29e492da6da4bb248ec3b301023eaa48cc55111ce1df214dc1cb05363d82488c4df24d1242628790d7164e460247ccf9d005e080c96f48eb8bbe080c6bf45518bbe1544100856a91cf18bc479888a8a5f19dc2974873a7c621ca46cd2b11f9210f2456c64b115911c633b850508e1235e2a488fe91a318fc31e8c94916717544598f30919f4de42b248c58c76280a1e0c64d07811e8e1c68cfd0f45230690a8282915b1a445fb489983ee07d45444895a0c62dd243fd20d13ca07d4547474d8fb21d32426cbd90919211e3259223062d20ee7cf933a906b1b4c74247f9820a254a3f0cf9f1f0d1f4e26584708f1f1a244a147298c5e18cc8b046e58dca1ca23b5c04726991cbe19a84428dcb1f4c1f946579832336a308d0d70bea47f22becccd09fa321a272c9e70992278a1e0cdbd01da1d321b8c55713b90dae97b8d5e86b7069c28c408f811e268a1a2cda316e90ce625593df09650af6399874506710a4e01d8034818b03141d341df891249b205ec35b06ed00ee05e86510aae184401d85e103be24040d241df817a184401d865111261f2c93c8d99095202545c387db1cf21e5408e8efd16660dcc67092b32809069656692d881af490c381846b24e900ee328803b017a0ca41a2403b807602f419f865101ae0dc4194940701d5038643f8b7481af362c07f87790782195c41a93d3017713dc5b4403b817a0cfc05d86511b160a4c32987eb01fe20ec05e881100761e3c0f480d72536362c14986530fd6155c70587791bce13dc5b4939312522aaa06bcd29021a042c99b929f250e1b9406b81a501c212a41949330834b0b1400340e183be18d206bc59b0b46035c685888a81af39e41f584aa807702f419f86110686362c1498653108e106c1ae803b01fe02ee0d283708077155c705803b1b160a4c32987eb0f6602ec07080d685271944635836b185a3cdc73240d78086150475487f10d6213943f5883b0bce50243fc903b26ae1f842be829301ae357c15e872f0ed5211e3f4873d0fd6211c58c8b6127562caa423c7450e664e4c19c8ab490772dd49c98d35156d1f863e1939304b63f045ba479587da224a05dcd5516ea4bcc05d45258a4a05aa308c01103d21e5430887e10ba241ac90f47e18bae362c90f46118c22186c9914795802207a42e888d10fc11da60168cea86734e0c7f683388caf195c5b640f5a7aa03d40c2467b834e211a2f8c3ed09550f0641d8b1a817b02f401a439b87820e6a0acc48709b614fa05ec0bd0b9619d40ac85cb0cea19ec9d387950c8237ec27d897882b323443b48816817b02f442685e113a6385460381591996195427f85f082b333dc0ac8149197921364268b7490ff4bcc585484d9076372497e483ba5e62aaa41bc1f915e11c7e38f84ff126d207626b8530817b02f410d81e925f102f62e880bd1622190410d81e90fc3487c2a18b748437086c00e87e118fd086e3f0801d043600743f085d3139e2dc408285e88fc302f43b6c5d10eda2d623cac6550a86207237ac10527e502f637a87e10a02261405e89d31b621ff237ac5d7165e1bd42808966817b0e8c6ee82cd13261e5405e88dc8fc3175c97787790fc11bd633c83e48cf717a47158e5c8caf4bcc57d45478ba2151a2f8c8eb0fd517ae0408f668bd3242430786171b49151e2e98b508a8b136c34a81ad0a7e121428c449d8aaa24ca24bce051ce511d6341850f0a7e121c7968009090a4b32238c5d31c890c6e0858ae682ef13ec0bb42ab86ba49aa0dec5c908e9051e2e8899081772adc05d8b04820f0b2c1668a0a82030abc81140118cf60c6c12c801d093a195c0088a53278a3212008d37b06ba0044428884d14e229fc26b847b0cb210d43f887f30d62142c9ba8433219217ac2f48195037900460fb80110a8642e2008c1f71b864c446658919123a11ec44c836b0cb2051c21a8101020e1fc430885450a8e0aac358849700224dd423885f08caf31fc65a8cc51bb64dec810449d8cf6127437a8a2d14fe150c52e863f0cae20763f58b8b0fd11f8686188168deb19ec9b1849d8cf60c6c00e8651093a300465086570fd61ccc3a286f4893b) (q (ReplayFast.packedGroup 6 0x18fc32c87ed0fd204540b5837101d20ac415b89d7060617446c0849b24c6271c48085b3065a467c2ac8ec513b504561b880e9056e0ac418182730a36278c27283890fd61fa431f82b1056e04546f68894822b275c2ac8b8b13b503a6074830304e60d14979938881d309cc161835f061a0f3c13983030ba218fc58b87f7089e19543f58d8105860cb48bd8dfd0b5a0fac2b78f0922de45c44a780370ab20e041dd877127a21afc3c881f703ea07ac42a83c9022a127c82286f126da03a4846430d858616cc186435f865a13448bb434593fa07d45464303858624dc181832d217d0c0e181893705860cb409c8f08860724dc16183030b5a0c36196917a860724dc18182c30ade0cb48bd91770b660fac1f683cf22de45c48ba804307021a9c3758770860724dc10382c304dd09ce1618207074202b4137c32d220d0956203834483af17242ea8af68353409c76f812d214106568c88f57046644da03bc07300ee22d47c5886482d30b143c7415fa3a63ecc21291ea80af015c4ad85c512f9055621d935b0f5503ce3b984aa810b112c01f842b06d501a6593803d852626e2006c00d216100e608780f3095500367778133027240cc7f1914f01da102c8a8803d001a4f8408f936d078202fc84592b10696451c8a583e709d6114c8a6400d8272453c205915102663f8c81980ed019a45240af908b060600348a38cdf00720e040878f9f008a3e3c0b48085074e10ac8a5841b1b524532006c0ed228e337c9f082e722920e0401c81650352451405f908b128645440ca80cd009e00347c7818704e602141d3834102aa452c20d9210801b05940d4914522920654066804f001a055412a8039035202fc06681d7061a1aec0348d2104de501a186c02d228a10646af841b06f6200c8a5913b01d64a82006d149070200e48a28195019a013c623870d001a136c3b893d104aa4fec20c86bf03ae0eac03481f721ed057e9b69032807b102c8a881331fc640cc06686330c4e057c7c7803308aa0b9c18682d9228a451c2c9803d2292250c2b59151032a03340b4914522a2013c1af825702ab44e47e68154807b03b46e9811f26da02dc8458169010a452c1c88d5721ee095c01e91388b27451c01983cf19be0f7c19a914d0e064db48a58f9f21160594042445582663f8c9c8903286bf451c139d145006601ac02784550e1a1dc4981931d2612020c14b8259058a44ea0afc40b02663f8c81980cd009e164c0af9390801b452489c86ef1e5e00349818cdf0771057e0d1908b00da06a48a2804500e645440ca80ed05ce0b64464810f06fe059412a91391f9a0ccc0aa8be909d6452c1c891491286337c3564155866601b40af815484ab451412a825904de09cc89d80eb1a420d7c10e8a350a0a28ca2c9d03301ee047a205d0b108163bba2b5d36d2115115677790b101660c0a205d03302664fa47f14303a06604cc3698fe285e318e43db429b84ca21ac3914189831208f46bd428f8cce461a146c207058644420e9c1f3055a1f543eb87dd0e661a642bc82e5047604cc9d641bb8eb21f5480240ef8c9219a2018c5c911fd001e00380310402095a018c62d0c521884315856a800f18a493986870016177c00387df051d001e34385df248a03bc003828d0eaa4ce422240078016177c12c8007087a00c496580a2806334fc018418d81120ba2003cd3f253a0024961806102220ba40dd92d3031e034c05180070b7a115414d82f081df177c922800b108a123c20d80b3017e0634077802b1b1247743618d3f035a1c8421e92d305e6018408882e9054a0cc40dd80a327f2074c20580d300a24e7c5e940ef8bbe4914100862924e62c8c005c00b0f960d0481e80ef24f2350493b400b80163384175c7251125080e23e878680170bac181889324f211741008203102202541a085df0f9640f40778d9d13a60e44255879524ee4db495180b3034e4b4c4269349215e4d7c31680530662002c19043039022153c1a088f90f9603bc81e42c98d2e3bf2136c5d51c5a07cc39b822b059107f626587a28017140c18183070d2a0cfc1918bcb24ea164c0fe85b304b2226c1748009273e022412b8d391e5a4b1c20d82f304da00fc005456b8ad61a1431a45b58b92174c61e415382a62632042c383084a1f9c2da80848e33118486c43ad85ce04641d686670df20d249c88f3921ce04cc7fa46f9879e0d347e4802b27c21f921d6c3cf075a0d347e4802b27c2270a1d6c349272243ac7fc81331e790d26838866720d90c7e270848707ed092600c871881a30334068901683971e0488040ad815a4b6a092c10d111502b60568e3719622a5a056ca771c6e2c02029c14504920eb409286290c42014c0568349063d014e1d682f101460a8c0298125005a044446681bb04ae115403086f905d24c940e585bd24fa022412c8f60919b18a431083f9063f493c1a385a3119a0bcc1e9811d063e0cba1d6c02d044504960168223024a092699b93650ea63fc4004412585e218a4310802b005a028c176856f0b460eb41c88347001202b412b92a3024a044403093210491280631b84151b9e205a171cd11122a4af437e41fb8a8607e431c82e303f61cc249cc649127127ae2a685a50c924a1471a49e5820a06dc9284235855e084c11a8e2c93bf0abc123c1f304ca091c8b34937926e277a4f0c6390c76) (ReplayFast.packedGroup 6 0x19c4788b61007212ac00c88e706890b8e0958c4712a612cc01c845100921c3200fc98d026a007a095c12b0ee20b8c2d48ca685c71dc434986690c92329a095c7710d2649a4623812b0cd219245b08ba705c60b2c03383458dd62b92095cc4724d204ac2a585bf0bc2177410380670f0e135477382d1068a2d7a168c1f705a11e1e5b68ba3192e220c64945bf8d2648a4255454b8bd20cfc349926906a2152c6ae80530b7e0db48ee454b9a221a4c1a88915067e0d6e1ad815482571a4c095891506a22afc966898e82571dc43c385a5091a311c19f92690742019c3ca8b6d1926317c1d184791e8e3aac095854b17451e5626a847d1e8d1e1e2468c4718c6325403384790f291dc62b78787188e1e8c17187710b5d0b8e34986690c423bf451782e309191dc63d186930bbe1dc491347a38f0e15bc19f869324d212ac312862b1eb219a42d782530f46357455f82290ac602c23d1c4ab0c560cfc34987870ade189433485af04a6311c9348b6500ce12343d18ae110c61e523d1c1f30f46084c6b78e2c8f4718ec5cb8ba3055e1bac27e8617218d1e5626a8f468f2307cc17287370e2e3fda3c3c78716ca49a4575823517591916550864515c519f633e82908f0f1e1c2d58b6524d21e42322c213059619142a081f70de61ec43dc873d0a3e15cc17d8237025235a23c3cb6524d21e1c2ef8791975a328465485410de61f047d147878d2619a431092268ee30cfc934832f07424e5235fc33f24d206143ed89a08d5304641d984cf0df241b49c88ff48d37261c4ca83e107b645522f4c6930d51152e16586be89a3210c246444989361dc2211c83b24850f9672b8b7486cf18e446242fd8d0611d429d42d183e62b8a0d9c4c505fa1c4c0f482d10cea06cc2e48a0107c90bf642482d10366172c33a84c5102e18fc25980ff0bd22d92168c4d1195106ce16881b309f2134463342d18892240417e41b38892152c16889010d3637ec32a87eb0f861ecc33f86510f0e06cc83b92f309b22d1a168c69b1bf61e1c3fe86550fd61ecc6aa80430c6e13143f482170a861f0c2688b5b18ba238c9798b8b05a2108c1b3478789a2323234dc69b09a2322a34dcdfb0caa1fac39984c50e2607a425980ff05ca13445ad454b89a2152c27d8c908a97152c4ae93111269152e262854b0d3626ac4d684f9093e244a34dc50109f6317424f8c8a8a97131431f854b043607a425980ff05ae345c32a454b893e4ef2224d30f1886112426284d1191213e458f904f0966334c07f8b6d15c22ff497982cd0a96369471988d089db4e0c5fe44498ca213dc64743ff8a0a27021c1c69b0ad613b41ff401f803e296411982311fb5063e1098b9a822b3bb44f340e7822a402a055c18f00da039c83a8ead20e6112405540e7831e01b4028812d01ce3d1c7a083831af11e0676c90f1203d1dfe8098ecb02523f423bac3a917f91dce2f0809520c11dc62658d128ec335545ba475d8c9249c2284c6390a11127e43c849f27b51d36088800705851ce619181448e5b496c3f68ce905bd1c8612287428e274f6c00e444d89fa1132386d3db0b5d1bc626e927a8ddf294c27c8a66880f1764203463d8c96494a18fc5ab063d18662d2925288ef188c88043ad93ee281419183b3075a27ca042c3d10109023e1a0808e884b135423b40f781ee10922aac555212d106631e84188ab741342ad45cd9d522f0a1ffc67707fd16fe56080588a4f450c94744f58c56366a279c5d50efd128e2a8852688b71374348853b0a7e1c1c95e8f3921ce4e8492c428b922a34442309269149a0cfc4d08daf021604346ae8e87030e05542a2828a82eb041427f8174877f172c0d942458b4a27ac93e85df2471054623d815084870cfc3df41c3800e070a0bcc2291d863bdc09a812f1d064f5474d4173a80e4cf20b8c0671df505be67c891f083a13d203fc5d1184901f620185cd02924944396938303261cdc398873909ce497c99584e9242613cc3ba81790c3212842518243048a01fc03e85bf08b61a920b6c16f0bb207e4158826b0c7605c4172816d02e63f3a0b8c5730e6610543ac8171077d05be0fc85d90c761c8c2b8822b24b61d7417282df077e185c0b784148a73121c26d815913a214e4707454f8a9e23e2375c2af03e64e6471d46bf8ba207dc96a4615a72e18549a146bb9c4e0cb451846ad9fd2199c7fd46a79e12199c78a455f83ee0adc11d92fb0e25031e1d185d703ee157c06346978e66031a145cd1125b20a2c5e545bda1d6438c1ea8ed68b27252c64c431386262aa22b5ce171e09156608289c881df169407744058ba218e420244e591ba136c24fc049007111564d6895d12fe470c4d84453804a005444282048897189431984a70e99109618093e08833190c655440ba2da3c5a1e4caa513e627640fc8a1687834a4453c8b0303e62dc2189c9a9177d0136189804c87774e447ac84b087434e44723436b88f62e7a1afd101209a078a0aac18726fe036c0aa430d86864ec2181c63f1b8226dc23983f924a909ce109800c83130d0404a8189107d030e0618bc484df3c9c118917c83d74a247934115a16e3b0a074c2c3040e09cc18180e9022a4bcc13782b1055e27da08ac273060617440748115040e0b0c1969107056e1d8454341158ec2275a074c37101d20ac41398303056e278c43f84d104e6))))) (q (q (q (ReplayFast.packedGroup 6 0x2bf201bd269272234f2009ca0924d200643498013099e290c1c580a9092e0d9c01b8107059624fc082886f0e62017c5398a6314f619dc24d83cc80bf006400984cf1486125c349838b00be298453a8c61009d017e00c8013099e290c24b869307160d9c93480a905961504027821714c9013e33b82d4802700dc00c869324d2013c19e806501fe4e447cf808309561264315889b06ea02ac02f8a1f246a004a055c9f307ca395202fc05f06ce01940278693067a020c07f801924d202ac5098a11142a19dc0db8fd2815702ac3718a70815704644ff8b6d036e3c14286813a81070cbc90b4065a4d20192027d269009e01964c989a0809f017c01b85e900321a4c934835d01fe4e441248f9f0d4602ac0678647023240a40278a4301063ab42b7806501a2275c41289e905961b8c4378de303e20332068c69306ba49a42f4801900be4e4401b82491f3e1a8c05580cf023240a407f804f1486020c75680650ade191c80c81b701a205ac5018841059621bc0f680cd819a1b72068c05f203206dc521806524d207e40f7882716da03341119038819b17a4521805f00321a4c80c83510362490c1a483b1041e225c150904b06da417a027c2490d464e4408c90291f3e02ac1c580cd009e2812066d391023209241c5822720721a8c6b88f9f015603fc06680d113ae27a443785410e6238e436c40d184921a8c08c902901a21b8c6f181f915de292c20485ea81a33e7c1c582490d4640a406883490af641fc6808e0f058a3d9c130904a81a31c241f4907b0a6e4fea067d26913e603fc01b86930032017c9c882491f3e1a8c05583c905ca1cdc25d8a171aaa286a055c0ff01de125c9ed8a43069a1c2c0558a1113b2247450c40ab82321aa43658f6680bf24fc01bc6bf01fe017c9348019067e0e8401b84cf14861a4c1c584cb054a489c2e380ab140a286453582cb15de1bbc0678e528157041c02f926900320cfc1d08037099e290c24b84cb05162db406780ab14d1033e6ac813919e902ae07f84ab0a82126436c873109d9017e00c8037099649a41458990806f0cfc00c869324d202ac01b80ef092e0e84521805f0232286450d83b30dca116c50a405f9d5a1be402f906c819b41f49c88ffe8153190c3238a18806f041c055803714960d9c527854313f60b2c00c8a4707060a2c52440838d520eb4027c0a914e500de9348b6b020e04ac19f81650bd20064934835d203200dc1a1836d2096034c02780cd2052020c756823904ee410410880cf27560af439f40cd86ba49a42f4812b06da412c12c8165250a40e47568239052a0a1406840839ece412c0f486d518fa0a1a027c12b040e0f0481440378256263c01b9407010602ac12580dd040e40a44d08239009e27c2041c2072052344483a847b02d5013e1e28bf5208205f412f8f66806f263c09590191ae6059412c803702e640a40278ead0472033414082711ece410404181c706b1013e0958d73131e05cc814803704b2406482f81931ae20d9c0b2835d1d5a013c0668239050209c47b3904100d6020c14e86df0d8a1b0436386bd0b6e10842cf83fd03820e8c2834239825635cc12141738d2609f491340379d5a00dc019902904f63d9a095c0190232041e9348a1e81a31b3c7b340ab8d26045c1978efd06ce081c19f87bf24d200641d0920302564a7c0b98647023240a482080ab13ae27a44f6810710de085c39840ab838e40642f4825b04be412c7b3836d08764da421c891b1d5a1f948039065053a034401b80aa82e7081c50d8a0b13b20f2412091028257081c7e18fdf02320f2208bc33f0d260cbc129401fa4f6094a00cca5d096604ac00c86930c9219a42d286ab0b523e7c623811700ce007a08bc12b00321a4c324866924d22d9431d85a505a207dc19e89ad174a322c43b867709f612ac2b9862b113e105200fcee71dc20f4c1ee8ee30e063b9200cd2690256006400f853527c21aac4d0401fa4d2007c5d38b61003232744418ca2803f05cc07f8019003e49a45b28117172e2e942eb813583ee1f1a08bc21324d204ac0b98249044e04d408b80e703eb07d477b812f1d3507d66ba890682e704ac09a92691342045e3ed939127c200a411381171369006624b8018803f0064349801f0b5611dc334401f803e04ac058c6ab0965007e9348019003e3d64678401f803e0cf43498daf242d007e93480190256007c577817304721e1c05881b71d820b440fa8b5e8163038c22a401fa4d208a40589391003d02c69348229016108e65728645151904d609584b3008a0ce2063cc05042627e45c0401f803e427201cc5630b5d00666238019025649a40338039018e084c07f9269026a089c0148179a7c2268209acef7026a3b0a063cb13020a25b201ccc4700ce006409592690072031c7cf834d0492089c0bc821312da2e8c26a81b71da505e634d8c46818f019c74784d51746084c1148e8280732d946238067003204ac934803912da084c165931903ee07cc4d680c7129100e6623806724d200e40bc8791154105e69348ba904720b9439b84bb1aaa05e211cd26903ee05e65d280c78de239ba01cd2690bd2311c033801904260b2c43b817926321cdc0f9871704720a9c3498379067a2baa00ccc4716c204ac4d7926905c6019c0828019095a3a3c7ac898480332d840959269174e318c0638c9d0596) (ReplayFast.packedGroup 6 0x240c47b87850eee0e3200bc0e700e201bc00b8341022e3574095827702a642f426e916902723c020a9c1170d223bf479d86910a7614f427092c682571a4408b8efd02a604ac7c8415389ba1a4429d806b00e2054c5de8341022e357413a8f8304e23e6c12c851b02ca05cc7d38175043a3e020bac07100d608cc73a41738ef61f443258af482a7045c3488efd02573cec79693c2824735040d04117891e478412b848f26da01c40378d611be21adc2338df6802f1a44038806b00de005c24793711a4e37c494e84670a79005e07381170246005c24b85e2802f048c08b84e10d22357495a853b002e05fc0d392971341005e34884e10a7640dc09581830f56005c9ee89a08257245c036806b00de3dbc5de824f076a3db47bc857b1ee20fa47bb412395de045e44684dd024621a46ae85c7022e228409585710fba1a441588151a77614fa095c06b00de13ca091c869022e048c45584cf1149048e34881171142048c32480ef0cd20b04161882d040e07cc7b54123914a22ac036806b122e2f7c1d98fab0302426208bc06d00d601bc25e81e10e9207cc11584f31061039e0738925020f137400940e7921a2494073810709ee099c0388117240a23da08bc06d0f3e14542bb8175097a22ac038856b111e1a4c4098739244d041e00984c500e2137c43e820310e9039e440869300da01bc45884bd03c21d1c3a4874b03d2496c27384e9270605d407f881b01ce028447e87a111f5039e3b782670b86489a05dc5d925e62db405d8b690cee109a00ac015278d038e374815081bb13b45b640d79822258a069d3d92809014e9eb829080470094011805281a30b949e440b192161e3a054cdd70415020e1128417064101d63b4924880cb43a44158a4280a700bc556810e806f2db44c481b712b1008620a8e530ae60b341728a2b03e62ae200fd3c106f900663fc8a9680270194349802100a649a400c833f074200dc00f801300ea1d7424680830a1e1d7480481f701ae31540548d908107143c2468b6d27f639dc74591ec80eb014c01084ab0966043419f8aad124649a434982291a1618ac913929f04e209dc33e837880cb0084259810d095618ac02985e90d2649a4077859d00ea248c114929f1a15014e255805300421a4c312862b0cd2158c913405380421a4c29a8207095618ac91386fb04fa1a4c01084ab0c560cfc913837925464bb2010c6930bfa008402980190bd249a432e80b10ac201949c8941101064372058c0b1004312cc029801924d24e440688f9f006e007c0098693201207dc06980d70042125c1a6848d0bea36444b482ed167e2e52010c01924d24e44009805301a2402406981f701fe00dc00f8ddd196a26e401084cb177601fc76740d781de1d744dc8c55099e0082069c24924d2088a068c037003249a45b693fb099641ec08c8957036e43ba063c3ff139502a611486490b1a19a202fc16b036e038a029c50f006f1a4c29d86930a7e00dc1a8801f0246124201bc6930a7614fc24b8037040e0cf423a8d8304fa0de40d686fc806f125c02986930a76140c29f801908ea0d4493485e9019a40dc009805f02a60db438a8075096603fc054890b04e2069c25584992012246c01b80e7045e3b4c2608e96806f007c009926903ea3a5411780d10666031c01b40d19d3a04bc78140a9a80e1bf202fd2690451014e02983930ef9014e81b869300be05342428792806f2dd45908b2b0f3a2c9200fc01f24d21a4c02980cd1341007e01b805301521a4c06993db24d20064066801f002614e4068900881a749a4349801900a6033401b80a9003e004c19f8aef1b5e40244d380d1954a346c8068a8880a7006400f8b6d0996014c08b849e80a749a40298a4d006e033e10383c12011014e01b8019003e2db42658053022e081c934833f0742004c8048aa502324fec83d40538032007c5b68037002649a4029939104921a8c9ed84cb2012038c55281b70c09014e00c801f16da132c01b801324d226849f080290eca4fec1118020806f006400f803716da132c42193fb0a1e396201bc5e1067a006434992691aba0334029401f80321a4c934801f019a00dc421805381a6121c055808300a61c1201bc693003e056400f869306a2007c349853b003e034406780a924d21a4c00c80cd002612cc1248519280e00da069c6930a7d034600f86930a7e033c00f84830845033e00f8aef019e413c06b40cf8d2649a400c801f019a2bbc48a8d11067e0d44055835b25b10336526853a815300643499269040e1d94077831f0bba4f8446c80ab25b202a2055c32f054a12e418240a9a82249a40bc408386620cbc25b82a480bf11ac38485a92465007e00f84b30492017c4cf804927b5017e00f84b3003249a49c8805f00261aac6d78843201207cc5528d1b15a500de1118152803f12cc9348019067e0e84349801f00be03fc0548647059600dc267882318aa046426582a5189e210c0fd8ad2806f02a4934869300320cfc1d0801f00be004c0418d1b040e315444c803681531a4c19f801f00be004c00c92690152020c1038aa5006d02a626784cb1725017e00980190d2649a424b838b096612ac07f862b1086081c02f80370152132c5dd40a99ad21cdc39884bb0e7a02a40558d550996331a055c4cb198102a616586470426046417d405f83e607dc5528aff081e)) (q (ReplayFast.packedGroup 6 0x1fac399854d134a07a4328817924fa1d9471e8eaf005e09a411085dd0c9a49f46c4808d0a9a4404258862b043249544b58df308c6125496c821682f306cc020806b0fd61ccc2a689a503d20ea4328817906ba34cc172861305820b0c19690e11ab505e603587eb0e6601042a689a503d20ea455787ed02f209a43b289ee82f318dc19f8bcd24c62f3a0a7c0410a9a01ac3f587331c66269443386a10b8e05e40a7863305b21e0c102414f8d421a342d38e3312be129c4f7810d029d05e64d281e90752015e3cb807c808315340208b750cea219c4d28e330d421a3456d81b303d201ac3f9850b0fd618dc0a78f5d008e136c5b68b6702f24c044d1805682f339a4219414f8b4e08142aa81ed0fdd01062a689a500d61fc43588041029e17740cd82c316922cec54c81e102f248220cdd04d0a9a23cc100800b000e156c7cf91c682f311cc439414f80822d945a48b591676085450484cd0ba63d6a020c54d134a07a403587f10d621c5c3f587990fd218dc0208695048239bc0e188c716ea4f240008b65111228245a48179165e2d6431f8237047606f424d8403242611e414a81cd0572053c83387990bfe381c218819b073a0e9410142418a9a26940f4806b0fd617cc5ba8a091532173c597404180d61fcc2858b6d16ba01047458e6916ce14aa11cc8e71cf101062a689a50c9a0104005855b000e4374a08404196ba2db403587eb0c6e08e446385d5081a13dc4ff8041168108e65468303151d089e03587eb0c6e103433b8178843b02ec5694217944621e41968eaf11e9083e2ea81e900fa1cb431b85d51a4605c415784f9190a091c5f3407b83d21cb43eb87230baa01f410782af0c1a09ac239807b183e08462ee8444841f29c427b8a6680fb280430786172645005e00b807c8407005c35241fb802e0f1a090c017024107d600b85b683e3005c1e541efa4fe2ff20f6c3c30bf107869ae8ac9056e27c20e4c1f71485071e2e88639187107062ef8007112106c612985ae834f0a3c8c441a19e72199c79e4189a42e12320c0c3970bd905de35d80a0811702d4045417194ce05dc65f81711896125c65b8b6902f22ec416581f71ac632f20bcc177197e05c462581791222308a0bccb6902ee32fc0b88c4b02f232ec0c08cb70a82299c9cb80ff0e4d06060bb8cbf02e2125c625417982ee32fc0b88c4b02f2125c65b417982e2312c0bb8cbf206e32cc2d481bf16d20d742ab8a67056e347c2e881f70eb20a3400288af08e64c3c4498c1e82ef2da40bb89c1020a060417285730fea05e20c0c1811dfe2bca0bbc171189605dc65b81891bf619543f5873302fe23a446e418982ee32dc0bf90f9031106060bb8cb702e2312c4828867123232ec6598c9107121fc4358818118de1c7465e418182e2312c6488905123232cc2648dfb001627049258bf882f337ec32a417182f2299c0b88cbf0cb21fac3d98181196e2da40fb8d55197906060b88cbf079e06040d085b1039106865b48171197e05e40c4c6590fd61ccc0c4418196d205c465f81790cb21fac3998181031307a41d48bf8830315340b889a5197d05c60c08a6700ce05c40c4935516d22ec416581a10bbe1bac57941a1879e06240c0817126aa1c820c4cc2302e206042d28a670c92450c9298c6f196610940df87af0af24eb457985df0d9906065338067196e062465b8a6700ce0f3c0098b6903ee060426e8cb308fa06844e0930f020a18520d0c01309ba0cfc0a28f1f1dbe1efc24685e1040d06065b48a670026019c0b886490cce0c8c5d882cb0dd62bcc19e9253192232cc371811913820e84758417194ce019c0b88cb714ce32ec1e785af030232dc46981899846157c5b4418197622da4109869703ee15720b8ca67197605c42ee85df18de32f457984790bce0abc30587d70d3a0fcc6484171830205c4009866714ce019c65d85f5197a179c793418196d2308c53382b700ce05e40c08cb30d220624239847918de1d343478193058609fc92e41938d4e3c420c4c1791846299c15b81811966019c0c4867f000a18340da87d713821a6411d81e903e62bcc9a98629280506266118a67056e18ec0c487790f5906262e48cbc830311f40df8db7000a1d7c33f8d3a82e3299c03381711762234c0c08a6718460adc65d85df197a17d416185e7232105c665d8a6702e2177c579823516d105c610982e70ace05c20c0ccbb079e32444678d2a82ff0074757892b134905e62678c9082ef174480a417587220e642d14173975609cc52d40c188c203020a9c8930d2a14f42ce8f3b1b6a002495f85e506da4f549908d9e827f1a545c3812b8cf6107a091c095246d045e07f818881cf1e0409781391d65026612480491f3e0cb41028e6f000e0dd41548db325ba0262038c59d24f901be976924480db19d409f4017802e01b432a80170c7e23da036c7eb0e8a223425e88bc80d706cc32c4017802e208407388cb120601b4038806b11ee126c0da8176802f249407380170256045c0a9806d00de048c4344153822e2ff442b806b00de21b441681bf055a07cc13193ac8257045c42c88a100da01bc43881e103e620c2091c88d1c86214208bc1170246143c038806b02563eba091c12300d6045c037850f02563e52091c1230a1e045c036806b1eea04ae47b890d0a0a240a08bc095121a2384036807100d6) (q (ReplayFast.packedGroup 6 0x7a43288031006a074c9b392d883a7002c0e98b6d25fa2eea0e9c1d70ef2134c0e98e5c83af085c26981d6840700ec00e91d5064e4b7a0a1c6130c820b7c58d41239bae083201dc03500621364091827f007630045818fb704064c5c3f5833f01fe1d140c2814306763352101cbc1103e273a091c1230076194462685b309c6080a105c695067a178477e8095207e46648f0820b2491048e142827f007600c45e086410caa1fac399828718fe35f4091428780762f043208cd50b9211e458b82a721da0162142c27f00762f044e782cb0c8204146d2427f8076280c32885b300621944194910484db192c33542458d5e00c211ccdd712460814330859c82a3054415b8ce4827b07dc09e423589aa00c210ec479006107e60fc939c83931c4c6c680a082a307dc97d40cd87ba00c2001c459000502062f38cd480db2cdc66740318062315c0668081043a1c8410e8b49019a290c0368c55172a13740098c0f1e521bfa066c0cd00da22b410e40cd8062315c10e832314862d240368691019a315460781f70392199c2e882b725f61f540a841c9843a18f403640cd843a01b4325861880db2d240188c5700da08740e48739019907260e480cd819a303a0e4cc53043a290c0e48c550102208c3499227268613fc4bd91fb1335072610e80810d9903360e48031019a2f6a0e4c081043a1b340e48a4318a6208c62a813d8ba20adc97d93430eb21f5409e860c8393020410e81e90e860722066ca43019a07a40188081043a07dc62a874318ad033652183a90e661d6462982b71b6d02ae77490ab025a40aa036c21d00da2d243498081188e02ac91389690a1e0cc2055cc53172a1b8c4ce406d981e2d245ca82cb18a6208c055899d019a01b462481d389ee05c2036cc53169202ac4ce80cd00da07260e48c5480db2e541658c5300da020410e88230e8616942a681e9189213f48808c40819b17442e98ad118aa002c62040ab8156172462c40ab8c76208c980875910b6290a036cc57006331642a480cd015615bc0408823169218ec52182ed0b9201b401884150faa08f42b98607054e0adc607833d051207a44ee40cd9692290c055856f15a618ec41182ed116502ae055821d002605c410e84f7047102ae2b78081043a074c0b884f909f613dc620899d18a6137404a834100161a443978d5d188e33cc06680aa83a7303c5a48a4315a631640e985fa810302045a44179a15205c2040c68d0d0a020462a8689113609fa040c23515a60204607821d104605e49c98c530faa4ea4904416f8a8605ba11ac5e110463104521934301c713e40b8408198b20a142ee868d0d121a1444d8a4301c608745a48b9515a63104136823503e6020462b899d0b4a0e841228c28850b290c0718c551692220c5ca40e3948609fc2ef89e118aa1a3410e85e106461a242e38823050a0a1c61e80e3189d0a1e5ee91fb16910a16083821c84ff290c62c8b4917ba277c569423989ba314a11bce8b16d9087662d8637104608e411b8c5b043a08e413f828f050e31542da805700d61fd42bc8c0d0016266c4278a4284ff208c13bc06b0a121faa11ccb4918b608e41428c54847308e462d8b4900d6290c3f5873313ba07a40f9801d00162b4a11cc99d09f605c210ec21d18aa09dc1468c5b04fe002c00e88db040208e213fc21d18aa0a3413b8999209a0a2a13bc21d18aa0a3462d806b0fd61fb43998295053a266413f887901fe09dc172429d8cfe18dc150904d053a078c0c68e2727ca2ff2150c01d27ca2f5214ed04d03c6389c0f483a917ad0a561468b6d09ee2d02146cc5b051a0a3e31b882315a208da146c21d18aa316c31b8823050e235403587eb081a16d4145d30b04710a1e31b806d0fd601aa10ecc5b104601ac3f58509050e316c10e806b0fd61f0c3d98c5318b213fc1df899c850f316c03587eb0aae18dc4118c3b183e1032142d311148509fe4a28ace84ef07cc52142758b620d7a0e0c63b1b72496c0c6419f80ae1a542ce8bcb0f9e070207ec19f097e03f2139c2c3220d07f603587eb0e662a4c1d48ab283031fac39987ed0c6e07f4854818084d701ac3f58637081a09ac4638837196909ae31b8269881a01f44634267a7920ea417b404f8f1a1cf4165804f02320bec2ba84c284c72954521424d8ab22db2123c6772525090e16b883d0d69090631b8237a73601aa10cc16b0399085e9e4883d17c1080e328905683fb0e5c1d48b7a818f031c4da41ef8e6619e41d483b6839b1dd45b641bd836e05240fe41bb83ca1c020bcd393037605e20cdc4f91401063633b871082f307e420341538baa07cc2e2414f894a0932045d3650ec5015e0038e6e808301042a6806b0fd61ccc4d281e90116053c17280ff10f201ac3f5873303d20ea45578056829f010403587eb0e6615344d281e90752022c0a7904d240e22dc454881503660bd20a7c54d134a080404581e9008201ac3f5873311ce06f4339800700d61fac39983a90f2e0bdc500408b8ca2053c0bc8341001615344d28201008201ac3f5873303d20ea432687f10d620bdc0cd88e7037a022c10088e7022205142518e79065a2f2c0c6815325a61a7a0dec54d0c9a38f431a408b80d61fc43588651054e1f3c30681ef027e0cb49a893a306ae022c69690db1d21066e45388a908a611e4708417982f241340a7804100d6) (ReplayFast.packedGroup 6 0x11cc488804700f212cc0b880ff040e143c04680ad164e3ba489781392155023603587eb0e6608646e084d701760fd45f84079801e0fb426280471222014c243847300f22c241e081fc80f305c433b8d8100f213dc72e808382e213dc33b8b270db501e62878207043205ac2b987f500d62c9c8994047801e01ec03c80471eba0fb4542407ba7b60fb496f4079801e12240318481209a30dc2ee8e331222014c24383cf040a1d9493e81d5039647740a683ed113a12ac19c86d70a1e4db45c385f9086e01e459390d713763d5409c90f480f3143c0f485dd00d606cc3f587f113761ccc35893fb16620ea4288807b156d018e719800f0a4e0fb4255844b27b5014e007848700a6018c26284df07da0cb40a282c9065a149c10f81710cee143c03c91ba80c71dcc844406182e226e49fd80c716624e740fb84fb0ba222fc51640538bc2491419e8061095618ac90b8063012a2544029837311822e1a031d08900c3003c2628061067a1784488848708e6018c04a808f01062c9c4dc85d1086a0a9c0694083812a0cf42f0850f011e0cc490b80d306e62e1c9b68d4680c7003c26280611222121c041821f0ef201e40b0806280f302345934063801e121c488806107da0cf42f092450912120461b87e123ba485c031841b079e05c410f850f01221d5414883f906e601e47d290951e46467425080c48123020c124800f07da17849228093164603b46a24083801e121c4888061098a0f9c1f685e1248a018c23984b102e2087c28787790932129c0418b2700f20fe422180931646155430840838a1e01ac3f9850b0106023640789b8810744cc8008f530a5604a45b68c032589018e0f486ab0a1e018c7a99001026643ca030c00f0bc249142448481186e219c2a8855b11ce12ac1f68d1d0a9e440468780ed0c461f64190400f80c217844499245088a024c0078299041a137c26d83f10fc2085c2d685510ab62c8c076808d0386025c04893530c46020a048c5ad0ab603b407f81e90121029693789d481472d8c4d989e517dd02460b885f50121025e2fa850f20ba2ecc6a3408d80c2003c2f084450532137c10683f10b5a001c26d8cfb02ed003e71980610bc211140498163248a224c3f08217001d01e633b84ef0f36497c3f6806b05e227345b78cc313ca2ffa031c1710cee2c9c4dc85d10285003e19c84df249e1b0c1f880bf088e11a40e98063096237cc007406387f20b9c2548249021e095c06f8079065a0cf48b1889d06da217c03183471a7203f41524079828a36f42c28c4480c3018406780a5120201e471985dd24aa1b0c05f81d3011a1f6404b84b10c561ca436b83690659025e0f4817101fe0246484863700d61fac3f6873301a2063406e408d8bba413471380a103c6025a03cc061019e24040468079249e0fc42d6820702464a7c4a6849d2109023603080cf120210f421f8685011a028c039820702460244445929f0939048e70581710cee087c13580ad04aa335a051c64d00e6382c48084b11b5a048c0228201043e4934135814a811b018406785ad07e2053405f81d30b5a081c0f6406180c2177441440619f0e0594252801b019e02941e7808d087a0fe4927839907e216b42b7864d02ea093c0e782ff060e18d49b4932100c20bcc0518063053e0d1a0e7c64d028a0c2c07492d101d6077c162408d84123e1c0b284a5003600ac01680cf12021a1421c81cf0b5a0fc41ca808d0a1e084488d91bb21aa14948d94211861207b2046c5ad0d0a1cec07492d1011a05a418081ed878230a20e7c01b0056009c1cd86ec82cb129400d802b004e033c0528445042210fc342924f07320fc42d6864d0b460c2c37682ff0f1203a2067ccf1094a125c26f83f707de16a40a680bf03a6033a052c0a519e2137c325862b0c663dfc21e86890eba17d2052c901014a059425886250c5618bc3198f7f2062495421f85c70b5a081c0398589253e4d940f381d30122087c113814a82cb02942fa858707de240405285f51c6636041038e0b0b0e16040b8841b079e073c21f87530a1e11a416286c306fe1f840b281ed00d62c9c056911d1dd23e2440283a683db1fac3f68733031a08620e7c4c500e6382c2fa80ff02e24a7c103849d26ca1d4c0e98e0f06360fe40a5806b0fd61ccc3cc8219240a13dc47680ba8297143c1038b27015a02aa052c1ed07ee0fc4254924f08da029421f814b00e601142c785f7039e36b48eb41ed9f0e0fc40f6932e843f1c7c4df8e0126220d8a05dca8d01762d7a10bc63310122322106c3e70bdd080e5938e228403253469491c680df01cc03741d38da64d1c08f409d806220ac15d805788be108a00ac05703a6080c00a8adb03d21de40d98d8b048637ba00ac6510652051401a805703a6080c01d803111d6080417c848d013a16c43578015041a18cc27184ae841b162c4b79240802b080400a838511ce490204ec48d00623c948d983e30139015e0e982030076194401a8879093e0924351805709c5075e397845f1c95050e0b880c727f613ec500409d840607a411b86590fd61ccc41e8143175e378404e881683a7074c01d8651006200d40eb82f90366123419484e3043d075e0e9803103ae136437341d783a600c4101803503d2194410680ff0966075c271420d89b238320ebc33f25e248dc04d87ab25b9074e01d85dd0406)))) (q (q (ReplayFast.packedGroup 6 0x1243b285b10395001e030803b000e014a03ec06b0fd617cc3f886b100fa10b43064083803a07a40414061807600740f481710ef2018404480350022228c04785d30122206458d40918ba62802047cb9f038a3212044c03b02e200740f4806b0fd61f0c020808301122dd477c8b72811305c42e987790335020e03587eb0e662d641d48be680c305c431b8adb00c201ac04487ed24c62b7a030c0830076007401a8061067e4bc468889150f56468c7438186811300ec00e8adb044e083c833408395b605c4451822702e2228c01d801d15b61de40f4806305a618dc40b864112f204045cf406189b60052029c003002a39bc03d404f8e3612c201dc06100762dc403089cf19421bd4600403b8106018466a80530022022401d8bc11c621fac3cc800300c2013c63f408980c20044662817109ee33542e4822680a7018466a80531801013e0278ca081071944074808300d61fac399806116e21f2c07f82e503d20baca02408380d61fb4030863702f231fa03cc6510106086a031c063141201ac3f5873300f228b2011c6510006008a041c5dd0006039203dc0030bba1944018804111b216c419682ba80f30ea40f481c90039018e53c806180d61fb403185d70c6e0182031c0630ed901d607f8f7c80df271431a406380c61de413b406380ea01ac3f5873300f20ea40fb874500de00640b887e909f601ec031806b0fd601d43a2873300de00644da407b82e213ec2a1893c80f301d403d81f700de01ac3f580790ef2020c51485cb0481020e0b884fb125d01ee97c807480f30d0404a818b012a0d042f080ff0b4207a4924802d1b1101d603587eb0f661d840f487c316ea172c0378543021218dc2e58967048e05c2037c06b0fd61ecc07092911aa901a6315872880c718fc0b34061a4c605c202cd2ff12cd014e5b88b0313be29e200fce27014212ac3338a3080230044737800b003e04fc0cf82e90112014c13d80590222018434f40539a5e004200fc01110222462008c0531796007c2a28010803f0044029801f1796016440892750916121461b832880c30ad4969927480a7004400f820b00a61884314894100c2018c93a8cef07ce4b4c2cc40639e7625c2030c4751229014e15f8811067e33dc140818700a63444060891480a7136c008401f89c2004a008c107067e014c030803104161a5419480631796007c07a8acd0df616cc0088d3719ae2ac4528406380a60a040d2406180b205141408cf680a70cfc10586950256061a027c17113722032023d19d232e13ac847403d88da148a012cd9107de00c2011c015008209d200cc3a9270607a408b400f84ea000e00784df0026000c192800f09be000c1dd9330801f000c0b8800f004a006431b80231c66011c2e684c50ca61fac3f6873310f203fc06e8303031a4f244948d3516f9008e00180250045006600c803d008f177400784ab09660ce43178cfe807b00647198cdb000617340b8800f004a00f4262804713922ee464c88770936013c3984047898a00640b8800f004a00f44df80030146141402383f924aa11cc1f6807b0a56044c0f48df50f4d011e2b58861036e25da00cc171001e009401e8d810fc226fc00188df003217846c48b2700de024c2628338807b2db44b28b2d037a2d8a00cc8df00c200f41268019020a07044bb403d91be19dc23f8ecf0625009e5bb82cd18110096012868902b1009646e8fbb008a136c19c800f9202000c1dd800f06523522007c0270a1e003c01280ff00060eec0b88e330bba078c71385cd0c9e0ca40ea81d9028a18d4254829908e6499c01e8b2719b62cd482c91a7097205ca01ec6550fd61fcc399850b01ba353c27b881c804f000c011c0690a1e000c1dd8062801f00f4011924512a211141f68a85021a1314085802f01fe000c007834100e9008e086868d008e009c01140478bc2177407f800312a21314007403d81fe000c039809512a2131401e85dd001f011c007403d821a042c039802f12a21314092800305ba03fc01e807906aa078c2a9925706de011c4a3403d812a060c28784c502fa01cc07f80030776014c341803d0c6a06740f18553087a360470585f5008e11cc59390d70106164c841403d812a000c3278e3300060eec194803c80a71a3c28781af00a60cac01a820280f301cc0858095024a060c00182dd06aa01e4046c329127501e600183bb0d061b8431a864f1c6600f6287814b007a351a037c677081a1e9c0528ccc80c70ca46a3406196de2efc6618c9f0dc62732029c3290179011e14986590fd61ccc6c98b70801f30245bb8cd7161a3cdc66e400380c6014c0078047091201bc07487e10e4e137c70780030eba1a246c4400380f201bc0078063008e014c074872701fe1f84103848709020f3c0a68003060e143c03083c10155000e10382c30a1e17d403083c1000501e60078063008e014c074806f0e4e122470784df0fc21b446c44063808e018a037c04700de018e24b832d00c501be029800f090e011c074872719e2137c287810d01fe081c0b8847300f20f04804936d00de222c046808f1dd204e4897408f840e03a40b882c313724fec31c939d05ca1744598873724b616a411087ef0d62063469b85e5022a1822046d0ab210e13ac852407980a6003c02380e909be3662001cee9221e43fc89180032269011e029800f090e) (q (ReplayFast.packedGroup 6 0x115c0db84bf023e3da201fc55704be09748909127222600fc02a8381280e092c0de8767255a07ec06f8085226212d428c9134810b000c26d93870a2e047c8969135205e12fc042407780c6000c07a8079021a010406885f501ba152472f80bb022201dc96b8569226e136c31781e3096204ac04f88ff01a6097c7d941118082000c93e81112322092c3e7837b02be0292088d1d3000606541bd91eb0156057c20e92e323e902ae0018111055e02aa0cac003016a02fc128916b07e24b8c671815f1f66097405540bb81ba17d48e98003082247ac05d927d029a117c8fa841d011902ee06e85f500ee072c1258195012d018e03c85b1040617d406e913700c64de42b44063821a16c404b91e302e602ec0f98062840704342d8927d069a025c1048173040602ea104c0671e79080e93e834d00f216c404c80970406049c0f48035055e0b9439b871700ce08ea101c5b10213123407e810923b102661af87b50132138a03cc10d000e150401180970de604b43dc8573004e0b7a030c0610b8a01e20f3c4db05f9054e01a809702a602220c5c30d066d05a697a81d882c701044ef802282c3070428791da81b723bc9ab40d988f602c60b18170815f059c209404b8026199c08385a90096080c9c38843158a1a4c3c7837d067e02bc06d8443016a1f8436140afa7e2074c4268e0f1a91012e05785a90406004c33386930c9209142c1833502c20cf41bb804b0952437406c924102d23e7c9938705016105a619e92a3030d012e32485a90406004c3498667015e09142c18161067a012c06c818a80971a4c00986670c9216a410180af048a16342c18161067a20e425884230f7e036431980b904fa09c402581e682c309140b4922702c2108c05f87631a91058612283351f3e1c140b080b1840a05c2057c5a90b4a080c00986670d2602bc05980b5048a0cd4211833f244e02c406c843f0bc508160c28047808e06044de4203828a18ac100c667095507f619a81d7087907e60c289bd033e469c84884eb2341075e0eb848c838b071479241ef8c62189c2cd846d09e107b6068800703da187c020854300461bcc04b41ed825610120efd09b23e213ac8f241db9e7e13ac7a440a5815601ac05289df00f9076629d83510a31034e069891e839311ec0404185839246aa017c4db1eba07540174135826a177c0c2833d03b210a448c41d9830a004427241d18856032c3c586b8830b16c409a85df01ba17d47308cf6826b04d42d6818503a203742fa8e60826b001c0728097021a049c09a8022830b043400381270309072e0a6802b003634120c2c02303f200d206cc14506fa1a3c06c828102d1049e09386950a7a073408380ff096218ac0e59237067e489c21d8185257a0a0a0e7cf53157a3afa093c1270356074a093c69501fe073c29981cd0962189431586331266035c093877f030206cc76641278266049c75281b31d4d073e29f853b1d7a26820e6c0ff11b9072e011810500d907268d884eb212504b600381f70045039e073878120fe04b47a841c5833e46ca0e0c0810a0a020a051c4f709f2028a0dec3cf075506de1e783b880630ebc01841b387a200c20d7c3d7006106961ea8030833f0f64018419b87b600c20c0c3df006105fe1f0803080cf019c018417d873e00c20bdc47d006105e61e9803082ef0f8c0184175899e00c20b9c3b30061059e263803082ab1a340aa404d809a08a20b2c4ff02f5058e27b852e82b3262c018414b8c5a0aca0a1c63b004104fe27e80a08133000c01885dd0ada044c04c82ba825705c427d806c825347ec0204123874600c2063d0cd0cce439a049c5bd006101ee03d8041000e024c0634117945e00c208ac1db0151024e8fd80928223000c035410f8e661d1400c4007800e335a013c007004d0086003802080ef001c03b410d800e336a056c0070159042600386568203001c2be40fd800e289a07ac007183503960038b9881c3001c95b40dd800e435a069c0071f2d03460038ed4819f001c71440c7800e221a062c007124d030600389208177001c5b140ab800e2b72052c00716ad028e0038c768143001c5374097800e2a02049c007109502460038af8811f001c61a408d800e321a044c0071811020e0038caa8103001c666407d800e2f9203dc007117101e60038a2a80db001c4ea406b800e2942031c00715d101860038a0680a7001c6414041800e337201dc007179100d60038b0c8047001c5bb401d810201b200ac2b71719003e15b8a9a800f00ec00a804102e200ec00e817f03d2001c328800f00d61fac39981cd0fda18dc133818c803b1de4003930f00d61fac399803b00f206cc72e81e900a631a4068401580760054001801d004607a40038063036619640c08034804700ec00a86a10d1a1a244338651011a008a01ad0bb0fe21ac45b68b75006a2d4c628836b26ad00d67df93748047001c01a803b0046018403e807b003a07a403587eb0c6e07bc4c1826880fb01ac3f587330fda18dc0058171003a07a40c681cc80c301842e48c3280c3001c2e48ccb00d61fd42bc80631a3e00ec011806103724702030c5d30b92002c6424053803a07a41334023800e00d401d81e100f6386c03587eb0c6e00740f48269003a07a470d937716ce01f4041400780760184011800700c200ec3288079000621e482680150082) (ReplayFast.packedGroup 6 0x254c025404f82e6477a025c0c721d5010e00386910a7500f6033875b1a3d00e688b9115034a3b7a00fd2ed08761232009c00702e2010c02580130cce00f426f81070a1e007c122833506960d3405f802b02b6081200fc0070026010c333801f009600e4027844b0961013e00380130086199c26f8145020e007c025869300ad00e600380130086199c26f8145009e012c00f81070d2600e402bc5af091a0d94129404f800e004c26f810709a100e600380430096004c26f80390cce00f4083876b158a03ac943884c803f001c00984df0086012c01e8f9f069a199c0838693048a007c2d7848d03862b144c0401f800e004c021866709be012c01e8f9f069a091400380130952010c025803d09be041c34985af091a007c0e1804e8087001c00984df007a010c32f809c8087001c083801309be00f44698059067a018402b848d0086440496f81130c5e013e024804e8087024c103805f008501ce726848c80c301cc03780bf066a11ac0b892a900d5010e0218eea80b3001c083801309be234c08e869300b20184994837903122b12030c007002600f402c80bf11a60eec26f806109621ef4037833508d6018e035817080c3001c0098107007a02fc26f817109520574287806b066a018c06b4059800e004c46984df00e6001c46980070026137c0838693092a4fb418e403d800e004c26f810700b2234c030865f007a02fc9f88073823a148c037c06300db01bc8e5406380c63ccc0d98f3c807b001c00984df067e018402c88d3074213140368a45007a01bc0d98181034101be8ec81a51e9500f6003801309be016446980610cbe20440368335023a00f46df8705069a05c4035814b050601ba036c059023a001c34992270026137c083848d067e10ec9d98b8680d7073c419818103bd018e0c0819f23890186003805911a60cfc34980bd000e016400984df00c232e405f834b04890186003805900261a4c19f88d309be041c9f880bc80b3001c19f801309be041c34986670096051402c81b109190166003801309be0cfc3498667028a012c122834b06fa092c2ce85ae80a7001c8218938808b07148d44043a24a069488f4041a35243a439281c4807f3c240bf916e8077000c0338ed2806b3d940124027800e125c2464023829a0092010c6d30dad005e00384dd020e1a4400b92b50a76140c079802102e207640d584b3067212ac07f82490092011424c862511ce1d5433683f91a1a4b2c804882f01ce008c4b3867709f613bc3cf8515004e052474a8278804f27d459481c71639008e31d805909f618043644021800e13740084017800e1a4426e84ab243200460038691256a4af40ec400780460044044800700da023c07087cc800f005c003800b011a031404480e3000e005c2e9802310161cd200bc03b02e2005c044812b09f2001c01a8023011a39ac0f483a90e6e08ac15882650081005e0a98022800f05c40108017007e0204013802301a2001c04685d709f20734729403f81a2001c00b808d010618e401f84cb1fa500fe0df803a8043008c00b8007011a02240918020802f07b4011801701120044003810f0faa224c23985d101c2183201dc011011d00860a38096803705ec057401781d200460b8803b00360044095804100461a5409380c100da025c04491fb002e001c0e1808c803700d4010801b007e0104011804303d24754056404380761a5409382e50e624cac04482cd03160a6a01fc03f00fa058c0354021807604ac33b8127004618ec0678020807f13e42ed86770076049c0a180228077020c0218171038200fc040803b09ee05ec2244043800605c402980410146070406880230c761fec046925f0806381c041403f808600fc2ef80230bba01040a980a500c213f45b68bfd13be024201fc0430036018c00185e100f6081c94f803f093a258409540638202025c011800701a24d0a030c13f00d5010e0318043025a025a021c06300860394039806b014213f4030407380c6001c0398b6d02522ff2039c02300c6010c072807302021712039c0630086039400380d1089a01f2031c01b0d4235fc0f4804300361a8407e848d09c61ffc7a3817100ce028c02980608087000c0fe804280ab3c848cd81a52349010e00184e30ffe00940b893f1245e07040b091cd034a3d3201fc041000e02b46d1401b80c6006c03c8135007e000c3ab80dd008601540318079003604d401f80031e5a053a02ac079003604d401f85df00aa48e41f5904e80ab006c03c8135007e03742fa805480c717d403c801b026a00fc00180dd02e2070428791f30392023201fc5df0b62233c04c8108803703742fa807700c601e401f80730036000c34a84db11ba01147ee401b8006010c001801b029e026c05a83bc80e701cc031800307d20fac04f8043005a006c491403f80ee018c0018085007e0fa41f5809f209e010a04fc77d218a1e4a042c06300f2158c04281e725b21392042d27d00c60156001804382e201041ba81c10a1e47a4201808c807f00d408680790082152403b8063000603d420c803f0b821f143e1869d0faa15fc021860700820434031800301ea09840558dcb224210bc46b40438082000c07a85c10f9215c47c689751f4208b404b403f8aae08f411f803f1f1a3ea47d6804304b601541c081bd1f421d9ca03824b255a07ec06f85191f62))) (q (ReplayFast.packedGroup 6 0xa43448087015e08a2014c0052372387c01480870c4a02bc02685292326007488c81f700b1017e0478173017100a634580290fb2017a07ed1b9236e040c05780870d121a2c07e834b029a03c4047876900be00a2081d1b9236e08a407880fd81ea117c82840f1869605340478769227a4b9a076c45f06c201ca066c1af033e3c8205cc5e7195102ce0598f1b02fe4652059c17903363c62054c0a91e4206048cd40a9819a05dc78c407b80ae05dc7844059a43a0162038c07100f604240d2810280f705e40bf8f0c80e33c2c8bf819b230501b6282803080030004076811300da015c07e80c1004a16342c384ab09ea02fc03e80f901421b5a036c17100ae000403e807b062203f4089808d095201b405c811b01da36b431880f1023a38d40f7842300e201b419a850f00d649dc059809b023d01c603880a8823f015c188807d00da047469b800481730cd43f193850c6a1c1405c80bf02e234a43de806a823b0bfc2cb41138002044c02b8001011a0474383834d06c200ac1a58171017e49dc035411d80ae0234036411b809e0342089d28b004904462ee85ae81db000402b80bd00463d2c8f7817f23950006000807b000603b475581111da103b61888057272203b418086d326da4f7407e80bf1d7605c40ed819d06f50446055812f1e8d0056827814c8027004c00a404180260102007c013001d001e1368006821f004c395410d80260aaa084c193000d041e0098740820b004c9d24103834e001a01bc013006d040600981e081fb004c43d40f580264d42079c01312e503be00993a281d722b4003405d80260172074c955000d0396423800681c7004c39240e18026361a06fc013157503760098a3681b7004c1b840d980264aaa06bd253000d034e00992ae81a34ad400340cf99e6001a064c38b000d031e3388006818b48c400340c18cd2001a05ec663000d02ee34880068163196c00340af8c96001a056c649000d02ae26f8006814f004c60a40a580262832051c013179902860098356813f004c1aa409b80260b1a04cc01306a5025e2d28006812716a4003409180260b0a047c5ab000d02363338006811319bc00340878cda001a041c013185d02060098c3080c3004c61540358cc2001a011c665000d0006000800709be0fda000c0070102015c33385a9010601840008307006a004c9a88225005a008a01ad18b02624122000c0070026015c2d4865d0cce44fc9a88087000218cc01a4087800e080402b4083810201ec002822f000e16ac04180130586081c8854083800e015c2d586630cce000404186fb0d5648ac13e892d105d02169158ad8810744a409c90a68103020411880048103001c03d84df092e020c975808081070014119912b21f6001c2d4800700ae137c1148307201102068ae8139216901f6009832480f7001c39380071ffa1ab47f7817f1d1901e624b800680c3004c030407780263072030c32500ad017e00981ba80af433c02b8f1f026641547f480ed048a4f7419a936d030a05c202bc0071e3e433c09c84df235d00ce0258031091a143c009817b000a394472791ed02e2141427b8c1d0066319a01dc0671e49006e00384c50126199c0638931034a432a00cc01303c209ca002c171002629740028a710a0a13dc00c8a4109960784296401980264a5453f8a5d1482282431d800514e2172400c893f09fe06e401d801b0006294a00cc171145a29fc2e4929514ba282431d800514e213dc282818d09361054912925b0aee0064529403b83720362014c013040e0f040f082c3221900163bc8007007640dc53e805714f2001452985d714fe18e402f80288077015c53c80050075015e0038497000e00145298691009e03bc53e821d14ba190c0b9805680bf0014377405794fe4b9c2a480da809f13740034005800e13740038691000a03bc53e800300ae17d49738a7d14ba23640ba804e800b28240028a7880af004c52085e10bba27c41e08a7f14f23ef45164029a5ce05ba002c003000e214c02b869109ba017c4a880050052077202fc853127e005c0098a410aae081c4f8929103c20b0c6dd816c800b004c003805709ba29740ba832f0d2229042ab85d11dfa28b4103929111763b9c83781810009015e01885d102f6004c52081bf14ba00f631d80b08077294c09186ef1baa29fa002c0130ba20014153940503c100c60098c2b16da00c46628a7100ce157a018c0070062243c0f1803b0e6a002c25192bb0aa2009c5fd8125062208e201dc013000e012c01d8a710586019c0c9403b802630ac15b8a708063004c4e58031185500ce2e988e48063004c01d92af00960414018803d14e100c6025817b09fe041429886b310ba1eec3d387a90f4a0a5c0cc85bb0e661a040b2887702060b9417082cf2706029c9c7814102760324019834f04c2186c30e87510e9e4ffc97485b903e24ae498e8121023607fc0be8031071e055c1fd8086809705d411a8c9a8077001c02c81b516ca00ec5b9805702ea05cc0254057800e0164001849716b22dc42808a09118e071a01dc00716ca016401d84df0006125c81b8b590a8e2dc45b6847b0c72132c461403b80762d642e9803b042a01640da901d000900ee5b2817500b206d402b800709ba00ec504405796ca015c02cc0131675015e5b684ff0372059c0bd85310f5e15e468f8a088097) (q (ReplayFast.packedGroup 6 0x234037400b800e009404683f0800f003c0758013015600340078145015e002c003862f0ec602fc9f8803e801700a4003c00b000e003c0a280af000a019c76380e1006e07dc08a8ede8017002c04b854d001a05140168038801b003c006801501420c5a00ac0070016005404b80930b1a004c6a486ab0352006c070803703ee037200ac00700320272006c00b0026003400a80ab005b02fc00393f10846011200ac0930b1a4fc4122400d801602fc003800f1b7a003404b8074801b02fc00984f10156108a003c00d001e05140058015003200d401d93f1005a00e42c280070d1620d201dc00f015e015c01d80bf034606ac0b8803f0632168c19a8046807f003c0a280af061e4e14122403b828a00b401c85850b22011201cc00f015e1d8a016c00f015e00b201ac019001a002c0079361062e3524599800f028a02bc0098035012e16349678245003600e42468efd021d005600980150156486a00ac00f001a02bc00a8319062e051404540158016004c2c48014805b0c643b140158b2a02ac022400d802602ac00a800d008a4d3c082803a801b002c00680290b1a0912006c4b1001609142c6800d005301a4007400d8026025c12285830b1a00d402b800f028a02bc967831500523bf4131800d1a4100a60bd803e802b4fc4050400b802602ac0058557002a16bc022834b069a03d4016822500c90056007814527e2074c05080e48017004c0208015005200640bd8057028a4cfc24693f103a648bc02480d3209a003c05781e31cd6002c3ec927d089645843c188c88093433486984bf201d00a600980ab006100560208c9b00ee06fc00980ab002a177446c80288083004c0558083006206fc00280671d8d00ee19a8062801f003c99e8013003200ec02793f08077003c9f0802b267a02fc00c9243149a1f6c36181f902e100a600d8012802b0054018400f802602ac014800f00610036048834104b2051402b8067009200ec7508ec700a2064406a82451e3216342c3800d20ba113c15181f50d82032c3878e70807f081c0b581a8802b123401f400f8032003c00a82b702f6015c07180671e110056014801902f6015c9f880e3009a003c00a8013028a06fc85f82b1166600d477e809905823b744ec40198156004a007c0150052004c00c80ab014a05ec02b80e3091a019c02481451e123bf4157800e8033004c0558077003204640338ea08033004c00a80ab003202b4014804d01e601546b28d49166612a401a81151dfa0102024c013006a00ea020c0db0351006600980ab005201042468057003208a40064041800a005411481450026012477e80950016178401a932d00821da42204049801a027c00984c50122102c8748d2101be044493e923b055e04248b881a522dd006610e804d02f6063c63940158032004c01480ab00ba005405a82290696352402f82450036038c06e8d2121d201242b080b125a1005600c80291a92004c0558f9f00b20d34122801b01c61254231801501b9006600980290156016c0298d491f3e1aac02f8d0301ea348406e801b00323b1a03acd4900bf004c0558f9f0d56490c122801b01c6348406e405b9a920166124822280ab153404b91008053013c00940198e06060402b401581660432009c02900aa004c02c80d901ea006404480c7015e08a402d801522a5016e66484cb194d0066014801300aa03d40778059000a023c02d851700322dcc0408cd11992174409e81510a42388200cc05500b600a400982a7000a017c00c8b6d000602a423d8b5880bf016c02a808f198a000c054847b18fd00660fb85d110021ee43d985790a3e1f5411d860d003204e468f405b80aa023c02c8005017603a404382290c4a003402f821316362f040fb8075273900a602a91b7011e0164002802901d2016c02fccd1178a33644418b7280b7004c02a8059005203a411480d9237203d4078805a80ab017c009403f82f6015a009c013015a0314049808701760152009c0050026020403d82b7007e45da03dc07b00262dcc0408005011e334415b85d11bfa054409e847301a2332203dc089015e026c0024013802601ec11487d9015e03a40448101220e0f0404780548033018423d8003014d004e2fa8005230a3484874800d042609bc05980131e1200fc04783e90ed2015c8b7844f029a006412c846b08ca45e48b98521032e074427581371f3242349b48fe48027001400980af01d2021c344860300ae0fa407640b3801a030c13740a9800a015c071848d00b21d5c054801900f6003405983e904de02e4061c1eb0af6346205ccc8116e6334404085d302a102ce071848d00b20014054801900f643a2054c059011e0224057809b845243a200cc2070782006203dc1e504521f640578d07010d016604980c480ab015402c80291f9202ca02ac0ad010e1a24062802900aa161c0eb805700f605dc7f34055816600a2026c263091a015a014c029015a031404380930d12013404d8a3f00ae075c02a409b80520314049805e809b00a406280930b0e469496980cd00ad00a670f8029236a491c237809b237241449238edb245e1c640d580e504520bbc06140298052013402f80a901c6015a054c4730152023c1fb40a9800a3874664851d16e64d0c668405f81c601660548056809b00148c287d9132d00a62fa80fd234a016c8dc91b700be) (ReplayFast.packedGroup 5 0x38019001e02bc00080ab0182000c064807902360d4402185f10a0612cc24c8633094e05c425292c90a3205a405b83210eae00bc0029009003a039a003c001015612ac003800901fe00040018019019201e424c862b02e219dc006800b16da399c5b88b6d0c722d943e98b58801700440058bfc802313dc45f863b0cee005428284cb170a11c4051400d8032171c042400ba706496c166863b0cee01fc9318a4918be31cc2008c708013000405584b2800f000405584b3000e003c1248f9f000202ac00c80c90956002c0a68225017e041c01040078032003c05780010156030400180c90be2124c31984b301f20284190824904490006000800f015e004c01184ab0012003c057800d0c5618cc87280230022143c2308519016e03bc00b8101000d00460118001003214ec0184009801e00340118019002214ec0044011894e006428784610a3206b49ee8011016e1b5c4a8822103aa4f6c067401381ae00c2006c001023600c2004c0310003146c012802302e2143c000800d001243ca006c51b00da01dc5f88b650dee26d2004c51b01a5000601280230a36003c000800d066a006c0048f2d08ba02bc1af8437207e061c103810f0d0e31ec0148c288013004c00484b080274db419a801b004600642528da9006648b4013400d8002009428d8023001a4db4512800982160022006c51b00024fc400c851b000205c4012850f0a26007c1a0868d001a008c009801b03a612c43178565004f081c0878c288027006428d800102e2143c289801f0306004a00fc01f0d1d004e28d800125da110c246400d8002146c22f87030056004c004d3f124ed0006012851b02e2143c0118027001203fc000806308f64db49b4843f005a3512004c00d004e003c012851b02e2143c011933b069a490c05f8107001201ac9b6927701f60b6c94c400d804a008c0064027804a008c013403380460d7c1ba4027866a0032012c23502e2146c287800500ce3b4c7a681bf00da01da00cc019004e413c00180250176012c0ac4027806a009c01280bb003200cc01b8061014e132c23d91ef100e05c428291f6806f001401280bb00320adc01b8b5916da132c23d91ef01c6463a01bc0050ba2009400c815108e60fda01ac02700ee174405d80051936319c5b2847b02a1009e0138ca1017631fc662808316e20e1c23d81bf0079009e01280bb003201e40138116805b2c3c63c401d803a07dc5ba8b590f3a2dca003c071000d00a607b8006804b02f40034023811a001a00cc023000d00361f8800c802b2fb49a18a2080270554039400f80fa001a006c007004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37547 : (runProg 6 (evenMask 217) (s37547,get4 s37547 0) p37547).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 54] [57] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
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
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h52 h56 h63 h64 h68 h76 h80 h84 h87 h90 h93 h98 h106 h107 h109 h110 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s37547 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3876,(R Z7170 u52 52),(R u1 Z5 1)⟩,⟨Z897,(R (R Z5081 u84 84) u90 90),Z897,Z897⟩,⟨Z1877,(R (R (R Z5576 u63 63) u93 93) u127 127),Z1877,Z1877⟩,⟨(R u56 Z2882 56),Z6500,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z267,(R (R Z4283 u90 90) u109 109),(R Z7290 u52 52),Z267⟩,⟨Z1118,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1118,Z1118⟩,⟨Z2057,(R (R Z5746 u63 63) u127 127),Z2057,Z2057⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6734 u68 68),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u12 Z443 12),(R (R (R Z4646 u63 63) u109 109) u127 127),(R Z7499 u52 52),(R u12 Z443 12)⟩,⟨Z1370,Z5301,Z1370,Z1370⟩,⟨(R u62 Z2368 62),(R Z5984 u68 68),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3473,(R Z6823 u68 68),Z3473,Z3473⟩⟩,⟨⟨Z686,(R (R Z4971 u93 93) u109 109),(R Z7707 u98 98),Z686⟩,⟨(R u1 Z1663 1),(R Z5425 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2640,Z6248,Z2640,Z2640⟩,⟨Z3672,(R Z6940 u80 80),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4119 u63 63) u127 127),Z7202,(R u65 Z27 65)⟩,⟨Z958,(R (R (R Z5106 u84 84) u93 93) u107 107),Z958,Z958⟩,⟨Z1928,(R Z5626 u109 109),Z1928,Z1928⟩,⟨(R u121 Z2954 121),(R Z6559 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4371 u93 93),(R (R Z7401 u28 28) u80 80),(R u7 Z304 7)⟩,⟨(R u7 Z1146 7),(R Z5213 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2100 57),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3321,(R (R Z6754 u28 28) u68 68),Z3321,Z3321⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4729 u63 63) u127 127),(R Z7545 u98 98),(R (R Z543 u76 76) u107 107)⟩,⟨Z1393,(R (R Z5329 u90 90) u93 93),Z1393,Z1393⟩,⟨Z2459,(R Z6044 u80 80),Z2459,Z2459⟩,⟨Z3528,(R (R Z6844 u28 28) u68 68),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z725 7),(R Z5004 u109 109),(R Z7748 u28 28),(R u7 Z725 7)⟩,⟨Z1718,(R (R Z5473 u107 107) u109 109),Z1718,Z1718⟩,⟨Z2664,(R (R Z6312 u28 28) u80 80),Z2664,Z2664⟩,⟨Z3754,Z6991,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4167 u84 84),Z7234,(R u1 Z43 1)⟩,⟨Z1032,(R (R (R Z5126 u63 63) u84 84) u127 127),Z1032,Z1032⟩,⟨(R Z1974 u110 110),(R (R Z5662 u63 63) u127 127),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z3022 57),Z6644,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4422,(R (R Z7436 u80 80) u98 98),(R (R u71 Z333 71) u87 87)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5238 u107 107),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2212,Z5838,Z2212,Z2212⟩,⟨Z3372,(R (R Z6779 u68 68) u80 80),Z3372,Z3372⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z4921 u90 90),Z7584,(R (R u12 Z572 12) u28 28)⟩,⟨(R u126 Z1546 126),(R (R Z5355 u90 90) u109 109),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2509 57),Z6120,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3579,(R Z6870 u68 68),Z3579,Z3579⟩⟩,⟨⟨Z782,(R (R (R Z5035 u63 63) u109 109) u127 127),(R Z7798 u98 98),Z782⟩,⟨Z1794,(R (R Z5498 u63 63) u127 127),Z1794,Z1794⟩,⟨Z2741,Z6368,Z2741,Z2741⟩,⟨Z3801,Z7048,Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z157,(R Z4221 u109 109),(R Z7265 u98 98),Z157⟩,⟨Z1088,(R (R Z5166 u84 84) u109 109),Z1088,Z1088⟩,⟨(R u71 Z2012 71),(R Z5719 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3114,(R Z6712 u52 52),Z3114,Z3114⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4551 u63 63) u127 127),(R (R Z7465 u80 80) u98 98),(R u1 Z389 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5278 u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2285,(R Z5894 u80 80),Z2285,Z2285⟩,⟨Z3430,(R (R Z6798 u68 68) u98 98),Z3430,Z3430⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4945 u90 90),(R Z7628 u52 52),(R (R Z650 u93 93) u109 109)⟩,⟨(R (R Z1627 u28 28) u30 30),(R (R Z5385 u90 90) u107 107),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨Z2590,Z6188,Z2590,Z2590⟩,⟨Z3619,Z6905,Z3619,Z3619⟩⟩,⟨⟨(R u65 Z853 65),(R Z5062 u84 84),(R Z7830 u52 52),(R u65 Z853 65)⟩,⟨Z1833,(R Z5535 u93 93),Z1833,Z1833⟩,⟨(R u126 Z2818 126),Z6440,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3835,Z7096,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3881,(R Z7188 u80 80),(R u1 Z13 1)⟩,⟨(R Z913 u84 84),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1893,(R (R (R Z5586 u63 63) u93 93) u127 127),Z1893,Z1893⟩,⟨(R (R u56 Z2902 56) u64 64),Z6515,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨Z271,(R (R (R Z4309 u63 63) u90 90) u127 127),(R Z7294 u80 80),Z271⟩,⟨Z1124,(R Z5196 u90 90),Z1124,Z1124⟩,⟨Z2069,(R (R Z5789 u107 107) u109 109),Z2069,Z2069⟩,⟨(R u126 Z3201 126),(R (R Z6740 u68 68) u98 98),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z465 u42 42),Z4666,Z7515,(R Z465 u42 42)⟩,⟨Z1377,(R Z5308 u117 117),Z1377,Z1377⟩,⟨Z2412,(R (R Z6000 u68 68) u98 98),Z2412,Z2412⟩,⟨Z3498,(R (R Z6829 u28 28) u68 68),Z3498,Z3498⟩⟩,⟨⟨(R Z703 u110 110),(R Z4982 u107 107),(R Z7716 u52 52),(R Z703 u110 110)⟩,⟨(R u1 Z1675 1),Z5431,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2646,(R Z6264 u98 98),Z2646,Z2646⟩,⟨Z3690,Z6956,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4128 u84 84) u90 90),Z7211,(R u65 Z31 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R (R Z5111 u84 84) u93 93) u117 117),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1936,(R Z5634 u117 117),Z1936,Z1936⟩,⟨(R u121 Z2958 121),Z6576,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4380 u93 93),(R Z7407 u80 80),(R u7 Z315 7)⟩,⟨Z1187,Z5220,Z1187,Z1187⟩,⟨(R u106 Z2166 106),(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3326,(R Z6758 u68 68),Z3326,Z3326⟩⟩,⟨⟨(R u12 Z548 12),(R Z4904 u84 84),Z7557,(R u12 Z548 12)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5334 u90 90) u93 93),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2472,Z6060,Z2472,Z2472⟩,⟨Z3545,(R Z6852 u68 68),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5011 u63 63) u127 127),(R (R Z7752 u28 28) u52 52),(R u71 Z748 71)⟩,⟨Z1735,(R (R Z5477 u107 107) u117 117),Z1735,Z1735⟩,⟨Z2700,(R Z6328 u80 80),Z2700,Z2700⟩,⟨Z3760,(R Z7015 u98 98),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4182 u84 84),Z7243,(R u65 Z69 65)⟩,⟨Z1046,(R Z5141 u84 84),Z1046,Z1046⟩,⟨(R u7 Z1981 7),(R (R Z5683 u109 109) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3046 121),Z6664,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4466 u63 63) u127 127),(R (R Z7444 u28 28) u80 80),(R u7 Z337 7)⟩,⟨Z1235,(R (R Z5246 u63 63) u127 127),Z1235,Z1235⟩,⟨Z2248,(R (R Z5846 u63 63) u127 127),Z2248,Z2248⟩,⟨Z3378,(R (R Z6784 u68 68) u80 80),Z3378,Z3378⟩⟩,⟨⟨Z609,(R Z4928 u107 107),(R Z7590 u28 28),Z609⟩,⟨Z1574,(R (R (R Z5362 u63 63) u90 90) u127 127),Z1574,Z1574⟩,⟨(R u57 Z2518 57),Z6136,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3594,(R Z6875 u68 68),Z3594,Z3594⟩⟩,⟨⟨(R u1 Z819 1),Z5040,(R Z7808 u98 98),(R u1 Z819 1)⟩,⟨(R Z1815 u107 107),(R (R Z5508 u63 63) u127 127),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6392,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3809,Z7055,Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4251 u63 63) u127 127),(R (R Z7270 u52 52) u98 98),Z164⟩,⟨(R Z1101 u30 30),(R Z5172 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2019 71),(R Z5725 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3118 u122 122),(R (R Z6716 u68 68) u80 80),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4594 u107 107),(R Z7471 u80 80),(R u1 Z404 1)⟩,⟨Z1352,(R Z5283 u107 107),Z1352,Z1352⟩,⟨Z2308,Z5918,Z2308,Z2308⟩,⟨Z3439,(R Z6803 u68 68),Z3439,Z3439⟩⟩,⟨⟨Z654,Z4953,Z7674,Z654⟩,⟨Z1633,(R (R (R (R Z5396 u63 63) u90 90) u109 109) u127 127),Z1633,Z1633⟩,⟨(R (R Z2610 u98 98) u122 122),(R Z6204 u98 98),(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩,⟨Z3633,Z6916,Z3633,Z3633⟩⟩,⟨⟨Z864,(R Z5067 u84 84),Z7841,Z864⟩,⟨Z1850,(R (R (R Z5551 u93 93) u107 107) u109 109),Z1850,Z1850⟩,⟨(R u56 Z2828 56),(R Z6456 u28 28),(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3858,(R Z7132 u28 28),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4064,(R Z7193 u80 80),(R u1 Z18 1)⟩,⟨Z917,(R Z5091 u84 84),Z917,Z917⟩,⟨(R Z1919 u109 109),(R Z5600 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2939 57),Z6532,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z291,(R Z4316 u93 93),(R Z7355 u28 28),Z291⟩,⟨Z1128,(R Z5201 u90 90),Z1128,Z1128⟩,⟨(R Z2079 u120 120),(R (R (R (R Z5795 u63 63) u107 107) u109 109) u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3302 126),(R Z6745 u68 68),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z493,(R (R Z4690 u63 63) u127 127),(R Z7520 u52 52),Z493⟩,⟨Z1384,(R Z5316 u90 90),Z1384,Z1384⟩,⟨(R (R Z2449 u107 107) u109 109),(R Z6016 u68 68),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3505,(R Z6835 u68 68),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4990 u63 63) u127 127),(R Z7732 u52 52),(R u7 Z710 7)⟩,⟨(R u65 Z1698 65),(R Z5445 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2655,Z6280,Z2655,Z2655⟩,⟨Z3719,Z6976,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z35,(R Z4139 u84 84),Z7216,Z35⟩,⟨Z976,(R Z5116 u84 84),Z976,Z976⟩,⟨Z1945,(R (R Z5646 u63 63) u127 127),Z1945,Z1945⟩,⟨(R u121 Z2962 121),(R Z6596 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4391 u93 93) u109 109),(R (R Z7413 u28 28) u80 80),(R u71 Z319 71)⟩,⟨(R u56 Z1197 56),(R Z5228 u93 93),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),(R Z5821 u109 109),(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122)⟩,⟨Z3335,(R (R Z6762 u52 52) u68 68),Z3335,Z3335⟩⟩,⟨⟨(R u12 Z555 12),(R Z4908 u84 84),Z7563,(R u12 Z555 12)⟩,⟨Z1459,(R Z5340 u90 90),Z1459,Z1459⟩,⟨(R Z2480 u64 64),Z6080,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3563,(R (R Z6860 u68 68) u98 98),Z3563,Z3563⟩⟩,⟨⟨(R u12 Z759 12),(R (R Z5025 u107 107) u117 117),(R Z7760 u28 28),(R u12 Z759 12)⟩,⟨Z1770,(R (R (R Z5487 u63 63) u109 109) u127 127),Z1770,Z1770⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6340 u80 80),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3775,Z7035,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4187 u63 63) u84 84) u127 127),(R Z7250 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z5146 u84 84),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u7 Z1990 7),Z5691,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3071,Z6675,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z341 7),Z4490,(R (R Z7449 u28 28) u80 80),(R u7 Z341 7)⟩,⟨(R u57 Z1245 57),(R Z5254 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u12 Z2252 12),(R (R Z5856 u63 63) u127 127),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3385,(R (R Z6788 u68 68) u80 80),Z3385,Z3385⟩⟩,⟨⟨Z620,(R Z4933 u117 117),(R Z7594 u28 28),Z620⟩,⟨Z1585,(R Z5367 u90 90),Z1585,Z1585⟩,⟨(R u121 Z2542 121),Z6152,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3609,(R Z6880 u68 68),Z3609,Z3609⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5050 u63 63) u127 127),(R (R Z7815 u52 52) u98 98),(R u1 Z828 1)⟩,⟨Z1819,(R (R Z5517 u93 93) u117 117),Z1819,Z1819⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6408,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3825,(R (R Z7074 u80 80) u98 98),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4263 u90 90),(R Z7276 u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1106,(R (R (R Z5177 u63 63) u84 84) u127 127),Z1106,Z1106⟩,⟨Z2024,Z5732,Z2024,Z2024⟩,⟨(R Z3123 u122 122),(R (R Z6721 u28 28) u68 68),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4604 u107 107),(R Z7485 u80 80),(R u65 Z421 65)⟩,⟨Z1359,(R (R Z5288 u109 109) u117 117),Z1359,Z1359⟩,⟨Z2318,(R Z5956 u68 68),Z2318,Z2318⟩,⟨Z3447,(R (R Z6810 u68 68) u98 98),Z3447,Z3447⟩⟩,⟨⟨Z667,Z4959,(R Z7690 u28 28),Z667⟩,⟨Z1643,(R (R (R Z5407 u63 63) u90 90) u127 127),Z1643,Z1643⟩,⟨Z2625,Z6219,Z2625,Z2625⟩,⟨Z3644,Z6925,Z3644,Z3644⟩⟩,⟨⟨Z873,(R (R (R Z5072 u63 63) u84 84) u127 127),(R Z7846 u52 52),Z873⟩,⟨(R (R Z1867 u68 68) u98 98),(R (R (R (R Z5558 u63 63) u93 93) u107 107) u127 127),(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨(R Z2851 u63 63),Z6472,(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨Z3862,(R Z7149 u98 98),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4088 u107 107),(R Z7198 u80 80),(R u65 Z22 65)⟩,⟨Z938,(R Z5097 u84 84),Z938,Z938⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5619 u107 107),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z2945 57),(R Z6551 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z295,(R Z4334 u107 107),Z7379,Z295⟩,⟨(R u7 Z1139 7),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,(R Z5800 u107 107),Z2083,Z2083⟩,⟨Z3317,(R Z6750 u68 68),Z3317,Z3317⟩⟩,⟨⟨(R u12 Z503 12),(R (R (R Z4717 u63 63) u117 117) u127 127),(R Z7527 u28 28),(R u12 Z503 12)⟩,⟨Z1389,(R Z5322 u90 90),Z1389,Z1389⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R Z6024 u52 52) u68 68),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3515,(R (R (R Z6840 u28 28) u68 68) u98 98),Z3515,Z3515⟩⟩,⟨⟨(R u7 Z719 7),Z4995,(R (R Z7743 u28 28) u98 98),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),(R Z5456 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2660,(R Z6296 u80 80),Z2660,Z2660⟩,⟨Z3735,(R Z6982 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4154 u84 84) u107 107),Z7223,(R u1 Z39 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5121 u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1960,Z5656,Z1960,Z1960⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6628 u98 98),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4416 u93 93),(R (R Z7421 u52 52) u80 80),(R u71 Z326 71)⟩,⟨(R u56 Z1201 56),(R Z5233 u93 93),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2198,(R (R Z5828 u109 109) u117 117),Z2198,Z2198⟩,⟨Z3351,(R Z6773 u68 68),Z3351,Z3351⟩⟩,⟨⟨(R u12 Z564 12),(R Z4914 u84 84),(R Z7568 u28 28),(R u12 Z564 12)⟩,⟨(R Z1470 u30 30),(R Z5346 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2502 u80 80) u110 110),Z6104,(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3569,(R Z6865 u68 68),Z3569,Z3569⟩⟩,⟨⟨Z774,(R Z5030 u109 109),(R Z7765 u28 28),Z774⟩,⟨Z1787,Z5492,Z1787,Z1787⟩,⟨Z2731,Z6356,Z2731,Z2731⟩,⟨Z3783,Z7041,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4203,(R Z7254 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,(R (R Z5159 u84 84) u107 107),Z1076,Z1076⟩,⟨(R u7 Z1996 7),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6692,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4523 u109 109),(R Z7457 u80 80),(R u71 Z363 71)⟩,⟨(R u121 Z1276 121),Z5262,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u12 Z2262 12),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3412,(R (R Z6792 u68 68) u80 80),Z3412,Z3412⟩⟩,⟨⟨Z626,(R Z4939 u90 90),Z7613,Z626⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R (R Z5372 u63 63) u90 90) u127 127),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2570,(R Z6175 u80 80),Z2570,Z2570⟩,⟨Z3615,Z6884,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z845 65),(R Z5058 u84 84),(R Z7825 u52 52),(R u65 Z845 65)⟩,⟨Z1825,(R Z5525 u93 93),Z1825,Z1825⟩,⟨(R u62 Z2790 62),Z6424,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3829,(R (R Z7080 u52 52) u80 80),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4277 u90 90) u107 107),(R Z7285 u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1113,(R (R (R Z5182 u63 63) u84 84) u127 127),Z1113,Z1113⟩,⟨(R u56 Z2042 56),(R (R Z5737 u63 63) u127 127),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z6729 u52 52) u68 68),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4624 u109 109),Z7494,(R u65 Z428 65)⟩,⟨(R Z1364 u28 28),Z5296,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2356 62),(R Z5968 u68 68),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3456,(R Z6815 u68 68),Z3456,Z3456⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4965 u63 63) u127 127),(R Z7694 u28 28),(R Z677 u30 30)⟩,⟨(R Z1656 u80 80),(R Z5418 u93 93),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2631,Z6232,Z2631,Z2631⟩,⟨Z3658,Z6931,Z3658,Z3658⟩⟩,⟨⟨Z882,(R (R Z5076 u84 84) u90 90),Z7850,Z882⟩,⟨Z1871,(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),Z1871,Z1871⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R Z6488 u52 52),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z3868,(R Z7156 u52 52),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3877,Z7175,(R u1 Z6 1)⟩,⟨Z909,(R (R Z5082 u84 84) u90 90),Z909,Z909⟩,⟨Z1879,(R (R Z5577 u93 93) u117 117),Z1879,Z1879⟩,⟨(R u56 Z2888 56),(R Z6504 u98 98),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z268,(R (R Z4284 u90 90) u109 109),Z7291,Z268⟩,⟨Z1119,(R Z5193 u90 90),Z1119,Z1119⟩,⟨Z2058,(R Z5748 u117 117),Z2058,Z2058⟩,⟨(R u126 Z3195 126),(R Z6735 u68 68),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z446,(R (R (R Z4647 u63 63) u109 109) u127 127),Z7508,Z446⟩,⟨Z1372,(R (R Z5302 u63 63) u127 127),Z1372,Z1372⟩,⟨Z2401,(R Z5988 u68 68),Z2401,Z2401⟩,⟨Z3488,(R Z6825 u68 68),Z3488,Z3488⟩⟩,⟨⟨Z695,(R Z4972 u93 93),(R Z7708 u98 98),Z695⟩,⟨(R u1 Z1666 1),(R Z5426 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2642,Z6252,Z2642,Z2642⟩,⟨Z3675,Z6953,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4122 u84 84),Z7203,(R u65 Z28 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R (R Z5107 u84 84) u93 93) u109 109),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1929,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1929,Z1929⟩,⟨(R u121 Z2955 121),(R Z6560 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4374 u93 93),(R Z7404 u80 80),(R u7 Z305 7)⟩,⟨(R u7 Z1148 7),Z5215,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2102 57),(R (R Z5807 u107 107) u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3322,(R Z6755 u68 68),Z3322,Z3322⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4730 u63 63) u127 127),Z7549,(R (R Z544 u76 76) u107 107)⟩,⟨Z1427,(R (R (R Z5331 u90 90) u93 93) u107 107),Z1427,Z1427⟩,⟨Z2461,Z6048,Z2461,Z2461⟩,⟨Z3530,(R (R Z6845 u28 28) u68 68),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z742 71),Z5005,(R Z7749 u28 28),(R u71 Z742 71)⟩,⟨Z1724,(R Z5474 u107 107),Z1724,Z1724⟩,⟨Z2665,(R Z6316 u80 80),Z2665,Z2665⟩,⟨Z3756,(R Z6994 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4170 u84 84),Z7237,(R u1 Z45 1)⟩,⟨Z1038,(R (R (R Z5137 u63 63) u84 84) u127 127),Z1038,Z1038⟩,⟨(R (R Z1975 u98 98) u110 110),(R Z5673 u107 107),(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨(R u57 Z3032 57),(R Z6648 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z334,Z4426,(R Z7437 u80 80),Z334⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z5241,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z2213,Z5841,Z2213,Z2213⟩,⟨Z3373,(R (R Z6780 u68 68) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z599,Z4922,(R Z7586 u52 52),Z599⟩,⟨Z1553,(R Z5356 u90 90),Z1553,Z1553⟩,⟨(R u57 Z2512 57),Z6124,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3589,(R Z6871 u68 68),Z3589,Z3589⟩⟩,⟨⟨Z811,Z5036,(R Z7799 u98 98),Z811⟩,⟨Z1797,Z5501,Z1797,Z1797⟩,⟨Z2743,Z6376,Z2743,Z2743⟩,⟨Z3803,Z7049,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4239 u117 117),(R Z7267 u98 98),(R u12 Z158 12)⟩,⟨(R Z1097 u30 30),(R (R Z5167 u84 84) u109 109),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2013 71),(R Z5720 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3115,(R Z6713 u68 68),Z3115,Z3115⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4589 u107 107) u109 109),(R (R (R Z7466 u52 52) u80 80) u98 98),(R u1 Z392 1)⟩,⟨(R Z1312 u28 28),(R Z5279 u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2293 u76 76) u107 107),Z5902,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3433,(R Z6799 u68 68),Z3433,Z3433⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4946 u90 90),Z7639,(R (R Z651 u93 93) u109 109)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5388 u90 90) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2599,Z6192,Z2599,Z2599⟩,⟨Z3620,Z6906,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5064 u84 84) u107 107),(R Z7832 u52 52),(R u65 Z854 65)⟩,⟨Z1836,(R (R Z5538 u93 93) u117 117),Z1836,Z1836⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6444 u52 52),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3840,(R Z7097 u28 28),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4050 u84 84),(R Z7189 u80 80),(R u1 Z15 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5088 u84 84) u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1894,(R Z5589 u107 107),Z1894,Z1894⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),Z6516,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨Z287,(R (R (R Z4310 u63 63) u90 90) u127 127),(R Z7322 u28 28),Z287⟩,⟨Z1125,(R Z5197 u90 90),Z1125,Z1125⟩,⟨Z2074,(R (R Z5790 u107 107) u109 109),Z2074,Z2074⟩,⟨(R u126 Z3203 126),(R Z6741 u68 68),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u106 Z473 106),(R (R Z4670 u63 63) u127 127),Z7517,(R u106 Z473 106)⟩,⟨Z1378,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1378,Z1378⟩,⟨(R Z2425 u63 63),(R Z6004 u68 68),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3500,(R (R Z6831 u68 68) u98 98),Z3500,Z3500⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z4983 u109 109),Z7723,(R (R Z704 u80 80) u110 110)⟩,⟨(R u1 Z1677 1),(R Z5439 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2647,Z6268,Z2647,Z2647⟩,⟨Z3696,(R Z6957 u52 52),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4130 u84 84),Z7212,(R u65 Z32 65)⟩,⟨(R Z969 u87 87),(R (R Z5113 u84 84) u93 93),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1937,(R (R Z5637 u63 63) u127 127),Z1937,Z1937⟩,⟨(R u121 Z2959 121),Z6580,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4387 u93 93) u107 107),(R Z7408 u80 80),(R u7 Z316 7)⟩,⟨(R u56 Z1189 56),(R (R Z5221 u63 63) u127 127),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122),(R (R (R Z5816 u63 63) u107 107) u127 127),(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122)⟩,⟨Z3327,(R Z6759 u68 68),Z3327,Z3327⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z4905 u84 84) u90 90),(R Z7559 u52 52),(R u12 Z550 12)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5335 u90 90) u93 93),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2475 u64 64),Z6068,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3546,(R (R Z6856 u68 68) u98 98),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5021 u107 107) u109 109),(R Z7754 u28 28),(R u71 Z749 71)⟩,⟨(R Z1736 u42 42),(R Z5479 u107 107),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2706,(R Z6332 u80 80),Z2706,Z2706⟩,⟨Z3762,Z7018,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R Z4184 u84 84),Z7244,(R (R Z87 u68 68) u98 98)⟩,⟨Z1047,(R Z5142 u84 84),Z1047,Z1047⟩,⟨(R u7 Z1984 7),(R (R (R Z5686 u63 63) u109 109) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3048 121),(R Z6668 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4467 u63 63) u127 127),(R (R (R Z7445 u28 28) u80 80) u98 98),(R u7 Z338 7)⟩,⟨(R u57 Z1239 57),Z5247,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u12 Z2249 12),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3380,(R (R (R Z6785 u68 68) u80 80) u98 98),Z3380,Z3380⟩⟩,⟨⟨Z612,(R Z4929 u109 109),(R Z7591 u28 28),Z612⟩,⟨(R Z1577 u63 63),(R (R Z5364 u90 90) u107 107),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u57 Z2524 57),(R Z6140 u98 98),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3595,(R (R Z6876 u52 52) u68 68),Z3595,Z3595⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5041 u63 63) u127 127),(R (R Z7810 u52 52) u98 98),(R u1 Z823 1)⟩,⟨(R Z1816 u107 107),(R Z5509 u93 93),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u62 Z2777 62),Z6397,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3820,(R Z7068 u80 80),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4256 u90 90),Z7273,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1102 u30 30),(R Z5173 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2021 71),(R Z5727 u109 109),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3119 u122 122),(R Z6717 u68 68),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4595 u107 107),(R (R Z7472 u52 52) u80 80),(R u1 Z405 1)⟩,⟨Z1353,(R (R (R Z5284 u63 63) u107 107) u127 127),Z1353,Z1353⟩,⟨Z2310,Z5926,Z2310,Z2310⟩,⟨Z3443,(R (R Z6804 u52 52) u68 68),Z3443,Z3443⟩⟩,⟨⟨Z657,Z4955,(R Z7687 u52 52),Z657⟩,⟨Z1634,(R Z5397 u90 90),Z1634,Z1634⟩,⟨(R (R Z2611 u98 98) u122 122),Z6208,(R (R Z2611 u98 98) u122 122),(R (R Z2611 u98 98) u122 122)⟩,⟨Z3639,Z6918,Z3639,Z3639⟩⟩,⟨⟨Z868,(R Z5068 u84 84),(R Z7842 u52 52),Z868⟩,⟨Z1852,(R (R Z5552 u93 93) u107 107),Z1852,Z1852⟩,⟨(R u56 Z2829 56),Z6460,(R u56 Z2829 56),(R u56 Z2829 56)⟩,⟨Z3859,(R Z7133 u28 28),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4067 u93 93),(R (R Z7194 u80 80) u98 98),(R u65 Z19 65)⟩,⟨Z926,(R (R Z5094 u84 84) u109 109),Z926,Z926⟩,⟨(R Z1920 u117 117),Z5601,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2941 57),(R Z6536 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z292,Z4318,(R Z7357 u28 28),Z292⟩,⟨(R u7 Z1132 7),(R Z5202 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2080 u120 120),(R Z5796 u107 107),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3303 126),(R (R Z6746 u52 52) u68 68),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u12 Z496 12),(R (R Z4691 u63 63) u127 127),Z7521,(R u12 Z496 12)⟩,⟨Z1385,(R (R Z5318 u90 90) u107 107),Z1385,Z1385⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R Z6020 u68 68),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3509,(R Z6836 u68 68),Z3509,Z3509⟩⟩,⟨⟨(R u7 Z713 7),Z4991,(R Z7737 u28 28),(R u7 Z713 7)⟩,⟨(R u65 Z1700 65),Z5447,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2656,Z6284,Z2656,Z2656⟩,⟨Z3722,Z6978,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4142 u84 84),(R Z7217 u28 28),(R u1 Z36 1)⟩,⟨Z982,(R (R Z5118 u84 84) u107 107),Z982,Z982⟩,⟨Z1948,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1948,Z1948⟩,⟨(R u121 Z2963 121),Z6600,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4392 u93 93) u109 109),(R Z7416 u80 80),(R u71 Z320 71)⟩,⟨(R u56 Z1198 56),(R Z5229 u93 93),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122),(R (R (R Z5822 u63 63) u109 109) u127 127),(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122)⟩,⟨Z3337,(R Z6763 u68 68),Z3337,Z3337⟩⟩,⟨⟨(R u12 Z557 12),(R Z4910 u84 84),(R Z7564 u52 52),(R u12 Z557 12)⟩,⟨Z1461,(R Z5341 u90 90),Z1461,Z1461⟩,⟨Z2485,Z6084,Z2485,Z2485⟩,⟨Z3564,(R (R (R Z6861 u52 52) u68 68) u98 98),Z3564,Z3564⟩⟩,⟨⟨(R u12 Z764 12),(R Z5027 u107 107),(R (R Z7761 u28 28) u52 52),(R u12 Z764 12)⟩,⟨Z1773,Z5488,Z1773,Z1773⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z6344 u52 52) u80 80),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3776,(R Z7036 u52 52),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4188 u63 63) u84 84) u127 127),(R Z7251 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z5147 u63 63) u84 84) u127 127),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u7 Z1992 7),(R (R Z5692 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6680,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z4494,(R (R Z7450 u28 28) u80 80),(R u7 Z342 7)⟩,⟨(R u57 Z1248 57),(R (R Z5257 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2259,(R Z5858 u117 117),Z2259,Z2259⟩,⟨Z3386,(R (R Z6789 u68 68) u80 80),Z3386,Z3386⟩⟩,⟨⟨Z621,Z4935,(R (R Z7595 u28 28) u52 52),Z621⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5368 u90 90),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u121 Z2547 121),Z6160,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3610,(R (R Z6881 u52 52) u68 68),Z3610,Z3610⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R Z5053 u63 63) u117 117) u127 127),(R (R Z7817 u52 52) u98 98),(R u1 Z830 1)⟩,⟨Z1820,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1820,Z1820⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6412 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3826,(R Z7075 u80 80),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4266 u90 90),Z7279,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1108,(R Z5178 u84 84),Z1108,Z1108⟩,⟨Z2030,Z5733,Z2030,Z2030⟩,⟨Z3124,(R Z6724 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z422 65),(R Z4614 u107 107),(R (R Z7486 u52 52) u80 80),(R u65 Z422 65)⟩,⟨Z1360,(R (R (R Z5291 u63 63) u109 109) u127 127),Z1360,Z1360⟩,⟨Z2319,(R Z5960 u68 68),Z2319,Z2319⟩,⟨Z3451,(R Z6811 u68 68),Z3451,Z3451⟩⟩,⟨⟨Z670,Z4960,(R Z7691 u28 28),Z670⟩,⟨Z1650,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1650,Z1650⟩,⟨Z2626,Z6220,Z2626,Z2626⟩,⟨Z3645,Z6926,Z3645,Z3645⟩⟩,⟨⟨Z875,(R (R Z5073 u84 84) u90 90),Z7847,Z875⟩,⟨(R (R Z1868 u68 68) u98 98),(R (R Z5559 u93 93) u109 109),(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6476,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3863,Z7153,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4091 u109 109),(R Z7199 u80 80),(R u65 Z23 65)⟩,⟨Z940,(R (R Z5098 u84 84) u117 117),Z940,Z940⟩,⟨Z1924,(R Z5620 u107 107),Z1924,Z1924⟩,⟨(R u57 Z2946 57),(R Z6552 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z296,(R Z4340 u109 109),(R Z7390 u52 52),Z296⟩,⟨(R u7 Z1141 7),Z5209,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2095 57),(R (R (R Z5801 u63 63) u107 107) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3318,(R Z6751 u68 68),Z3318,Z3318⟩⟩,⟨⟨Z519,(R (R (R Z4718 u63 63) u117 117) u127 127),(R (R Z7529 u28 28) u52 52),Z519⟩,⟨Z1390,(R (R (R Z5326 u63 63) u90 90) u127 127),Z1390,Z1390⟩,⟨Z2454,(R Z6028 u68 68),Z2454,Z2454⟩,⟨Z3519,(R (R Z6841 u28 28) u68 68),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z720 7),(R Z4998 u117 117),(R (R Z7744 u28 28) u98 98),(R u7 Z720 7)⟩,⟨(R Z1706 u98 98),Z5457,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2661,(R Z6300 u80 80),Z2661,Z2661⟩,⟨Z3737,Z6986,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4159 u84 84) u109 109),Z7224,(R u1 Z40 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5122 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1966,Z5657,Z1966,Z1966⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6632,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4418 u63 63) u93 93) u127 127),(R Z7427 u80 80),(R u71 Z327 71)⟩,⟨(R u56 Z1202 56),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2200,(R (R (R Z5831 u63 63) u109 109) u127 127),Z2200,Z2200⟩,⟨Z3352,(R Z6774 u68 68),Z3352,Z3352⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z4915 u84 84),(R Z7578 u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R Z1472 u30 30),(R (R (R Z5351 u63 63) u90 90) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2503 u80 80) u110 110),Z6108,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3570,(R Z6866 u68 68),Z3570,Z3570⟩⟩,⟨⟨(R u12 Z775 12),(R Z5031 u109 109),(R (R Z7766 u28 28) u52 52),(R u12 Z775 12)⟩,⟨Z1788,(R (R Z5493 u63 63) u127 127),Z1788,Z1788⟩,⟨Z2732,Z6359,Z2732,Z2732⟩,⟨Z3784,(R Z7043 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4206,(R (R Z7255 u28 28) u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,(R (R Z5163 u84 84) u107 107),Z1077,Z1077⟩,⟨(R u7 Z1997 7),(R (R Z5707 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3105,Z6700,Z3105,Z3105⟩⟩,⟨⟨(R u71 Z364 71),(R Z4524 u109 109),(R (R Z7461 u80 80) u98 98),(R u71 Z364 71)⟩,⟨(R u121 Z1277 121),(R Z5264 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u106 Z2279 106),(R (R Z5868 u63 63) u127 127),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3425,(R Z6794 u68 68),Z3425,Z3425⟩⟩,⟨⟨(R Z646 u93 93),(R Z4941 u90 90),Z7614,(R Z646 u93 93)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z5382 u90 90) u107 107) u109 109),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R Z2581 u52 52),(R Z6176 u80 80),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3616,Z6887,Z3616,Z3616⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5059 u84 84) u93 93),Z7827,(R u65 Z847 65)⟩,⟨Z1827,(R Z5527 u93 93),Z1827,Z1827⟩,⟨(R u62 Z2792 62),Z6428,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3830,Z7082,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4278 u90 90) u107 107),Z7287,Z247⟩,⟨Z1114,(R (R Z5183 u84 84) u117 117),Z1114,Z1114⟩,⟨(R u56 Z2044 56),(R Z5739 u117 117),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u62 Z3181 62),(R Z6731 u68 68),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4627 u109 109),Z7496,(R u65 Z430 65)⟩,⟨(R Z1365 u28 28),(R (R Z5297 u63 63) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2358 62),(R (R Z5972 u68 68) u80 80),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3458,(R (R Z6816 u52 52) u68 68),Z3458,Z3458⟩⟩,⟨⟨(R Z678 u30 30),(R Z4967 u93 93),(R (R Z7695 u28 28) u52 52),(R Z678 u30 30)⟩,⟨(R Z1657 u80 80),(R Z5420 u93 93),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2632,(R Z6236 u80 80),Z2632,Z2632⟩,⟨Z3661,(R Z6932 u80 80),Z3661,Z3661⟩⟩,⟨⟨Z884,(R (R Z5077 u84 84) u90 90),(R Z7851 u52 52),Z884⟩,⟨Z1873,(R Z5566 u93 93),Z1873,Z1873⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z6492,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,⟨Z3873,Z7163,Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3878,(R Z7180 u98 98),(R u1 Z7 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5083 u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1885,(R (R (R Z5580 u63 63) u93 93) u127 127),Z1885,Z1885⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),Z6508,(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨Z269,(R Z4296 u90 90),(R Z7292 u52 52),Z269⟩,⟨Z1121,(R (R Z5194 u90 90) u93 93),Z1121,Z1121⟩,⟨Z2061,(R (R (R Z5749 u63 63) u117 117) u127 127),Z2061,Z2061⟩,⟨(R u126 Z3197 126),(R Z6737 u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u12 Z452 12),(R (R (R Z4648 u63 63) u109 109) u127 127),(R Z7510 u52 52),(R u12 Z452 12)⟩,⟨Z1373,(R Z5303 u117 117),Z1373,Z1373⟩,⟨Z2402,(R (R Z5992 u28 28) u68 68),Z2402,Z2402⟩,⟨Z3489,(R Z6826 u68 68),Z3489,Z3489⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R (R (R Z4978 u63 63) u93 93) u127 127),Z7713,(R (R Z701 u80 80) u110 110)⟩,⟨(R u1 Z1672 1),(R (R Z5427 u93 93) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2643,(R Z6256 u28 28),Z2643,Z2643⟩,⟨Z3677,Z6954,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4123 u84 84),Z7204,(R u65 Z29 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z5109 u84 84) u93 93),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1931,Z5632,Z1931,Z1931⟩,⟨(R u121 Z2956 121),(R Z6568 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4375 u93 93),(R Z7405 u80 80),(R u7 Z311 7)⟩,⟨(R u7 Z1149 7),Z5216,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5809 u107 107),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3324,(R (R Z6756 u68 68) u98 98),Z3324,Z3324⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4731 u63 63) u127 127),(R Z7550 u52 52),(R Z545 u107 107)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z5332 u90 90) u93 93) u109 109),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2463,Z6052,Z2463,Z2463⟩,⟨Z3531,(R (R (R Z6846 u28 28) u52 52) u68 68),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z745 71),Z5007,(R Z7750 u28 28),(R u71 Z745 71)⟩,⟨Z1725,(R Z5475 u107 107),Z1725,Z1725⟩,⟨Z2694,(R (R Z6320 u80 80) u98 98),Z2694,Z2694⟩,⟨Z3758,(R Z6998 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4171 u84 84),(R Z7238 u28 28),(R u65 Z66 65)⟩,⟨Z1041,(R (R Z5139 u84 84) u107 107),Z1041,Z1041⟩,⟨(R (R Z1976 u98 98) u110 110),(R Z5678 u107 107),(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨(R u57 Z3033 57),Z6652,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4434 u107 107),(R Z7440 u80 80),(R u7 Z335 7)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5243 u117 117),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2242,(R (R Z5842 u63 63) u127 127),Z2242,Z2242⟩,⟨Z3375,(R (R Z6782 u68 68) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z605,Z4925,(R Z7588 u28 28),Z605⟩,⟨Z1554,(R Z5357 u90 90),Z1554,Z1554⟩,⟨(R u57 Z2515 57),Z6128,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3591,(R (R Z6872 u52 52) u68 68),Z3591,Z3591⟩⟩,⟨⟨(R u1 Z814 1),Z5037,(R (R Z7801 u52 52) u98 98),(R u1 Z814 1)⟩,⟨(R Z1813 u107 107),(R (R Z5502 u63 63) u127 127),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2744,Z6380,Z2744,Z2744⟩,⟨Z3805,(R Z7051 u52 52),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4248,(R Z7268 u98 98),(R u12 Z159 12)⟩,⟨(R Z1098 u30 30),(R (R (R Z5168 u84 84) u109 109) u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2016 71),(R (R Z5721 u107 107) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3116,(R Z6714 u68 68),Z3116,Z3116⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4590 u107 107) u109 109),(R Z7469 u80 80),(R u1 Z395 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5280 u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2299,Z5906,Z2299,Z2299⟩,⟨Z3434,(R Z6801 u68 68),Z3434,Z3434⟩⟩,⟨⟨Z652,(R Z4950 u90 90),(R Z7641 u52 52),Z652⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2607 u98 98) u122 122),(R Z6196 u28 28),(R (R Z2607 u98 98) u122 122),(R (R Z2607 u98 98) u122 122)⟩,⟨Z3621,(R Z6909 u98 98),Z3621,Z3621⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5065 u84 84) u109 109),(R Z7835 u52 52),(R u65 Z856 65)⟩,⟨(R Z1839 u52 52),(R Z5540 u93 93),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2825,Z6448,Z2825,Z2825⟩,⟨Z3841,(R Z7118 u28 28),Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4052 u84 84),(R Z7191 u80 80),(R u1 Z16 1)⟩,⟨(R Z915 u90 90),(R Z5089 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1895,(R Z5594 u117 117),Z1895,Z1895⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),Z6524,(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩⟩,⟨⟨Z288,(R (R (R Z4311 u63 63) u90 90) u127 127),(R Z7343 u28 28),Z288⟩,⟨Z1126,(R (R Z5199 u90 90) u107 107),Z1126,Z1126⟩,⟨(R Z2077 u120 120),(R (R (R Z5792 u107 107) u109 109) u117 117),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3208 126),(R Z6743 u68 68),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u106 Z484 106),(R (R Z4671 u63 63) u127 127),Z7518,(R u106 Z484 106)⟩,⟨Z1379,(R (R Z5312 u63 63) u127 127),Z1379,Z1379⟩,⟨(R Z2427 u63 63),(R Z6008 u68 68),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3501,(R Z6832 u68 68),Z3501,Z3501⟩⟩,⟨⟨Z705,Z4985,Z7727,Z705⟩,⟨(R u1 Z1678 1),(R (R Z5442 u63 63) u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2649,Z6272,Z2649,Z2649⟩,⟨Z3716,Z6958,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4135 u84 84) u93 93),(R Z7213 u52 52),(R u65 Z33 65)⟩,⟨Z971,(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),Z971,Z971⟩,⟨Z1939,(R Z5639 u117 117),Z1939,Z1939⟩,⟨(R u121 Z2960 121),Z6584,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4388 u93 93) u107 107),(R (R Z7409 u52 52) u80 80),(R u7 Z317 7)⟩,⟨Z1193,(R Z5222 u93 93),Z1193,Z1193⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z5817 u109 109),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3328,(R Z6760 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R u12 Z551 12),(R Z4906 u84 84),Z7560,(R u12 Z551 12)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5338 u90 90) u93 93),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2477 u64 64),(R Z6072 u98 98),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3548,(R (R Z6858 u68 68) u98 98),Z3548,Z3548⟩⟩,⟨⟨(R u71 Z751 71),(R Z5023 u107 107),(R Z7755 u28 28),(R u71 Z751 71)⟩,⟨Z1765,(R (R (R Z5480 u63 63) u107 107) u127 127),Z1765,Z1765⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6335 u80 80),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3763,Z7021,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4185 u63 63) u84 84) u127 127),(R Z7248 u28 28),Z88⟩,⟨Z1049,(R Z5143 u84 84),Z1049,Z1049⟩,⟨(R u7 Z1986 7),Z5687,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3059 121),Z6672,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4478 u107 107),(R (R Z7446 u28 28) u80 80),(R u7 Z339 7)⟩,⟨(R u57 Z1242 57),(R Z5249 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2250,(R (R Z5852 u63 63) u127 127),Z2250,Z2250⟩,⟨Z3382,(R (R Z6786 u68 68) u80 80),Z3382,Z3382⟩⟩,⟨⟨Z615,Z4930,(R Z7592 u28 28),Z615⟩,⟨(R Z1578 u63 63),(R (R Z5365 u90 90) u109 109),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u121 Z2535 121),Z6144,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3596,(R Z6878 u68 68),Z3596,Z3596⟩⟩,⟨⟨(R u1 Z825 1),Z5045,(R Z7812 u98 98),(R u1 Z825 1)⟩,⟨(R Z1817 u107 107),(R Z5510 u93 93),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 Z2780 62),Z6400,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3823,(R Z7069 u80 80),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4259 u90 90) u93 93),Z7274,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,(R (R Z5174 u84 84) u117 117),Z1103,Z1103⟩,⟨(R u71 Z2022 71),(R (R Z5728 u109 109) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3120 u122 122),(R Z6719 u68 68),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4598 u107 107),(R Z7479 u80 80),(R u65 Z415 65)⟩,⟨Z1355,(R Z5285 u109 109),Z1355,Z1355⟩,⟨Z2313,Z5930,Z2313,Z2313⟩,⟨Z3445,(R Z6807 u68 68),Z3445,Z3445⟩⟩,⟨⟨Z663,(R Z4957 u107 107),(R Z7688 u28 28),Z663⟩,⟨Z1637,(R (R (R Z5402 u63 63) u90 90) u127 127),Z1637,Z1637⟩,⟨(R (R Z2612 u98 98) u122 122),Z6212,(R (R Z2612 u98 98) u122 122),(R (R Z2612 u98 98) u122 122)⟩,⟨Z3641,Z6919,Z3641,Z3641⟩⟩,⟨⟨Z869,(R (R Z5069 u84 84) u117 117),Z7843,Z869⟩,⟨Z1861,(R (R Z5553 u93 93) u107 107),Z1861,Z1861⟩,⟨Z2837,(R Z6464 u98 98),Z2837,Z2837⟩,⟨Z3860,(R Z7145 u98 98),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4068 u93 93),(R Z7195 u80 80),(R u65 Z20 65)⟩,⟨Z932,(R Z5095 u84 84),Z932,Z932⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z5607 u63 63) u127 127),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u57 Z2942 57),(R Z6544 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z293,Z4319,(R Z7359 u28 28),Z293⟩,⟨(R u7 Z1135 7),(R (R Z5204 u90 90) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2081 u120 120),(R Z5797 u107 107),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3306 126),(R Z6748 u68 68),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u12 Z497 12),(R (R Z4706 u63 63) u127 127),(R (R Z7523 u28 28) u98 98),(R u12 Z497 12)⟩,⟨Z1386,(R Z5320 u90 90),Z1386,Z1386⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R Z6021 u52 52) u68 68),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3510,(R (R Z6837 u52 52) u68 68),Z3510,Z3510⟩⟩,⟨⟨(R u7 Z714 7),(R Z4993 u107 107),(R (R Z7741 u28 28) u98 98),(R u7 Z714 7)⟩,⟨(R u65 Z1701 65),(R (R Z5453 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2658,(R Z6288 u52 52),Z2658,Z2658⟩,⟨Z3724,Z6979,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4146 u84 84),(R Z7219 u98 98),(R u1 Z37 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5119 u84 84) u109 109),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1953,(R (R Z5652 u63 63) u127 127),Z1953,Z1953⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6604 u98 98),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4402 u93 93),(R Z7418 u80 80),(R u71 Z322 71)⟩,⟨Z1199,(R Z5230 u93 93),Z1199,Z1199⟩,⟨Z2194,(R (R Z5824 u109 109) u117 117),Z2194,Z2194⟩,⟨Z3339,(R (R Z6764 u68 68) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u12 Z559 12),(R (R Z4912 u84 84) u107 107),Z7565,(R u12 Z559 12)⟩,⟨Z1464,(R (R Z5343 u90 90) u107 107),Z1464,Z1464⟩,⟨Z2497,Z6092,Z2497,Z2497⟩,⟨Z3566,(R Z6863 u68 68),Z3566,Z3566⟩⟩,⟨⟨(R u12 Z770 12),(R (R (R Z5028 u63 63) u107 107) u127 127),(R Z7763 u28 28),(R u12 Z770 12)⟩,⟨Z1779,Z5489,Z1779,Z1779⟩,⟨Z2722,(R Z6348 u80 80),Z2722,Z2722⟩,⟨Z3778,Z7037,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4191 u90 90),(R Z7252 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5157 u84 84) u107 107) u109 109),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1993 7),(R (R Z5697 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6684 u52 52),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4500 u117 117),(R (R (R Z7451 u28 28) u52 52) u80 80),(R u7 Z343 7)⟩,⟨(R u57 Z1250 57),(R Z5260 u109 109),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u12 Z2260 12),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3388,(R (R Z6790 u68 68) u80 80),Z3388,Z3388⟩⟩,⟨⟨Z623,(R (R Z4936 u63 63) u127 127),(R Z7605 u98 98),Z623⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R Z5369 u90 90) u117 117),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u121 Z2548 121),Z6168,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3611,(R Z6882 u68 68),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5056 u63 63) u127 127),Z7823,(R u65 Z840 65)⟩,⟨Z1822,(R Z5521 u93 93),Z1822,Z1822⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6416,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3827,(R Z7077 u80 80),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4267 u90 90),Z7283,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1109,(R (R Z5179 u84 84) u117 117),Z1109,Z1109⟩,⟨(R u56 Z2036 56),(R Z5734 u117 117),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6725 u68 68),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4618 u63 63) u107 107) u127 127),(R Z7487 u80 80),(R u65 Z424 65)⟩,⟨Z1361,Z5292,Z1361,Z1361⟩,⟨Z2320,(R Z5963 u68 68),Z2320,Z2320⟩,⟨Z3452,(R Z6813 u68 68),Z3452,Z3452⟩⟩,⟨⟨(R Z675 u30 30),(R Z4962 u117 117),(R Z7692 u28 28),(R Z675 u30 30)⟩,⟨(R Z1653 u80 80),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2629,Z6224,Z2629,Z2629⟩,⟨Z3649,Z6929,Z3649,Z3649⟩⟩,⟨⟨Z877,(R (R (R Z5074 u84 84) u90 90) u93 93),(R Z7848 u52 52),Z877⟩,⟨(R Z1869 u68 68),(R (R Z5561 u93 93) u109 109),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z6480,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z3864,Z7154,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4092 u109 109),(R (R Z7200 u52 52) u80 80),(R u65 Z25 65)⟩,⟨Z942,(R Z5100 u84 84),Z942,Z942⟩,⟨Z1925,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1925,Z1925⟩,⟨(R u57 Z2947 57),(R Z6555 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z297,Z4342,(R Z7398 u80 80),Z297⟩,⟨(R u7 Z1143 7),Z5210,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2097 57),(R Z5802 u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3319,(R Z6752 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4719 u63 63) u117 117) u127 127),(R Z7543 u98 98),(R Z540 u76 76)⟩,⟨Z1391,(R (R Z5327 u90 90) u93 93),Z1391,Z1391⟩,⟨Z2456,Z6036,Z2456,Z2456⟩,⟨Z3521,(R (R Z6842 u28 28) u68 68),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5001 u63 63) u127 127),(R (R Z7745 u28 28) u98 98),(R u7 Z722 7)⟩,⟨Z1713,(R Z5460 u117 117),Z1713,Z1713⟩,⟨Z2662,(R Z6304 u80 80),Z2662,Z2662⟩,⟨Z3738,Z6988,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4162 u84 84),(R Z7225 u52 52),(R u1 Z41 1)⟩,⟨Z1023,(R (R Z5123 u84 84) u117 117),Z1023,Z1023⟩,⟨(R (R Z1971 u98 98) u110 110),(R Z5659 u117 117),(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨(R u57 Z3020 57),Z6636,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4419 u63 63) u93 93) u127 127),(R Z7428 u80 80),(R u71 Z329 71)⟩,⟨Z1203,Z5235,Z1203,Z1203⟩,⟨Z2206,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z2206,Z2206⟩,⟨Z3353,(R Z6775 u68 68),Z3353,Z3353⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R (R Z4917 u84 84) u117 117),Z7581,(R (R u12 Z570 12) u28 28)⟩,⟨(R u126 Z1541 126),(R Z5352 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z6112 u80 80),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3572,(R (R Z6867 u52 52) u68 68),Z3572,Z3572⟩⟩,⟨⟨(R u12 Z776 12),(R (R Z5032 u109 109) u117 117),(R Z7767 u28 28),(R u12 Z776 12)⟩,⟨Z1790,(R Z5495 u117 117),Z1790,Z1790⟩,⟨Z2735,Z6360,Z2735,Z2735⟩,⟨Z3787,(R Z7045 u98 98),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4210,(R Z7256 u28 28),(R u12 Z152 12)⟩,⟨Z1079,(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),Z1079,Z1079⟩,⟨(R u71 Z2007 71),(R (R Z5717 u107 107) u109 109),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3106,Z6708,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z370 71),Z4528,(R (R Z7463 u80 80) u98 98),(R u71 Z370 71)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5266,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u106 Z2280 106),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3427,(R Z6795 u68 68),Z3427,Z3427⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4943 u90 90) u107 107),Z7623,(R Z647 u109 109)⟩,⟨Z1606,(R (R Z5383 u90 90) u107 107),Z1606,Z1606⟩,⟨(R Z2582 u52 52),Z6180,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3617,Z6888,Z3617,Z3617⟩⟩,⟨⟨(R u65 Z849 65),(R Z5060 u84 84),(R Z7828 u52 52),(R u65 Z849 65)⟩,⟨Z1829,(R (R (R Z5531 u63 63) u93 93) u127 127),Z1829,Z1829⟩,⟨(R u126 Z2815 126),Z6432,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3832,Z7084,Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z262,(R (R Z4279 u90 90) u107 107),(R Z7288 u52 52),Z262⟩,⟨Z1115,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1115,Z1115⟩,⟨(R u56 Z2047 56),Z5741,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u62 Z3182 62),(R Z6732 u68 68),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4635 u109 109) u117 117),Z7497,(R u65 Z431 65)⟩,⟨Z1368,Z5298,Z1368,Z1368⟩,⟨(R u62 Z2362 62),(R Z5976 u68 68),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3469,(R Z6818 u68 68),Z3469,Z3469⟩⟩,⟨⟨Z683,(R Z4968 u93 93),(R Z7696 u28 28),Z683⟩,⟨(R Z1658 u80 80),(R (R Z5422 u93 93) u107 107),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2634 u52 52),Z6240,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3663,(R Z6933 u80 80),Z3663,Z3663⟩⟩,⟨⟨Z885,(R (R (R Z5079 u84 84) u90 90) u107 107),(R Z7852 u52 52),Z885⟩,⟨Z1874,(R (R (R Z5571 u63 63) u93 93) u127 127),Z1874,Z1874⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6495 u28 28),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨Z3874,(R Z7165 u52 52),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3879,Z7184,(R u1 Z11 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5086 u84 84) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1888,(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),Z1888,Z1888⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),Z6512,(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨Z270,(R Z4308 u90 90),(R Z7293 u80 80),Z270⟩,⟨Z1123,(R Z5195 u90 90),Z1123,Z1123⟩,⟨Z2067,(R (R Z5752 u63 63) u127 127),Z2067,Z2067⟩,⟨(R u126 Z3199 126),(R (R Z6738 u28 28) u68 68),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u12 Z454 12),Z4654,(R Z7512 u28 28),(R u12 Z454 12)⟩,⟨Z1375,(R (R Z5306 u63 63) u127 127),Z1375,Z1375⟩,⟨Z2403,(R Z5996 u68 68),Z2403,Z2403⟩,⟨Z3491,(R (R Z6827 u52 52) u68 68),Z3491,Z3491⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),Z4980,Z7714,(R (R Z702 u80 80) u110 110)⟩,⟨(R u1 Z1674 1),(R (R (R Z5430 u63 63) u93 93) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2645,Z6260,Z2645,Z2645⟩,⟨Z3689,Z6955,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4127 u84 84) u90 90),(R Z7205 u28 28),(R u65 Z30 65)⟩,⟨(R Z967 u84 84),(R (R Z5110 u84 84) u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1935,Z5633,Z1935,Z1935⟩,⟨(R u121 Z2957 121),(R Z6572 u98 98),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4376 u93 93),(R Z7406 u80 80),(R u7 Z314 7)⟩,⟨Z1182,(R Z5218 u117 117),Z1182,Z1182⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3325,(R Z6757 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z4732 u63 63) u127 127),Z7551,(R u12 Z547 12)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5333 u90 90) u93 93),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2469,Z6056,Z2469,Z2469⟩,⟨Z3534,(R (R Z6847 u28 28) u68 68),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z746 71),(R Z5008 u117 117),(R Z7751 u28 28),(R u71 Z746 71)⟩,⟨(R Z1734 u42 42),(R Z5476 u107 107),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2695,(R Z6324 u80 80),Z2695,Z2695⟩,⟨Z3759,Z7003,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4174 u84 84) u117 117),(R Z7240 u98 98),(R u65 Z67 65)⟩,⟨Z1044,(R (R Z5140 u84 84) u109 109),Z1044,Z1044⟩,⟨Z1977,(R (R (R Z5679 u63 63) u107 107) u127 127),Z1977,Z1977⟩,⟨(R u57 Z3034 57),Z6656,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4450,(R (R Z7442 u52 52) u80 80),(R u7 Z336 7)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),Z5245,(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨Z2247,(R Z5843 u117 117),Z2247,Z2247⟩,⟨Z3376,(R (R (R Z6783 u28 28) u68 68) u80 80),Z3376,Z3376⟩⟩,⟨⟨Z606,Z4926,(R (R Z7589 u28 28) u98 98),Z606⟩,⟨Z1564,(R Z5361 u90 90),Z1564,Z1564⟩,⟨(R u57 Z2516 57),(R Z6132 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3593,(R Z6874 u68 68),Z3593,Z3593⟩⟩,⟨⟨(R u1 Z817 1),(R Z5038 u117 117),(R (R Z7806 u52 52) u98 98),(R u1 Z817 1)⟩,⟨Z1814,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1814,Z1814⟩,⟨Z2772,Z6384,Z2772,Z2772⟩,⟨Z3806,Z7054,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z4250 u63 63) u127 127),(R Z7269 u98 98),(R u12 Z161 12)⟩,⟨(R Z1100 u30 30),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2018 71),(R (R (R Z5724 u63 63) u107 107) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3117,(R Z6715 u68 68),Z3117,Z3117⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4592 u107 107) u109 109),(R Z7470 u80 80),(R u1 Z398 1)⟩,⟨Z1341,(R (R Z5281 u107 107) u117 117),Z1341,Z1341⟩,⟨Z2304,Z5910,Z2304,Z2304⟩,⟨Z3437,(R Z6802 u68 68),Z3437,Z3437⟩⟩,⟨⟨Z653,(R (R (R Z4951 u63 63) u90 90) u127 127),(R Z7645 u28 28),Z653⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5390 u90 90) u109 109),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2608 u122 122),Z6200,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3632,Z6913,Z3632,Z3632⟩⟩,⟨⟨Z859,(R Z5066 u84 84),Z7837,Z859⟩,⟨Z1849,(R (R (R Z5541 u63 63) u93 93) u127 127),Z1849,Z1849⟩,⟨(R u56 Z2826 56),Z6452,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3854,Z7124,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4060 u90 90),(R (R Z7192 u28 28) u80 80),(R u1 Z17 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5090 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1897,(R (R Z5597 u63 63) u127 127),Z1897,Z1897⟩,⟨(R u57 Z2938 57),(R Z6528 u52 52),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z290,(R Z4315 u93 93),(R (R Z7354 u28 28) u98 98),Z290⟩,⟨Z1127,(R (R Z5200 u90 90) u109 109),Z1127,Z1127⟩,⟨Z2078,(R (R Z5794 u107 107) u109 109),Z2078,Z2078⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z6744 u68 68),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4672 u63 63) u127 127),Z7519,(R (R Z487 u76 76) u90 90)⟩,⟨Z1381,(R Z5314 u90 90),Z1381,Z1381⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R Z6012 u68 68),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3503,(R Z6834 u68 68),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z707 7),Z4986,(R Z7728 u52 52),(R u7 Z707 7)⟩,⟨Z1680,Z5443,Z1680,Z1680⟩,⟨Z2651,Z6276,Z2651,Z2651⟩,⟨Z3718,(R Z6961 u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4138 u84 84),Z7214,(R u65 Z34 65)⟩,⟨Z973,(R Z5115 u84 84),Z973,Z973⟩,⟨Z1942,(R (R Z5642 u63 63) u127 127),Z1942,Z1942⟩,⟨(R u121 Z2961 121),Z6592,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4390 u93 93) u109 109),(R Z7412 u80 80),(R u71 Z318 71)⟩,⟨(R u56 Z1195 56),(R Z5224 u93 93),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u122 122),(R Z5818 u109 109),(R (R u106 (R Z2186 u98 98) 106) u122 122),(R (R u106 (R Z2186 u98 98) 106) u122 122)⟩,⟨Z3333,(R Z6761 u68 68),Z3333,Z3333⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z4907 u84 84) u93 93),Z7561,(R u12 Z553 12)⟩,⟨Z1458,(R (R (R (R Z5339 u63 63) u90 90) u93 93) u127 127),Z1458,Z1458⟩,⟨(R Z2478 u64 64),Z6076,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3550,(R (R Z6859 u68 68) u98 98),Z3550,Z3550⟩⟩,⟨⟨(R Z754 u80 80),(R Z5024 u107 107),(R Z7759 u28 28),(R Z754 u80 80)⟩,⟨Z1767,(R (R Z5484 u109 109) u117 117),Z1767,Z1767⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6336 u80 80),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3764,Z7024,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4186 u63 63) u84 84) u127 127),(R (R Z7249 u28 28) u98 98),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1070 u87 87) u93 93),(R (R Z5144 u84 84) u117 117),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R u7 Z1987 7),(R Z5689 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3069 u107 107) u127 127),Z6673,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u7 Z340 7),Z4486,(R (R Z7448 u28 28) u80 80),(R u7 Z340 7)⟩,⟨(R u57 Z1244 57),Z5251,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u12 Z2251 12),(R Z5853 u117 117),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3384,(R (R Z6787 u68 68) u80 80),Z3384,Z3384⟩⟩,⟨⟨Z618,Z4931,(R Z7593 u28 28),Z618⟩,⟨(R Z1579 u63 63),(R Z5366 u90 90),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2541 121),Z6148,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3608,(R (R Z6879 u52 52) u68 68),Z3608,Z3608⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5046 u63 63) u127 127),(R (R Z7813 u52 52) u98 98),(R u1 Z827 1)⟩,⟨Z1818,(R (R Z5513 u93 93) u109 109),Z1818,Z1818⟩,⟨(R u62 Z2781 62),Z6404,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3824,(R (R Z7072 u28 28) u80 80),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4260 u90 90) u93 93),Z7275,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,(R Z5176 u84 84),Z1105,Z1105⟩,⟨(R u71 Z2023 71),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3121 u122 122),(R Z6720 u68 68),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4602 u107 107),(R Z7483 u80 80),(R u65 Z418 65)⟩,⟨Z1358,(R Z5287 u109 109),Z1358,Z1358⟩,⟨Z2316,Z5942,Z2316,Z2316⟩,⟨Z3446,(R (R Z6808 u28 28) u68 68),Z3446,Z3446⟩⟩,⟨⟨Z665,(R Z4958 u109 109),(R (R Z7689 u28 28) u98 98),Z665⟩,⟨Z1639,(R Z5406 u90 90),Z1639,Z1639⟩,⟨Z2613,Z6216,Z2613,Z2613⟩,⟨Z3642,Z6920,Z3642,Z3642⟩⟩,⟨⟨Z871,(R Z5071 u84 84),(R Z7844 u52 52),Z871⟩,⟨(R (R Z1866 u68 68) u98 98),(R (R Z5557 u93 93) u107 107),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨Z2838,Z6468,Z2838,Z2838⟩,⟨Z3861,(R Z7147 u98 98),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4076,(R Z7197 u80 80),(R u65 Z21 65)⟩,⟨Z935,(R Z5096 u84 84),Z935,Z935⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5618 u107 107),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u57 Z2944 57),(R Z6548 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z294,Z4322,(R (R Z7375 u52 52) u98 98),Z294⟩,⟨(R u7 Z1137 7),(R Z5206 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2082 u120 120),(R (R Z5798 u107 107) u117 117),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z6749 u68 68) u80 80),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z4707 u63 63) u127 127),(R Z7524 u28 28),(R u12 Z499 12)⟩,⟨Z1388,(R Z5321 u90 90),Z1388,Z1388⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z6023 u52 52) u68 68),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3512,(R (R Z6839 u28 28) u68 68),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z716 7),(R Z4994 u109 109),(R (R Z7742 u28 28) u98 98),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),(R Z5455 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2659,Z6292,Z2659,Z2659⟩,⟨Z3733,(R Z6980 u52 52),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4147 u84 84),Z7220,(R u1 Z38 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5120 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1954,(R Z5655 u109 109),Z1954,Z1954⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6620 u98 98),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4408 u93 93) u117 117),(R Z7419 u80 80),(R u71 Z324 71)⟩,⟨(R u56 Z1200 56),(R (R Z5231 u93 93) u117 117),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2196,(R (R (R Z5827 u63 63) u109 109) u127 127),Z2196,Z2196⟩,⟨Z3341,(R (R Z6769 u28 28) u68 68),Z3341,Z3341⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z4913 u84 84) u109 109),(R Z7566 u52 52),(R u12 Z561 12)⟩,⟨(R Z1469 u30 30),(R Z5345 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2501 u110 110),Z6100,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3568,(R Z6864 u68 68),Z3568,Z3568⟩⟩,⟨⟨(R u12 Z771 12),(R Z5029 u109 109),(R (R Z7764 u28 28) u52 52),(R u12 Z771 12)⟩,⟨Z1782,(R Z5490 u117 117),Z1782,Z1782⟩,⟨Z2723,Z6352,Z2723,Z2723⟩,⟨Z3780,(R Z7038 u80 80),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4199 u93 93),(R Z7253 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R Z5158 u84 84) u107 107),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u7 Z1995 7),(R (R Z5701 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6688,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4510 u63 63) u127 127),(R (R Z7452 u28 28) u80 80),(R u7 Z344 7)⟩,⟨(R u57 Z1251 57),Z5261,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u12 Z2261 12),(R (R Z5862 u63 63) u127 127),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3390,(R (R (R Z6791 u52 52) u68 68) u80 80),Z3390,Z3390⟩⟩,⟨⟨Z625,(R Z4937 u90 90),(R Z7608 u98 98),Z625⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z5371 u90 90),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2560,Z6172,Z2560,Z2560⟩,⟨Z3613,(R (R Z6883 u52 52) u68 68),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5057 u84 84) u90 90),Z7824,(R u65 Z843 65)⟩,⟨Z1823,(R (R Z5524 u93 93) u109 109),Z1823,Z1823⟩,⟨(R u62 Z2789 62),(R Z6420 u98 98),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3828,(R Z7078 u80 80),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4268 u90 90),Z7284,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1112,(R Z5181 u84 84),Z1112,Z1112⟩,⟨Z2041,Z5736,Z2041,Z2041⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6728 u68 68),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4619 u63 63) u107 107) u127 127),(R Z7491 u28 28),(R u65 Z427 65)⟩,⟨(R Z1363 u28 28),(R Z5294 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2351 62),(R Z5964 u68 68),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3454,(R Z6814 u68 68),Z3454,Z3454⟩⟩,⟨⟨(R Z676 u30 30),Z4964,(R Z7693 u28 28),(R Z676 u30 30)⟩,⟨(R Z1655 u80 80),(R (R (R Z5417 u63 63) u90 90) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2630,(R Z6228 u52 52),Z2630,Z2630⟩,⟨Z3651,(R Z6930 u52 52),Z3651,Z3651⟩⟩,⟨⟨Z879,(R (R Z5075 u84 84) u90 90),(R Z7849 u52 52),Z879⟩,⟨(R (R Z1870 u68 68) u98 98),(R (R (R Z5562 u93 93) u109 109) u117 117),(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z6484,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,⟨Z3866,Z7155,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4096,(R Z7201 u80 80),(R u65 Z26 65)⟩,⟨Z943,(R (R (R Z5101 u63 63) u84 84) u127 127),Z943,Z943⟩,⟨Z1926,(R Z5625 u109 109),Z1926,Z1926⟩,⟨(R u57 Z2948 57),(R Z6556 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z298,Z4344,(R Z7400 u80 80),Z298⟩,⟨(R u7 Z1145 7),Z5211,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2099 57),(R Z5805 u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3320,(R Z6753 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z4720 u63 63) u117 117) u127 127),(R (R Z7544 u52 52) u98 98),(R (R Z541 u76 76) u107 107)⟩,⟨Z1392,(R (R Z5328 u90 90) u93 93),Z1392,Z1392⟩,⟨Z2458,Z6040,Z2458,Z2458⟩,⟨Z3524,(R (R Z6843 u28 28) u68 68),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z723 7),(R Z5003 u107 107),(R (R (R Z7746 u28 28) u52 52) u98 98),(R u7 Z723 7)⟩,⟨Z1715,(R (R Z5463 u63 63) u127 127),Z1715,Z1715⟩,⟨Z2663,(R Z6308 u80 80),Z2663,Z2663⟩,⟨Z3741,(R Z6990 u52 52),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4166 u84 84),Z7227,(R u1 Z42 1)⟩,⟨Z1030,(R Z5125 u84 84),Z1030,Z1030⟩,⟨(R (R Z1972 u98 98) u110 110),Z5661,(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨(R u57 Z3021 57),Z6640,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4420 u63 63) u93 93) u127 127),(R (R Z7434 u28 28) u80 80),(R u71 Z331 71)⟩,⟨Z1222,Z5236,Z1222,Z1222⟩,⟨Z2207,(R (R (R Z5837 u63 63) u109 109) u127 127),Z2207,Z2207⟩,⟨Z3359,(R (R Z6777 u52 52) u68 68),Z3359,Z3359⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R (R (R Z4920 u63 63) u84 84) u127 127),Z7583,(R (R u12 Z571 12) u28 28)⟩,⟨(R u126 Z1542 126),(R (R Z5354 u90 90) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2506 u80 80) u110 110),Z6116,(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3574,(R Z6869 u68 68),Z3574,Z3574⟩⟩,⟨⟨(R u12 Z777 12),(R Z5034 u109 109),(R (R Z7768 u28 28) u52 52),(R u12 Z777 12)⟩,⟨Z1791,Z5497,Z1791,Z1791⟩,⟨Z2740,(R Z6364 u28 28),Z2740,Z2740⟩,⟨Z3789,Z7046,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4218 u107 107),Z7261,(R u12 Z156 12)⟩,⟨Z1082,(R (R Z5165 u84 84) u109 109),Z1082,Z1082⟩,⟨(R u71 Z2010 71),(R Z5718 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3107,(R Z6709 u52 52),Z3107,Z3107⟩⟩,⟨⟨Z387,(R Z4539 u117 117),(R (R Z7464 u80 80) u98 98),Z387⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5267 u63 63) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u106 Z2282 106),Z5890,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3428,(R (R Z6796 u28 28) u68 68),Z3428,Z3428⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z4944 u90 90) u109 109),Z7627,(R (R Z649 u93 93) u109 109)⟩,⟨Z1614,(R (R Z5384 u90 90) u107 107),Z1614,Z1614⟩,⟨(R Z2586 u52 52),Z6184,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3618,Z6903,Z3618,Z3618⟩⟩,⟨⟨(R u65 Z851 65),(R Z5061 u84 84),Z7829,(R u65 Z851 65)⟩,⟨Z1831,(R (R Z5534 u93 93) u109 109),Z1831,Z1831⟩,⟨(R u126 Z2816 126),Z6436,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3833,Z7091,Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z265,(R (R Z4280 u90 90) u107 107),Z7289,Z265⟩,⟨Z1116,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z1116,Z1116⟩,⟨Z2052,(R (R Z5742 u63 63) u127 127),Z2052,Z2052⟩,⟨(R u62 Z3191 62),(R (R Z6733 u68 68) u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z440,(R (R Z4636 u109 109) u117 117),Z7498,Z440⟩,⟨Z1369,(R Z5299 u117 117),Z1369,Z1369⟩,⟨(R u62 Z2364 62),(R Z5980 u68 68),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3472,(R Z6822 u68 68),Z3472,Z3472⟩⟩,⟨⟨Z684,(R (R Z4970 u93 93) u107 107),(R Z7705 u98 98),Z684⟩,⟨Z1659,(R (R Z5423 u93 93) u109 109),Z1659,Z1659⟩,⟨(R Z2635 u52 52),Z6244,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3666,(R Z6939 u80 80),Z3666,Z3666⟩⟩,⟨⟨Z887,(R (R (R Z5080 u84 84) u90 90) u109 109),Z887,Z887⟩,⟨Z1876,(R Z5575 u93 93),Z1876,Z1876⟩,⟨(R u56 Z2881 56),(R Z6496 u28 28),(R u56 Z2881 56),(R u56 Z2881 56)⟩,⟨Z3875,(R Z7168 u52 52),Z3875,Z3875⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37547 ok37547)
