import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s19430 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 105557411708980) (lf 286725) (lf 286725)) (node (lf 1564854) (lf 134701181485092) (lf 1564854) (lf 1564854)) (node (lf 1657386792662138960) (lf 118759604682840) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 14362001432)) (node (node (lf 1695879) (lf 105565330604086) (lf 1695879) (lf 1695879)) (node (lf 113263322349706) (lf 693635715602481160) (lf 113263322349706) (lf 113263322349706)) (lf 3482023) (lf 8855256896282189807644)) (node (node (lf 11476967587) (lf 123158187999296) (lf 11476967587) (lf 11476967587)) (node (lf 118211661586583) (lf 738672812193251348) (lf 118211661586583) (lf 118211661586583)) (lf 3391845) (lf 117653515960360)) (node (node (lf 130303739125901) (lf 1035951066443415642) (lf 130303739125901) (lf 130303739125901)) (node (lf 57731139018789) (lf 828759099465662500) (lf 57731139018789) (lf 57731139018789)) (lf 116553870016536) (lf 136347495776296))) (node (node (node (lf 1089541) (lf 105560230330420) (lf 1089541) (lf 1089541)) (node (lf 14161633475) (lf 138001998102598) (lf 14161633475) (lf 14161633475)) (node (lf 2056437) (lf 1071975465952804952) (lf 2056437) (lf 2056437)) (lf 16107044888)) (node (node (lf 29139004497941) (lf 125356540198966) (lf 29139004497941) (lf 29139004497941)) (node (lf 13893198023) (lf 738665112659066888) (lf 13893198023) (lf 13893198023)) (lf 3227943) (lf 112160655638556)) (node (node (lf 125905692565667) (lf 117661435084876) (lf 125905692565667) (lf 125905692565667)) (node (lf 66526426882073) (lf 999890386673778708) (lf 66526426882073) (lf 66526426882073)) (lf 3252619) (lf 112155286781992)) (node (node (lf 1369155863667154984) (lf 8855473108646722584676) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 108203214782563847118798886) (lf 882806693175001126) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 11543085080) (lf 11543150636))) (node (node (node (lf 11074183301) (lf 1117009263874179124) (lf 11074183301) (lf 11074183301)) (node (lf 125908377247941) (lf 134701315325990) (lf 125908377247941) (lf 125908377247941)) (lf 2007253) (lf 6715389547731715719196)) (node (node (lf 963870385950048390) (lf 1080980466318344250) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 14295916739) (lf 1071957875511640072) (lf 14295916739) (lf 14295916739)) (lf 3547567) (lf 1080949679992815644)) (node (node (lf 1035927981061849222) (lf 9150548947436481200212) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 190221619183690) (lf 1071938082557460500) (lf 190221619183690) (lf 190221619183690)) (lf 954848892238331932) (lf 1035933474257109032)) (node (node (lf 1387137825643986964) (lf 1103472077786349576) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66527500754985) (lf 972868785957175334) (lf 66527500754985) (lf 66527500754985)) (lf 918834384642424856) (lf 8412580083304722071596))) (node (node (node (lf 1663115) (lf 1117018059967332404) (lf 1663115) (lf 1663115)) (node (lf 14564253893) (lf 16443228264) (lf 14564253893) (lf 14564253893)) (lf 206716307161176) (lf 963856087936040988)) (node (node (lf 86321998758028) (lf 954868680159297600) (lf 86321998758028) (lf 86321998758028)) (node (lf 121510330671253) (lf 738675010679635980) (lf 121510330671253) (lf 121510330671253)) (lf 3391829) (lf 131951865233436)) (node (node (lf 1342130966025822242) (lf 14227947604) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 123709958095064) (lf 107762206703684) (lf 123709958095064) (lf 123709958095064)) (lf 85765396856856) (lf 1117010363385823272)) (node (node (lf 136902151184567) (lf 134702523580428) (lf 136902151184567) (lf 136902151184567)) (node (lf 15906676941) (lf 999917876343930928) (lf 15906676941) (lf 15906676941)) (lf 1080976068271767576) (lf 9150611975841031946284)))) (node (node (node (node (lf 1138821) (lf 123151745237044) (lf 1138821) (lf 1138821)) (node (lf 12953567408) (lf 16845881494) (lf 12953567408) (lf 12953567408)) (node (lf 132507124990128) (lf 909835983359918150) (lf 132507124990128) (lf 132507124990128)) (lf 123152416636952)) (node (node (lf 11879456905) (lf 8486421108292781178934) (lf 11879456905) (lf 11879456905)) (node (lf 42336231399437) (lf 666607518621007880) (lf 42336231399437) (lf 42336231399437)) (lf 3227913) (lf 85769020981276)) (node (node (lf 12013854883) (lf 125357211287616) (lf 12013854883) (lf 12013854883)) (node (lf 9076798002144061571270) (lf 82473305047060) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3408231) (lf 126450682724392)) (node (node (lf 130303739076749) (lf 16107044954) (lf 130303739076749) (lf 130303739076749)) (node (lf 1603338648727093284) (lf 972881984123240484) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 125351036780568) (lf 16643981352))) (node (node (node (lf 4630585349) (lf 954875276826345524) (lf 4630585349) (lf 4630585349)) (node (lf 11953868503918561476612) (lf 1103473179177041956) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 2023651) (lf 819740897712603164)) (node (node (lf 83418980732527781374738436) (lf 131953610063926) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040714439) (lf 7969741112153366380552) (lf 16040714439) (lf 16040714439)) (lf 3195179) (lf 8486457122796149047324)) (node (node (lf 125355399856260) (lf 123158993305676) (lf 125355399856260) (lf 125355399856260)) (node (lf 66526963769369) (lf 792714905257377812) (lf 66526963769369) (lf 66526963769369)) (lf 3449251) (lf 123151745237032)) (node (node (lf 132504104607889) (lf 9150666049822886068324) (lf 132504104607889) (lf 132504104607889)) (node (lf 135805726941383) (lf 972878685722574886) (lf 135805726941383) (lf 135805726941383)) (lf 112155286732824) (lf 100067101294636))) (node (node (node (lf 1237127) (lf 1026938369496236084) (lf 1237127) (lf 1237127)) (node (lf 8412670172895966150788) (lf 1103489672657010736) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7986798679) (lf 7895981168451274506268)) (node (node (lf 48929945329673) (lf 15033172026) (lf 48929945329673) (lf 48929945329673)) (node (lf 963886882651390098) (lf 972852293282758664) (lf 963886882651390098) (lf 963886882651390098)) (lf 3342661) (lf 1008892085552283676)) (node (node (lf 57727112241189) (lf 8412724220483030745172) (lf 57727112241189) (lf 57727112241189)) (node (lf 14832804045) (lf 101166211055654) (lf 14832804045) (lf 14832804045)) (lf 112159514787892) (lf 1035940071326973992)) (node (node (lf 1396180759362289702) (lf 1103478674856214536) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 66528037642281) (lf 101166479114282) (lf 66528037642281) (lf 66528037642281)) (lf 116553870163992) (lf 9150503889449974857772))) (node (node (node (lf 1207006483456303108) (lf 15435874356) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 14497136836) (lf 134703731048522) (lf 14497136836) (lf 14497136836)) (lf 136905708437688) (lf 85769020932124)) (node (node (lf 120956816359564) (lf 8855392024062220468288) (lf 120956816359564) (lf 120956816359564)) (node (lf 9003002017000365523092) (lf 828753600296828940) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3359063) (lf 864785690750451752)) (node (node (lf 11476942986) (lf 14362034262) (lf 11476942986) (lf 11476942986)) (node (lf 1859683) (lf 118757322850384) (lf 1859683) (lf 1859683)) (lf 918820090991050776) (lf 1026943867054456872)) (node (node (lf 16644571321) (lf 134705073717260) (lf 16644571321) (lf 16644571321)) (node (lf 62129856929895) (lf 12752191592) (lf 62129856929895) (lf 62129856929895)) (lf 1008922871206674456) (lf 9150666019036560490540)))) (node (node (node (node (lf 1204359) (lf 136347495383092) (lf 1204359) (lf 1204359)) (node (lf 5033730115) (lf 16442900584) (lf 5033730115) (lf 5033730115)) (node (lf 974947) (lf 1071965570348154950) (lf 974947) (lf 974947)) (lf 1035953265466703896)) (node (node (lf 12013707411) (lf 954863183674900534) (lf 12013707411) (lf 12013707411)) (node (lf 121509793849485) (lf 101165137199112) (lf 121509793849485) (lf 121509793849485)) (lf 3244301) (lf 7896071240443822080028)) (node (node (lf 8338730055520019054755) (lf 12885770304) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9076798002144061472918) (lf 6272631656766815633428) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3391851) (lf 100059450884136)) (node (node (lf 1062944631225090188) (lf 125359358771296) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1099004218327990436) (lf 999917875538624548) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 327704) (lf 918828887084269612))) (node (node (node (lf 4630683653) (lf 1080976068271767604) (lf 4630683653) (lf 4630683653)) (node (lf 15369543875) (lf 1103489671851704356) (lf 15369543875) (lf 15369543875)) (lf 2056403) (lf 1008892084880736284)) (node (node (lf 954848892909928580) (lf 1080969471201902650) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 184725470322764) (lf 828755799051681800) (lf 184725470322764) (lf 184725470322764)) (lf 3244337) (lf 116558702215196)) (node (node (lf 56628540153895) (lf 13691076684) (lf 56628540153895) (lf 56628540153895)) (node (lf 15101272279) (lf 7453367392674450538516) (lf 15101272279) (lf 15101272279)) (lf 3219847) (lf 136347495383080)) (node (node (lf 131954281685136) (lf 9150666050922397696102) (lf 131954281685136) (lf 131954281685136)) (node (lf 1071983720075411622) (lf 7453376409769309945894) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 123151745187864) (lf 1008900880973905964))) (node (node (node (lf 145137145552900) (lf 126450683035700) (lf 145137145552900) (lf 145137145552900)) (node (lf 179227241136199) (lf 134703463465030) (lf 179227241136199) (lf 179227241136199)) (lf 16712130775) (lf 8855211860285916020764)) (node (node (lf 85772310036618) (lf 15435874362) (lf 85772310036618) (lf 85772310036618)) (node (lf 1531272257522515988) (lf 693635715870916620) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3293511) (lf 8855464061865049227292)) (node (node (lf 26940786647049) (lf 9150593983432754987092) (lf 26940786647049) (lf 26940786647049)) (node (lf 123160269340878) (lf 972874286602321968) (lf 123160269340878) (lf 123160269340878)) (lf 116557561364538) (lf 1008922871206674472)) (node (node (lf 101717107859607) (lf 1103489669972656136) (lf 101717107859607) (lf 101717107859607)) (node (lf 61030076604459) (lf 882806693846089776) (lf 61030076604459) (lf 61030076604459)) (lf 1035933474257109016) (lf 9150539918246993887276))) (node (node (node (lf 112711552966797) (lf 16107044916) (lf 112711552966797) (lf 112711552966797)) (node (lf 14497120392) (lf 134704670769240) (lf 14497120392) (lf 14497120392)) (lf 2056429) (lf 7527091322972686172188)) (node (node (lf 6510092317) (lf 963875880487796800) (lf 6510092317) (lf 6510092317)) (node (lf 1540295949653041234) (lf 828759097855049740) (lf 1540295949653041234) (lf 1540295949653041234)) (lf 3440987) (lf 1080958476085461032)) (node (node (lf 26941055131661) (lf 9150593984532266614870) (lf 26941055131661) (lf 26941055131661)) (node (lf 15504023779) (lf 101166211088422) (lf 15504023779) (lf 15504023779)) (lf 1035913683047514136) (lf 15033172008)) (node (node (lf 483357) (lf 1103478675661520916) (lf 483357) (lf 483357)) (node (lf 16108085454) (lf 108864000032838) (lf 16108085454) (lf 16108085454)) (lf 1080980466318344216) (lf 918834384642424884)))) (node (node (node (node (lf 1335443) (lf 963875879145439284) (lf 1335443) (lf 1335443)) (node (lf 14161584323) (lf 138000521707568) (lf 14161584323) (lf 14161584323)) (node (lf 811059) (lf 1071975465952673872) (lf 811059) (lf 811059)) (lf 1080990361923141656)) (node (node (lf 14161207443) (lf 8855401025763917086774) (lf 14161207443) (lf 14161207443)) (node (lf 1062962225558880396) (lf 6493992579054663139336) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3522841) (lf 864776897476165660)) (node (node (lf 55528894308389) (lf 954875278302806092) (lf 55528894308389) (lf 55528894308389)) (node (lf 66526426882133) (lf 999889287162134548) (lf 66526426882133) (lf 66526426882133)) (lf 3482023) (lf 100062672109608)) (node (node (lf 62125695672361) (lf 15033253984) (lf 62125695672361) (lf 62125695672361)) (node (lf 61029942616135) (lf 828759099599880230) (lf 61029942616135) (lf 61029942616135)) (lf 963864884028997656) (lf 1026915279751774252))) (node (node (node (lf 13221568645) (lf 1026937269984591924) (lf 13221568645) (lf 13221568645)) (node (lf 15369609413) (lf 1103478676869480486) (lf 15369609413) (lf 15369609413)) (lf 1728691) (lf 1080949679992406044)) (node (node (lf 116558702747780) (lf 112157300195386) (lf 116558702747780) (lf 116558702747780)) (node (lf 5839167571) (lf 792708308187611144) (lf 5839167571) (lf 5839167571)) (lf 3506485) (lf 8486466129995403804700)) (node (node (lf 1324114369164140578) (lf 8265105231896812109908) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 16711950553) (lf 999910177883373588) (lf 16711950553) (lf 16711950553)) (lf 9328558104) (lf 963875879145439272)) (node (node (lf 12282388643) (lf 136355548954736) (lf 12282388643) (lf 12282388643)) (node (lf 66527500755045) (lf 972868784883367974) (lf 66527500755045) (lf 66527500755045)) (lf 131948911951896) (lf 1116987273641410604))) (node (node (node (lf 79174032212100) (lf 1035951066443415604) (lf 79174032212100) (lf 79174032212100)) (node (lf 14430101703) (lf 16443490488) (lf 14430101703) (lf 14430101703)) (lf 16577650871) (lf 85765799706652)) (node (node (lf 237589) (lf 16107044922) (lf 237589) (lf 237589)) (node (lf 119311307530389) (lf 882787999732498444) (lf 119311307530389) (lf 119311307530389)) (lf 3211601) (lf 126454307012636)) (node (node (lf 10920940888539839889416) (lf 1035944469642133588) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 14967029966) (lf 118760007712856) (lf 14967029966) (lf 14967029966)) (lf 136348770959466) (lf 1117009263874179112)) (node (node (lf 105015642742935) (lf 134699302060040) (lf 105015642742935) (lf 105015642742935)) (node (lf 1630361895557480490) (lf 101166881767472) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 963882476215304216) (lf 117659287601196))) (node (node (node (lf 7527046286980775231620) (lf 7822284278442500816950) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 927853687049044106) (lf 6493884492663606050824) (lf 927853687049044106) (lf 927853687049044106)) (lf 1941725) (lf 8264961085922410414108)) (node (node (lf 2885984291) (lf 1080969471202115648) (lf 2885984291) (lf 2885984291)) (node (lf 119311441649815) (lf 909828289194442764) (lf 119311441649815) (lf 119311441649815)) (lf 3408225) (lf 3892740136)) (node (node (lf 97318390292645) (lf 125358687682646) (lf 97318390292645) (lf 97318390292645)) (node (lf 15504007331) (lf 7969741127546529169444) (lf 15504007331) (lf 15504007331)) (lf 10469212184) (lf 15301640232)) (node (node (lf 434221) (lf 134700107169812) (lf 434221) (lf 434221)) (node (lf 62129856913489) (lf 111063023288394) (lf 62129856913489) (lf 62129856913489)) (lf 1026938369496236056) (lf 1026920777309929524))))) (node (node (node (node (node (lf 548869) (lf 112155286782004) (lf 548869) (lf 548869)) (node (lf 1581121) (lf 138000119021610) (lf 1581121) (lf 1581121)) (node (lf 1657386792662138928) (lf 14899675240) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 737304)) (node (node (lf 113259362467974) (lf 7822338321638029361206) (lf 113259362467974) (lf 113259362467974)) (node (lf 1679437) (lf 6124985639985762959368) (lf 1679437) (lf 1679437)) (lf 3514795) (lf 100066027552796)) (node (node (lf 12013838499) (lf 8486529200181396406336) (lf 12013838499) (lf 12013838499)) (node (lf 135804653068487) (lf 747680011448008724) (lf 135804653068487) (lf 135804653068487)) (lf 3457381) (lf 6040223784)) (node (node (lf 97318390243469) (lf 123152416637018) (lf 97318390243469) (lf 97318390243469)) (node (lf 1603338648727339076) (lf 7969786163542802956324) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 117653515862040) (lf 868392))) (node (node (node (lf 872488965) (lf 1080969471201902644) (lf 872488965) (lf 872488965)) (node (lf 15235375299) (lf 138002266538058) (lf 15235375299) (lf 15235375299)) (node (lf 2007267) (lf 130856782774376) (lf 2007267) (lf 2007267)) (lf 16643981336)) (node (node (lf 46731190542357) (lf 8855473083357955145782) (lf 46731190542357) (lf 46731190542357)) (node (lf 14966972619) (lf 8781388844198808289288) (lf 14966972619) (lf 14966972619)) (lf 3309863) (lf 7896161312436369653788)) (node (node (lf 125905692565637) (lf 1035940071327088716) (lf 125905692565637) (lf 125905692565637)) (node (lf 66526963769429) (lf 747678908983590932) (lf 66526963769429) (lf 66526963769429)) (lf 3375481) (lf 116553870164008)) (node (node (lf 106114751766673) (lf 9150621013826612281444) (lf 106114751766673) (lf 106114751766673)) (node (lf 131407143526599) (lf 891813892429758502) (lf 131407143526599) (lf 131407143526599)) (lf 100059182432280) (lf 819749694074175532))) (node (node (node (lf 13221666949) (lf 14227767348) (lf 13221666949) (lf 13221666949)) (node (lf 117111747289221) (lf 1103478677137915946) (lf 117111747289221) (lf 117111747289221)) (lf 8121147495) (lf 7084324429206577840156)) (node (node (lf 117659959222406) (lf 14227767354) (lf 117659959222406) (lf 117659959222406)) (node (lf 14295916691) (lf 7969903241739952013320) (lf 14295916691) (lf 14295916691)) (lf 3195205) (lf 10469720092)) (node (node (lf 126456052375686) (lf 117661971955796) (lf 126456052375686) (lf 126456052375686)) (node (lf 15101305045) (lf 12751945878) (lf 15101305045) (lf 15101305045)) (lf 94567328546860) (lf 1080969471201902632)) (node (node (lf 1499191) (lf 1130493675550572552) (lf 1499191) (lf 1499191)) (node (lf 66528037642341) (lf 122056931606566) (lf 66528037642341) (lf 66528037642341)) (lf 954863182198259736) (lf 8855301941074556616748))) (node (node (node (lf 1155085) (lf 15301640244) (lf 1155085) (lf 1155085)) (node (lf 13356277897) (lf 134703328591940) (lf 13356277897) (lf 13356277897)) (lf 206716307046488) (lf 1008892084880834588)) (node (node (lf 120956816408724) (lf 8412670166292385923136) (lf 120956816408724) (lf 120956816408724)) (node (lf 9003002018649834406084) (lf 747682209934393356) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3473749) (lf 136349911810076)) (node (node (lf 94569476931722) (lf 9150666041026793046100) (lf 94569476931722) (lf 94569476931722)) (node (lf 15101313244) (lf 972886381230227526) (lf 15101313244) (lf 15101313244)) (lf 819740897712504856) (lf 14362001448)) (node (node (lf 136352328261814) (lf 1103489670241091596) (lf 136352328261814) (lf 136352328261814)) (node (lf 15906676909) (lf 972874283515314224) (lf 15906676909) (lf 15906676909)) (lf 1117004865827602456) (lf 125355869110316)))) (node (node (node (node (lf 1204357) (lf 126450682773556) (lf 1204357) (lf 1204357)) (node (lf 12953518256) (lf 138002266505290) (lf 12953518256) (lf 12953518256)) (node (lf 132507124990128) (lf 8781560015069509140550) (lf 132507124990128) (lf 132507124990128)) (lf 1080987063388209176)) (node (node (lf 96766755176584) (lf 8855355989767643299894) (lf 96766755176584) (lf 96766755176584)) (node (lf 44535388872717) (lf 738672811387944968) (lf 44535388872717) (lf 44535388872717)) (lf 3293449) (lf 1116978477548388380)) (node (node (lf 15235080355) (lf 1035933474525855808) (lf 15235080355) (lf 15235080355)) (node (lf 8191327264458147414166) (lf 738675011216506900) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3457383) (lf 131948911951912)) (node (node (lf 792728653582860428) (lf 16643981402) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130307497435301) (lf 882795693897973796) (lf 130307497435301) (lf 130307497435301)) (lf 126450682626072) (lf 819749693805723692))) (node (node (node (lf 1409392645) (lf 963882476215304244) (lf 1409392645) (lf 1409392645)) (node (lf 11953940561512599404548) (lf 1103478676735262756) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 2023635) (lf 864776894657396764)) (node (node (lf 117108525670547) (lf 954868679756480570) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040845519) (lf 999890385868472328) (lf 16040845519) (lf 16040845519)) (lf 3309867) (lf 954848890023739420)) (node (node (lf 1026915284114751620) (lf 9150611993433217990732) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 123709622509781) (lf 972878684514615316) (lf 123709622509781) (lf 123709622509781)) (lf 3473785) (lf 126450682773544)) (node (node (lf 105564995944592) (lf 131956697071716) (lf 105564995944592) (lf 105564995944592)) (node (lf 131407143297191) (lf 122058140074022) (lf 131407143297191) (lf 131407143297191)) (lf 116553870114840) (lf 918828887084318764))) (node (node (node (lf 1368199) (lf 1035945568885194804) (lf 1368199) (lf 1368199)) (node (lf 1630279) (lf 134701986218032) (lf 1630279) (lf 1630279)) (lf 7986798647) (lf 774704903854850076)) (node (node (lf 5972893705) (lf 1117018059967332410) (lf 5972893705) (lf 5972893705)) (node (lf 1744981) (lf 122054918340616) (lf 1744981) (lf 1744981)) (lf 3162439) (lf 8855446047466539712540)) (node (node (lf 26940786663433) (lf 8486511196778003169364) (lf 26940786663433) (lf 26940786663433)) (node (lf 14832803997) (lf 972868789044183078) (lf 14832803997) (lf 14832803997)) (lf 116557561364532) (lf 1117004865827602472)) (node (node (lf 101717107957911) (lf 1130500272620437512) (lf 101717107957911) (lf 101717107957911)) (node (lf 13282196226605860044840) (lf 1071957877793341482) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 117653516009496) (lf 112161729380396))) (node (node (node (lf 1207006484530044932) (lf 131948912394292) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 118760544960648) (lf 134703731245130) (lf 118760544960648) (lf 118760544960648)) (lf 1121531563521802424) (lf 1080949679992504348)) (node (node (lf 794653) (lf 8265105220901695832128) (lf 794653) (lf 794653)) (node (lf 9003002018649834291348) (lf 747674510937079820) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3424599) (lf 1008900880973791272)) (node (node (lf 1417261) (lf 8412724221582542372950) (lf 1417261) (lf 1417261)) (node (lf 6913040483) (lf 10067181648) (lf 6913040483) (lf 6913040483)) (lf 954848888546885656) (lf 1035951066443415592)) (node (node (lf 532539) (lf 134699570495500) (lf 532539) (lf 532539)) (node (lf 132507192058063) (lf 909834889216999492) (lf 132507192058063) (lf 132507192058063)) (lf 1026937269984591896) (lf 131952938975276)))) (node (node (node (node (lf 1204363) (lf 475188) (lf 1204363) (lf 1204363)) (node (lf 5033746499) (lf 138004682424430) (lf 5033746499) (lf 5033746499)) (node (lf 974931) (lf 122059347525706) (lf 974931) (lf 974931)) (lf 1080989262411497496)) (node (node (lf 14161191059) (lf 8855392018564662329398) (lf 14161191059) (lf 14161191059)) (node (lf 130305886871693) (lf 972859992011636744) (lf 130305886871693) (lf 130305886871693)) (lf 3293453) (lf 8265006121918684200988)) (node (node (lf 1351717) (lf 9150666030031676768320) (lf 1351717) (lf 1351717)) (node (lf 9076798001593970114710) (lf 6493992585651732906004) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3441003) (lf 918834384642424872)) (node (node (lf 1062946280693858444) (lf 1035951066711900256) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9003074083391570215076) (lf 972867686445547556) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 94561490010136) (lf 954857684640104492))) (node (node (node (lf 9463472261) (lf 1117004865827602484) (lf 9463472261) (lf 9463472261)) (node (lf 125907840311491) (lf 134701180911652) (lf 125907840311491) (lf 125907840311491)) (lf 2056371) (lf 1026906483658653724)) (node (node (lf 116558702747794) (lf 12885426234) (lf 116558702747794) (lf 116558702747794)) (node (lf 184725470445649) (lf 828759097586614280) (lf 184725470445649) (lf 184725470445649)) (lf 3309873) (lf 963856088204754972)) (node (node (lf 1324087979945549858) (lf 9150666036628746534988) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 16711885015) (lf 882786896194338836) (lf 16711885015) (lf 16711885015)) (lf 3416479) (lf 475176)) (node (node (lf 3691421747) (lf 136354877866086) (lf 3691421747) (lf 3691421747)) (node (lf 1108012517094375590) (lf 7969903258232626429990) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 125351036878872) (lf 1035922479140782124))) (node (node (node (lf 145138219294724) (lf 136347495645236) (lf 145138219294724) (lf 145138219294724)) (node (lf 13893165251) (lf 16443179088) (lf 13893165251) (lf 13893165251)) (lf 16712130743) (lf 9150359765465805717532)) (node (node (lf 10403070090) (lf 131948912394298) (lf 10403070090) (lf 10403070090)) (node (lf 1531270608053633044) (lf 7231790286609372577804) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3244363) (lf 125354795368476)) (node (node (lf 57727649128485) (lf 123159530176596) (lf 57727649128485) (lf 57727649128485)) (node (lf 15034212566) (lf 122057603072048) (lf 15034212566) (lf 15034212566)) (lf 117657073008698) (lf 1035944469373550632)) (node (node (lf 135802102669463) (lf 1130512367248523272) (lf 135802102669463) (lf 135802102669463)) (node (lf 1630363545429098570) (lf 909828291610361904) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 105560230330392) (lf 8265105209906579554348))) (node (node (node (lf 6346382602072256233604) (lf 16643981364) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1663051) (lf 134706147213416) (lf 1663051) (lf 1663051)) (lf 2056413) (lf 7822239228152575868956)) (node (node (lf 6510092313) (lf 8855401031261475225664) (lf 6510092313) (lf 6510092313)) (node (lf 119311441748119) (lf 792710507210866700) (lf 119311441748119) (lf 119311441748119)) (lf 3473755) (lf 1116987273641295912)) (node (node (lf 3020251173) (lf 123159664394326) (lf 3020251173) (lf 3020251173)) (node (lf 15369789635) (lf 118759605092440) (lf 15369789635) (lf 15369789635)) (lf 85769020735512) (lf 1035953265466703912)) (node (node (lf 532533) (lf 134702523645972) (lf 532533) (lf 532533)) (node (lf 131957436235982) (lf 1071965575314260038) (lf 131957436235982) (lf 131957436235982)) (lf 1117009263874179096) (lf 954863182198259764)))) (node (node (node (node (lf 1597587) (lf 1008911876090232884) (lf 1597587) (lf 1597587)) (node (lf 15235326147) (lf 16443179162) (lf 15235326147) (lf 15235326147)) (node (lf 679987) (lf 14899019856) (lf 679987) (lf 679987)) (lf 15435874328)) (node (node (lf 14161240211) (lf 117659958689846) (lf 14161240211) (lf 14161240211)) (node (lf 1062970472097464460) (lf 828752500516749320) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 3195173) (lf 8855301932278463594524)) (node (node (lf 55528894341157) (lf 8855392030659290234956) (lf 55528894341157) (lf 55528894341157)) (node (lf 48934106603545) (lf 738671709728833556) (lf 48934106603545) (lf 48934106603545)) (lf 3359091) (lf 1080963973643681832)) (node (node (lf 62126769446957) (lf 9150666047623862812768) (lf 62126769446957) (lf 62126769446957)) (node (lf 61029942616103) (lf 999895885439959078) (lf 61029942616103) (lf 61029942616103)) (lf 1008900880973791256) (lf 1035922479140732972))) (node (node (node (lf 10000375941) (lf 1035944469373550644) (lf 10000375941) (lf 10000375941)) (node (lf 15369674949) (lf 134702523793446) (lf 15369674949) (lf 15369674949)) (lf 9224480056518695862450) (lf 1116978477548240924)) (node (node (lf 118209782145171) (lf 13690830906) (lf 118209782145171) (lf 118209782145171)) (node (lf 6107603027) (lf 891813890416492552) (lf 6107603027) (lf 6107603027)) (lf 3522869) (lf 8855401011470265925660)) (node (node (lf 127005875298467) (lf 8412679184486756958292) (lf 127005875298467) (lf 127005875298467)) (node (lf 1117015867454570708) (lf 81370840432660) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 116557561364504) (lf 105559156588584)) (node (node (lf 12282388627) (lf 1103458883646619656) (lf 12282388627) (lf 12282388627)) (node (lf 57731273498665) (lf 91266445082662) (lf 57731273498665) (lf 57731273498665)) (lf 136347495333912) (lf 11543199788))) (node (node (node (lf 1155211) (lf 1080987063388209204) (lf 1155211) (lf 1155211)) (node (lf 15503843527) (lf 16443179112) (lf 15503843527) (lf 15503843527)) (lf 2039929) (lf 864776894657495068)) (node (node (lf 237581) (lf 16643981370) (lf 237581) (lf 237581)) (node (lf 117112149942421) (lf 909809597496770572) (lf 117112149942421) (lf 117112149942421)) (lf 3244369) (lf 1080949679992946716)) (node (node (lf 1400875) (lf 8855473099850629562452) (lf 1400875) (lf 1400875)) (node (lf 1843297) (lf 909834886935298116) (lf 1843297) (lf 1843297)) (lf 16644137080) (lf 14227767336)) (node (node (lf 9076653869361651925158) (lf 137997836943368) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16175177957) (lf 1071957878195994672) (lf 16175177957) (lf 16175177957)) (lf 1008918473160097816) (lf 8412724198492798189612))) (node (node (node (lf 1187979) (lf 7896071254737473241142) (lf 1187979) (lf 1187979)) (node (lf 927853687049044106) (lf 828739306377019400) (lf 927853687049044106) (lf 927853687049044106)) (lf 137455329968348) (lf 8412535038512355262492)) (node (node (lf 6644080675) (lf 8412724209487914467392) (lf 6644080675) (lf 6644080675)) (node (lf 135804250415255) (lf 101164465651724) (lf 135804250415255) (lf 135804250415255)) (lf 3490145) (lf 105557411659816)) (node (node (lf 97318390292621) (lf 126458199326806) (lf 97318390292621) (lf 97318390292621)) (node (lf 1035953273856082082) (lf 999890387747520548) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 94560953106456) (lf 126450951569448)) (node (node (lf 434205) (lf 134700107366420) (lf 434205) (lf 434205)) (node (lf 62129856913457) (lf 118759604551760) (lf 62129856913457) (lf 62129856913457)) (lf 1035945568885194776) (lf 1035927976698888244))))) (node (node (node (node (node (lf 548883) (lf 116553870164020) (lf 548883) (lf 548883)) (node (lf 106115691389105) (lf 16443179158) (lf 106115691389105) (lf 106115691389105)) (node (lf 1657386792259289136) (lf 130854232637544) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 1026943867054456856)) (node (node (lf 9731940489) (lf 8265060179407863906358) (lf 9731940489) (lf 9731940489)) (node (lf 44535388921925) (lf 6493920521460625080328) (lf 44535388921925) (lf 44535388921925)) (lf 3178761) (lf 864776894657544220)) (node (node (lf 15235063971) (lf 1026926275271098432) (lf 15235063971) (lf 15235063971)) (node (lf 122609976533143) (lf 101165137297428) (lf 122609976533143) (lf 122609976533143)) (lf 3506533) (lf 123151745187880)) (node (node (lf 130304007577765) (lf 15435874394) (lf 130304007577765) (lf 130304007577765)) (node (lf 1603338648727339044) (lf 792723701350400036) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 6040125464) (lf 1117024657037197352))) (node (node (node (lf 1409359877) (lf 1116998268757737524) (lf 1409359877) (lf 1409359877)) (node (lf 1613893) (lf 16846143642) (lf 1613893) (lf 1613893)) (lf 2007251) (lf 774704900767809564)) (node (node (lf 46732801155093) (lf 126456051843126) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040714443) (lf 6494001586253917896712) (lf 16040714443) (lf 16040714443)) (lf 3326247) (lf 954848888949997596)) (node (node (lf 94569074278532) (lf 112157300310092) (lf 94569074278532) (lf 94569074278532)) (node (lf 53332287332377) (lf 6494019607249497178132) (lf 53332287332377) (lf 53332287332377)) (lf 3408249) (lf 117653516009512)) (node (node (lf 132504104607917) (lf 126459138850916) (lf 132504104607917) (lf 132504104607917)) (node (lf 131407143526567) (lf 909828290939273254) (lf 131407143526567) (lf 131407143526567)) (lf 3892740120) (lf 7896026213243641315372))) (node (node (node (lf 13221798021) (lf 117653784674356) (lf 13221798021) (lf 13221798021)) (node (lf 125907840311429) (lf 134701583761450) (lf 125907840311429) (lf 125907840311429)) (lf 8121147479) (lf 7527046286976412385308)) (node (node (lf 1677893641) (lf 14362001466) (lf 1677893641) (lf 1677893641)) (node (lf 14430134467) (lf 972852292208951304) (lf 14430134467) (lf 14430134467)) (lf 3227973) (lf 8412724189696705167388)) (node (node (lf 26940786663461) (lf 1035944469373599828) (lf 26940786663461) (lf 26940786663461)) (node (lf 15101305037) (lf 972867689532555300) (lf 15101305037) (lf 15101305037)) (lf 94567328596012) (lf 1116998268757737512)) (node (node (lf 1396180759362289702) (lf 1103473177297993736) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 62129454227497) (lf 1071947978162110502) (lf 62129454227497) (lf 62129454227497)) (lf 963870381587218456) (lf 9150449846254446313516))) (node (node (node (lf 42334217805837) (lf 126450951569460) (lf 42334217805837) (lf 42334217805837)) (node (lf 14564253833) (lf 134703462613062) (lf 14564253833) (lf 14564253833)) (lf 136905775325369) (lf 1026906483658752028)) (node (node (lf 120956816408716) (lf 8486457142587358347328) (lf 120956816408716) (lf 120956816408716)) (node (lf 9003002018649834406036) (lf 738667311682322444) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3490133) (lf 94561490010152)) (node (node (lf 11544125578) (lf 131955623329876) (lf 11544125578) (lf 11544125578)) (node (lf 15101313240) (lf 111060741390410) (lf 15101313240) (lf 15101313240)) (lf 85765799510040) (lf 136347495645224)) (node (node (lf 16644513974) (lf 1103492968776024076) (lf 16644513974) (lf 16644513974)) (node (lf 15906480301) (lf 8781623053369664536624) (lf 15906480301) (lf 15906480301)) (lf 13690830872) (lf 126455380754476)))) (node (node (node (node (lf 1335429) (lf 7114014772) (lf 1335429) (lf 1335429)) (node (lf 1597507) (lf 138003206029400) (lf 1597507) (lf 1597507)) (node (lf 16175186096) (lf 108858631127110) (lf 16175186096) (lf 16175186096)) (lf 1117015860944044056)) (node (node (lf 10134659219) (lf 112162400469046) (lf 10134659219) (lf 10134659219)) (node (lf 1495239061920104516) (lf 747680010642702344) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3326217) (lf 10469457948)) (node (node (lf 12013887651) (lf 8855473088855513284672) (lf 12013887651) (lf 12013887651)) (node (lf 9076798002144061571222) (lf 747682210471264276) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3309929) (lf 136347495333928)) (node (node (lf 1062946280693907620) (lf 8855464099248444571744) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1099008066820260036) (lf 122056797192228) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 131948911853592) (lf 94561892728876))) (node (node (node (lf 2483134469) (lf 1008918473160097844) (lf 2483134469) (lf 2483134469)) (node (lf 11953940565911115702276) (lf 134702523777060) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 2023603) (lf 954848888546983964)) (node (node (lf 117108525670533) (lf 1008911876090232890) (lf 117108525670533) (lf 117108525670533)) (node (lf 62128917192781) (lf 747672311913824264) (lf 62128917192781) (lf 62128917192781)) (lf 3178801) (lf 8855392004271011168284)) (node (node (lf 125355869642884) (lf 126457528238156) (lf 125355869642884) (lf 125355869642884)) (node (lf 14564384981) (lf 122058139926548) (lf 14564384981) (lf 14564384981)) (lf 3506553) (lf 7114014760)) (node (node (lf 131954281685164) (lf 136354743648356) (lf 131954281685164) (lf 131954281685164)) (node (lf 1108016365720846534) (lf 101166210678822) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 117653515960344) (lf 954857684640153644))) (node (node (node (lf 1630343) (lf 1080981565829988404) (lf 1630343) (lf 1630343)) (node (lf 179226167271490) (lf 134701986414640) (lf 179226167271490) (lf 179226167271490)) (lf 7986667575) (lf 8264916049926136627228)) (node (node (lf 1261056275853246472) (lf 15301640250) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 48933972254741) (lf 1071931485487693832) (lf 48933972254741) (lf 48933972254741)) (lf 3211591) (lf 123155772080156)) (node (node (lf 57727649128487) (lf 1008922871877861460) (lf 57727649128487) (lf 57727649128487)) (node (lf 14832738461) (lf 122056931983398) (lf 14832738461) (lf 14832738461)) (lf 117657073008692) (lf 13690830888)) (node (node (lf 105015777091751) (lf 134702523547656) (lf 105015777091751) (lf 105015777091751)) (node (lf 13282196226605860028456) (lf 122057200042026) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 475160) (lf 7896161321232462676012))) (node (node (node (lf 95118293082253) (lf 868404) (lf 95118293082253) (lf 95118293082253)) (node (lf 13289160840) (lf 16442523728) (lf 13289160840) (lf 13289160840)) (lf 1121531563521802424) (lf 1116978477548339228)) (node (node (lf 4362313753) (lf 8412679173491640680512) (lf 4362313753) (lf 4362313753)) (node (lf 1761367) (lf 828755799320117260) (lf 1761367) (lf 1761367)) (lf 3359067) (lf 1026915279751708712)) (node (node (lf 26941055131685) (lf 8486511197877514797142) (lf 26941055131685) (lf 26941055131685)) (node (lf 7181475939) (lf 122060287426648) (lf 7181475939) (lf 7181475939)) (lf 963856087935844376) (lf 123152416636968)) (node (node (lf 483381) (lf 134700241944596) (lf 483381) (lf 483381)) (node (lf 16108085478) (lf 107764488208452) (lf 16108085478) (lf 16108085478)) (lf 1035944469373550616) (lf 100059450884148)))) (node (node (node (node (lf 1335435) (lf 918839882200645684) (lf 1335435) (lf 1335435)) (node (lf 13356277955) (lf 137999850618918) (lf 13356277955) (lf 13356277955)) (node (lf 974899) (lf 1071967769371410506) (lf 974899) (lf 974899)) (lf 1117018059967332376)) (node (node (lf 10403111059) (lf 8265105215404137693238) (lf 10403111059) (lf 10403111059)) (node (lf 1062970472097464516) (lf 82472499740680) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 3326221) (lf 8412580074508629049372)) (node (node (lf 29140078370853) (lf 8412670172889455689804) (lf 29140078370853) (lf 29140078370853)) (node (lf 1777753) (lf 828752501322055700) (lf 1777753) (lf 1777753)) (lf 3457387) (lf 1008906378532012072)) (node (node (lf 1450033) (lf 9150621011627589025888) (lf 1450033) (lf 1450033)) (node (lf 1099008066820014244) (lf 122056797388836) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 94561892663320) (lf 963864884029063212))) (node (node (node (lf 10000343173) (lf 13690830900) (lf 10000343173) (lf 10000343173)) (node (lf 125908377182403) (lf 1103500666968145956) (lf 125908377182403) (lf 125908377182403)) (lf 1859795) (lf 1035913683047612444)) (node (node (lf 116558232961156) (lf 954875276826345530) (lf 116558232961156) (lf 116558232961156)) (node (lf 1513271053890756684) (lf 7969786148149640167432) (lf 1513271053890756684) (lf 1513271053890756684)) (lf 3391797) (lf 8265105201110486532124)) (node (node (lf 1324114368224616482) (lf 131955086458956) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 15101272277) (lf 891794097059708948) (lf 15101272277) (lf 15101272277)) (lf 3383707) (lf 918839882200645672)) (node (node (lf 3959857203) (lf 1117024657037197418) (lf 3959857203) (lf 3959857203)) (node (lf 1108016365720617126) (lf 909818391173873702) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 126450682724376) (lf 94565114003500))) (node (node (node (lf 1188972293469052932) (lf 737332) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 14430036163) (lf 134704671424600) (lf 14430036163) (lf 14430036163)) (lf 16577781975) (lf 94568469331996)) (node (node (lf 1286173) (lf 868410) (lf 1286173) (lf 1286173)) (node (lf 1531272257522401300) (lf 7453151215494289850380) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3391821) (lf 1035913683316555804)) (node (node (lf 57727112224777) (lf 9150611997831264501844) (lf 57727112224777) (lf 57727112224777)) (node (lf 15034212558) (lf 118759605059672) (lf 15034212558) (lf 15034212558)) (lf 1105978) (lf 116555346772008)) (node (node (lf 105015642841255) (lf 1130514566271811592) (lf 105015642841255) (lf 105015642841255)) (node (lf 1630363545429098538) (lf 101166881570864) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1080969471201902616) (lf 8412679162496524402732))) (node (node (node (lf 7526974222789667537028) (lf 864791188308705334) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 58829979623499) (lf 693631317555904520) (lf 58829979623499) (lf 58829979623499)) (lf 2007277) (lf 7896026204447548293148)) (node (node (lf 1335331) (lf 1026926274868363328) (lf 1335331) (lf 1335331)) (node (lf 122610110881991) (lf 882806691430170636) (lf 122610110881991) (lf 122610110881991)) (lf 3318163) (lf 11543085096)) (node (node (lf 24741897609229) (lf 8486529212276024311894) (lf 24741897609229) (lf 24741897609229)) (node (lf 15369789603) (lf 6494001601647080685604) (lf 15369789603) (lf 15369789603)) (lf 1080949679992307736) (lf 1080989262411497512)) (node (node (lf 532525) (lf 138001058529300) (lf 532525) (lf 532525)) (node (lf 16040902862) (lf 111063023091786) (lf 16040902862) (lf 16040902862)) (lf 14227767320) (lf 963870381587218484)))) (node (node (node (node (lf 1597603) (lf 1026926274868150324) (lf 1597603) (lf 1597603)) (node (lf 13624729795) (lf 16845832346) (lf 13624729795) (lf 13624729795)) (node (lf 1666396739890462770) (lf 130849266532432) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 868376)) (node (node (lf 7748434236364146507923) (lf 8486511180285328752694) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8707854107422429315212) (lf 7969732104954111623176) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3309861) (lf 105563585773596)) (node (node (lf 88253503491431971867082756) (lf 116561923440716) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 66526963769431) (lf 6494001592850987663380) (lf 66526963769431) (lf 66526963769431)) (lf 3391859) (lf 12214255656)) (node (node (lf 62126769446953) (lf 131956428636256) (lf 62126769446953) (lf 62126769446953)) (node (lf 57731273252903) (lf 792724800862027814) (lf 57731273252903) (lf 57731273252903)) (lf 1026915279751708696) (lf 1080958476085526572))) (node (node (node (lf 11074117765) (lf 116555346772020) (lf 11074117765) (lf 11074117765)) (node (lf 14295801989) (lf 138001058676774) (lf 14295801989) (lf 14295801989)) (lf 2040053) (lf 10469310492)) (node (node (lf 100065692762246) (lf 963886874261880890) (lf 100065692762246) (lf 100065692762246)) (node (lf 6107619411) (lf 972878683709308936) (lf 6107619411) (lf 6107619411)) (lf 3359031) (lf 117658213859356)) (node (node (lf 100066766635142) (lf 8486466160781729382484) (lf 100066766635142) (lf 100066766635142)) (node (lf 190221619183690) (lf 972858890352525332) (lf 190221619183690) (lf 190221619183690)) (lf 85771235524636) (lf 1008911876090232872)) (node (node (lf 3557187621) (lf 137998776729608) (lf 3557187621) (lf 3557187621)) (node (lf 66528037642343) (lf 1071947978161913894) (lf 66528037642343) (lf 66528037642343)) (lf 426008) (lf 7822284272944942678060))) (node (node (node (lf 1269899) (lf 15033172020) (lf 1269899) (lf 1269899)) (node (lf 15503909063) (lf 16845832296) (lf 15503909063) (lf 15503909063)) (lf 1693419988264484952) (lf 918820090991247388)) (node (node (lf 86322065875085) (lf 7822338327135587500096) (lf 86322065875085) (lf 86322065875085)) (node (lf 121510599237781) (lf 82472767979532) (lf 121510599237781) (lf 121510599237781)) (lf 3342673) (lf 10469851164)) (node (node (lf 58827831877675) (lf 126458065109076) (lf 58827831877675) (lf 58827831877675)) (node (lf 6510288977) (lf 107762206507076) (lf 6510288977) (lf 6510288977)) (lf 85764591550488) (lf 117653784674344)) (node (node (lf 9076626847213796245654) (lf 1103472078054785036) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16175177933) (lf 7969903263730184568880) (lf 16175177933) (lf 16175177933)) (lf 1026932871938015256) (lf 9150593961442522431532))) (node (node (node (lf 1695889) (lf 8265006136212335362102) (lf 1695889) (lf 1695889)) (node (lf 113263389532298) (lf 630578721601978376) (lf 113263389532298) (lf 113263389532298)) (lf 3187075) (lf 8486322014807327686684)) (node (node (lf 2886000675) (lf 1008911876761583680) (lf 2886000675) (lf 2886000675)) (node (lf 122609976631495) (lf 101164465848332) (lf 122609976631495) (lf 122609976631495)) (lf 3514795) (lf 112155286732840)) (node (node (lf 130304007577771) (lf 14362165334) (lf 130304007577771) (lf 130304007577771)) (node (lf 1876069) (lf 747687705076613156) (lf 1876069) (lf 1876069)) (lf 3489988632) (lf 1080990361923141672)) (node (node (lf 368669) (lf 137998642249748) (lf 368669) (lf 368669)) (node (lf 62129856716849) (lf 12348883024) (lf 62129856716849) (lf 62129856716849)) (lf 1080981565829988376) (lf 1080963973643681844))))) (node (node (node (node (node (lf 548899) (lf 117653516009524) (lf 548899) (lf 548899)) (node (lf 12953567416) (lf 16845832342) (lf 12953567416) (lf 12953567416)) (node (lf 16175186156) (lf 1071964470836527172) (lf 16175186156) (lf 16175186156)) (lf 1035951066443415576)) (node (node (lf 11879456909) (lf 8412634131997808754742) (lf 11879456909) (lf 11879456909)) (node (lf 44535388921869) (lf 999880490263674888) (lf 44535388921869) (lf 44535388921869)) (lf 3211529) (lf 918820090991296540)) (node (node (lf 11476983971) (lf 8855464081656258527296) (lf 11476983971) (lf 11476983971)) (node (lf 135804653068439) (lf 972859992816943124) (lf 135804653068439) (lf 135804653068439)) (lf 3359079) (lf 125351036878888)) (node (node (lf 130304007577741) (lf 868442) (lf 130304007577741) (lf 130304007577741)) (node (lf 1603336999258325028) (lf 101166076461092) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 123151745089560) (lf 16107044904))) (node (node (node (lf 2483101701) (lf 12885426228) (lf 2483101701) (lf 2483101701)) (node (lf 55531042086981) (lf 138004682457198) (lf 55531042086981) (lf 55531042086981)) (lf 2056439) (lf 85765396955164)) (node (node (lf 46732801187861) (lf 12214681654) (lf 46732801187861) (lf 46732801187861)) (node (lf 14966972615) (lf 828753600028393480) (lf 14966972615) (lf 14966972615)) (lf 3408169) (lf 8412670146501176623132)) (node (node (lf 125355869642914) (lf 8486511192379956658252) (lf 125355869642914) (lf 125355869642914)) (node (lf 66526426865689) (lf 7969786154746709934100) (lf 66526426865689) (lf 66526426865689)) (lf 3424633) (lf 6040272936)) (node (node (lf 132503030833297) (lf 15301689444) (lf 132503030833297) (lf 132503030833297)) (node (lf 127008828350631) (lf 101166210482214) (lf 127008828350631) (lf 127008828350631)) (lf 105557411659800) (lf 8412535047308448284716))) (node (node (node (lf 1122439) (lf 1008923970718318644) (lf 1122439) (lf 1122439)) (node (lf 125908377182341) (lf 134702523875376) (lf 125908377182341) (lf 125908377182341)) (lf 8121147447) (lf 7822194192156302082076)) (node (node (lf 5972893717) (lf 737338) (lf 5972893717) (lf 5972893717)) (node (lf 14430134419) (lf 999917873659576328) (lf 14430134419) (lf 14430134419)) (lf 3293509) (lf 8486511165991677591580)) (node (node (lf 22542605918217) (lf 14227816532) (lf 22542605918217) (lf 22542605918217)) (node (lf 15101304989) (lf 90170020659236) (lf 15101304989) (lf 15101304989)) (lf 9328607284) (lf 12885426216)) (node (node (lf 170432221601842) (lf 1130494775062216712) (lf 170432221601842) (lf 170432221601842)) (node (lf 66527500738601) (lf 828759099868315690) (lf 66527500738601) (lf 66527500738601)) (lf 1008906378532012056) (lf 105564659515436))) (node (node (node (lf 1206988891270258692) (lf 1080990361923141684) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 14564237449) (lf 134703462809670) (lf 14564237449) (lf 14564237449)) (lf 136905708437720) (lf 1035913683047710748)) (node (node (lf 990878240020267148) (lf 954868681233039424) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 9002984002601856041108) (lf 6494001588452941152268) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3539285) (lf 94561892663336)) (node (node (lf 94569476931722) (lf 1080981565830021206) (lf 94569476931722) (lf 94569476931722)) (node (lf 15101296856) (lf 972888580253483082) (lf 15101296856) (lf 15101296856)) (lf 864776894657298456) (lf 737320)) (node (node (lf 136352328261814) (lf 134699570298892) (lf 136352328261814) (lf 136352328261814)) (node (lf 1957999) (lf 1071953475720249392) (lf 1957999) (lf 1957999)) (lf 963886874261880856) (lf 11543593004)))) (node (node (node (node (lf 1597573) (lf 131948912001076) (lf 1597573) (lf 1597573)) (node (lf 4765294659) (lf 16846143638) (lf 4765294659) (lf 4765294659)) (node (lf 16175169712) (lf 1071965570347958342) (lf 16175169712) (lf 16175169712)) (lf 15033171992)) (node (node (lf 10403094675) (lf 7896161326730020814902) (lf 10403094675) (lf 10403094675)) (node (lf 112713566560397) (lf 792716006916489224) (lf 112713566560397) (lf 112713566560397)) (lf 3195149) (lf 7822284264148849655836)) (node (node (lf 15235113123) (lf 126456722931776) (lf 15235113123) (lf 15235113123)) (node (lf 9076770979996205891734) (lf 6125057704176870785044) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3342697) (lf 426024)) (node (node (lf 1062946280693907596) (lf 9150612004428334268512) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1099008066820260004) (lf 90166933454884) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 136347495235608) (lf 864785690750517292))) (node (node (node (lf 4630618117) (lf 1035940071326974004) (lf 4630618117) (lf 4630618117)) (node (lf 14295802051) (lf 134702926430244) (lf 14295802051) (lf 14295802051)) (lf 2056419) (lf 963856087935942684)) (node (node (lf 85771907383428) (lf 1035933474257109050) (lf 85771907383428) (lf 85771907383428)) (node (lf 184724396580940) (lf 8781397851398063046664) (lf 184724396580940) (lf 184724396580940)) (lf 3211569) (lf 9150539909450900865052)) (node (node (lf 1368103) (lf 1117004865827848268) (lf 1368103) (lf 1368103)) (node (lf 136903762043093) (lf 101165002719252) (lf 136903762043093) (lf 136903762043093)) (lf 3187075) (lf 131948912001064)) (node (node (lf 131953275011216) (lf 15435907174) (lf 131953275011216) (lf 131953275011216)) (node (lf 1108016365720846502) (lf 1071957877524906022) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 6040223768) (lf 94564040261676))) (node (node (node (lf 1122313) (lf 14362001460) (lf 1122313) (lf 1122313)) (node (lf 179227241013314) (lf 134703329247300) (lf 179227241013314) (lf 179227241013314)) (lf 16712130791) (lf 8412490002516081475612)) (node (node (lf 10470252682) (lf 1080990361923141690) (lf 10470252682) (lf 10470252682)) (node (lf 1531272257522516036) (lf 675621317361434636) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3227975) (lf 1026906484061798428)) (node (node (lf 57727112241161) (lf 8855446078252865290324) (lf 57727112241161) (lf 57727112241161)) (node (lf 123710025162959) (lf 972870988067438634) (lf 123710025162959) (lf 123710025162959)) (lf 1105972) (lf 963886874261880872)) (node (node (lf 105015777091735) (lf 138001058430984) (lf 105015777091735) (lf 105015777091735)) (node (lf 61030076801067) (lf 1071950177185366058) (lf 61030076801067) (lf 61030076801067)) (lf 1026926274868150296) (lf 8265096202707324796972))) (node (node (node (lf 112711552835717) (lf 1117024657037197364) (lf 112711552835717) (lf 112711552835717)) (node (lf 14497136776) (lf 134706147213392) (lf 14497136776) (lf 14497136776)) (lf 136905573990584) (lf 10469408796)) (node (node (lf 6509797401) (lf 8486466149786613104704) (lf 6509797401) (lf 6509797401)) (node (lf 12618104419557713788998) (lf 7453250294686092181516) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3391835) (lf 1035922479140667432)) (node (node (lf 3288703019) (lf 8855446079352376918102) (lf 3288703019) (lf 3288703019)) (node (lf 7181492323) (lf 118757322981464) (lf 7181492323) (lf 7181492323)) (lf 1026906483658555416) (lf 1117015860944044072)) (node (node (lf 483373) (lf 1103472078591655956) (lf 483373) (lf 483373)) (node (lf 131957436235982) (lf 107764488405060) (lf 131957436235982) (lf 131957436235982)) (lf 116555346771992) (lf 864791188308672564)))) (node (node (node (node (lf 1597579) (lf 954868679756480564) (lf 1597579) (lf 1597579)) (node (lf 13624713411) (lf 138000119054378) (lf 13624713411) (lf 13624713411)) (node (lf 811091) (lf 118754235842640) (lf 811091) (lf 811091)) (lf 15301640216)) (node (node (lf 12013723795) (lf 8412679167994082541622) (lf 12013723795) (lf 12013723795)) (node (lf 990904631520952460) (lf 6125057697579801018376) (lf 990904631520952460) (lf 990904631520952460)) (lf 3227925) (lf 8486367050803601473564)) (node (node (lf 55528357437477) (lf 8486457149184428113996) (lf 55528357437477) (lf 55528357437477)) (node (lf 53332287348821) (lf 7969732111551181389844) (lf 53332287348821) (lf 53332287348821)) (lf 3457393) (lf 1035927976698888232)) (node (node (lf 35737416605737) (lf 126458870415456) (lf 35737416605737) (lf 35737416605737)) (node (lf 1892455) (lf 1071946878650482724) (lf 1892455) (lf 1892455)) (lf 954857684640038936) (lf 1008900880973856812))) (node (node (node (lf 11074084997) (lf 1008922871206674484) (lf 11074084997) (lf 11074084997)) (node (lf 14295867589) (lf 134701181108260) (lf 14295867589) (lf 14295867589)) (lf 1859763) (lf 85769020833820)) (node (node (lf 954848892909928580) (lf 1035940071326974010) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1728595) (lf 999895883426693128) (lf 1728595) (lf 1728595)) (lf 3473717) (lf 8412679153700431380508)) (node (node (lf 10847144912192706764834) (lf 136353133035596) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 16711885013) (lf 909808493958610964) (lf 16711885013) (lf 16711885013)) (lf 85771235328024) (lf 954868679756480552)) (node (node (lf 3959873587) (lf 16643981418) (lf 3959873587) (lf 3959873587)) (node (lf 62129454243941) (lf 8781559997477323096102) (lf 62129454243941) (lf 62129454243941)) (lf 7113965592) (lf 1080958476085575724))) (node (node (node (lf 145138219417609) (lf 1026943867054456884) (lf 145138219417609) (lf 145138219417609)) (node (lf 15503777987) (lf 138003206307928) (lf 15503777987) (lf 15503777987)) (lf 16577781943) (lf 819740897712701468)) (node (node (lf 1946329101) (lf 1117024657037197370) (lf 1946329101) (lf 1946329101)) (node (lf 119311307530437) (lf 666609716033650700) (lf 119311307530437) (lf 119311307530437)) (lf 3457357) (lf 8855473069064303984668)) (node (node (lf 57727649128457) (lf 125358553464916) (lf 57727649128457) (lf 57727649128457)) (node (lf 123160269340878) (lf 12349259880) (lf 123160269340878) (lf 123160269340878)) (lf 1117004867103031372) (lf 1080980466318344232)) (node (node (lf 105015642841239) (lf 134699301863432) (lf 105015642841239) (lf 105015642841239)) (node (lf 1630363545428901930) (lf 972878686393663536) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 12885426200) (lf 8855401020266358947884))) (node (node (node (lf 7527046280383705464964) (lf 12214288438) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1486246156249423938) (lf 6124949611188743929864) (lf 1486246156249423938) (lf 1486246156249423938)) (lf 2007261) (lf 819740900128636956)) (node (node (lf 2617548835) (lf 1035933474257322048) (lf 2617548835) (lf 2617548835)) (node (lf 122610110881943) (lf 891813890684928012) (lf 122610110881943) (lf 122610110881943)) (lf 3375457) (lf 100059182432296)) (node (node (lf 26941055082509) (lf 8855464093750886432854) (lf 26941055082509) (lf 26941055082509)) (node (lf 15504007363) (lf 828753601907441700) (lf 15504007363) (lf 15504007363)) (lf 1116978477548142616) (lf 1117018059967332392)) (node (node (lf 532509) (lf 1103489670777962516) (lf 532509) (lf 532509)) (node (lf 1974385) (lf 972888582535184458) (lf 1974385) (lf 1974385)) (lf 1008923970718318616) (lf 100061598367796)))) (node (node (node (node (lf 7158066364012550996100) (lf 1035933474257109044) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15235342531) (lf 16845881498) (lf 15235342531) (lf 15235342531)) (node (lf 2023669) (lf 122060287049816) (lf 2023669) (lf 2023669)) (lf 1117024657037197336)) (node (node (lf 1220629) (lf 1008906379203444790) (lf 1220629) (lf 1220629)) (node (lf 1062970472097415308) (lf 999889286356828168) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 3162407) (lf 8412634117704157593628)) (node (node (lf 88255274378863047984037892) (lf 8855401037858544992332) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 53332287348761) (lf 828753600833699860) (lf 53332287348761) (lf 53332287348761)) (lf 3506547) (lf 105557411708968)) (node (node (lf 1369129474381414440) (lf 1035953265735155812) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 61029808136231) (lf 104465954029606) (lf 61029808136231) (lf 61029808136231)) (lf 1035922479140667416) (lf 1116987273641361452))) (node (node (node (lf 13221601413) (lf 1080980466318344244) (lf 13221601413) (lf 13221601413)) (node (lf 15369543813) (lf 134701315129382) (lf 15369543813) (lf 15369543813)) (lf 2007269) (lf 774704901304713244)) (node (node (lf 117657878806662) (lf 116555346772026) (lf 117657878806662) (lf 117657878806662)) (node (lf 14430150867) (lf 101164197412872) (lf 14430150867) (lf 14430150867)) (lf 3350935) (lf 85769021243420)) (node (node (lf 126455045701766) (lf 8855401042256591503444) (lf 126455045701766) (lf 126455045701766)) (node (lf 23220412498) (lf 122055723646996) (lf 23220412498) (lf 23220412498)) (lf 85771235573788) (lf 1026926274868150312)) (node (node (lf 3557072917) (lf 137999045165064) (lf 3557072917) (lf 3557072917)) (node (lf 62129454243881) (lf 999917875672842278) (lf 62129454243881) (lf 62129454243881)) (lf 864791188308672536) (lf 864785692495446060))) (node (node (node (lf 1400971) (lf 1080989262411497524) (lf 1400971) (lf 1400971)) (node (lf 8486466157489704943750) (lf 138004682702958) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 206716307161192) (lf 954848888547082268)) (node (node (lf 121506572181645) (lf 112163071557696) (lf 121506572181645) (lf 121506572181645)) (node (lf 119311307415701) (lf 972859992280072204) (lf 119311307415701) (lf 119311307415701)) (lf 3375445) (lf 9150666010240467468316)) (node (node (lf 1342104577746755618) (lf 1080980466318524500) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 193520556769360) (lf 972885281718599748) (lf 193520556769360) (lf 193520556769360)) (lf 774704900767711256) (lf 1008923970718318632)) (node (node (lf 9076653868811560468630) (lf 1103478675124649996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16175177901) (lf 972874282441506864) (lf 16175177901) (lf 16175177901)) (lf 1035940071326973976) (lf 8855464070661142249516))) (node (node (node (lf 1695883) (lf 8412580088802280210486) (lf 1695883) (lf 1695883)) (node (lf 112163810721930) (lf 675621317092999176) (lf 112163810721930) (lf 112163810721930)) (lf 3318163) (lf 819740901202378780)) (node (node (lf 11208532131) (lf 8855446067257749012544) (lf 11208532131) (lf 11208532131)) (node (lf 122609976631447) (lf 1071933684510949388) (lf 122609976631447) (lf 122609976631447)) (lf 3375461) (lf 116553870114856)) (node (node (lf 95119232770189) (lf 131955757547606) (lf 95119232770189) (lf 95119232770189)) (node (lf 57731139264549) (lf 8781397866791225835556) (lf 57731139264549) (lf 57731139264549)) (lf 105557411561496) (lf 1117019159478976552)) (node (node (lf 1573055) (lf 16845586582) (lf 1573055) (lf 1573055)) (node (lf 62129454063665) (lf 122060287705176) (lf 62129454063665) (lf 62129454063665)) (lf 1117010363385823256) (lf 12214255668))))))
set_option maxRecDepth 524288 in
private def p19430 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14d428d45078a6a141a25fc4bf0a1d137625f84dc899312fc26444f589ea143224ec4f50939130e29884c2893714c424d441d8a3e107228dc51b0839058e02f816288db10f423649d38082311a03cc05b00f101de02d8076871f10fc1c7413d809604f213dc06104f509fe030827e8283012c0a0413f809604fa0a1c04b0285059e02f816685cb110417240bd809202f2061c049018501d602d807480e7016c03940c18092030205fc049017d0e3621f838c872b10fc1ca4391887e0e421c9c43f07250bae22082ea85cf110417342e388820b8a174c44105d111a621e846888d710f423540d180ba034202cc27300b105a602f8168802300444e949db889e317a4eac01113a9272e00889ca938f00444e349bd802226f24dfc011137d273e00889da89a3012464344a9859a170a219cca109510c161f2829484bf013412f4059941210cc213805918f6337202cca09040228242688c8d139e0224182805f00b205a2182c427086613440ee8a25060a337c51349cf88fa13466458a088947006c124447d8022273a140c1191861073607f81288343097418741658066011c64440d3806e312a02cc00d00b1004650480d3040207640b281a113fe134415180108343034c64c8a0882cb28240698201039a07fc10581651412034c10081d9192a004450184d10556284a0b2ca09143a034e251806102ca034c00d8281054613420b2c4a300c232d45048a151432068450b81ff040205a410181c3003a059414041a1996a286450a814b094631145108273141206845098c8308fa329a0d0ca09054a07fc10083f10406070c1fb81a08947128c02e80d3003205a42518c7b1412283c5098a03943e280c1e88a0a941f32d465484d198f6283a251ccb51412285450c814b0946017c640816902d607fc10080f51921128e0a58a231412289c50b81ff0402080c0e181a118fa0fdc25183f107da13d4154839709a2333c5104cdf855632c250ec201039a287266ec1ff040208140ee4cb5941210cc21381ff0402081465a81dc802311cc0084cdb82aa014a008c05d019e034c008808f0106021c0744c8f899612120b2c14b00fe05a40b280f502d6323a13ec06104f933660d3808299af0cc41b34cd580c20a02658c42f084e32c2669c15100a53346011806a895b0fa436c41a1829606842568c7c999f084c1274cb187660fd2513ca1f1962289a666c48909b5332e01380528a3b14cc28e841c999300a40284cc38202330a663c04905ee02fa262c52109893316080818e82ff00f40bf81010249325602f8c949987017c0bc8166998307341044c9781fe325a65bccb7141932fe0208cac997b019c0288cbb8912124265cc2bd067d234e15d82ce90d721ac0f688d2989307b43da4689808e00d462444ab89ba12fc24a4493895613d424945ef83da1a2223fc05b010e060c23f45b78bde16dc41e80a30cd117be2f780a1014a1aaa2f7c5ef014e15ca65bc0cb137931be15d832718dd120e24184e4943f287c46a44ef8a6613ba50fc1ed10d9149e29485269413287c63d8a08996b31ec50e44e18a661382659c02900a532c650b83d1144532a623882ab195132be0478c72995b03fc0924cab83e21ee2654c40f07e104b6024812c9407285c63d8a02993b07b43d044a18a4212824e1c1450296270a244c5210911274e4ea8c4513a5123e298848e99072854511839f188a288224fc41d190613fa23fc03d00e50c16153830488fb127c251847d08fe12142688c9d00a5133e29084ce994f03f409a4305860a0d62652c2870bc1328e033819f091e328629884ae993f00d402c44b388fe12ca64ec003049d326e01e8124993307fc10081cd0415325e02581cd027932560838168992704644b54c918386080c6474c85990a127a647c19f095a04ca297c52f093d132e29784ca819f01740674c8d8866109c024804b03ba0802645c20503fd32260428058990f023405e4c858a5e1212641c5350a35320602f8164987b018461e4c7f88fe128a288c5330a2104b60e780bc824f049c006812c98f7017463d4c7d81fa04ca63dc09501a5284e509820098f3012c07f813c8a2f012c07f813e8903120428b4c778112082c0ff4a5f801e00740924a1394be284a63ac4730862108411d82e298e701740694a5f839e297a638c441046e0d2417141098212042c21d4467887a0cdc2334c6f85a231b627284610907120c2964c6b8a4a12d629984b498d3114c21e81e108d5319e61f801e897b14d425e479983e61e62632c2bb05a1318e228843d0666119a630c4df09db14d42764c5f887a119a62ec4df09d314d42744c5b841231660d4808298af006400d837a82c7043c0b14c55889a0c7c1784c53885e108c6194c51887e0e3423c82e2989f0ae41674c4d80be04040b14c4b808e31260448058988f02440574279843a09e2622c061054208741404c43811a02ba620c0af003204a2256c49f0a5e12b2040c07f0102007a61fc103020a10ea61ec2a3050130ee22883529873101c61bc2ab010530d604982c888db113c236446f808e0162058c08d01610c4621e846e84f30184150827886170c44215830a98670d3423d43d784ea0f5a618c45f070a30be29285018a661402616c275068130ae222832108c130a6614894f063225ba614c31d064624fa613c2c10586007a612c2bd0679) (ReplayFast.packedGroup 6 0x9146e4c1230725371e0d28db28d27371c0fd81f30d25371e33181f710353716292845c8ccb20740fb8664904320840fd81f30d1d208632f81f7102d19a633481f71041370e07985609b83203c0f8866a9b7f023c05b4dbd863a179a2b2c1ed0ac936ee08081289b73143c5ae45ef83f617ba342c1f303f607b4342469983e607ec34c465983ee07ac32c4db783d61be26dac1e314a9203640681f10cd1355e1dc8d569a7f11d469f4545878215121d1c2a9074535562208d5485e30ae41784ca9805632a26d9c3dd081d32f60118cbc9a7b0d0c69e4d8180563602540c34d1501359e04a8d669b63025405e4daf855a0d7a615cdab090630aa6d6c33506cd36ae0528c5c8a77046429d4da9865a0b8a6d3c42b18bd369619c8366894f0eec08b815982b2344428084a69b47006400581289a5303fc0a04cad880a34a42314139806e32b207ec0fd0271368602080b69b3f2fe460283d1179136760fd81fd0f3d366e1a182e49b33112422289b29b2f115c1b883ac9b2b0d741594c91810a3242058c0350161364e1bc801e9b23041c0b3464f9b22364c31f81190c9d364e08a81170cc9364631286330236189a6c7c3471af1254618d831f064225426abc44306d6355c22f4d779aee117a6c6c34d01d1362e1a482e89b13109420f83129b0f04941c94d85859210ea6c1c1f7033d360606b806894430d145104d7f886a0ba26bec349057e0ba26bdc52b08c512be22284608937126c2574d7987be11ea4eac05913a935de286852299f70dc41c74ab9886a10a418743b595722ab21d8c3b508520ec2540c3e519f529d654080d714e935d61ed838c9ae708ac261848688a7114c0f08468893f06cc1b58d110896127a6b8c4c304512ca60628b049573051455c44f789ee3152542cb29150a053c58e4d6f8296051c5c04d6d87c60e526b5c371076513de27484f69ad311bc006813c9acf0be405f4d6586960b8a290c52109b5134e26284d29ac701f41fa4d61842e09ea6afc10902793576111843a9ab700340574d598086092416f826e907307cc40746a786620d82279c50f09e517ae41c85eb0ade029435345eb8142029c2f548398b66199405188389aaf149428083829aab0afc22c843a9aa70cdc6384d51883207026a7c36d070531ae1a38362882b0f0c20a8503070a104420c845f18d6070220ac4b70a56070420a845e94270fb45094d4d8232070425b84b90a0613941c2841705a1352e23c80e501c600ec03b4d4986e20e325aec3e906de0f4a56ec231047e007a251c00b0945151e01f80788a8b04c45d645438a86151c2a24ad996ba2b741428ad896bb0a1c1448b5c9a8f113c234454383de150a073c4e5059d017602d80130012017405a80e69a8b09d46124d43869a0a6a2a1c1ed0a8534f619a82e29a73016c02f81a51a7934d623c818e8a7f016c02e853e8a8f07e42a341a188aa06822a5c36d070915061e4845e8a7f0d1c072453d8a3214fa29dc3c5070914e61928c648a6f14dc29e8539014e14ea29ec0a30142152a29bc5370a7a02942a0453f9a6a34e429f4d3583e234d26a0c44d038d317615c831b05a10bc6226831b01460bc462e82d08a33016c009800900ba14640704d3f9942064269ec3df031d34ee0048015025134e60f6853c99a3008c0288cbb19a134de23c80e488d711442354d3583f6151a699c107027d34c601f8076821b0434087843a9a5f2bf40158b2e9a5b30bc22f4ad3850e0a145694d2b880634a6240852a9a4f008c14380689a4b010405a4d239976019a29ac0310a693486022801e9a3f0ddc219c4570875057e0cf843302bd34761cc824e9a3702540604d19830e345e04380769a2b0d3403880e890df21bc68a870d078a218268ac3c907861c1a437c86f0e160f1c42f4d13902607e43dd4d1186d60e12687c50709fd34361a182e28173023c06840b38172002c0594d0b887a317c684c42708f5341e21a838c9a0b0f6c2074d03885e11ea680cc5f08520e3a67fc4e10a020e0c20b82ce99fb10fc23d4cfb80e20a7a67cc459062533de11d8cf5857e0b9a679c23b05d533c615f82e4848309041c94cef89f20d7a628c23b18a133b611584c309b133ae292846099d30dd41b9801e99cf0cd41b04ce5834a102a671c36d07b10d0615d834099c3002c0924cdf807e01d266ec48f099932d6109824f191e014a654c0d700cd328621f8128993f00a40ab805299330d1c0744c91806601d2646c3e50539322e03e83f0991300bc145806a8747006c048809304be0e8c1d4843a990f0dec21d4c838692312e220847a988f0d2c23d4c4382ca038214ac34505293106153825e944f008c1458a2580a232ec0344a238082310a510c3dd08f528761ef819094330cb415f8c70942f0d741574a15841e0932507c135000e093a0b0c02302c1282e145806894070fdc1e649ff887a11ea29ac2cd015114ce10a825e8a63062423d4529990a31f2290c48900a5147e01b846e8927083c127421b84720f84629838c82c3019c24981608433086c10c843a8a3700d4237402d828a00b228cc0b506960392016c02d02ee328a28ac041188113f6156828c89d7012464f44d58a5213aa260c53309a9125e29084968977130425d44998982126227dc4fd09f5139627e84e48a1f146428a450b8a32142a26bc51909ad140e28c85028a1b)) (q (ReplayFast.packedGroup 6 0x1da77dc373046a0e3277cc45707653bde1ba8121071d043e08781689deb03a4072808f1a493b061ba8eee9cf3116473c4d999b323b02564cb931592051c5e041d383a610ea779cb8715fa05d45e44b2996522a42778c1ed1175318622a8c609ddf0f6c1c7440d9ac61032776c07b0355088e111827a99c3358c0d54bdd80fa06aa505c02f14152ece00c8ce095872ecc561814b17b932be0728caf01d11ec60fc87b0993b07bc64e4b079dd22c1a775c1a503253ba60628a929dcf00646394dcd817e0772459c8b303e63732718ce3110693a066398e808817102c13e4d6f88ae3b7421d4ab395662a6c6b78b769dcb205c0f688aa9dc7077404c843a9dc311646304edd83723b8217dc2fb05e610ea3d8c1ed0f612ace76e8ab29dc306ec00f4b9b87ea103255bcab71736055c5554ab7829a053c55b4edf88260b3a456c8ad10353b760a88145154d3b6e55f8bd902962eb276cc459058e06ec21d4ed78696309c00f80ab05c93b560f581f30df13b4e0f687328e3f1c7c37d4ed18e1a07cc3a24ecf83e620d2765cecb1185350e0388d4295672e646b78ab29d9b010c05a4ecb83da210a459c8b3104d3b261a389fe81230244049843a9d7b3af45cc814f156532361a68c8c9d8f07a40ed4ec5811e0392761c06d01c93b06221897a9d7f07b4398471f83da1c7a75ec14d02ae2a9a75dc34708f53ae6153826e9d6f0f1c3784eb5817a0c3a700c26f1c0211ba759c44512fd3ac622388a89d5b056c7564eaf868e0d9a756c27307b13aae0f481dc92cf0aec15c89669d53115c1d7483d907a239a753c1f31085335e1a38cd6907b07cc41e4ea5889e385a751c07d06b13a861a582e49b27115421d837786ee364a74fc3210c1d1ba60f981f90dd13a6608b8e989af735ec1c247cd863a0c8c3e64cf1865a33c274ec70f03f21bd274dc3dd053d35ee2818d7a9d330f1c6174ceb888e33aa617c45d185e152a74bc327063217da74ac44d036610724cec1470199265e4cb899c9a9b0f146a64e93878a06cc05283251a9938ee3f181f910c5388e71181f91c75388e71187a08fb307e43ec4e2b869a38aa3e1c7c310453a460f988629d1f0db41ea4e8d87d221a2745c1170af91f0e0fc87c29d1304c425344f386de112c1f483a182620e821e9c4f307a53a1e00e82c8851b09d414647998f32386e70d881c8f3307d43cc4e47857a391c65c4e85881e034c1364e83861a0c3c15383549d03038c0728e7f807602d2289c4430a262d72656c3c9033a32b273ec2ab06a139ee04c80c089ef13dc1af4e459c8a309273cc2c50875315615e8c549cef08944694e7584ea2d72739c23f072139c608982250729265e1f489969cdf0a8c13d4e6d8a56142c1d04e6b86e237ba29cc0a50a71398622a8e609cd309741374e6786e20e426f7c25d1bdd39961ed8cfa9cc70f6c1ca4e6184ba0eca716c4d709c51f2e0fc87ca886710fc1b88432904b38b44124e5f92a60ca42fa48a5888e110c4524e5d87921c3a72dc6fb03ea1b922d6c5ad0b620c8442345ad86520c742d64e59810e06ba72bc3c90782219a72ac07701d1394e03e83509ca301f40d74e4f84ea33ba6d4c2bf069636a2677ccef1849393615f8da885af10ac16b8c5e9c970da41e94ded87c237b2724c3e11865391e27884d518a9391626a84f0914f111c4534e2b87ba27fa375c11b02321baa412ce2b1049390e22b83790875390608d81190de538fe3d08e3d83fa19ba6cecd9d0cd935760fd8d5c9c77045c3874e39985e117271bc3db1a911da608a876884470f6c1114d8787b6101a672c3df19c934b66968d4e81cf039c28246438c86361a70cc11b02321ba26c3cd871c31190e0f981fb0c8538d611383409c6702941684e2d83e638b2718c1f311bd33ae0d9851d19d538be1138cfe9c5b07e43e24e2b83ea1e7a714ce290f8f07cc0fc87c69c531e84713c1f5104d389605185bc875b107c21183ac8cbf1e4c0fe865e9ad302246b44e2382321bd2322c1fb0c8938860fe86568a0f141c2914e1f8366112c2864e1d86d2044c1c7445188a2317a70dc1f90f81190e0fc86429c3318fc0fa865a9c2f0ce462f4e078886381a70ace110cbd35760fc8652844308846ae4e1399f60ec46cb8c788447007400782229b0f07dc6c34e1183f2191a707c2a50105361e0fe878e8447088c10b8d869c1b00f403a4e0b832a0632704cadd0719344608c8d1088130f9c2044e078772117a702c1190c55380e1138c4e9c0309a401c826e9bff0aec6bb48b183da22c2677c4ef19dd37f60f5880a915b07b445648b383da22ca463c1ed118d144e28985270a8137ee0d981c0950308e45404c6f814a31ba6fcc1e9145937de00d800f016937d66f9868d83da07ec3464df38cde07c44094d7786de110c6bb4df189ca1412087c10f02020e3a6f7c455075937b611c8d489bd708946a44de988360b426f3c1fb0d59379629284629bc707ec3704dcb83f61b4a34cc36d0a751a163428dca8cd31a643344de1814e02942bc4ddf854a101a630c2c708750d0615d834118c20b3a67cc2c7017633e26eeccff0a49376e02281288d2b07ec34a4281878e0a026ecc0a318dd375e00781289bab0694207440b854a102a6e9cc6d05a9374619182d49b9f068c0c94dcd83d6204a406c3e912b917be2f7880c9b9719bc0fb8826848b) (ReplayFast.packedGroup 6 0x30cc23f4a5981fe2962290c0290a412a260838c79032112760a380f7023f009c029811f093a122a09bc137004e2a22518c109027d00e601c846e9437286c5684a0f873a28c426d84cf0942283a56bc2a515092b560a58ad3000204ca569c14b00a5074e0dd809903a52b3e065805084bf0aa412f4a89990a014a542c0470112020a52cc2191a4128c61ff82b2943731ec56749f787ba352a4a4c327065225224f4c7c71c4d27765198a3105162772323c55d0be918fe22c830c8b2f165c4f48647014a18fa4f4c0a101461e4a2cbc5970abe029c2c949e595a62cca4f1c9e3166e0a2456b49e385160a1456a45218a422bca13bc28504ed0a3e21f81cc80cf019c0d28a97051e286c0d381a509d6278c21e81e9154a3b8452a49e3998e296421e81e8851f10f40d281e91409019e21e81a503d2019c50d8441034a39fc5528ee114aa29646638a0480cf069414d8067034a05ac65e80d50882278a033c28f004e10f40d2816b03d20a6c4f2806709221224029815514b5279621e80d51509278e05980d7154927860228248853710f40f489e0816f00ec05b4217807e10fc2208216851f279450d8441034a05ac58e89f9051e278c5758cbd01aa035c6d089f6851f05e45448477087e11041ef804504920a6c21f8045088205e454482490506286c0d2816b15d6334461e89e8842f085c14749e593ca2c760d2818313f310f46fc49e5834a00a41128a1b08ee0f7c1fb829f13f2279c4ee817915d62a24028848d09ba27944f44af3850a0ac24f2ce6f05620a144f249f9943606940b5843d1bf200a42208aeb00a232f424380d501ae123c6d08c8913f12bae22080c51a4a2a9250dc43d034a07a4502843d034a07a404a8a1a95cf10f46da4aa5887a07a44f94aa3856633340284a9b9dc227ca54cc4ab05612a5e21e81e913992a2600e800f1a7d2a1622080b303d203144f94a7d94fa2e1c5d68147157d29f653e814f02922a6a53ecb7702aa2a9a53cc5710d5202943334a7794fa2a1453c814d14ed2a160a7815715cd29f65798aeb14f9161e75e8eda8abb3784712866e81e305240a78aa281db03c407680f301de18aa076c73d01da18c2078c5870afe03c42ae4a83950a2a0c544814b16452a0e58e814d150505b60b68aa516ea2a5c0b68aa516ea2a627a1c6fb1c321cfa552c16d02a605540a48aa4952f053454b4f4185720c641684d078476341c69e4cf38476393250ec343066a33ca1e9c05b00be287219ec27507a60cf258ec14f02ae2c72589c17502e22c4a79fc3e518650f3601183cd00a612fc2464f3d8046328a5bac14f02ae05545ba4f3b87c6063a79cc07f06b13cde1f0838c9e6b0f7c4ff469b8cb61a6c29d862a9c7338e46a74f33846e0a7a67ec3e319f937261f182471b913cc60c88f2f810e01d277ec43f1df93cb61138d4e9a733cb442045c38b46170c05385628a8734e42a14f2d844e20ca787c01500be002402d8d3f0a8504de07b8147026d3c360fd86a28fb707dc33047698e0a215c08b87968dd71bac3b487da9927324c3af4efd8306049a770c0c71dc211042fa83230c1e0c5460a4ee1887a188a747c0f702690a3e1478248809311d42038049083e109461c808305520c226b9c47518711a9e1a786a68c270ef43094cff92960ca42f64c4786460c9c30346af8d5e0294336404d86460c9c3054049883e1094024804d061d305623b8366981700c478743a188960e825cec441188d2e1667f8dc48b3707e42cd4aa187c6064a432c3e3071d126e770801e876b04c4786416d82da0ed4550416d82da052c0a38b8482db2df40a88b9c823b1e6c405815d10c903e607c802702da05440cf849b0239134e1a58e8e84ef084413b84d3045500ce0198efc9813010c1714bb7888e15025dac2ab07e12ec61f0839495c70d2c17449b181ae2b8a4d1c02904220a246b9805290c321845c38bd9028a2eb2430c86102a605245cc4861970205345bb47f986920baa3bfc77f176a30241cf8c148eff1dfc5d88399176d1dfe1ce839b18151dce3b989a30eee1e141db877e8efb1ddc386811b0de51dd608a811710c11dce4d8877d0eea0ef43b947a79e5a1fe408a87a69e5b046408b878a8efb0ee41e1877c93630f041e383c91341268e4d889a9077e268a4d8c3bb078a26c2575c14b15d53cae0ab80569e53009c0284a8b9516032c5a24f27803202ba792c3c70c713c8e04880ae98970d0c6254f218046014278fc1ed0f6d057e07c816d02bd3c7626484949e3700dc09481251e330f8c1c646c78cf218c409886c6820f041c09e4901812a02fa150c03501690876150821d04bd1a7678b89010bae03bc34e4f179e2e1b34076860e9e2f03cc07885789e2b085c7374f1387be0632257c08d0181120e6278483095d339e1a18ce69d1f309c1714e2d86da140c2878e8f070913f618b84fd1c5a313a5f8c39f07362fc2788c50109c20e240df82d29e1f083c16682288aab08ec1f18d488a9f153c0f685549e1b06dc0e24f0b847635d2784c43708520772747ce8f0226056c0c64d7f87c635fc1c94ef787b6369611d8d48991b01c46464345868a3692122c3e5048909061f082408cb307cc32c429987c63bda14bc29908f20a5a783c03718cd3c160d180829e070fd42034f0182d206426e7c06d1b9d3bfe05d81dc9dc33b747704efd810a))) (q (q (ReplayFast.packedGroup 6 0xca418e85fc9cf302ac11a440b8176102a739c863119b07b4466485f82763be224dc0ab09351b4636881fb10bd39b622b83af1df2396612d83f09b9b2ec46e64e438da20f243194d9388f20b8a162c2c51b252b2609e8ac89c6b07ec4364bf5813e2b8a5f6c2250b770cac2dd4beb8402081a57dc071069a039257cc2bf1b252bd657d8af9050e0a1457a4af997d60a2c57c4afb95f62fd41448bec9bb706340c881b1810e06c26d8cc3f1bb5153e6d880e28937153c24d440b8a9e102a11ac54f0469191e2a786468be7153c2f94cf78a9e33da095c54f025516862a785a086ef153c1bb4d938a9e364a62dc54f18b535be2a78d6e99d3153c6744d738a9e35ca269c54f09a5389e2a78f049c4b153c76b4e138a9e3b7256ec54f15b933662a78cd8986f153c61b4c598a9e316261cc54f1871020e2a78082803f153c00f4c278a9e309a284c5110a11383e20b8c4687070f944ff40e7844e2dec208841301ce0e0a6e2ce2f1b8937961938de4893f04641dd849e9c130f9403881909bf300647434de59c5e37926f0c13b1d51377604680be9bab083c1144dc197222b1c0a38bbe9b7b05144e24db58636313a569c52f090a2b4a6d0c3bd1b4136b61f18b9c9b43110c1f489b889070c642414d9985be3b326c5c36b1cd9331e1f484008ca319440fd879c98a308e479b409b8136038a585cc5f08520e423e9c42908560cdc62847cf81463d023e6c37501fe0e3a3b4c7cd0fa60c643e746eb8dd61da2570cae11615306e23a840697cb0fe41ff8be495c3035c5704b6586860b2256dc0d715f92b660f687ac95730d7460d46cd87921b32205c459061e2ae42188439081524ae13a8e348bd31d2c49983c51255065e0cb819d0fd112ae2228cc680d70a1c15784ab00d5126e61382e8881739e424d43a78bfe17a21d2c3e90f05073656c840b16ca2b6a09cc517027203fc0e683a51e3507361d381cd18f12d961458b64874f145c09c80ff074e3c6a6adc23b02511e1647481f3107d1d1618c83230ebd066e3c286f303361d120e6c0ff1ab607326b0c07b08dd356e6cb813e827332540698139006e07341c5846f010a063a0e6c03703992c162708b049ab300f40944d5183e207b43364d4b80a6315c0128a1a99bb285466e8c889a87213c18c88428aeb24e42ba80a70b7134fe0fd864896272c4c50d4c1998320fec5ef4d2b98f60382323c3e30c8e0a6456e4d21854a3582686c2c3015d210615684048d5f0cb405946478d5e0e322aec55d0c8e1ac40508842813b02ec04e46af99d2048c1ca45f3853238222ddc2bf1a1915de2bb86af0146028442045778be615dc05385ba9a1306c40c54cff886e1b7267bc43703763822677c99b064a258a66dc1e90db9335648381f310bd33466f18dc0998f111c44d4cc583e621b216ec34b05b9283e0a68a0e997b0cd47574cb182f6396256bc06115ad27a60b589e8852b0f7414a4c67834a3c4a62bc02300a530961968cf69787116c6cc424b87be3baa02cc3b305520fc2008c2ab1962016429e824b150a0042023c0471e0d2ec60dd8ee2972b06e47214b85824e04a40808d34846b01046334077830601da095c041003e02bc692812b046a134a5bfc02719b50fae1ed83eb04b6384a5bdc22706462e125adcddd08c52d561ef8b9c876b112c1da4b39827e145c1ba838e959b06a4682469d87be069434e8eea955f113c6b58c7919f52aae036808a94f309c4299826e946306dc6a049b99a56117a4ccc3431b590c2612e8455057e0c224a8c32116a924a64d989b907d226da3dcc2391ae91b8e4a183270c011b86187808d1d6913ce1df84f28dbb28c40ee46cd833a2f62361c36b188d1af60f687b88d4300bc1148f1d00d11a76093812907be3312347c2f71201180e19a80b48bdb356413645a1886e06ec0dc8add1ae9149e05080a50d1d13c64a8837b18ae356a26ac2391761102e56c8b5a867b29e419e80a3014e16d219ec5ed014220ea177ccd5052d09ae13c826a80eb00ec03a42dd85de0d0c16e899901de187216ec2ef05ba13c413a84d485bb0d0c177833d05de03bc1a183490a4e0b7423c8315065a0d4c301860119de036434e82ad03fa2ce431085a1034a102a293c92901de1792278c34903f620d226ac1fb10a90cf60fd885c85df1b7417786d306da0d0c1a486a10d8609d43668479062a0cb435e82bd19de0cf415683e7080e1b82177c343066e1b8c1a486a10d8609d43668479065a369435e86d9057a0dbc19e831d088a0af461284f10a4e135422e839905dd27de1ef89f6953f0ab420041558a0212d46a8838481e303c45e28b97028e2b32078c0f1155e05545bf4149972a05245bd814f153d05260aa814915552e565ca8acb028e2f0a642c3df1ba9311e11383828487090c6c54c3d86e239ca463c8c710a92c1620982d092e309746b549518036003c05749399272028c052866a92731ab4050883e8fbb1fa43ee82ad0f9117fe4a885ff064e0ca449c404b80c2012c7074941988e33fa2ffc95112e2254419289408bd317a430685f3062e17fa548cb55160a032454845e9987a3a5c2f44c3d864636f252cc04b14b11fe611b87f898670f8c1c94b75885210ac62840a9892e02a259bc3191c052cce20f8d08901307bc4044b1d87ca350a575c4370852076a568c0b3165101de043803d00ee) (ReplayFast.packedGroup 6 0x4404a870703f61ab436586810646111c230852509c21d9c1f18d4919b2089462786ba909b120c4264d4583f6384242acd4510a927a60fd81f90ca919060fd89e90c81228e0fd863c8c7318e41e086d68e370254451871a9ac700446b1884d107e1c246f584829ac700446f1486783f61a023b3c7090ece0ef41e48f548ecf0044384886707821d9a689c01108b621ba368c0110da20f1c743496792ce0b3a67cc1f70cf5336e22284471131228e1e088a288ab0d0c22a4cd98532327609e897099070cb467a4c818476398a62dc23d00820baa008c011188b321445948af83da07cc4574b0d84ea1dfa186c30d04c20c4a4d8c9b116190bbe26a82390f7236cc23f837305dd30a6622826c8b170c9c2c5462583f607e431247ed8fda18940fc86268fdb07ec3f649698c4e1fb60fe86e480e700f4039401180223a741e08f508f470d2c22a4769993a344a370c6e103de07b43c546e18f4607e43f6445588aa097419682bf0dc233c2008c0111dee3202008caf90ed20d1c04a8c81087e0f6c7328d05080e31ac63c801108f51da604a8c8107b638dc7328225047e04943e6897112d21da45ffc1ef03f2204a4b4c4ab08c214942708ecb11a6313c4b44b7380fa080462d4af995de1e840fd865495df07e471e497188aa25c24f4c1f91c41203e75a818c8f3b0f94641475d8eba1e740f7880e92b7110457c415d84ea05740328aee8e0f19445b981fd0cd518ae37d81fb0c5518ce38381fb0c651f1e0478d36846708cc79b47418e821c223dbc7570782256a0fac7c713d207d43c746e7807a010407441f583ea07ac37383c90f6d1c2672b8708921b189c1e4866a8e8307cc3a083c9078224325e1c1fb0dad2dce0fc8650965702941938b648f371e6c0f7880a929f07e40f687b2809b01344a783290be11d760fc8f1e8b0b234c2c28db50eb9025639983c9012a21c41e4809503da2362460c1ed1181160e75985830c4202945954b6588c2149427084b51bd20702595c4610a4a13841c6822505a91d5e3a983bd0ead1c2e38581248e9f115c6b58e59075d16062c1874f064216022c1c319064e160a52cc6ff03da1c8a385c3710e1526160498ecc8e1704ec73647098e120ef4385494b803a252a3a1c391072a10d46c947418e821d0a2f9c3e30be525762c583bd0b191d061de874090cf1b5c0fd88669297006c0078a5f07c6077a3b3c1fb0c71160e2fe83c90b051d1661483c907d71d1478241a79e260e4204ac0951e920f6c683894b087e14f4323800b081e069c237845b190a07a423e8d8f07d625745e1876687d73d244a583eb19b125761ed8331058e02ec31f834f1e051d9e52c8767078226144ae8dd90c351d9e3ad85911bb21d9a52cc63d07821b624eac3311cd1252e7a483db012a101c207853d0b42252c0d58bdd0112358c1ed8ded1a92115c732823f04622ecc09282230f9a27546b5843304ba09845b2836692973d247a68733078223440f68868848f002c1238b2b1df610fc29e838d086a10bc2148ea8927b0cb4741473d843a3802129c07d14f1077e29e8add19d20e3204acf4907b610fc29e81df012a094c11d8f0b1df610d421784291cf22b8a18eca5f05e73d6470042a58e7a07cc382409594b2116c7a4853d0b420f6c21f8395071e08ec21a842f0852252c152831d05e6336c0f4833b012a2dca179c3db072a08ec566833b05bb3c0c20382a91c010a964a583db19f21d7a0efca591e920f6c22d825304763c2c77d8e63086a10bc21481df1eae0b720efc53d0b4210fc0ef8cda84a7296422d8f4907b624f403e8f5b054a0cec70082531eb10a9629e85a107b6116415281e91d5602ec3238bdd081d0a9603e82591c0211641ed8c851a0a101c5d98a5f0a2e034c15281df13aa0bcc5ff4f5b80fa3d241ed845b072a252c11f823108de33e419d8f5904dd33e603e853d04b230e467c4bff887e14f461f8047808e25b656e826c92970f6c29e83951d822b7249ecf4914b21d7a0efc53d0b420f6c0ef8eab040a34123afc3db1e050c763af893d063a252a3afc323063225b41e0875e900f20640f588069297252c1e08750927b24f41e0874e94b33d241ed8d4908ae39942068ef70a7a168422d8f4d03d211f452c833b074e0d4c5ff4f4d87d62b347a649d593aa3412206c263027235aa039c07308fe10327acc25f080d3d5e04680af00822caa7aac1fb0c693ad6706818e886f116415f8f1c83bf14f421b8d75008a384c7aa81de886f10dc75a4b2b8a7a0e541c7824719d12af655e80c516553d561ed8b389d6b145c0ef4ddf85de377c14b4eab9672077252cc37108ae10fc29e84331db2296475a8eaa8a8f151c01982709ea708bc7124cd98a7a0f7c66c840e9ea31f940f788d09903320474e4f4f92820f041dc89490b113d267a48e729e9b14f40414f4b83f21b9a7a4c3c70e671ccc7a3c1ed0e1d3d1603e835499030f1c71d42e99902044216ec2e705ba0ba278ec441087611cc1724f1b847a09c401a82ea9e2704e41364f07844a313a782c74f063a1d42775c16503213b8e23a840e9dbb07cc3a34edb831a35640c74ed785f2077275ec0bb015d302660482e49d6b10d41808ef89d5308d417446e38dc60c6419085f49d3f3a7c4b983290c013a7e18e8e9e9d2f08bc00f4e878c7207c43974e7f9cfe25bc190860a9cff)) (q (ReplayFast.packedGroup 6 0x116c0f385190936153c24e81f31b6e116c600833b19b234a42a28dfc8a9f116c0e38519093600440f3849d0a9e0d3400881c708b6079c3238c0100360cec13f8cd917f234a42f884470cb2151440f85d118de23da2a7c1e70c8e2d5c046854e89370d2c640864704760a64091849a893b05ac7328ec102820df46008e63170e2eb4133849d157d19662bf86fb18de1cea230c1f30cc910260fd864e83d707e42ce41c783d6218c0f981c683d7071c32c8e29038e10240f98011088e117429285110e4a07ac230465b906e37144164461900a3714401440988120044223845d0a4a14046a782251b5110260e384090cb110c60fb85608813071c008844708ba148c25e843103e6201c2d5846108ba14ac22d81e707be29746c78067081238b22d5c4470022117429288070a22116c19d865b0b56371471487250b51196e22d81e712a21a5c68d84af18851186518878d1d321be2218c34b08b6079c7148581140e2d520e3c011088e1174292850108b6079c0e386950a9610c423080b30e6e196c2d3881701462cba230c011088e1174292850110561a542a583df0f6e1182218c011088e117429281c70d221384280854b08621ce43e7c65b0b4e1f3c40b44318022111c22e85250a02353c112882b07be10c422381c70022117429285010a961186230873783f638120e3c011088e117429285011056071c22d81e71212111c22e85250a0220ac288836d0a96353c089822509560a041988ae714ae363a140cd4f044a0db42238da90e6a0a0440d881516f6205a39ac7371b8a1cd2415ce1b0a96208e70c8f43022e1e3a0e3c011088e117429184bd104620ac40e81b3038d20ae1ef801108ba149428884e10a02152c6a78725044a10c439c8819102a2cdc40b4739823206fc39b8f410e7110c662584311a79208e008845b03ce208c0fa47098e1223b2411c45b03ce00441a588018b022d5a2c5c36d088e06cc140858b0e711ede625832b14ad1b560fb86d48be3237413a88e08aeb15d449c85f08ea7175463788f8836f06dc40047458022111c22e852509c2173c40e80a518ca23d23a0c3e9153d1c9e223845d0a4a14041a58e4d044a07cc6a788628d2b1a5440e4725985e0db471c871b82260894255470991c630ac40e46ad8d5a23a234bc951095e2af22dac81f03f61a5a2d7c1f30b6a216462a885086df0dbc70f42c1866a34f4160827f03e62fdc2d482750b5d1c0e19a8d3d058209fc0f98bf7105609d44224691903207ec3484701909207ec35b40e78646039a16dc2db130918e61bc8de08b0701f42c145cb88e632ba119c373046517262388f008b0b0d247994137828e04da2c1c07f1ae51606257854e89fb03cc42344ab9c123ab4646446188c2196c2d380ef103511860fb8dc30cc50f061f0838e86330f0418c83270b950f062e4832111790ef60378043053d0d060218248848f0c541b383a683eb0cec600401180223d24255829907c607d41a08709048e0ef438d84470f6e11841e043bd8e1202541de83c90e2e111c3a9895d08c302941938b651ce21182123c53d04760d2c77d82470936007a230c4fd0e361edc23083c089fb02541de83c90e2e25743a98461888e0c9c6e941f5802202542558f4919b2155422d81f507c60d0423087451a92089427e8cdb1072230441f44fd88b602547a481f5095633641f1834108c237b46a482250aaa0f2452c858103da1cb439487210e4a13f439345818e0221b438286fd0e0613f613a84fc8957004474e83c90eb9118665e81e50c7107d67a48011012a208c0fa83e30e82341c6a4837119b2089423087850b0621c2230c09509563d241e4858108c2149427085850eb51ba63748e5a904702547a4801103ea0f8c3a0855519b23524411878519b639fc112883998da259a411cf49012a116c0f381f507920a946f6855519b20fac19d8823055a2fea411c6fd03e61cd20fac01103e91e4e5f28c188ecf0d1c7628c98813711e4238843b0122026a3abc6e50f2607bc40246e583f22b622dcc5d503e616e22c6c3350b1a2542368c6cb1162208a365c1eb10711a062e781f30b65162e25e8d408b030f241de80110b021a042c587568d5b208c61588f28d030cc4735825d1916380231cc3471bda082c31c8cfb187a346464c80e5011e02d231ccef50dce18960c18d168b1b030425782c31b350c261968308868300442c687090b1a21b43128011012a116c4378ded06e2243431c81fd0d5a0f2437f86fd0dca33641f187011a920c64112870304ea0d0231cc43f066a0d0c50e8c7516ea3c6c791458d802207ec2c68639077a0f2431a458d83f6189400886cb066a0d0c78d86810b1a390a365c1fb00221a0472186ad0792228a356c011012a1c1c66c83e31ac51a061e18f248b1b0cd42208a1d06e231d45ba8f22878318641e0858c8c4b004434083c90c4a1ab436587090aaa25a2365cd130d5b1a041e483bd1eaa1894356855513d118963128e5d0d011896008876703f61a041e183c90022025436586d10c4a33643a246d18022390a365c0950d020f240fd81f90c52111c230852509c21ab432a83e31a9218b466c8225189e18ba356c6810786372a340c0110da21a0435687070aaa1c22356c6d10d02004438381fb0aaa18e2340c0110d0220fc36880950e0e1d9c1f18d4919b2089442646818da2) (q (ReplayFast.packedGroup 6 0x3184162801e8937278c4f28b3088c3270c4e34455829e04f45df443195c2051c4d8439986e210cc238838c86ef0ddc1cd839d17e50dde5d18399175d0c865fe8bef05162bf2177cb4b02962d42160cc23179a0f4460942a58f2630845f183fd182d088e3a582750ec907de5f98baf073a30120f9c34306cd079e68f83771add071e2218940836f105c169419d9c1e3c420c8c05f00b606420c1c36d1a5a1c6c2a540ed8306079c0c180ed064e071c0ce88e703ee1aaa0cec1c7033a03b41948183036e07cc2dd82250686115467986d51aae07dc36741f39c6a1b220dbc18311fa11541a185bb121633cc11281b6838f060c0768327107a06740768329030621b40f980ed062a0d2c15f82e3044a060c47e845519e6242c0dbcd57120906760768321030633144784183836e06740c141b7833a03b419381b7038e21e40fb8672838f06dc07683290642067415282ef038e0b0411142ef90f621f4160c34319e50a960db80ed065206740088881038e088c2dd822508aa22946968cf8844707dc33c41c7864207dc33a41b781da00440ce8321064e071c43d88790f4636a44528225047634b443f419d9c52088c0db819c844706dc07683271042088c0768321036e0a9416083e31a0d0b06223801108be149428082c10b7608946a78460858307cc3ed42a5844603b419081b7054a0d0c6798690854b088c0768321036e00442238691054a1a52111c0ed06521a4c0dbc2230b7a07cc0db422381da06dc11183271d4d088e0768321036e0c541a582c104460d2c67982ef03e61532177c23b143a34f4056843509a60484619422399e6088a160c34b01da00440db8cbd0652111c22f85250a020c5411182bf05c608940f98d4f10ad088e0f985ac836f175c07683271dca03b41948321069606dc65e82c0836f06dc223801104460bba0dbc1b3036d0bbe076832911590b0667988ea854b2fb469642239212117c292836d1a5a1474112822283cf33142e940ed81da21b40f981e6850307e443641e781da24420c1c5bf03e6168a076c0ed0306071e0f987fe830703b43f781ed10e903b60768183033b0a940e340ed8306190c07682ef050103b60c186430502060c0768011088e1174295850b033a111c22e852b0a161494270862b09e616d4059845b03ce336459786910a4e1f3a0cec62b09e615542da4183830606740f985bc833b175c0c1c18308b6079c0ce82c1086206b436686e90863067416082ef81da0044223845d0a56142c76a84f303e60044223845d0a4612f44348cd9109e28c440942c1893606760ce81830022116c0f382c1035a1f0c17784310f1e06645ec4431833a0b0437d82ef888e07e43de8c6f0f7d0b06413818301da0674008844708ba14ac28582c10e8e13cc1778cd9121d0bbe223845d0a56142c27982ef07c633ec08981ed165622aa177c8e5185623ba160c4470ea623a20cec18308b6079c16082ef086212740ce84fd035a0cd45eb44fd8022111c22e80ed058210c424e81f30a56142c279855510d11276160849b83061b2a218ced505810bbe16080ed0022111c22e852309d214ac28582811c523b5427981f3069633cc2aa85af09f90b0614080ed0022111c22e852b0a161c7c2798e2907c60b046d2881e858338a41f18011088e1174295850b0e3e13cc6d288ae8503060c36840ed8d0a0a047488011088e117429282810a2207cc0768e290e4a004422388431b8a20d2076c2810022111c22e85250a02353c11280ed08b6079c21882ef058110c6008844708ba149428887251c510bbe008844708ba116c0f380ed050214942808d4f044a16ec2c68702850303b40c18011088e1174295850b0502241c39f84f3120614dc2e7845b03ce11542c688ec8503060c008844708ba1494280828105de15fa140c01101da111c22e85250a02353c112854b02260db41a3851108b6079c41584ab0502046440a8e2f102e39342c688188503111c22e85250a02353c112836d0df61cd46758223856e34f2076c0110306088c076844708ba1494280828105de0a960f98430850300440c182231e2e111c22e85250a021a54315836d0d3603bc24d42238306088c1408011088e11742928511054a00440f98e290b721a042d88725195a0ab42d442a583e615f2140c2810446116c0c18011088e079c0f98e29054a1274656886308ba149428887250cb60ab441a449d8022111c22e85250a221e1466a8dc50e4a20c2152c34b0e4e2002140c22301e60a92111c1830022111c22e85250a02088c14082ef8b9e175434c85a6850300441778011088e117429285011056144424e85370e4a0a0229bc74511c5127600881830446111c22e85250a021ab438486990b550bbe22d81e705dd126e47f88fb0d32206a177c34b18020cb44004223888e1174292850110561444291873f0df61c94140858a838f159c0fd85a68307126c0e383db08b6079c0088c010a8a341c207833117fa02cc597853703062f740d580c3150a0bbc111808715b62b445fc8afd050e15a20c1cbfd07b6103c1ad8a5d087e05ac24e81830c8e28846978afd003601ac13f8bf88a8b126c00881c70c86116c0f380ed180212742e88f170a89174677b8cd90675151622d81e71a5215142da449b838e116c0f38011093638a421f8a5d1b1d153e05680ab19d1126e7148011038e) (ReplayFast.packedGroup 6 0x1747144513923a313c49043d580760f52223c05d0d090f5e05d82db83d2144a087c1ff15d5017606c8447021e399c61e8cfb08f211c4118823b08ae0dc421f805d1ade384c16d809b01c5043e223810f04761da41f1819107ad066e21a854f15c5043e22380110ed2321408781950b4a066c2238769190a043c2d281950022071e231852b0902071a087c10f0ed1071e0e3851d03da22ec42088c88a3b21b46d08868838f23640f688708337071c4a0804d033626e2289c435085e33fa285cc05033716a41f4819a888f2be41f1844719f606940ca85ef19a2368422ec6d903e22342223caf9021f0f8c087818c880b0d2c05680e887432824102847c85ab10fc681838e82bf14ac24083a10eb903e607c81ed02bd036606c87ff03da21da06cc0ed080a036416a83e30a160044223845f0a5612041fb8cfb08b9142e642878688bb3d1c2e943a1874207b40fc87b1129e1ed43a087aa874321b407585130e821e6a06cc0d9087e0d1c1d0840585aa3a721d0c3e30ae611ea16ac0d905aa10141d084018ae636b21ebc34b1866153c6bf43a183f207b43dd42d585aa18b406c876907c610fc1d085731d76004467d84470a8214ac24085250a2216a44dc8401032a190c0c6850702b6245c1eb894485ab1da41f18cfb01b21da41f1843f0ae63aec16a8323064e18b430443a18c5a0b5418a80d91d5e013216ac76905aa30cc1b883690c7a0044223845d0a56142c292851107c618b428e83a10b52056c70589b88a3b0044223845d0a4a10140d9876905aa30cc1b4851d06e210fc1f180d90ae618f475d82bb0c821914492850712451916223801108ba14b427d8dae8c83260c283898085ab089431e80d90ed20f8c21f84050022111c2b98ebb0c5a33ec14c83ed02820b542d489b9172e05145e242d5888e1174295850b0a4a138416a88d30c82248c27989248c83111c22e852d09f606fc5be81311b5e260231ec769080a18b4008844708ba14940d9863d044a30cc1b4851d13120aec4b2463d8022111c22e852509c2262446989648c5b32043168c8501d918b67328405002218b40d981f903da253c3d78dff0f5918b620281f91891189e11d8e66880b10143b483e310da33ec438850710d116961f1843f1d7615ce21788648a271e440f7880289070c54757440581da0d86642876885bb0f6c21f8ebb085e3bba075c8090f2d036616e80eb01b23994760814101da116c1b081a5049632440fd86ad0c510d8616e864101d703ac16ec0ed01b22b347318cdf049638fa075c0d901d603b420280d90022111c22e852509c2398c64282250b4903ae07683151cca0f6c56682dc81b30364328840501b203ac6f3883e81d7036443880d903f61b6c33581b300221c1c1f186c1057635dc67d86d681b3036407581fb0dee1fc443681fb0c961fdc13a86990a261fea075c67f0cae19c431486410cee09d434c85130cf9036606c81fb080a0d84008844701d50d8606c81fb0c7a036422381fb06c21afc637857286c30364008844708be07ec295850b09e61b6406c81f903f60dc4432865481d7117c295850b0d56385434c862c81b319bc4368011088e117c32f836101d6141c06c82251cce21a206cc48301b221b4331864519b2211a06cc52509c203646e840eb8c4e03ac354436190da0d8438785070d66399c33346b383e2399c405469987c633ea1b0c65f10da1c3c283866f044a120c0fe886919f611e41f18795066239ac1b083f08cbf101443686ff0cbe141c1f18cfb1075194643387fc8c9b07ec339464b83fa1e2a2d2c65f03f607e432545618b4a07c42b0464b91a6192a202c23b080a0c543a14405847635b4202464590b6141c42c440580221a6411d8c810c8a1fb4733845b080a07940a188608c8b1904710878a880b0654223845d0a56120432686b303f2194420282ad0c891ace43687070a0e1e6a354c6a90e091ab60f28ab28d5307ec31846a583ca29f234cc23b066a1d0a331c6990cc51a6e2af83270cbf351432f455f8d3607ec0fc855e8d37164c0fe85608c9b1a6432681f90cc51a660fe81fb0f2d0d8615583608aff0c8c2bf46979a66376a34ac45908760c3c0e78a0887ab05a42d343a18b520f54448895907421d5230ec5070f51066e193861c832f065c0cd462b80be016c03d8d08802f005400b837a831f0594069818e8c170cec70046098c12181c30585070b8d065e0cb8913032e18aa349cc3f190d1a460838b4a8cf326541df899a8ccb1d2c1e289328cb71e041e289b48cb31d644aa83c512c5189601e86248c87253415689188c5b18b435484f30ce5142613a85088c5706643e245f18e2a0ab438945d58e62235c1e288ca8b9f173c35182bd0d4914265ae850909e5141e5db850709e5174e39787290e5a1cac3a087208ba316d467345cf85760ae435945bf8de607f431d43eb87d61dbc3b083170eb116e60cc89b881c731cc07145b59d7229e22d8c4e304ea36e22d7c955064a263a2d6cb13162116ae10c8d8489fb13f454a45a992ca20344b045a79e6206322d1c3b70c3d0d661ac83648b1b1fa40fe86de8b1724a4509457f864e183a2bec3e9134915a613c82688acf33bc30f454d914a117a2a2c30103b905d60ba87dc8a6f26fc63d89bc886310c453a422384461e02293cb45028e2d2a27ec0c5161112760988570858b))))) (q (q (q (ReplayFast.packedGroup 6 0x21457480631752000c55380cb174e0d740438b9901b61b4c55140db849a036c5d08003154e2eac03d8a3b147a00940138b1f16ee2d2418382ff043109367518baa81b7018c001822504e102e651d8a3d08f502160018aa70046018c5d48bab174e2b3c243848f010a2e8436083ca810b000c55380631752008c5678487091e2e9c1458a0b1b021b22001c08515d2000c06a80d701722c7a001c08515d22e9c0018ba10516018c5d4835d01122e64505849509ba1b4c15a40038006098c5d14003810a2ba40318ba917562e9c06d8ba10d822e9c0428ae900c62ea450b84db09b2133c2478d81163e0d5c001824d05da1b121abc08507962ba206dc08515d22e9c145802f142e136c26c84c5091e3754605806916920b2c58f80d50161018e5d3835715d2018c0448b9901b62e84145802f175a0ffc15884d9091e0f2a06dc26700c70d5c0318ba301b62eaa35fc2ed1429036e5748aa7174e1b5427a808b09b6036c5d086bf055e1b0614182870a433c545d243cb9b021b2403440db81b6289a1abcbab010a021c5538b9901160d5c7958bac86af2e9c5d584f500fa123426e83cb05660d6c1ab44f585ee2d221e5c08717321b4c5d3408b8d822a9a031cbab174e098417a8ba1175a018c5748085010e2a9c2c38b99193e0ffc245852109ea2e9410e839700220f2a031cbab04c22e8417a8ba70516018c5cc8089154e022c5d08ba705162eac15786bf86b6394a045c4db09b2122424786d10d7d018e031819504ca022a36ac023099e12247908acf169203145d48b1f011a37741768a151b322e82369c3ff17591b460118acf16922ea417c8ddc8d9f098c55346cd85060a1c36546c98d922c7a365c27917491b2606a80b981722dc2362cddd16911b065a480c505ee377458f46bf9b022c7a35ec9fd13f611ea359c43f1c91016602c83ae8d5b10bc1f18239071906de1c384e5036d1aae07685768c1f2ee45ef814b158917962f28621055a183a2d6c4431b16381a2bdc57b0b591aa60068f268d4f0fe4158469799d23cda346c2ab06c51a2e1438afc8d0b049c51b86778cee1df2341c6e7024919de33b87751c821e7a33bc7770eea1f82338cd5d1b39088e07382228cd735242dcc261155d0f261e485b88ccf106429d43c187820172090c1230242007a331cebf0e19197e13c826c8cab0a14579821119d9086604682190469039607480e5011e0a82163c2c71e86207408a87c086173d1418546518666030a325c40d1a911916022803f1e01190e1a58ea10586038a320cf5904d90c0e17f8307187d0bf618182fd187d18f614282ae8c5b37e461f462b960e031c0658a7e828b2e445f08145177d174618d831f0ea106b60c281ac893b12742b142ef9506174417780c9151e053454642ef85de2aa40a68ab48ba32dbc0648a9485cf369c1734559866a174202fc05f1b3e15620edc46f027231dc0ed45d3920234da1c9c3930ba634f2304c60915b9066e11d819b0719153e21f8435085e0dcc22c8e130a9e007a304c13f0afd0e4e1f1837502420e4a2e9c4351b92309a2bfc4590afd169e3538082813b06ec04e412b887e320415f8c25065a31d45d98c3f025516961f38e6a8b271f4405386528af7286c58981771649142e285857b0232164a2bfc1bb1dfd0886110827e8ae70cb4269856f815a08f457145659aa220440fd868a8ac315843cf81ef102115860fc86bc82e324a457f8bcf02e22f9a2a0c10d0b4d14761ae8b8c8a17046c74542c786fa208a04ec2c70139134e7a984d28a0b31c468687f881db116c07644ed90de07e40fa44838afe397a233c165185111861ee8c5288b7116c0f28bea803b00746eb4447824e039a222c1fb0d050f561ea8f00882b039c34242d3844e0b4a195c32b0ac1104e2d981fb0add100636281fb10ad0f7e3ca81fd0cc1019608d806515c903ae3d880ea86531f4c23342dd857e24f216dc1b919ed01de77e8076836b06cc0da871081cf0044073805d05b62334769811903da287c464836d1af60ca42e642db880232f420083df05ba1d343ad87831e5a1414272848305b50b7620083df01ce1da408c82dd082624d448e8415014a1792209c44512c20db42a58c3109fe104c2768c2d128d1116113848316b5100634680e687bf039c02e88cc87a707b4390419d8a020672195c1fb0ac9039e3b4805d10c61c3c41a83c71be60cac42e80e7108616f419484630a5a13ec1e98daf10e10f4e0d28c6704962d5464a816507a50cae6f9805d10c61c3c1e388350ed221b42de82dd10e2379442183df088a213c1958eae87bf0f1c6968541044a14942dd84ef07af215442743d388c2272a16ec3470a7e0f7c1b18dcf186e339216dc2271dbe37120fac1f507863ada0fac6ed07921f7a0cec2270339071e1138388821f1b4c0fd886281b321b408c877a80bb017434c851c80bb111c28e840105b6017406c810f0022116c1f6804d128207a428540d985b614741f1810f002203646198375038e065416e40d98a3a017422d810f05b6004406c843f047e18ac43281f519d10b6e28e810f00ba036421f845b1dde0f4c323842905b60f5c1d342db821e14741e986471dde017406c8011087e116c0fac42905b607a405d81f48a9f02ec36e42dd82d20632087c51d00ba116c16e80d910ca0f8c0f48697021d0b7616e84468a3b) (ReplayFast.packedGroup 6 0x1440a086a480a300ac731823f1dde135402e8c630ab633a449b89b71cca26cc1ba8429086a02ec0288259027e0c4c78a82ab00ad01460158e650ebd00ce26a805d18c600cc379802b190a3b42019c4d500ba318c0fc870c806335bc6af402b89aa0174631856118c61354009829910ca0dc409f805d0f1224a41f680f0802714f40288033047e099c131803118c610fc01c808903ca07a4009802b08f20d9c104812d061500ce018839508f233cc26a8d6d0066318c02e839100d2146c074867080d30dd41b9805d00fa02240b3827b006603940598577093615ec3e44051806201a402883911cce0dd409f405180d20594028803109aa0174631823f04ce00e40448aa11b22021423c820b06ce065c5ea8b81178e05d45784085871e33ec3e6854f028101a60b280510062135402e8c6312e201a4237803907220e546b6847919e600d40d788610b1e1d64379870d014a058c2bd4069936601f404483ef10c2022c3a5826304f22bd2028c0311cc608fc034846e806300dc6b08031006e0144566846e80eb2ae460f405180620144034c0891a0901460188051006e33a42f981ab1a090186221801102be117a018c051006e11bc03d8ce901620e3423c8cf308e217cc6268697027225c403e83ef01a60594631843f016e01a4134836704aa007c17e80e50062004434d8c1e806324a40308031183901a605b8051006e11bc03d8ce901620e3423c8cf30be6313434b813912e201f41f780d302ca318c13283311a4a03a4042892900c201d460e40618fba05c4030806901520ab4077861e810b0bb40088085017200441c6847901d2157459a839f164502e66038c1115fe2f9c5e7816f19b902de028803708de01ec67485f3027225c47a840b180a200dc237807b19d217cc11d8ecd02ca31cc0708af881531b7c1df863a8027004c00c840a811701ac0014085977630741cf8c0c80eb2ef41ce8c0e80d72fc40fb40698cf21dba030c74b077e24ca02bcb0d131501460b280d3003205a479d8bb2806300444d985bf077e1632015c395071e08fc01c807b19d1001632e81ed0d0d000e0188ba9174e000c5d5802b15d2016c61b8baf00a22e8c0028ba504262eb41fc8d1d099e136c6ca40518006016c12640319756014401884f500d100c602b8b1f00a22e840188005174a01845d1821301160d6c19c8ba7050a0abc26d84cf098a2eb4249822b072e0df41068295059501460028ba500c22e8c1098057163e022c0018267154e2eb401280510a7a1214265824f186e0dda034c061174200145d28ba7050a2e8c5d680690562136c26784931cfa0dda034c53d00060fe461b8bae80c300145d2808b04c20bd45d08ba704ca2a9c030835b0459001602b8b1f000a01a413e82a3175500160028ae880d30a4c14880b88057015c58f800581ae01d40028057163e02145d3802b00062eb41338ba906ba01a41fc83ff175e2e6456b8ba500d606ba034cba700d200165d38ba114161244267808b00ae2c7c0028ba916922dc46b389010d7e2e8a002ca0b0922125c1668535000a02f2042cba700ae2c7c015808b010a2ea40588ba1059a282c05e8491000a02a2058c3f7174e01a602b8b1f005601a406d408587ee2e9c02b8b1f005602145d0828b01b502161338075974e015c58f802b01162a9c5138ba1144a01a61418287046a2e92030ccc9199a18f202bc06100d2037402b8ba1169202345d382d903e602c45538075016e2ba202bc05701ba125413740578d9e2e9c02b8ae90d9a01d60458f21091a1374030835b055d015e034808b04c62a9c03a84db09123ca402b8b7708fe161a03ac069174e000c03a806106b60212126c2a70105037603082b500d301a406e408585060aba034c49500d22e8406a8061154e0d6c5d380851759083e2428f20810b008c0458a251e420a0c143848d174a13746908baf07f20aca034cb4901aa0214017808b000628942758aa680c3000c03084eb169101861078ba1008601845538ba71756083c5d080d501ba022c0118f21090e123c0348d2705061482030c0611b7e2dc2107c20f092a2a9a107c20f044a013c138422d854e0d42107cba7000608b4126820e85b3000c141828b00ea2ba2126c08b049a2e8406a8a2701bb0374574424d84322d2211acf151755083e059806185fe0184235820f046a08ec5d68ba9174e022c1268e6906ba181430383b90c190936030820f049a08d2165c5dd0bc60ee42ef423597522e9c0458ba104d209e45d2828506ba176a107ca1905fd01865d382cb00060b7c16c8ba1065a083c1418061045b146c5534229841a184c30a420d8772168a030c08b147628f40148cc9090e123426184dd1baa08a41168ba3041a08445d28bad00c208743538381175e2ddc1d183a90469083e16f8ba1174e0b2c04583571746083c1e58495154e00a41838cc8892b000c28d43cb85be2e84001828b15d201d406ec0dd16e10d5e19b82df17422eb41ab82850d950d5e04580110bc50c1e6b8848685ff0d4c5d54093816602bc04982e2856b0cd4059424d800600e210cc08d1b3101ae0b5806a83af01342b340db953201a2045c08b169102f614586a081172dc405e808b154e000c5d480c709d62c7a05ec68f1755022e02780cb1752022c5d5408585162e9a031ccbb1911000e5cf80031692075c04b80bc8007)) (q (ReplayFast.packedGroup 6 0x3046e382cb0c5600dc6dd818e811f00ac166808f016600d4282408f98c60b6c63482cd009e0b7411480c300561fe416f829307ba36cc044808e85bf0cf458042dd8fea212c3ca8e8910910b6e6348c63059a094c015824b07ca0b2c0c98689068a1fe416d81fb01de217216dc6610d6a19d435186bb1d261ada166cc6918c6094c0a1802b059a39ec68d84af1aa610c433086750d721adc2e7849e859b094c1668c6918c6092c165814305b632dc3ce42cd98c608b6015822c84a7318c0158c6902ca094c0a182cc84a7317c2148c510a8e21941298e0c859b0594631802b18d20b3428a8da308fe030416e8e0d00fa2e6c31582ca85bb318c63480c11b660bbc16542cd82ca318c01582cd05b20b6c3fc803b0a090b6e631802b18d202cc31585bd0b8a15b42fd85f90bce04c408c80a7161d0b6663480c2859b059401582cd007e3cbc0b642cd82ca09c2165c5bd0b8a17ec2fc81c50bf90ad62de81190bb901ae2e1806b0ce6029432b42b38c560caa158c27d0b79031e0638aa8855f1fd40508674855709043fa4235909600ac11a42a3846a212a14ac42718bd06de08c8227038212dc25c8503036d00ae228802a84ab07e42cf402b8056317c227897a84530464114402b8056095463187d8852707e43eb87a5038a1f52143ce5114f10a0e6fb827106823b343e3838e805700ac1cb8c69050e05940a18c6318be10ac1498c991d420a0a149cc6905231a24104c2010411071609881b308960dac29d84ff097a0712143c02b04aa31a4631828707c625fc44d897912fa0dac29d8d0f09e50a1e62f842718c600ac1cb8c69173a3b2461d8143050e22642fe893f12de04c41928bbe850f0efc03a85f7112a04c455680cb17810a0e4bf889b0c02250c4b983bf02620c945e04163803a2784138402b872e31a4631807b08f2050c134802b034a030c141816301be0bbc3004163834a31a41cb847902860a0c0b681631a690a0e0b2851f032500ae1cb826900f611e4631808f005509a603e81a91735023e1cb846f001e0bca015c07b08f2317c2138e2b081e06a40158d3104e100ae1cb807b08f20d2c20781a918c6317c6348143068e10a412a808f1dde09a4141802a84d307e42cc402b951609a408c802a850712bc695408f872e318c18e407b98be109c79a8b331c5631a403d89f718e6002c0478e5484fb07b42e642698a4e2a2c55481310f4d0956228884e849f064c01b8b84849b368c692424183f619d211ac1fb0d7108b61ef81f91a7d08a608a87d4843f3a7c4cc86e284272a4c5a58263073a2d8a106c2290c3218441e189b283ef0c7c27b41f390da00442a541dd932e264a049c09305d5072e0fd856a833710a4628417989ca3a5206ec27501b905d63258cfa816308ec1c94097812e02c20b8c37910bd05be2dd82dc82cf25242d7407b80f62dca0afc15f10b9058e0bc840e82bf07b4464405798c6015c26a413f84623522099c2bf0ae504ae1d28786820b276c1ed85b91c6d015e11c8ded00ad040e746840281c3348c6a540dd9c8a315206dc24100b902e605c856c81af0f6c0cd40bd83e215e205cc1fb0b7902de2de81f90b2902c60e580c08027004c0588c6b13320d9419c80b70022300a05bc0b30aee2cb2058c01306ca0ce40588c8503d102c60098365067231ac4cc80b3016219c40088b3e81632bbc2cb40138162004c1ed8ea3187102c61a780130ebe0f6c61c840f01122752009cf3907b6101c00989d500fe0fd2054ce230ef21f8c08a8862814719dc51640518a160142042c88d055a22a2035c0a301421fca034c86d002234b202bcd0501a60f6c6ba8e85043e190202acb191642051c54340338066015409381e9170d0156711879880a316742d981150b1100ce2768824805724ec2fc832512d5001e01989710056004c631843f038615fc23e80030a7a01a40038095129626cc1ce806b010a1c340288aed14f62bdc63e80570a5e007c2428021008201546128a1b014a1d62042c0070066000c6318971012a26cc1ce839b0a7a004c23e8459005610fc0a78abb1582096402b860907e6168476b827080d700cc2bf802b0a7a252c0908c4c80a300cc0098971000e0254631800313660e741cd81c306fa014455d8ab11582096463e84a5097e280c1f94051800e00cc0018c6312e202544d9839b03860df41e6805107ee0fb45e5405788b2040c2a28c3e800f01a401980030386004c55f8057000e2bf40288bc880d3004c23e8033005614f42bf8459087e00f467485f314be04947098c3f00d60772003c05700262afc0198971005614f400181c306fa04040bf860915fa2fbc0118c57134612142438bf90a5e130c099800704560a0c32f405780ae00cc0098587157e11f44b8802b0a7a15fc22c843f00d20f6c323812b1a4a01dc5978afd1a5e031406b8a2518060c84181860880d3015c009847d08b200ac21f8069020a040c61f806b85f60c0413740698a7a00cc2bf8971005601a4091854f0be501a601989710a7a18245f780570006004c2c3802b024a394402083f3184a2cbc60285a9059a300417c806b1ea1015e019802b0a7a15fc22c8f0903ba17cc0dc82db024a11e4020868319e6157459740518a52315a019c53d087e00cc1b8802b01fe3274009847d1db209744b640338a2e00ae01580131cca318c0198eef06ea) (q (ReplayFast.packedGroup 6 0x3d4011834b087a049c0b5802b05da03540008c5f084e2ccc5aa8531030a00bc53b85b507da09fc55b82c1179a0584565402f80460d2c093804518be2ccc0c2812901fe31a401582ed0b02003c000851f1ca600bc5a9814d169900be007807502bd008e011802f02ca00dc0698329170a145404982d705c900be0118271008a0c4400d802b05da31a462f82d7084e113c01782e508f20ca46d1812702520304080826f0a6601f440780d1040a2d0a017c51505c20e2c4ff402380d6003c0008c6900aa008c17382710d5216f40b28689006a024c194813d08f2093c0a280510a3a166a011c05505ce015463486a900460594344803501260ca409e8479032600ba011c32900560bb463484af000201ac0118a8b017204640078dc1063e100205cc6a918d204f2011c00f004600aa02ac00f003601ac000802b18d2033405c808f13b60ca411e8f2f00aa0cac54580c710ba0c7c6e040c78232043a02ac2ed1a3612bc21885791b82015418f80c90d8e031a05cc0b918d2023a05cc0b9019b01ac000802b05da31a4061803913b60ca40448143019a037c03a815316a5037e007800110ba04644c840cd800201ac00780cc805f01ac0078001005e03360a2851d02bd00be375802f00a101ae01582ed06a6003e1b3847901be3404634802b05da03340618165009e0d0c1a380b31d4a006c00083651d4600e4237800f1cde01ac05980e50b7a0ad408c85eb093503960728119039a197441482f10fe1039605985eb0936221c34f82f11229037e066802b05da147c03e8358819b3a9401582ed0b6a0d9205cc16d0001029e28f8b0a80d72c04035833d0bd604c40ac401b868a00ac17683530035023e4ed8142805f03bc327401b8056006c2de885d063e0bb463480c316d9008e42e831f16d9006e1a2808f0036066c093401b811e008c01780b900360c44102802b081203345c4401b811e008c00d802f1b6600ac05380cd8142157a05cc3e11a01029e00080a7022a165c59381531679029e58b8b830b2e06642ba40979cf6025c21d408f8036023c053802300560bb46348c5f085231446d180c10565029e6348208811f0f94015808f02ca064c044803905da317c227873d02ca0a5a047c3e50046006c017802b05da0d4c6808001005631a462f844f014e17ac04783bb0679029e227800118d2050c02a40a186360c7c4a9408f85da17ac03585b7023211340d9836d0a9607ec27f85cf0a19008e00d8d1504fa0004017821b18d200ac00d834d05da160401180a512a60c7c0474023824e008c580401b805e02cc050802b003603ac18f827c814310f479f80710b95006e01780b3069a086c000829500360e0c011406d816600ee0b280e4803710f400d80b31a4a2ecc6d186ad1e7d00be6d38c708047046471d401b80560bb463484af1689000638788a30b2200ac000801b1d5e174200dc02b0b2200041a5831f06ce1dc2000c00106521c3c3ad802b0b2231a400089db004606d400d40238892113438b401b814a36ac27384bb0382139415c837d083a03ec0fc80a51b56139c25d81c10932047c0664001814200041e986fc8003008c00080ad0c8500060118001003602842c88c6900560bb406189db18be10a4134802f00820a8401d8282805f18ac0b2803915be2d7c144856916cd008e000801b18d200ac17680c313b61644011802f1d9a18ac1348038805f31a401582ed018628344ed81430a322d540938c5f085a10a417484d28047000400d8c6900560bb40618023005b369c6b2402393b6164405a80230c55006e05089db0a320064005801b1c4a128c138802384d211ba000c02b05da31a406180d5062231a41018b59040a2d4406f8001168a00b40b28a930172060407c8b4e8003080c6348311040a2d44000816b01aa147c54980b90312029a000c16b16a203540368adf005a2d1463c8b4b1946067c000802f004612c45af84a1026a084c5b7402d95be2d44089802d0d22062a06fc787024e2d147578b69055a1baa05cc5910c5628340508b9d13fe37dc1a080df16be2b7c144826b16cd029e79e8ade814310f414a8f3f1d39023e04f8ee902ca3632015c02b08a21d8a032cc47082e0b4a015c9db005631a463180b900ca14546d180c1011e0284053862b0b79029e0478c690056318c05c80650142368c06085150c5605a405c8065024e00ac28a825318c631a42b682cb014e1a742f3823d05cd05a60478c690056318c05c8065055604c46d180c11a52145458140a18226013c155813102b21c02047cc6304690196631802b0546318c0158c69045209041148c690056028435480b904a6318c032851b0d1201f45cd829302d2062a032c13118d200ac05086a90282318c129808f0172019406181c5151908a6631884e838b032c29340a198d200ac6318253011e02e403280c3038a1ae442589750142046458041c598c600ac0e2866104a631a43fa81310286033c4d84159877605620e2cc690056318c129808f01720194061862b009e08a415780a102621adc2538649038a092c35d4229960204640a1889702622c0a032c5bd0ada17ec2ec85f905960eec12580650b3102e662f84290172318c432822c8173318c01580b9065231a401580b318c60824061862a8413034c104408f811e066e0cd8c5e811f318c0158c69011e14540938da307ca) (ReplayFast.packedGroup 6 0x11b400f840d08fa08c411f8e13086601ac56e8639010604841f88acd1049007e00380950a7a0dc421f84571dde351c7338cfb187a08c42388d6f003e0984131806b15ba04ec02c401f800e14f47338cfb08e208c421f8371187a384c43286271a8e02546f6845702e23be456e8d910122026c1108079003e00a46558652805315dc58a81150cc5001e6f68371087e115c52e8029006205c477c80071a8e399c67d8c3d0c4e21941188d910a7a2b74709809101362cbc03c8221003e3bcc2c9400786e200c477c8139000e09b2018c03104b60dc402d82611aea0fc202dc029006237b413c8bf917fa297422b8371087e0eac5d8846d00be17cc02d868b0aad017e02f839704c62afc01883ab0006070c09b8b87071608ec600846d04ba096c52e83f1002617fc1f58c4d0b0e2f2403b80fd15fa14bc107405f88da00a40188ded04f22fe45fe83ab04ba095c52e8371087e115c7338bef04e20a1401b85571c263732018c02908ae365c31c8bfd04ae0dc41d78ded04f2017c13082630061017e5fc8ded06e23c645f78d91050a367c6a3892e80630dc41d78a5d087e11b4138823f00be00c456e806b813202445488622805300a41b88ef9034e001e003806b03aa2fa2035c23b14ba0dc421f8457086616ac04c8b568053001c03583e71bda096c12b83ab00062ff410f837d03863004130826517de2afc13d802917f21954108828508c608ac29584c70992120463f848d15aa100a035c371078237b41be8457075e365c09c825b04ae2afc5fe821f1802098478c8bef1b2209ec0148d9f04ee2fe202ac227023206dc20c841b070e37c41694047859210fc3168046808702945b2403f841a075c7a78167076e26ca01cc577012a1aaa017c071193100b61dd8d10803f21b4419866d10a620440ae879e8033087c2314017814a254a00ac3390001002e1008a0880130afc22c802f009e0024196800b002a10bc78e8a0908b2005c186830f054e01d428a4017808a116405d8055039e076a00ac009088200bc027800b08b20afc6d8400b9c9a320c6d4847300823554278832d057e3af40d04009809e00bc22c82bf08820024005801500b6005c2e4843a801700240058da9045e0afc2b78019015601ac01c84590882007c0168d33021207a42388eeb08f900b60358039005e11640ff8ec68017006419682bf005a0b8c604800a805b006450c8459057e110423c8473007d00661968a19009e00bc22c82bf088233c40168c83086e3a8423c8473047a00640c8895b008501ae1968a19009e00bc22c82bf088200240378d5500d633c40168ea108f2010a035c2bf08b201bc004804f005e3554278832d00d60c3c31f825900eb3abc1aa406b888201bc22c8a19005e088415f8009009e355400b84f102660434633810b069600e463d8ec309d601ac12c808280d72864073806a80df0cb40178459057e11c4217847303223c741718c09001602ac6e785a71d0613ac02a4009865a00bc22c82bf0882068412e80bb001210bc78e86951412015463b84ea80130cb415f81a10176286401784590882347c5ca806f001204cc0f38c0908f200fa004c32d057e068405d8309001201fc0578cd706a901be6788c8308f208f40c8801e80d70fb44d9892901161dfc078822303d100fe01f83d480ab11f40968a08809f1164612823b1b52013c511816e809f08ec6d48c25143200bc0278d5506ea0f8c1ea404f88e633ca005c00b015d010e1bd8693007f00342a04039865e116462f402f807200bc0dd81b9065a320c6d48055015d00e601781bb037201ac6be80af00722bea017c02f037206ec74b823b037206ec0178519015e013c678402f837201ac0218045007e191402a8479065e03a4017406b857e0f94037824300823c0202ac2bf181211e41a5864519ea274c1ea404f88f204a40c84039837631ca017c4150ac900b61178c828033002c067809c8017002c00c802d1ab602ca016c6af016608dc20a84510ac900ae0f681c10eae02942e64023847e08c4709843f04ba0dc40b882c4803b3304105401b93e627d423d400193b60002007c0ff1ab10006015800f003a00040508c6905da030c1a98b6c8003008c0b2804f003a000463485bd003609a428d80390a3e00bc125805103d609541dd815917262e2c58d81310951006e007801b0bca00b2017c039014d00b6634802b05da030c0008b6b0c360efc310402398d200ac176801b003a008c047800102c616d40a4402398d2023c01582ed0036008c017828700aa0074000816d005a0bb40b68a5f04e209bc53c821d04be17d403e83171a62183c1528ac3194a29da02ac00f02bd00be14c8055005e0ac202ac02b05da0b62017c02b001e0074050800105da31a41a98b6f08aa2b1a016c01d00560bb46348bb30182349431540238046317c2148d7507b600ac1768231159a0bca011c27100460854137402380360074138802b05da058c2518ecd18d2030400780010492003401f8141049618ac028802304de310428e80ea80472b2454e814f16f1007600e802d004500760118c6905ae3a84148802305ae3a84055834b181208bc011834b18be2ccc2278429085a0074000802b05da31a453c807d0102023c088816d02fa01ec0d7401d80460d2c00e8da705c60e2c685401d804600b400e801b008a276c09480ff0202)))) (q (q (ReplayFast.packedGroup 6 0x85c0138cd314d6323c667404b801e006c526400f801e10f400d81e5198207a2007c01b148e0e5c007804b07f60ffc53783ab14ca09b4028805f808a0a3a028c157003610fc21e84751466009c65a8a69042e279c0c9817703ea19da025c00f02ae1e1a007c9d707fe006c23b843f08ea1e1c0a989c101fe0a3c0078127008a0a7c4dd8edb13a2041c1458095008d012600d814f029a272201ccedb024d00ce3ac82270e9500b65228173146d006e787801b005a004452d402d803610f40f28095087a07a41028a60803710f4016843f006619dc033808300361dcc024401b805a006c23b843d0882096c1d6868d0c1500ce21e8623003611dc2208033062a0d9c2ff40338066019c016801b08ee10fc210844108ea020c02580771b46349477a80bf0071012e00d8477087e10f42208a37146a1dcc19d825b0d1a0eb2019c02d087a006c23b843f0882049c0d789f918b2091c60d868d067628d2016c43d003611dc21f844100fa02240438247009606a40d1802d00a2188c33b89c1006603146ee89ee80a310f423b843f08ea039c14f805f00a213b423b847513b229c406286bd0432284202fc43d146e28b402bc09503c9012e044843d003610fc0f48a5b0096188c2c883c70d01012e21e81e9152e03145028ddd1549011e21f843d0bd100b621f8d3b1c4e049a00dc01b008e00b2019c43f088203144f6824d1401006e019801b040a298402b801b03a210fc21e80950096019c09386771401012e21e8057087e025443781ed0ba9006e0168057006611dc21f8423087a110423a8a5b012a017c03381a310de196412e8def0c46029400d80b31bee012c58e806d0bd9017e21f843d024e028a02bc02d0846015c6b48e6080af015c21e81e50c46273423b8475018a006c2688a0480af116c019404788463982019c033008e019c23a802d084606c45448e60808f10f40f1843f024e02a45164039887a1104508803913d900ce019806717ba3bb4542843f024e11dc21e8056806700b421f843d006606c40b5839705da10f4220825d03d20a6c5298a5119ba09445278a05099a02ec2478ecd19522a92016c047087e10f43b9802d008e012202dc43f087a1a12024c43d07da24a4539402d8882011c21f801107da29cc2d4802d198628dc024805b01da006429285010a221b0c02f886d023204aa02fc36b02b611dc23a83e907b2353c438893504e6089408d829d02f61faa02dc9a707d226aa024c01107da29cc21f804900b6267a024c011198628dc0ad844107da29cc2d4847708ea03b400c85250a02144406c8d4f1e5a338c112892d04e632c414e402d808e110400883ed14e616a40ca8a45005a26bc21f804900b715f44d04049888216a400880ed00321494295850109023cb4496805b0092040c438405b80220f3c07680190a4a14041c281131a9e089428884ab0fca07e408e4049978607ec256402d887e01241f489ab10e203b400c85250a0200b43c34049887e269c4c382bb10da110c00880ed06d60064291850d037a30c2023c53d008e0124542858300b63622024c441008e0224275806708ee10fc21e81270092099c0b28e9b0356111c33b80e9146e00e44f74049808e022402440598cee27ba023c04700b1016e1548c1a80b310f40338477087e049c02bc9f9152e07a402882c7019603cc5028a550dd60bdc1b14047887a10fc0338127008e19dc5168205145d011e0338047087e049c04a8a3700ce10fc0544047887a10fc09381e5145a116c33b402b82622c8a009c1cb0b79001e631801306a60f6c6828c4500ae001c194802b008e3bd416a402b8056016422981050ebd00ae1ed805908a604140a1800100560e541338149188a3a72023cc4515f100ae631805908a604141948c45176601fc52f8d87055211cc0a18001008e119474e802b0005016662283db00b22ce43e68d491cca08fc092405987b6016c6a4837100b1016e6828c4519c2361a02cc44f13b609841d9403d80321532018c4450ffd00ae7a881310dc1001e31280871a620e52002c3710782001c0028af9005610e40dc856f024900ae6d2847906e23c2c11d83990586038c056870a800b001c1b883c1000a07b418c80190a4a12d408981ed09c200ac2e6841b1c661d5a003c005003214941b881ed09c2155478c8225043e001c2a98c4f0aa1001e04a845707c605d44e78371027e01642aa800503da001c21f8d6f0be630d40e9809509fa1732002c0310aaa37b4002879106e23c2c4388da508f2087c06d80190a5a13ec3858c5b1b5e0cd442e400586e200c478588710aaa036c6f68da508f2087c00c852d09f61c2c62d803d066a21746d781fd080a0012018c7690032149427083e3109e350c4218deb189d006600c803100121da202cc123048a0172011c0231a9100c6018809508c600a404a8463062a3abc05e832703e21ac200cc095003100c604a848308c500a646183270b99007e54d8a54800f007c1b880291e3231341c68d471aea001c04a8ded00b204ec09c805f04f20eac64d805b040e076465f803080bf0dc40d3405b832e06b45e88bc717a62f6c578828907a224ba02cc371005235d43a7402988ae11a411880070a7a08fc7098457087e0dc40148171012a007c206847d08660e2c0ef8099012200c659486228053096c003853d08ae10fc1b8809504c2) (ReplayFast.packedGroup 6 0x118c29284e107c633646a48f07109d009600888a708be14942708961004a231a00dc01b1ea2006c01880091502117200dc031004622cc0048733003632145408cd1005217ba00dc8a5003600f43f380270fd500f614088a5004e07bc46c401b803611843dc4031804600cc4598733006232147a88bff00221eec01e8523097a0ed43d44031807e07b44648ecb0646004401e852d09f614ac2408041006221ac6d788b8806300c446c4041919e36bc45b403f802200f4295848110ba21c44368041006220ba01cc2bb118d00c62838085198d00a62838030804f00a430e40239bea00cc01c8009007e1da400c852b0a4a00441f18a8100420174089815f05620114002802710e2011c2a48022808f12042d28a9e804f009c7654045803214940af8ecb004e00d600c852b09020044438886d006a01067468a9e807f00cc241403986c222ca01acef1106900ce3b48df5003a22ca014c3e9079100961f18cd91a92087c73b40099ce6002407680190a4a13bc46382b7067d002607680290072002408c8edc801300cc012800900321494277803507ae21b201cc095003214942808389044a00cc2a5802903e605545fa8668805300642928501012a00cc01480e702260e24112803915c607cc04f81548073025400c85250a0200a407381130a9617ba01ac0350072116a01ac0291c6100ce07680291d9600fc0198ecf006900ce00c85250a0202546238411006500fe76580190a4a13842808095007201941138c47038e10440df8068807300a40738029012a006429285010226152c49840359d96025401488df1bca175a019c0190a4a0254113819d00d100a601980ed00321494012803503da173401685110a0202544618029014a2c140c188d4806b00cc07680190a4a025401a81550232228a01ac02d0ab900ce07680190a4a14040f981130a2221b4012836d012a353c11284ab1be50096714845b003214942808095004a388c2a54025804a312443640259c52116c00c852503f2140471181f2804314dc2398165195d007600e8a81068e33f464283e3002a008467d805d0b162822010c01d0a7e02c41a38cfd1dea059429b401d868e00740b2876719320d9c01a8602803b009463583470a6e00e45da853f1556008404180150416096c1d8801d03c9008666b8c6b00420d1c2ac8033054e09b42518e8080670094555853f010500961d08eaf068e00940c388c719321d9c0c281a5002a008418a8331066a174c07389ad1b3200fc5b08033168d00fe32c865b12561992019c11301ce26b469c8119006500ee19980008007000c04b4039800635e201bc0031e7d00be22681c8805b1da41f28585046e0d242338304804f02945828b64804b000c23d4021868e0f94017807115f60ef477381291e01007e15c81791b55006e1ed84d51bda08e411980731bbd003e1f1800d8cd60002001c00d087e11d40018037024e3284080818e8007000c006801b08ee10fc21e8475001e099c207816503260a7c02d867713ba011a007c00f1dc2000c006801b087e10f423a8a350cee05940c9400f801a11dc220806d08ea006c0078193000610fc21e805880071104001801f0ab9000e001847708ea007c01086bd087a015a00fc441001a11dc01d400f82ca0032001c00d0036291c0018a5b001e09947718a5307fe296c00d8a47001a10fc211841f087a1dcc3c383b302a604e4516400f94aa296c006801b087e10f42208425074e007c150808d03423b8c01f400394b6006c5238a53001e0d6c006843f087a0ffc60a826504ce29445278a0f000604e45168381002226a2010c44101650036006800f80363b8a006c00f003600b41cb8039008200344e48a431472329c2978485003610fc2208ccb00a628ac01080251b4602d44f8400d808200e40168397001e006c21f8475004e049c6d1816b1db6003407a8045009628fc09a84a10a5e12c4242819f04060122025c01b08ea10fc0938edb001a05ac6d1878708ee11041ff804b040601440298025016a1af2028c48b0966067a025c43d08ea006c21f81271db603d40068da3072e0124242852f026a07a400140498882014c01280b515490116020804b0f0d0106007804500a20102022c01b001e012201cc00f003600e402280499472012452640458072003c022805182ae052c52040458072003c020c9c50092276201cc03902fe040465080450082008421f812702d61e1c028804b00be279c02980e1091612cc6c1405f87fe298c6598487091e32244f540518036292c4e489df1492018c6594039805a0e5c007801b0072009c4e48a2b147203dc5268b7f090a14bc09a4027801e00e43c380270097275c1ff89d8804f003c01c8787004e28fc1ff8a40804f00b400780390f0e012c013839715a63a3a025ca3307fe28da01cc039009627040a58a28809705446de4039803627245158147147100b6007843f087a1dcc4ec8a41087a10fc3b98a6d003629340a5878707fa0fb4539400f803610fc21e8475025e003c3b98d3313b22934536802d007228dc0c681510cee1bc437786ed07fa16b201cc01b087e11d407f8038805b10fc0b581270059003e007804b00a210fc09380a9146d012e025800f075627645368a7307fa1e1c0a88a5b146e325c5304051801e27640078a670096003c1cb801b08ea09b402f8193146e)) (q (ReplayFast.packedGroup 6 0x6c0528dfb03da044c3ae83e30d32231c15d803d119d0076002800d0036004c0d9800f0006007c05281b7005e007200fc0050026137c27480030022006601d802d127d004e0098018803b00ec4bb4019800a000c01381e10036004444980a518ba00ec44c4013800a003c463803b0022000c009895312de005c62e40138006006c008853912be037449f400f800a0044001801b001e246c2f080a5003231740094019800a006c001802703c2222c0d985e10022246c052800d005e004e01d891e801f32143e5801a801b006c001878703da32147a54003800a007c0058013001e1acc00e8003002200d44a9801b00521c8c45a88bf03f20ab43d683e3118e003401d80190a1225ea00fc0050006004401a89530002009c0058013001e1acc0f08883055a0c54463803b1122393c4474013800a000c008802703c2006c326800500220074001803512a600c4463803b1c8e1a8a007c0030022003c00f80230025007e0028025001e000c008803512a6009c0f0801b0046007c0fd86731c8e231a011c003002200843ab400f8006004448e8005001e00ec00180111285007e00180111e1a006a007c0030022255c0018011006a254c156800e803b000c00885f4801f0bb4002800f078a006c08c802703c22e3c6d180c116d5003e00180110eb5000e00d8003014a002613e801a8007001400d8001062a07ec019803700060f8c004801f0042231c15d801d18ca138c26f84e709c2143c25d84f9001e00346d783e307ee008c002802703c2006c44e89931bf609d4089886503ba392a011c005004e078401e8e75113d003e0028001062a319427384bb09be0aec1f1802703c2008c442800f007a249a011c0050576006c29c84df09ce138425d84f90076001427483e307ee009c0f08001062a0034011803d010a0d7a011c97b18aa2222006c005004e0784006401f800a0f8c01381e10002007c01d866b000a009c0f0801b0cfa25ec0d9802f1b55007e0028027002202cc14c83f703c20e5c1df8141005619fc1f483ed16810026002801b0012008c00f8039118e003c31b8539057618d41b784de807300141f1801b0042231c29c82bb001e137c27380390e91008e00283e300020c54011801d118e0aec632800f09be139c3b58039897600f2011c023004d007e00482ad118e0f8c00d85390576138c26f84e709ae12ec6fd803d02260e5434c8225051a1dea004c005004e078400d8629003a0084463800f0e2a1c4c38c85390b621c5a001c005006e00cc00d802703c2000418a80391c66000c00e8021001200fc2f880050042006c00083151c661de401d84e7097637ec00f82ad0e99007e00e801b1926007c1b6876c807f001400d803700020c5401c8e3300121de401f8005007600dc01c802703c21c74002801b00020c5471984e7097637ec1bf801f0ec500fe002803b004e078459d84af16d5002600284e30a06000400d8315001200fc020803b12f200be00284e70976006c0e0849909be12f40008315005d0106002802703c2228201fc005004e078400d81b31141000e002801b00020c5401b80391c66138c28181fb004e078400181b30c52002433d4003800a006c0008315006e00e471984e70976126426f84bd038200ec0028027002202cc00d81fb0002002c0f08465007e01043148633003e0dfc1b4800316110106002802703c2006c00083151a9a19ec017c99d005d00fe002801b03f6000418a862f1a9a1ada01bc0050036000418a8591006e00fc168841b0572353401d85f8807f001400d859100020c5427185030012185a01bc005006600dc0108035004e00040f0831507c6231c15d8c6509be139c27084bb09f200fc335861a807f001401381e100020c5401e85c71b5e170201ec01b1bf6387470f4037800a009c00d859103f607840008315002202cc2b181b31a9a104c0078143093a15c41df8b22806b00540024033800a006c0f6803b016e001400d81f9004e07840198dab09be139c25e849909761ea4002801b00020c540d9802f1bf6267437a40338fb2006a018c1fb003500a60f6801a804f001410384530401006e013801b1069009e0028029004e001c4314027800a21b4013801510ba000418a8871055a393c46340298022210c00280270b7a005442e8001062a380c26f84e9005200b662a88c68053001422987fe804f0094427401b80360084013875d003600843d0801b0436008471d80050036086c010834d004a07bc09386f908a6045c1e28581168d009e002800b1c55008601080368037001400a885d003619ba012c03b0009005e00b885c8047001400084651c2e18c200dc1fb01de16f2005c00508a6002a008c011000900263338d4c800b00240f6800480330af40fb4011866e0002007c453001d001600288da801321cc002c011001200640768005009e1da200cc009002237d445980190a86035a00cc8c701da00240088033003214942778cb9005a057c01a81ed03f2231402780610f650046019802512a6002400d876907c60044011821f08c6149427080391bd60b3a011c01b0012008c66c8768804b009c00480331166008c00d8769004a0f8c67d8113190a00a4758804d12ca010c310402987c6004466c8ded1a92087c11284630a4a13042708513055a0a344634027801200cc011801b0ed2004442e88430646) (q (ReplayFast.packedGroup 2 0x1400a8005001200840058e2b00061d72004c005002e006c00480a5001e003402a8013190a001c71d40178022004c64286e50035004e00480050006009c0f088a90026139c25d84df001e0034001801b002206cc00c8953002e06dc00f898c8033001400984e70976137c27480030022007400c801f8006) (ReplayFast.packedGroup 1 0x8b3000a000401381e10ca2004400480b30aba000c0038c850152049c58040038012000c6f1801a8013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19430 : (runProg 6 (evenMask 217) (s19430,get4 s19430 0) p19430).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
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
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h8 h15 h16 h28 h30 h63 h64 h76 h80 h84 h87 h90 h93 h100 h104 h109 h116 h117 h127 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u15 (R u7 Z308 7) 15)
  have u23 := (R u15 (R u7 Z314 7) 15)
  have u39 := (R u15 (R u7 Z315 7) 15)
  have u79 := (R u15 Z705 15)
  have u13 := (R u16 (R u15 (R u7 Z707 7) 15) 16)
  have u11 := (R u16 (R u15 (R u7 Z710 7) 15) 16)
  have u31 := (R u16 (R u15 (R u7 Z713 7) 15) 16)
  have u47 := (R u16 (R u15 (R u7 Z714 7) 15) 16)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s19430 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5327 u90 90) u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R Z6178 u11 11),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127)⟩,⟨(R (R Z2899 u54 54) u64 64),(R (R Z7764 u28 28) u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R (R (R Z4875 u63 63) u76 76) u127 127)⟩,⟨⟨(R u71 Z329 71),(R (R Z5442 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z6732 u13 13),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,Z3335,Z4963⟩,⟨⟨(R u65 Z843 65),(R (R Z5637 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2230,(R Z7039 u11 11),Z2230,Z2230⟩,Z3776,(R (R Z5079 u84 84) u90 90)⟩,⟨⟨Z1112,(R Z5818 u109 109),Z1112,Z1112⟩,⟨Z2576,(R Z7512 u28 28),Z2576,Z2576⟩,(R (R Z4758 u76 76) u84 84),(R (R Z5188 u84 84) u117 117)⟩⟩,⟨⟨⟨Z35,(R (R Z5348 u90 90) u117 117),Z35,Z35⟩,⟨(R u65 Z1703 65),(R Z6268 u13 13),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2950 121),(R Z7851 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R (R Z4902 u63 63) u76 76) u127 127)⟩,⟨⟨Z452,(R (R Z5498 u63 63) u127 127),Z452,Z452⟩,⟨(R u71 Z2016 71),(R Z6804 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3501,(R (R Z5011 u63 63) u127 127)⟩,⟨⟨Z897,(R (R Z5724 u63 63) u127 127),Z897,Z897⟩,⟨Z2252,(R Z7104 u47 47),Z2252,Z2252⟩,Z3854,(R (R Z5104 u84 84) u93 93)⟩,⟨⟨(R (R Z1207 u8 8) u23 23),Z5854,(R (R Z1207 u8 8) u23 23),(R (R Z1207 u8 8) u23 23)⟩,⟨Z2635,(R Z7589 u28 28),Z2635,Z2635⟩,(R (R (R Z4783 u63 63) u76 76) u127 127),(R (R (R Z5207 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5380 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1755,(R Z6442 u116 116),Z1755,Z1755⟩,(R u126 (R u121 Z2997 121) 126),Z4922⟩,⟨⟨(R Z543 u76 76),(R Z5548 u93 93),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u121 Z2117 121),(R Z6847 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3620,(R Z5033 u109 109)⟩,⟨⟨(R Z967 u84 84),Z5759,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R (R Z2320 u13 13) u46 46) u61 61),(R Z7172 u116 116),(R (R (R Z2320 u13 13) u46 46) u61 61),(R (R (R Z2320 u13 13) u46 46) u61 61)⟩,Z4084,(R Z5122 u84 84)⟩,⟨⟨(R (R Z1312 u28 28) u58 58),Z5974,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2675,(R Z7628 u116 116),Z2675,Z2675⟩,(R Z4802 u76 76),Z5241⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5406 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u100 Z1846 100),(R (R Z6594 u31 31) u116 116),(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4943 u90 90)⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5609 u109 109),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z2180,(R Z6918 u13 13),Z2180,Z2180⟩,Z3708,(R (R Z5055 u63 63) u127 127)⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R (R (R Z5785 u63 63) u117 117) u127 127),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R (R Z2501 u104 104) u128 128),(R (R Z7270 u11 11) u116 116),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,(R (R Z4735 u76 76) u90 90),(R Z5163 u84 84)⟩,⟨⟨Z1427,(R Z6062 u28 28),Z1427,Z1427⟩,⟨(R u126 Z2815 126),(R Z7727 u47 47),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4856 u76 76),Z5301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5333 u90 90) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R Z6200 u11 11) u31 31),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7821 u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,(R (R Z4885 u76 76) u117 117)⟩,⟨⟨(R u71 Z366 71),Z5459,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1931,(R Z6746 u116 116),Z1931,Z1931⟩,Z3353,(R (R Z4975 u93 93) u117 117)⟩,⟨⟨(R u65 Z851 65),(R (R Z5642 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2236,(R (R Z7051 u11 11) u116 116),Z2236,Z2236⟩,Z3786,(R (R Z5083 u84 84) u90 90)⟩,⟨⟨Z1121,(R (R (R Z5836 u63 63) u109 109) u127 127),Z1121,Z1121⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7535 u31 31),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,(R (R Z4762 u76 76) u84 84),(R (R (R Z5192 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5363 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1734 u36 36),Z6350,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u121 Z2955 121),(R Z4906 u84 84)⟩,⟨⟨Z462,(R (R Z5507 u63 63) u127 127),Z462,Z462⟩,⟨(R u71 Z2022 71),Z6814,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3519,Z5016⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5737 u63 63) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2261,(R Z7126 u116 116),Z2261,Z2261⟩,Z3861,(R (R Z5108 u84 84) u93 93)⟩,⟨⟨Z1228,Z5860,Z1228,Z1228⟩,⟨Z2656,(R Z7593 u28 28),Z2656,Z2656⟩,(R (R Z4788 u76 76) u90 90),(R (R Z5221 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5384 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1763,Z6502,Z1763,Z1763⟩,(R u57 Z3032 57),Z4928⟩,⟨⟨Z561,(R (R (R Z5571 u63 63) u93 93) u127 127),Z561,Z561⟩,⟨(R Z2131 u109 109),(R Z6879 u116 116),(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3641,(R Z5038 u117 117)⟩,⟨⟨Z974,Z5768,Z974,Z974⟩,⟨(R u126 Z2391 126),(R (R Z7217 u11 11) u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,(R Z4272 u90 90),(R Z5143 u84 84)⟩,⟨⟨(R (R Z1365 u11 11) u28 28),Z5986,(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨Z2684,(R (R Z7650 u28 28) u116 116),Z2684,Z2684⟩,(R (R Z4816 u76 76) u93 93),Z5266⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R (R (R Z5411 u63 63) u90 90) u127 127),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R Z6654 u104 104),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,(R (R Z3119 u116 116) u128 128),(R (R Z4948 u90 90) u117 117)⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5614,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z2187,(R Z6961 u28 28),Z2187,Z2187⟩,Z3716,(R Z5060 u84 84)⟩,⟨⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z5795 u63 63) u109 109) u127 127),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2507,(R (R Z7283 u11 11) u104 104),Z2507,Z2507⟩,(R Z4740 u76 76),(R Z5172 u84 84)⟩,⟨⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z6090 u47 47),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2826,(R (R (R Z7739 u28 28) u31 31) u116 116),Z2826,Z2826⟩,(R Z4861 u76 76),Z5310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5338 u90 90) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z1666 1),(R (R Z6226 u11 11) u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2939 57),(R Z7832 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4889 u76 76)⟩,⟨⟨(R u65 Z421 65),(R Z5469 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1959,(R (R Z6754 u11 11) u28 28),Z1959,Z1959⟩,Z3375,Z4982⟩,⟨⟨Z859,(R (R (R Z5649 u63 63) u117 117) u127 127),Z859,Z859⟩,⟨Z2240,Z7083,Z2240,Z2240⟩,Z3803,(R (R Z5088 u84 84) u93 93)⟩,⟨⟨(R Z1127 u94 94),(R (R Z5842 u63 63) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2610 u116 116),(R Z7561 u47 47),(R Z2610 u116 116),(R Z2610 u116 116)⟩,(R (R (R (R Z4767 u63 63) u76 76) u84 84) u127 127),(R Z5197 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5370 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u100 Z1741 100),Z6370,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u121 Z2959 121),(R Z4914 u84 84)⟩,⟨⟨(R Z488 u76 76),(R Z5518 u93 93),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z2053 u8 8) u36 36) u39 39),(R Z6819 u28 28),(R (R (R Z2053 u8 8) u36 36) u39 39),(R (R (R Z2053 u8 8) u36 36) u39 39)⟩,Z3547,(R (R Z5020 u63 63) u127 127)⟩,⟨⟨Z926,(R (R (R Z5749 u63 63) u117 117) u127 127),Z926,Z926⟩,⟨(R u100 Z2273 100),Z7146,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3868,(R (R Z5113 u84 84) u93 93)⟩,⟨⟨(R (R Z1233 u84 84) u87 87),Z5866,(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨(R Z2662 u116 116),Z7612,(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R (R Z4792 u76 76) u90 90),(R Z5228 u93 93)⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u36 36),(R (R Z5392 u90 90) u109 109),(R (R (R Z163 u3 3) u8 8) u36 36),(R (R (R Z163 u3 3) u8 8) u36 36)⟩,⟨(R (R (R Z1790 u3 3) u36 36) u39 39),(R Z6542 u28 28),(R (R (R Z1790 u3 3) u36 36) u39 39),(R (R (R Z1790 u3 3) u36 36) u39 39)⟩,(R u121 Z3047 121),Z4934⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R (R Z5580 u63 63) u93 93) u127 127),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6885 u13 13),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3649,Z5044⟩,⟨⟨Z982,Z5772,Z982,Z982⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z7244 u11 11),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,(R Z4384 u93 93),(R Z5150 u84 84)⟩,⟨⟨Z1375,Z5998,Z1375,Z1375⟩,⟨Z2735,(R Z7689 u28 28),Z2735,Z2735⟩,(R Z4833 u76 76),Z5275⟩⟩,⟨⟨⟨Z293,(R (R (R Z5416 u63 63) u90 90) u127 127),Z293,Z293⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R Z6694 u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,(R u126 Z3197 126),Z4955⟩,⟨⟨(R u16 Z774 16),(R Z5621 u117 117),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨(R (R Z2212 u11 11) u47 47),(R Z6982 u28 28),(R (R Z2212 u11 11) u47 47),(R (R Z2212 u11 11) u47 47)⟩,Z3737,(R Z5070 u84 84)⟩,⟨⟨Z1079,Z5800,Z1079,Z1079⟩,⟨(R u121 Z2535 121),(R (R Z7322 u13 13) u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4746 u76 76),(R (R (R Z5177 u63 63) u84 84) u127 127)⟩,⟨⟨(R u62 (R u30 Z1510 30) 62),Z6126,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R Z7752 u28 28) u116 116),(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,(R Z4865 u76 76),(R Z5316 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5343 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z1694 65),(R Z6252 u13 13),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2946 57),(R Z7845 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4895 u76 76)⟩,⟨⟨(R u65 Z428 65),Z5478,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1973 u104 104),Z6795,(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z3439,(R Z4987 u117 117)⟩,⟨⟨Z879,(R Z5713 u117 117),Z879,Z879⟩,⟨Z2245,(R Z7092 u47 47),Z2245,Z2245⟩,Z3830,(R (R Z5098 u84 84) u117 117)⟩,⟨⟨Z1195,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1195,Z1195⟩,⟨Z2619,(R Z7578 u28 28),Z2619,Z2619⟩,(R Z4775 u76 76),(R Z5202 u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5376 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u100 Z1750 100),Z6406,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u121 Z2963 121),(R Z4918 u84 84)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5538 u93 93) u117 117),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u57 Z2086 57),(R Z6837 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3569,Z5024⟩,⟨⟨(R (R Z943 u3 3) u23 23),Z5754,(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R u100 Z2285 100),(R Z7160 u47 47),(R u100 Z2285 100),(R u100 Z2285 100)⟩,(R (R Z3988 u76 76) u90 90),(R Z5118 u84 84)⟩,⟨⟨(R u121 Z1276 121),(R (R Z5872 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2668,(R Z7623 u104 104),Z2668,Z2668⟩,(R (R Z4796 u76 76) u90 90),(R Z5233 u93 93)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5398 u90 90),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u100 Z1796 100),(R (R Z6558 u28 28) u47 47),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u121 Z3060 121),(R (R Z4938 u90 90) u93 93)⟩,⟨⟨(R u30 (R u16 Z664 16) 30),(R (R (R Z5585 u63 63) u93 93) u127 127),(R u30 (R u16 Z664 16) 30),(R u30 (R u16 Z664 16) 30)⟩,⟨Z2166,(R Z6909 u11 11),Z2166,Z2166⟩,Z3690,(R (R Z5050 u63 63) u127 127)⟩,⟨⟨(R Z994 u28 28),(R Z5779 u117 117),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R Z7261 u11 11) u31 31),(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,(R Z4716 u117 117),(R Z5155 u84 84)⟩,⟨⟨Z1384,(R Z6022 u116 116),Z1384,Z1384⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7695 u28 28) u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4850 u76 76),(R (R Z5284 u63 63) u127 127)⟩⟩,⟨⟨⟨Z298,Z5433,Z298,Z298⟩,⟨(R Z1919 u109 109),Z6720,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u126 Z3207 126),Z4959⟩,⟨⟨(R u1 Z817 1),(R Z5629 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2224,(R Z6995 u28 28),Z2224,Z2224⟩,Z3759,(R (R (R Z5074 u84 84) u90 90) u93 93)⟩,⟨⟨Z1103,(R (R Z5806 u63 63) u127 127),Z1103,Z1103⟩,⟨(R u121 Z2548 121),Z7497,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R (R (R Z4750 u63 63) u76 76) u127 127),(R (R (R Z5182 u63 63) u84 84) u127 127)⟩,⟨⟨(R u62 (R u30 Z1518 30) 62),(R Z6150 u104 104),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2884,(R (R Z7757 u28 28) u116 116),Z2884,Z2884⟩,(R Z4870 u76 76),(R Z5321 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5329 u90 90) u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1606,(R Z6188 u11 11),Z1606,Z1606⟩,⟨(R (R Z2900 u54 54) u64 64),(R (R (R Z7766 u28 28) u47 47) u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R (R (R (R Z4882 u63 63) u76 76) u109 109) u127 127)⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),Z5454,(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨Z1924,Z6735,Z1924,Z1924⟩,Z3337,(R (R Z4965 u63 63) u127 127)⟩,⟨⟨(R u65 Z845 65),Z5638,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2232,(R Z7040 u11 11),Z2232,Z2232⟩,Z3780,(R (R (R Z5080 u84 84) u90 90) u109 109)⟩,⟨⟨Z1114,(R (R Z5819 u109 109) u117 117),Z1114,Z1114⟩,⟨(R (R Z2581 u54 54) u58 58),Z7518,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,(R (R Z4759 u76 76) u84 84),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5349 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z1704 65),(R Z6272 u13 13),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2951 121),(R (R Z7852 u47 47) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R (R Z4903 u63 63) u76 76) u127 127)⟩,⟨⟨Z453,Z5500,Z453,Z453⟩,⟨(R u71 Z2018 71),Z6805,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3505,Z5012⟩,⟨⟨Z909,(R Z5727 u109 109),Z909,Z909⟩,⟨Z2254,(R Z7105 u116 116),Z2254,Z2254⟩,Z3858,(R (R Z5105 u84 84) u93 93)⟩,⟨⟨Z1222,Z5855,Z1222,Z1222⟩,⟨Z2651,(R Z7590 u28 28),Z2651,Z2651⟩,(R (R Z4784 u76 76) u90 90),(R Z5208 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5381 u63 63) u90 90) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1756,Z6450,Z1756,Z1756⟩,(R u57 Z3020 57),Z4924⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R (R Z5550 u63 63) u93 93) u127 127),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R u121 Z2119 121),Z6870,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3633,(R (R (R Z5035 u63 63) u109 109) u127 127)⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R (R Z5760 u63 63) u127 127),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u126 Z2386 126),(R (R (R Z7179 u11 11) u13 13) u31 31),(R u126 Z2386 126),(R u126 Z2386 126)⟩,(R Z4192 u90 90),(R Z5124 u84 84)⟩,⟨⟨Z1341,Z5976,Z1341,Z1341⟩,⟨Z2677,(R (R Z7630 u47 47) u116 116),Z2677,Z2677⟩,(R Z4803 u76 76),Z5244⟩⟩,⟨⟨⟨Z247,(R (R (R Z5407 u63 63) u90 90) u127 127),Z247,Z247⟩,⟨(R u100 Z1848 100),(R Z6622 u116 116),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z4945 u90 90)⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5611,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z2183,(R Z6919 u13 13),Z2183,Z2183⟩,Z3712,(R (R Z5056 u63 63) u127 127)⟩,⟨⟨(R (R Z1072 u87 87) u117 117),Z5786,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R Z7274 u11 11),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,(R Z4736 u76 76),(R (R (R Z5164 u63 63) u84 84) u127 127)⟩,⟨⟨(R (R Z1442 u84 84) u90 90),Z6070,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2816 126),(R Z7728 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4857 u76 76),(R (R Z5302 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5335 u90 90) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z6212 u11 11),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R (R Z2928 u104 104) u128 128),Z7822,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,(R Z4886 u76 76)⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z5461,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1937,(R Z6750 u11 11),Z1937,Z1937⟩,Z3357,(R Z4977 u93 93)⟩,⟨⟨(R u65 Z853 65),(R Z5643 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2237,(R Z7054 u13 13),Z2237,Z2237⟩,Z3789,(R (R Z5085 u84 84) u90 90)⟩,⟨⟨(R Z1123 u94 94),(R (R (R Z5837 u63 63) u109 109) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2605,(R Z7544 u116 116),Z2605,Z2605⟩,(R (R Z4763 u76 76) u84 84),(R Z5193 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5364 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1735 u36 36),Z6358,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u121 Z2956 121),(R Z4908 u84 84)⟩,⟨⟨Z473,(R Z5511 u93 93),Z473,Z473⟩,⟨(R u71 Z2023 71),(R Z6815 u47 47),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3524,(R Z5017 u117 117)⟩,⟨⟨(R Z915 u90 90),Z5741,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2269,(R Z7133 u28 28),Z2269,Z2269⟩,Z3862,(R (R Z5110 u84 84) u93 93)⟩,⟨⟨(R (R Z1229 u84 84) u87 87),(R (R Z5861 u63 63) u127 127),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2658,(R (R Z7594 u28 28) u47 47),Z2658,Z2658⟩,(R (R Z4789 u76 76) u90 90),(R Z5224 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5385 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1765,(R Z6514 u104 104),Z1765,Z1765⟩,(R u57 Z3033 57),(R Z4929 u109 109)⟩,⟨⟨(R u16 Z564 16),(R Z5575 u93 93),(R u16 Z564 16),(R u16 Z564 16)⟩,⟨Z2136,(R (R Z6881 u47 47) u116 116),Z2136,Z2136⟩,Z3642,Z5039⟩,⟨⟨Z976,Z5769,Z976,Z976⟩,⟨(R u126 Z2393 126),(R Z7223 u11 11),(R u126 Z2393 126),(R u126 Z2393 126)⟩,(R Z4276 u90 90),(R Z5146 u84 84)⟩,⟨⟨Z1370,Z5988,Z1370,Z1370⟩,⟨(R Z2691 u36 36),(R Z7651 u28 28),(R Z2691 u36 36),(R Z2691 u36 36)⟩,(R (R Z4817 u76 76) u93 93),(R (R Z5267 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R (R Z5412 u90 90) u117 117),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z6666 u116 116),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,(R Z3120 u128 128),(R Z4949 u90 90)⟩,⟨⟨(R u16 (R u15 Z762 15) 16),Z5618,(R u16 (R u15 Z762 15) 16),(R u16 (R u15 Z762 15) 16)⟩,⟨Z2188,(R Z6969 u116 116),Z2188,Z2188⟩,Z3719,(R Z5066 u84 84)⟩,⟨⟨Z1076,Z5796,Z1076,Z1076⟩,⟨(R u57 Z2509 57),(R (R (R Z7285 u11 11) u104 104) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4741 u76 76),(R Z5173 u84 84)⟩,⟨⟨(R u62 (R u30 Z1504 30) 62),(R Z6094 u116 116),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2857,(R Z7742 u28 28),Z2857,Z2857⟩,(R Z4862 u76 76),(R (R Z5311 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z5339 u63 63) u90 90) u93 93) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z1672 1),(R Z6232 u11 11),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2940 57),(R (R Z7840 u47 47) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4891 u76 76)⟩,⟨⟨(R u65 Z422 65),Z5470,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1960,(R Z6760 u11 11),Z1960,Z1960⟩,Z3378,Z4984⟩,⟨⟨Z864,Z5650,Z864,Z864⟩,⟨Z2241,Z7084,Z2241,Z2241⟩,Z3805,(R Z5091 u84 84)⟩,⟨⟨(R Z1128 u94 94),(R Z5843 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2611,(R Z7562 u116 116),Z2611,Z2611⟩,(R (R Z4768 u76 76) u90 90),(R Z5198 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5371 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1744,(R Z6382 u104 104),Z1744,Z1744⟩,(R u121 Z2960 121),(R Z4915 u84 84)⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z5520 u63 63) u93 93) u127 127),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R Z2055 u8 8) u36 36) u39 39),(R Z6829 u28 28),(R (R (R Z2055 u8 8) u36 36) u39 39),(R (R (R Z2055 u8 8) u36 36) u39 39)⟩,Z3550,(R Z5021 u109 109)⟩,⟨⟨(R (R Z938 u3 3) u23 23),Z5750,(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,⟨(R u100 Z2276 100),(R Z7147 u104 104),(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3875,(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127)⟩,⟨⟨(R u57 Z1239 57),(R (R Z5868 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2663 u116 116),Z7619,(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R (R Z4793 u76 76) u90 90),(R Z5230 u93 93)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u36 36),(R (R Z5395 u90 90) u109 109),(R (R (R Z164 u3 3) u8 8) u36 36),(R (R (R Z164 u3 3) u8 8) u36 36)⟩,⟨(R u100 Z1792 100),(R (R Z6550 u28 28) u104 104),(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R u121 Z3048 121),Z4935⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R (R Z5581 u93 93) u117 117),(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6893,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3665,(R (R Z5046 u63 63) u127 127)⟩,⟨⟨Z983,(R (R Z5773 u63 63) u127 127),Z983,Z983⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R Z7245 u11 11) u47 47),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,(R Z4388 u93 93),(R Z5152 u84 84)⟩,⟨⟨Z1377,Z6004,Z1377,Z1377⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7691 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4834 u76 76) u117 117),Z5278⟩⟩,⟨⟨⟨Z294,(R (R (R Z5417 u63 63) u90 90) u127 127),Z294,Z294⟩,⟨Z1871,(R Z6710 u116 116),Z1871,Z1871⟩,(R u126 Z3198 126),Z4956⟩,⟨⟨(R u16 Z777 16),Z5622,(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z2219,(R Z6990 u116 116),Z2219,Z2219⟩,Z3738,(R Z5071 u84 84)⟩,⟨⟨(R u30 Z1081 30),(R (R Z5801 u63 63) u127 127),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u121 Z2541 121),(R (R Z7358 u13 13) u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R (R Z4747 u76 76) u117 117),(R Z5178 u84 84)⟩,⟨⟨(R u62 (R u30 Z1513 30) 62),(R Z6130 u28 28),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R Z2876 u87 87) u127 127),(R Z7753 u28 28),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,(R Z4866 u76 76),(R Z5317 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5345 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z1695 65),(R (R Z6254 u13 13) u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2947 57),(R (R (R Z7846 u47 47) u104 104) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4897 u63 63) u76 76) u127 127)⟩,⟨⟨(R u65 Z431 65),(R (R Z5480 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1974 u104 104),(R Z6796 u28 28),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z3489,Z4988⟩,⟨⟨Z882,Z5714,Z882,Z882⟩,⟨Z2246,(R Z7093 u116 116),Z2246,Z2246⟩,Z3833,(R Z5099 u84 84)⟩,⟨⟨Z1197,Z5850,Z1197,Z1197⟩,⟨Z2620,(R Z7585 u47 47),Z2620,Z2620⟩,(R Z4777 u76 76),(R Z5203 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5377 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u100 Z1752 100),(R Z6410 u28 28),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u121 Z2964 121),(R Z4919 u84 84)⟩,⟨⟨Z535,(R (R (R Z5541 u63 63) u93 93) u127 127),Z535,Z535⟩,⟨(R u57 Z2089 57),(R Z6841 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3570,Z5026⟩,⟨⟨Z958,Z5755,Z958,Z958⟩,⟨(R Z2291 u76 76),(R (R Z7165 u104 104) u116 116),(R Z2291 u76 76),(R Z2291 u76 76)⟩,(R Z4012 u76 76),(R (R Z5119 u84 84) u109 109)⟩,⟨⟨(R u121 Z1277 121),Z5954,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2670,(R (R Z7625 u104 104) u116 116),Z2670,Z2670⟩,(R (R Z4797 u76 76) u90 90),(R (R (R Z5234 u63 63) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5400 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u100 Z1797 100),(R (R Z6562 u28 28) u116 116),(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z3071,(R Z4939 u90 90)⟩,⟨⟨(R u30 (R u16 Z666 16) 30),(R (R (R Z5586 u63 63) u93 93) u127 127),(R u30 (R u16 Z666 16) 30),(R u30 (R u16 Z666 16) 30)⟩,⟨Z2171,(R Z6911 u11 11),Z2171,Z2171⟩,Z3691,(R Z5051 u117 117)⟩,⟨⟨Z1023,Z5780,Z1023,Z1023⟩,⟨Z2454,(R Z7266 u11 11),Z2454,Z2454⟩,(R (R Z4732 u63 63) u127 127),(R (R (R Z5156 u63 63) u84 84) u127 127)⟩,⟨⟨Z1389,(R Z6024 u116 116),Z1389,Z1389⟩,⟨(R u126 Z2809 126),(R Z7696 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4852 u76 76),Z5292⟩⟩,⟨⟨⟨(R u71 Z318 71),Z5434,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1920 u117 117),(R Z6721 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128),Z4960⟩,⟨⟨(R u1 Z821 1),Z5632,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z2225,(R (R Z6996 u28 28) u104 104),Z2225,Z2225⟩,Z3762,(R (R Z5075 u84 84) u90 90)⟩,⟨⟨Z1105,(R (R Z5810 u63 63) u127 127),Z1105,Z1105⟩,⟨(R Z2556 u117 117),(R Z7498 u47 47),(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R (R Z4751 u76 76) u84 84),(R (R Z5183 u84 84) u117 117)⟩,⟨⟨(R u62 (R u30 Z1519 30) 62),(R Z6162 u116 116),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2885,(R (R Z7759 u28 28) u104 104),Z2885,Z2885⟩,(R Z4871 u76 76),(R Z5322 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5330 u90 90) u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1637,(R (R Z6194 u11 11) u28 28),Z1637,Z1637⟩,⟨(R (R Z2904 u54 54) u64 64),(R (R Z7768 u28 28) u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R Z4883 u76 76)⟩,⟨⟨(R u71 Z361 71),Z5457,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1925,Z6737,Z1925,Z1925⟩,Z3351,(R Z4966 u93 93)⟩,⟨⟨(R u65 Z847 65),(R Z5639 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2233,(R (R Z7043 u11 11) u28 28),Z2233,Z2233⟩,Z3782,(R (R Z5081 u84 84) u90 90)⟩,⟨⟨Z1115,(R (R (R Z5831 u63 63) u109 109) u127 127),Z1115,Z1115⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7520 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,(R (R (R Z4760 u76 76) u84 84) u109 109),(R Z5190 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5350 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1712,(R (R Z6284 u13 13) u47 47),Z1712,Z1712⟩,(R u121 Z2952 121),(R Z4904 u84 84)⟩,⟨⟨Z456,(R (R Z5502 u63 63) u127 127),Z456,Z456⟩,⟨(R u71 Z2019 71),Z6807,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3506,(R Z5013 u109 109)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5728 u109 109) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2255,Z7107,Z2255,Z2255⟩,Z3859,(R (R Z5106 u84 84) u93 93)⟩,⟨⟨Z1223,(R (R Z5856 u63 63) u127 127),Z1223,Z1223⟩,⟨Z2652,(R Z7591 u28 28),Z2652,Z2652⟩,(R (R (R Z4785 u76 76) u90 90) u93 93),Z5213⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5382 u90 90) u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1757,(R Z6486 u116 116),Z1757,Z1757⟩,(R u57 Z3021 57),Z4926⟩,⟨⟨(R u16 Z557 16),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R u121 Z2123 121),(R Z6874 u104 104),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3635,Z5036⟩,⟨⟨Z971,(R Z5763 u109 109),Z971,Z971⟩,⟨(R u126 Z2388 126),(R Z7211 u11 11),(R u126 Z2388 126),(R u126 Z2388 126)⟩,(R Z4200 u93 93),(R Z5125 u84 84)⟩,⟨⟨(R (R Z1363 u28 28) u31 31),Z5978,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2679,(R Z7632 u116 116),Z2679,Z2679⟩,(R Z4804 u76 76),Z5245⟩⟩,⟨⟨⟨Z267,(R (R Z5408 u90 90) u117 117),Z267,Z267⟩,⟨(R u100 Z1853 100),(R Z6634 u104 104),(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z3107,(R Z4946 u90 90)⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5612,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z2185,(R Z6957 u116 116),Z2185,Z2185⟩,Z3713,(R (R Z5057 u84 84) u90 90)⟩,⟨⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R Z5787 u63 63) u127 127),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R Z7278 u11 11) u104 104),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,(R (R Z4737 u76 76) u93 93),(R (R Z5170 u84 84) u109 109)⟩,⟨⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6078,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2818 126),Z7729,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R (R Z4858 u63 63) u76 76) u127 127),(R (R Z5306 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1659,(R Z6220 u11 11),Z1659,Z1659⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R Z7825 u104 104) u116 116),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,(R Z4887 u76 76)⟩,⟨⟨(R u65 Z415 65),(R (R Z5463 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6751 u11 11),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3359,(R (R (R Z4978 u63 63) u93 93) u127 127)⟩,⟨⟨(R u65 Z854 65),Z5644,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2238,(R Z7055 u13 13),Z2238,Z2238⟩,Z3799,(R (R Z5086 u84 84) u90 90)⟩,⟨⟨(R Z1124 u94 94),Z5840,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2607 u116 116),(R (R Z7558 u47 47) u104 104),(R Z2607 u116 116),(R Z2607 u116 116)⟩,(R (R Z4765 u76 76) u84 84),(R (R Z5194 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5366 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1738 u36 36),(R Z6362 u28 28),(R Z1738 u36 36),(R Z1738 u36 36)⟩,(R u121 Z2957 121),(R Z4911 u84 84)⟩,⟨⟨Z484,(R Z5514 u93 93),Z484,Z484⟩,⟨Z2044,(R Z6816 u116 116),Z2044,Z2044⟩,Z3545,Z5018⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5746 u63 63) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u100 Z2270 100),(R (R Z7134 u28 28) u47 47),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3863,(R (R (R Z5111 u84 84) u93 93) u117 117)⟩,⟨⟨(R (R Z1230 u84 84) u87 87),(R (R Z5862 u63 63) u127 127),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨(R Z2660 u116 116),(R (R Z7595 u28 28) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R (R Z4790 u76 76) u90 90),(R Z5225 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5387 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1787 u3 3) u36 36) u39 39),(R Z6526 u116 116),(R (R (R Z1787 u3 3) u36 36) u39 39),(R (R (R Z1787 u3 3) u36 36) u39 39)⟩,(R u57 Z3034 57),Z4930⟩,⟨⟨(R (R Z570 u11 11) u28 28),(R (R (R Z5576 u63 63) u93 93) u127 127),(R (R Z570 u11 11) u28 28),(R (R Z570 u11 11) u28 28)⟩,⟨Z2151,(R Z6883 u116 116),Z2151,Z2151⟩,Z3644,(R (R Z5041 u63 63) u127 127)⟩,⟨⟨Z977,(R Z5770 u117 117),Z977,Z977⟩,⟨(R u126 Z2394 126),(R (R Z7224 u11 11) u47 47),(R u126 Z2394 126),(R u126 Z2394 126)⟩,(R Z4280 u90 90),(R (R (R Z5147 u63 63) u84 84) u127 127)⟩,⟨⟨Z1372,(R Z5990 u28 28),Z1372,Z1372⟩,⟨(R Z2692 u36 36),(R (R Z7685 u47 47) u116 116),(R Z2692 u36 36),(R Z2692 u36 36)⟩,(R (R (R (R Z4825 u63 63) u76 76) u93 93) u127 127),Z5268⟩⟩,⟨⟨⟨Z287,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z287,Z287⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R Z6682 u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,(R Z3121 u116 116),(R Z4950 u90 90)⟩,⟨⟨(R u16 Z770 16),Z5619,(R u16 Z770 16),(R u16 Z770 16)⟩,⟨Z2189,(R Z6972 u28 28),Z2189,Z2189⟩,Z3733,(R Z5067 u84 84)⟩,⟨⟨Z1077,Z5797,Z1077,Z1077⟩,⟨(R u57 Z2512 57),(R (R Z7287 u11 11) u47 47),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4742 u76 76),(R (R Z5174 u84 84) u117 117)⟩,⟨⟨(R u62 (R u30 Z1507 30) 62),(R Z6102 u11 11),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R Z7743 u28 28) u104 104),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,(R Z4863 u76 76),(R (R Z5313 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5341 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z1689 65),(R Z6244 u13 13),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2941 57),(R Z7842 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4892 u76 76)⟩,⟨⟨(R u65 Z424 65),Z5474,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1971 u104 104),(R (R Z6762 u11 11) u116 116),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z3380,Z4985⟩,⟨⟨Z875,Z5711,Z875,Z875⟩,⟨Z2242,(R Z7085 u28 28),Z2242,Z2242⟩,Z3806,(R Z5095 u84 84)⟩,⟨⟨Z1182,Z5845,Z1182,Z1182⟩,⟨(R Z2612 u116 116),(R (R Z7564 u47 47) u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R (R Z4770 u76 76) u93 93),(R Z5199 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1746,Z6386,Z1746,Z1746⟩,(R u121 Z2961 121),(R Z4916 u84 84)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5532 u93 93),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z2056 u8 8) u36 36),Z6835,(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,Z3564,Z5022⟩,⟨⟨(R (R Z940 u3 3) u23 23),(R (R Z5751 u63 63) u127 127),(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨(R u100 Z2279 100),(R Z7156 u116 116),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3881,(R Z5116 u84 84)⟩,⟨⟨(R u57 Z1242 57),(R Z5869 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2664 u116 116),(R Z7621 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R (R Z4794 u76 76) u90 90),(R (R Z5231 u93 93) u117 117)⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u36 36),(R (R (R (R Z5396 u63 63) u90 90) u109 109) u127 127),(R (R Z165 u3 3) u36 36),(R (R Z165 u3 3) u36 36)⟩,⟨(R u100 Z1793 100),(R Z6554 u28 28),(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u121 Z3058 121),(R (R Z4936 u63 63) u127 127)⟩,⟨⟨Z652,(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),Z652,Z652⟩,⟨(R (R Z2162 u46 46) u58 58),Z6895,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3672,(R Z5047 u117 117)⟩,⟨⟨Z986,Z5777,Z986,Z986⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R Z7253 u11 11) u28 28),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,(R (R (R Z4418 u63 63) u93 93) u127 127),(R (R Z5153 u84 84) u117 117)⟩,⟨⟨Z1378,Z6008,Z1378,Z1378⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7692 u28 28) u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4835 u76 76),Z5279⟩⟩,⟨⟨⟨Z295,(R Z5418 u93 93),Z295,Z295⟩,⟨Z1879,(R Z6715 u13 13),Z1879,Z1879⟩,(R u126 Z3204 126),Z4957⟩,⟨⟨Z811,(R Z5626 u109 109),Z811,Z811⟩,⟨Z2220,(R Z6993 u28 28),Z2220,Z2220⟩,Z3756,(R (R (R Z5072 u63 63) u84 84) u127 127)⟩,⟨⟨Z1082,Z5802,Z1082,Z1082⟩,⟨(R u121 Z2542 121),Z7490,(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4748 u76 76),(R Z5180 u84 84)⟩,⟨⟨(R u62 (R u30 Z1515 30) 62),(R Z6132 u28 28),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R Z7754 u28 28) u104 104),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,(R (R (R Z4867 u63 63) u76 76) u127 127),(R Z5318 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5346 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z1698 65),(R (R Z6256 u13 13) u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7848 u104 104) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127)⟩,⟨⟨Z436,Z5489,Z436,Z436⟩,⟨Z1975,Z6802,Z1975,Z1975⟩,Z3495,(R (R Z4990 u63 63) u127 127)⟩,⟨⟨Z885,(R (R Z5716 u63 63) u127 127),Z885,Z885⟩,⟨Z2248,Z7096,Z2248,Z2248⟩,Z3835,(R (R (R Z5101 u63 63) u84 84) u127 127)⟩,⟨⟨Z1200,(R (R Z5851 u63 63) u127 127),Z1200,Z1200⟩,⟨Z2623,(R Z7586 u116 116),Z2623,Z2623⟩,(R Z4778 u76 76),(R Z5205 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5378 u90 90) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u100 Z1753 100),(R Z6412 u28 28),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u126 (R u121 Z2992 121) 126),(R (R (R Z4920 u63 63) u84 84) u127 127)⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z5542 u93 93),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u57 Z2095 57),(R Z6844 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3572,(R (R Z5028 u63 63) u127 127)⟩,⟨⟨(R (R Z964 u84 84) u87 87),Z5756,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R Z7168 u116 116),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,(R Z4060 u90 90),(R Z5120 u84 84)⟩,⟨⟨(R u30 Z1293 30),(R Z5964 u11 11),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2671,(R Z7626 u104 104),Z2671,Z2671⟩,(R (R (R (R Z4798 u63 63) u76 76) u90 90) u127 127),Z5237⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u100 Z1799 100),(R (R Z6564 u28 28) u116 116),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R (R Z3092 u58 58) u64 64),(R Z4941 u90 90)⟩,⟨⟨Z683,Z5598,Z683,Z683⟩,⟨Z2175,(R (R Z6912 u11 11) u104 104),Z2175,Z2175⟩,Z3696,(R (R (R Z5053 u63 63) u117 117) u127 127)⟩,⟨⟨Z1032,(R (R Z5782 u63 63) u127 127),Z1032,Z1032⟩,⟨(R u16 Z2472 16),(R (R Z7267 u11 11) u104 104),(R u16 Z2472 16),(R u16 Z2472 16)⟩,(R (R Z4733 u76 76) u84 84),(R (R Z5157 u84 84) u109 109)⟩,⟨⟨Z1391,Z6046,Z1391,Z1391⟩,⟨(R u126 Z2812 126),Z7719,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4853 u76 76),Z5296⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5436,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z6729 u116 116),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,Z3318,Z4961⟩,⟨⟨(R u1 Z823 1),(R Z5634 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2226,(R (R Z6999 u28 28) u116 116),Z2226,Z2226⟩,Z3763,(R (R Z5077 u84 84) u90 90)⟩,⟨⟨Z1106,(R (R (R Z5813 u63 63) u117 117) u127 127),Z1106,Z1106⟩,⟨Z2560,(R Z7499 u116 116),Z2560,Z2560⟩,(R (R (R Z4752 u76 76) u84 84) u90 90),(R Z5184 u84 84)⟩,⟨⟨(R u62 (R u30 Z1520 30) 62),(R Z6164 u116 116),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2888,(R (R (R Z7761 u28 28) u104 104) u116 116),Z2888,Z2888⟩,(R Z4873 u76 76),(R Z5324 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5331 u90 90) u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R Z6196 u11 11) u28 28),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z7817 u116 116),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,(R Z4884 u76 76)⟩,⟨⟨(R u71 Z363 71),Z5458,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1928,(R Z6745 u47 47),Z1928,Z1928⟩,Z3352,(R Z4968 u93 93)⟩,⟨⟨(R u65 Z849 65),Z5640,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2234,(R Z7049 u11 11),Z2234,Z2234⟩,Z3784,(R (R Z5082 u84 84) u90 90)⟩,⟨⟨Z1118,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z1118,Z1118⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z7529 u28 28) u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R (R Z4761 u76 76) u84 84),(R (R (R Z5191 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5351 u63 63) u90 90) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1729,(R Z6292 u13 13),Z1729,Z1729⟩,(R u121 Z2954 121),(R (R Z4905 u84 84) u90 90)⟩,⟨⟨Z459,(R (R (R Z5505 u63 63) u117 117) u127 127),Z459,Z459⟩,⟨(R u71 Z2021 71),(R Z6808 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3509,Z5015⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5733,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2258,Z7124,Z2258,Z2258⟩,Z3860,(R (R (R Z5107 u84 84) u93 93) u109 109)⟩,⟨⟨Z1224,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1224,Z1224⟩,⟨Z2655,(R (R Z7592 u28 28) u104 104),Z2655,Z2655⟩,(R (R Z4786 u76 76) u90 90),Z5216⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5383 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1758,(R Z6494 u28 28),Z1758,Z1758⟩,(R u57 Z3022 57),Z4927⟩,⟨⟨(R u16 Z559 16),(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),(R u16 Z559 16),(R u16 Z559 16)⟩,⟨(R u121 Z2125 121),(R Z6878 u47 47),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3639,Z5037⟩,⟨⟨Z973,(R (R (R Z5767 u63 63) u109 109) u127 127),Z973,Z973⟩,⟨(R u126 Z2390 126),(R (R Z7213 u11 11) u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,(R (R Z4260 u90 90) u93 93),(R (R (R Z5126 u63 63) u84 84) u127 127)⟩,⟨⟨(R (R (R Z1364 u11 11) u28 28) u31 31),Z5980,(R (R (R Z1364 u11 11) u28 28) u31 31),(R (R (R Z1364 u11 11) u28 28) u31 31)⟩,⟨Z2681,(R Z7633 u28 28),Z2681,Z2681⟩,(R Z4806 u76 76),(R (R Z5246 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R Z5409 u90 90),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R u100 Z1859 100),(R Z6646 u116 116),(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R (R Z3118 u116 116) u128 128),(R Z4947 u90 90)⟩,⟨⟨(R Z703 u94 94),(R Z5613 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z2186,Z6960,Z2186,Z2186⟩,Z3715,(R (R Z5059 u84 84) u93 93)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z5793 u109 109),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),(R Z7279 u11 11),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,(R Z4738 u76 76),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127)⟩,⟨⟨(R (R Z1445 u76 76) u84 84),(R Z6082 u104 104),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2825,(R Z7732 u116 116),Z2825,Z2825⟩,(R Z4859 u76 76),(R (R (R Z5309 u63 63) u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5337 u90 90) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z1663 1),(R (R Z6224 u11 11) u47 47),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z7826 u104 104),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,(R (R (R Z4888 u63 63) u76 76) u127 127)⟩,⟨⟨(R u65 Z418 65),Z5464,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1957,(R Z6753 u11 11),Z1957,Z1957⟩,Z3373,Z4981⟩,⟨⟨(R u65 Z856 65),(R (R Z5646 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2239,Z7082,Z2239,Z2239⟩,Z3800,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127)⟩,⟨⟨(R Z1126 u94 94),Z5841,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2608 u116 116),(R (R Z7559 u104 104) u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,(R (R Z4766 u76 76) u84 84),(R Z5195 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5368 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u100 Z1740 100),(R Z6366 u31 31),(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u121 Z2958 121),(R Z4912 u84 84)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5516 u93 93),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z2052 u8 8) u36 36) u39 39),Z6817,(R (R (R Z2052 u8 8) u36 36) u39 39),(R (R (R Z2052 u8 8) u36 36) u39 39)⟩,Z3546,Z5019⟩,⟨⟨Z917,(R Z5748 u117 117),Z917,Z917⟩,⟨Z2271,(R (R Z7135 u28 28) u116 116),Z2271,Z2271⟩,Z3866,(R (R Z5112 u84 84) u93 93)⟩,⟨⟨(R (R Z1231 u84 84) u87 87),(R (R (R Z5865 u63 63) u117 117) u127 127),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R Z2661 u116 116),(R Z7596 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R (R (R Z4791 u76 76) u90 90) u109 109),(R (R Z5227 u93 93) u109 109)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5389 u63 63) u90 90) u127 127),Z141,Z141⟩,⟨(R (R (R Z1788 u3 3) u36 36) u39 39),(R Z6538 u28 28),(R (R (R Z1788 u3 3) u36 36) u39 39),(R (R (R Z1788 u3 3) u36 36) u39 39)⟩,(R u121 Z3046 121),Z4931⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),(R Z5578 u93 93),(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6884 u11 11),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3645,(R Z5043 u117 117)⟩,⟨⟨Z980,Z5771,Z980,Z980⟩,⟨Z2432,(R Z7234 u11 11),Z2432,Z2432⟩,(R (R (R Z4310 u63 63) u90 90) u127 127),(R Z5148 u84 84)⟩,⟨⟨Z1373,(R Z5992 u28 28),Z1373,Z1373⟩,⟨Z2732,(R Z7687 u116 116),Z2732,Z2732⟩,(R Z4832 u76 76),Z5270⟩⟩,⟨⟨⟨Z292,(R Z5415 u90 90),Z292,Z292⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),(R Z6686 u104 104),(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,(R (R Z3123 u116 116) u128 128),(R (R (R Z4951 u63 63) u90 90) u127 127)⟩,⟨⟨(R u16 Z771 16),Z5620,(R u16 Z771 16),(R u16 Z771 16)⟩,⟨(R Z2210 u47 47),Z6976,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3735,(R Z5068 u84 84)⟩,⟨⟨(R u30 Z1078 30),Z5799,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u57 Z2518 57),(R (R Z7288 u11 11) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4745 u76 76),(R Z5176 u84 84)⟩,⟨⟨(R u62 (R u30 Z1509 30) 62),Z6114,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R Z2874 u87 87) u117 117),(R (R Z7746 u28 28) u116 116),(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,(R (R Z4864 u76 76) u117 117),(R Z5314 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5342 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z1692 65),(R Z6248 u13 13),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2945 57),(R (R Z7844 u104 104) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4893 u63 63) u76 76) u127 127)⟩,⟨⟨(R u65 Z427 65),Z5475,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1972 u104 104),Z6793,(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z3415,Z4986⟩,⟨⟨Z877,Z5712,Z877,Z877⟩,⟨Z2243,Z7091,Z2243,Z2243⟩,Z3829,(R Z5097 u84 84)⟩,⟨⟨Z1193,(R (R Z5846 u63 63) u127 127),Z1193,Z1193⟩,⟨Z2613,(R Z7566 u116 116),Z2613,Z2613⟩,(R Z4774 u76 76),(R Z5201 u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5375 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u100 Z1749 100),(R Z6394 u116 116),(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u121 Z2962 121),(R (R Z4917 u84 84) u117 117)⟩,⟨⟨(R Z491 u90 90),(R Z5537 u93 93),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z2083,(R Z6836 u47 47),Z2083,Z2083⟩,Z3568,Z5023⟩,⟨⟨(R Z941 u3 3),(R (R Z5752 u63 63) u127 127),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u100 Z2282 100),(R Z7158 u104 104),(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R Z3976 u76 76),(R Z5117 u84 84)⟩,⟨⟨(R u57 Z1248 57),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2667,Z7622,Z2667,Z2667⟩,(R (R (R Z4795 u76 76) u90 90) u117 117),(R Z5232 u93 93)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u36 36),(R Z5397 u90 90),(R (R (R Z166 u3 3) u8 8) u36 36),(R (R (R Z166 u3 3) u8 8) u36 36)⟩,⟨(R u100 Z1794 100),(R Z6556 u28 28),(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u121 Z3059 121),(R Z4937 u90 90)⟩,⟨⟨(R u16 Z663 16),(R Z5584 u93 93),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z2164,(R Z6896 u104 104),Z2164,Z2164⟩,Z3675,Z5048⟩,⟨⟨Z989,(R (R Z5778 u63 63) u127 127),Z989,Z989⟩,⟨(R (R Z2452 u79 79) u127 127),(R (R (R Z7255 u11 11) u28 28) u116 116),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z4548,(R Z5154 u84 84)⟩,⟨⟨Z1379,(R Z6010 u104 104),Z1379,Z1379⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7693 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R (R (R Z4837 u63 63) u76 76) u127 127),Z5282⟩⟩,⟨⟨⟨Z296,(R (R (R Z5430 u63 63) u93 93) u127 127),Z296,Z296⟩,⟨(R (R Z1894 u5 5) u39 39),Z6718,(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,(R u126 Z3205 126),(R Z4958 u109 109)⟩,⟨⟨(R u1 Z814 1),(R Z5627 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2222,(R Z6994 u28 28),Z2222,Z2222⟩,Z3758,(R (R Z5073 u84 84) u90 90)⟩,⟨⟨Z1088,Z5804,Z1088,Z1088⟩,⟨(R u121 Z2547 121),(R Z7491 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4749 u76 76),(R Z5181 u84 84)⟩,⟨⟨(R u62 (R u30 Z1516 30) 62),Z6138,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2878,(R Z7755 u28 28),Z2878,Z2878⟩,(R Z4869 u76 76),(R (R Z5319 u90 90) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5347 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z1701 65),(R (R Z6260 u13 13) u31 31),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2949 121),(R (R Z7849 u47 47) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4901 u76 76)⟩,⟨⟨Z440,(R Z5490 u117 117),Z440,Z440⟩,⟨(R Z1976 u104 104),(R Z6803 u47 47),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z3498,Z5006⟩,⟨⟨Z887,Z5722,Z887,Z887⟩,⟨Z2249,(R Z7097 u28 28),Z2249,Z2249⟩,Z3840,(R (R Z5102 u84 84) u93 93)⟩,⟨⟨(R (R Z1203 u8 8) u23 23),(R Z5853 u117 117),(R (R Z1203 u8 8) u23 23),(R (R Z1203 u8 8) u23 23)⟩,⟨Z2632,(R (R Z7588 u28 28) u31 31),Z2632,Z2632⟩,(R Z4779 u76 76),(R Z5206 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5379 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u100 Z1754 100),(R Z6430 u104 104),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4921 u90 90)⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R Z5547 u93 93) u117 117),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u121 Z2112 121),(R (R Z6846 u28 28) u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3613,(R (R Z5032 u109 109) u117 117)⟩,⟨⟨(R (R Z966 u84 84) u87 87),Z5758,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R (R (R (R Z2318 u13 13) u46 46) u47 47) u61 61),(R (R Z7170 u47 47) u116 116),(R (R (R (R Z2318 u13 13) u46 46) u47 47) u61 61),(R (R (R (R Z2318 u13 13) u46 46) u47 47) u61 61)⟩,(R Z4068 u93 93),(R Z5121 u84 84)⟩,⟨⟨(R u30 Z1305 30),(R Z5968 u13 13),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2673,(R Z7627 u47 47),Z2673,Z2673⟩,(R Z4800 u76 76),(R Z5239 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5405 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1817,(R Z6568 u28 28),Z1817,Z1817⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4942 u90 90)⟩,⟨⟨Z696,(R (R Z5607 u63 63) u127 127),Z696,Z696⟩,⟨Z2177,(R Z6913 u11 11),Z2177,Z2177⟩,Z3707,Z5054⟩,⟨⟨(R (R Z1044 u5 5) u23 23),(R Z5783 u117 117),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z7268 u11 11),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,(R Z4734 u76 76),(R Z5158 u84 84)⟩,⟨⟨Z1393,Z6058,Z1393,Z1393⟩,⟨(R u126 Z2813 126),(R Z7723 u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4854 u76 76),Z5300⟩⟩,⟨⟨⟨(R u71 Z326 71),Z5437,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z6731 u11 11),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,Z3326,(R Z4962 u117 117)⟩,⟨⟨(R u65 Z840 65),Z5635,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2228,(R Z7036 u116 116),Z2228,Z2228⟩,Z3775,(R (R Z5078 u84 84) u90 90)⟩,⟨⟨Z1108,(R (R Z5815 u63 63) u127 127),Z1108,Z1108⟩,⟨Z2564,Z7500,Z2564,Z2564⟩,(R (R Z4755 u76 76) u84 84),(R Z5185 u84 84)⟩,⟨⟨(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R (R Z6172 u11 11) u13 13),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127)⟩,⟨Z2897,(R (R Z7763 u28 28) u47 47),Z2897,Z2897⟩,(R Z4874 u76 76),(R (R (R Z5326 u63 63) u90 90) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19430 ok19430)
